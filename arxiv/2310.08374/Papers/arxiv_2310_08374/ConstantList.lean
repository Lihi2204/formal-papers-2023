module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v1), https://arxiv.org/abs/2310.08374v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.Doctrine
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Directed
public import Papers.arxiv_2310_08374.AddConstant

/-!
# Lists of Constants and the Diagram `D : J ⥤ Doctrine`

This module formalizes the directed preorder `J` of duplicate-free finite lists of indexed
constants, the iterated products and projections associated to such lists, evaluation of constant
families under finite-product-preserving functors, and the diagram `D : J ⥤ Doctrine` sending each
list to the doctrine obtained by adjoining its product of constants, following Section 3.1
(including Remark 3.9 for object-dependent index families) of Francesca Guffanti, "Rich doctrines
and Henkin's Theorem" (`arXiv:2310.08374v1`).

## Main declarations

- `ConstList`, `ConstList.instPreorder`, `ConstList.instNonempty`, `ConstList.instIsDirectedOrder`:
  the nonempty directed preorder `J` of duplicate-free finite lists in `P.C × Λ`, with
  constructors and operations `nil`, `cons`, `singleton`, `union`, `appendDisjoint`, `filter`,
  `erase`, and `existsUnique_indexMap`.
- `listProd`, `listProdCoord`, `listProdProj`, `listProdProj_ext`, `listProdPermIso`,
  `listProdAppendIso`: iterated finite products indexed by constant lists, coordinate projections,
  list-inclusion projections, permutation isomorphisms, and concatenation isomorphisms.
- `evalConstList`, `evalConstList_comp_map_coord`, `evalConstList_comp_map_proj`,
  `evalConstList_natural`, `addConstSubst_natural`: evaluation of a family of constants along a
  finite-product-preserving functor and its naturality.
- `addConstMap`, `addConstMap_eq_addConstDesc`, `constDiagramMap`, `constDiagram`,
  `addConstNilIso`, `constDiagramMap_comp_addConstDesc`: transition morphisms along base arrows,
  the diagram `D : ConstList P Λ ⥤ Doctrine`, and preservation of all ten doctrine structures
  (`IsPrimary`, `HasBot`, `IsBounded`, `HasFiniteJoins`, `IsImplicative`, `IsHeyting`,
  `IsBoolean`, `IsElementary`, `IsExistential`, `IsUniversal`).
- `DepConstList`, `depListProd`, `depListProdCoord`, `depListProdProj`, `depConstDiagramMap`,
  `depConstDiagram`: the generalization to object-dependent index families `Λ : P.C → Type uL`
  (Remark 3.9).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w uL u' v' w'

/-! ### The directed preorder `J` of constant lists (`ConstList`) -/

/-- A duplicate-free finite list of pairs `(X, λ)` indexing constants of sort `X : P.C` labeled
by `λ : Λ`. -/
@[ext]
structure ConstList (P : Doctrine.{u, v, w}) (Λ : Type uL) : Type (max u uL) where
  /-- The underlying list of `(object, index)` pairs. -/
  entries : List (P.C × Λ)
  /-- All entries in the list are pairwise distinct. -/
  nodup : entries.Nodup

section ConstListPreorder

variable {P : Doctrine.{u, v, w}} {Λ : Type uL}

/-- Preorder on `ConstList P Λ` given by inclusion of underlying finite sets of entries. -/
instance ConstList.instPreorder : Preorder (ConstList P Λ) where
  le l₁ l₂ := ∀ p ∈ l₁.entries, p ∈ l₂.entries
  le_refl _ _ hp := hp
  le_trans _ _ _ h₁₂ h₂₃ p hp := h₂₃ p (h₁₂ p hp)

/-- Characterization of the preorder `≤` on `ConstList P Λ`. -/
@[simp] theorem constList_le_iff {l₁ l₂ : ConstList P Λ} :
    l₁ ≤ l₂ ↔ ∀ p ∈ l₁.entries, p ∈ l₂.entries :=
  Iff.rfl

namespace ConstList

/-- The empty constant list `[]`. -/
@[expose] def nil : ConstList P Λ where
  entries := []
  nodup := List.nodup_nil

@[simp] theorem nil_entries : (nil (P := P) (Λ := Λ)).entries = [] := rfl

/-- Prepend a fresh pair `p ∉ l.entries` to a constant list `l`. -/
@[expose] def cons (p : P.C × Λ) (l : ConstList P Λ) (hp : p ∉ l.entries) : ConstList P Λ where
  entries := p :: l.entries
  nodup := List.nodup_cons.mpr ⟨hp, l.nodup⟩

@[simp] theorem cons_entries (p : P.C × Λ) (l : ConstList P Λ) (hp : p ∉ l.entries) :
    (cons p l hp).entries = p :: l.entries := rfl

/-- The singleton constant list `[p]`. -/
@[expose] def singleton (p : P.C × Λ) : ConstList P Λ where
  entries := [p]
  nodup := List.nodup_singleton p

@[simp] theorem singleton_entries (p : P.C × Λ) :
    (singleton (P := P) p).entries = [p] := rfl

/-- Juxtaposition of `l₁` with all entries of `l₂` not already occurring in `l₁`. -/
def union (l₁ l₂ : ConstList P Λ) : ConstList P Λ :=
  let _ : DecidableEq (P.C × Λ) := Classical.decEq (P.C × Λ)
  { entries := l₁.entries ++ l₂.entries.filter (fun p ↦ decide (p ∉ l₁.entries))
    nodup := List.nodup_append.mpr
      ⟨l₁.nodup, l₂.nodup.filter _, fun a ha b hb hab ↦ by
        rw [List.mem_filter, decide_eq_true_eq] at hb
        exact hb.2 (hab ▸ ha)⟩ }

theorem union_entries (l₁ l₂ : ConstList P Λ) :
    (l₁.union l₂).entries =
      let _ : DecidableEq (P.C × Λ) := Classical.decEq (P.C × Λ)
      l₁.entries ++ l₂.entries.filter (fun p ↦ decide (p ∉ l₁.entries)) := by
  rfl

/-- Append two disjoint constant lists `l₁` and `l₂`. -/
@[expose] def appendDisjoint (l₁ l₂ : ConstList P Λ)
    (h : ∀ p ∈ l₁.entries, p ∉ l₂.entries) : ConstList P Λ where
  entries := l₁.entries ++ l₂.entries
  nodup := List.nodup_append.mpr ⟨l₁.nodup, l₂.nodup, fun a ha _ hb hab ↦ h a ha (hab ▸ hb)⟩

@[simp] theorem appendDisjoint_entries (l₁ l₂ : ConstList P Λ)
    (h : ∀ p ∈ l₁.entries, p ∉ l₂.entries) :
    (l₁.appendDisjoint l₂ h).entries = l₁.entries ++ l₂.entries := rfl

/-- Filter the entries of a constant list by a decidable predicate `q`. -/
def filter (q : P.C × Λ → Prop) [DecidablePred q] (l : ConstList P Λ) : ConstList P Λ where
  entries := l.entries.filter (fun p ↦ decide (q p))
  nodup := l.nodup.filter _

theorem filter_entries (q : P.C × Λ → Prop) [DecidablePred q] (l : ConstList P Λ) :
    (l.filter q).entries = l.entries.filter (fun p ↦ decide (q p)) := by
  rfl

/-- Remove a pair `p` from a constant list `l`. -/
def erase (p : P.C × Λ) (l : ConstList P Λ) : ConstList P Λ :=
  let _ : DecidableEq (P.C × Λ) := Classical.decEq (P.C × Λ)
  { entries := l.entries.erase p
    nodup := l.nodup.erase p }

theorem erase_entries (p : P.C × Λ) (l : ConstList P Λ) :
    (l.erase p).entries =
      let _ : DecidableEq (P.C × Λ) := Classical.decEq (P.C × Λ)
      l.entries.erase p := by
  rfl

theorem nil_le (l : ConstList P Λ) : nil ≤ l := fun _ hp ↦
  absurd hp List.not_mem_nil

theorem le_cons (p : P.C × Λ) (l : ConstList P Λ) (hp : p ∉ l.entries) :
    l ≤ cons p l hp := fun _ hq ↦
  List.mem_cons_of_mem p hq

theorem singleton_le_iff (p : P.C × Λ) (l : ConstList P Λ) :
    singleton p ≤ l ↔ p ∈ l.entries := by
  simp

theorem cons_le_iff (p : P.C × Λ) (l₁ l₂ : ConstList P Λ) (hp : p ∉ l₁.entries) :
    cons p l₁ hp ≤ l₂ ↔ p ∈ l₂.entries ∧ l₁ ≤ l₂ := by
  simp [forall_eq_or_imp]

@[simp] theorem mem_union_iff (l₁ l₂ : ConstList P Λ) (p : P.C × Λ) :
    p ∈ (l₁.union l₂).entries ↔ p ∈ l₁.entries ∨ p ∈ l₂.entries := by
  let _ : DecidableEq (P.C × Λ) := Classical.decEq (P.C × Λ)
  rw [union_entries, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases hp : p ∈ l₁.entries <;> simp [hp]

theorem le_union_left (l₁ l₂ : ConstList P Λ) : l₁ ≤ l₁.union l₂ := fun p hp ↦
  (mem_union_iff l₁ l₂ p).mpr (Or.inl hp)

theorem le_union_right (l₁ l₂ : ConstList P Λ) : l₂ ≤ l₁.union l₂ := fun p hp ↦
  (mem_union_iff l₁ l₂ p).mpr (Or.inr hp)

theorem union_le_iff (l₁ l₂ l₃ : ConstList P Λ) :
    l₁.union l₂ ≤ l₃ ↔ l₁ ≤ l₃ ∧ l₂ ≤ l₃ := by
  simp only [constList_le_iff, mem_union_iff]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩

theorem le_appendDisjoint_left (l₁ l₂ : ConstList P Λ)
    (h : ∀ p ∈ l₁.entries, p ∉ l₂.entries) :
    l₁ ≤ l₁.appendDisjoint l₂ h := fun _ hp ↦
  List.mem_append_left l₂.entries hp

theorem le_appendDisjoint_right (l₁ l₂ : ConstList P Λ)
    (h : ∀ p ∈ l₁.entries, p ∉ l₂.entries) :
    l₂ ≤ l₁.appendDisjoint l₂ h := fun _ hp ↦
  List.mem_append_right l₁.entries hp

@[simp] theorem mem_filter_iff (q : P.C × Λ → Prop) [DecidablePred q]
    (l : ConstList P Λ) (p : P.C × Λ) :
    p ∈ (l.filter q).entries ↔ p ∈ l.entries ∧ q p := by
  rw [filter_entries, List.mem_filter, decide_eq_true_eq]

theorem filter_le (q : P.C × Λ → Prop) [DecidablePred q] (l : ConstList P Λ) :
    l.filter q ≤ l := fun p hp ↦
  ((mem_filter_iff q l p).mp hp).1

@[simp] theorem mem_erase_iff (p q : P.C × Λ) (l : ConstList P Λ) :
    q ∈ (l.erase p).entries ↔ q ≠ p ∧ q ∈ l.entries := by
  let _ : DecidableEq (P.C × Λ) := Classical.decEq (P.C × Λ)
  rw [erase_entries]
  exact l.nodup.mem_erase_iff

theorem not_mem_erase (p : P.C × Λ) (l : ConstList P Λ) :
    p ∉ (l.erase p).entries := by
  simp

theorem erase_le (p : P.C × Λ) (l : ConstList P Λ) : l.erase p ≤ l := fun q hq ↦
  ((mem_erase_iff p q l).mp hq).2

theorem cons_erase_le (p : P.C × Λ) (l : ConstList P Λ) (hp : p ∈ l.entries) :
    cons p (l.erase p) (not_mem_erase p l) ≤ l := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact hp
  · exact ((mem_erase_iff p q l).mp hq').2

theorem le_cons_erase (p : P.C × Λ) (l : ConstList P Λ) :
    l ≤ cons p (l.erase p) (not_mem_erase p l) := by
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem p ((mem_erase_iff p q l).mpr ⟨hqp, hq⟩)

/-- Removing an entry `p ∈ l.entries` and consing it to the front yields a `≤`-equivalent list. -/
theorem cons_erase_equiv (p : P.C × Λ) (l : ConstList P Λ) (hp : p ∈ l.entries) :
    cons p (l.erase p) (not_mem_erase p l) ≤ l ∧
      l ≤ cons p (l.erase p) (not_mem_erase p l) :=
  ⟨cons_erase_le p l hp, le_cons_erase p l⟩

/-- For `l₁ ≤ l₂`, there is a unique index reindexing map `τ : Fin l₁.entries.length →
Fin l₂.entries.length` such that `l₁.entries[i] = l₂.entries[τ i]` for every `i`. -/
theorem existsUnique_indexMap {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    ∃! τ : Fin l₁.entries.length → Fin l₂.entries.length,
      ∀ i : Fin l₁.entries.length, l₁.entries[i] = l₂.entries[τ i] := by
  have hex : ∀ i : Fin l₁.entries.length,
      ∃ j : Fin l₂.entries.length, l₁.entries[i] = l₂.entries[j] := fun i ↦ by
    obtain ⟨j, hj⟩ := List.getElem_of_mem (h _ (List.getElem_mem i.isLt))
    exact ⟨⟨j, hj.1⟩, hj.2.symm⟩
  refine ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec, fun τ' hτ' ↦ funext fun i ↦ ?_⟩
  have heq : l₂.entries[τ' i] = l₂.entries[(hex i).choose] :=
    (hτ' i).symm.trans (hex i).choose_spec
  exact Fin.ext ((List.Nodup.getElem_inj_iff l₂.nodup).mp heq)

/-- Nonemptiness of `ConstList P Λ` via the empty list. -/
instance instNonempty : Nonempty (ConstList P Λ) := ⟨nil⟩

/-- Directedness of the preorder `ConstList P Λ` under list union. -/
instance instIsDirectedOrder : IsDirectedOrder (ConstList P Λ) :=
  ⟨fun l₁ l₂ ↦ ⟨l₁.union l₂, le_union_left l₁ l₂, le_union_right l₁ l₂⟩⟩

end ConstList

end ConstListPreorder

/-! ### Iterated products, coordinates, projections, and evaluation -/

section IteratedProducts

variable (P : Doctrine.{u, v, w}) {Λ : Type uL}

/-- Iterated product `listProd P l : P.C` associated to a list of constant specs, with
`listProd P [] = ⊤_ P.C` and `listProd P (p :: l) = listProd P l ⨯ p.1`. -/
abbrev listProd : List (P.C × Λ) → P.C
  | [] => ⊤_ P.C
  | p :: l => listProd l ⨯ p.1

theorem listProd_nil : listProd P ([] : List (P.C × Λ)) = ⊤_ P.C := rfl

theorem listProd_cons (p : P.C × Λ) (l : List (P.C × Λ)) :
    listProd P (p :: l) = (listProd P l ⨯ p.1) := rfl

/-- Coordinate projection `listProd P l ⟶ p.1` for an entry `p ∈ l`. -/
def listProdCoord : (l : List (P.C × Λ)) → (p : P.C × Λ) → p ∈ l → (listProd P l ⟶ p.1)
  | [], _, hp => absurd hp List.not_mem_nil
  | q :: l, p, hp =>
    let _ : DecidableEq (P.C × Λ) := Classical.decEq (P.C × Λ)
    if h : p = q then
      prod.snd ≫ eqToHom (congrArg Prod.fst h.symm)
    else
      prod.fst ≫ listProdCoord l p ((List.mem_cons.mp hp).resolve_left h)

@[simp] theorem listProdCoord_head (p : P.C × Λ) (l : List (P.C × Λ)) (hp : p ∈ p :: l) :
    listProdCoord P (p :: l) p hp = prod.snd := by
  simp [listProdCoord]

@[simp] theorem listProdCoord_tail (q p : P.C × Λ) (l : List (P.C × Λ))
    (hne : p ≠ q) (hp : p ∈ q :: l) :
    listProdCoord P (q :: l) p hp =
      prod.fst ≫ listProdCoord P l p ((List.mem_cons.mp hp).resolve_left hne) := by
  simp [listProdCoord, hne]

@[simp] theorem listProdCoord_tail_of_nodup (q p : P.C × Λ) (l : List (P.C × Λ))
    (hnd : (q :: l).Nodup) (hp : p ∈ l) {hp' : p ∈ q :: l} :
    listProdCoord P (q :: l) p hp' = prod.fst ≫ listProdCoord P l p hp := by
  have hne : p ≠ q := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hp)
  exact listProdCoord_tail P q p l hne hp'

/-- Extensionality for morphisms into `listProd P l` when `l.Nodup`. -/
theorem listProd_hom_ext {Z : P.C} {l : List (P.C × Λ)} (hnd : l.Nodup)
    {f g : Z ⟶ listProd P l}
    (h : ∀ p (hp : p ∈ l), f ≫ listProdCoord P l p hp = g ≫ listProdCoord P l p hp) :
    f = g := by
  induction l with
  | nil => exact terminal.hom_ext f g
  | cons q l ih =>
    apply prod.hom_ext
    · apply ih (List.nodup_cons.mp hnd).2
      intro p hp
      have hp' : p ∈ q :: l := List.mem_cons_of_mem q hp
      have hq := h p hp'
      rw [listProdCoord_tail_of_nodup P q p l hnd hp] at hq
      simpa only [Category.assoc] using hq
    · have hq := h q List.mem_cons_self
      rwa [listProdCoord_head] at hq

private def listProdProjList :
    (l₁ l₂ : List (P.C × Λ)) → (∀ p ∈ l₁, p ∈ l₂) → (listProd P l₂ ⟶ listProd P l₁)
  | [], _, _ => terminal.from _
  | p :: l₁, l₂, h =>
    prod.lift
      (listProdProjList l₁ l₂ fun q hq ↦ h q (List.mem_cons_of_mem p hq))
      (listProdCoord P l₂ p (h p List.mem_cons_self))

private lemma listProdProjList_comp_coord :
    ∀ (l₁ l₂ : List (P.C × Λ)) (h : ∀ p ∈ l₁, p ∈ l₂) (p : P.C × Λ) (hp : p ∈ l₁),
      listProdProjList P l₁ l₂ h ≫ listProdCoord P l₁ p hp = listProdCoord P l₂ p (h p hp)
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | q :: l₁, l₂, h, p, hp => by
    by_cases hpq : p = q
    · subst hpq
      rw [listProdCoord_head]
      exact prod.lift_snd _ _
    · rw [listProdCoord_tail P q p l₁ hpq hp]
      change prod.lift _ _ ≫ prod.fst ≫ listProdCoord P l₁ p _ = _
      rw [prod.lift_fst_assoc]
      exact listProdProjList_comp_coord l₁ l₂ (fun r hr ↦ h r (List.mem_cons_of_mem q hr)) p
        ((List.mem_cons.mp hp).resolve_left hpq)

/-- Contravariant projection `listProd P l₂.entries ⟶ listProd P l₁.entries` induced by
`h : l₁ ≤ l₂`. -/
def listProdProj {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    listProd P l₂.entries ⟶ listProd P l₁.entries :=
  listProdProjList P l₁.entries l₂.entries h

@[simp] theorem listProdProj_nil (l : ConstList P Λ) (h : ConstList.nil ≤ l) :
    listProdProj P h = terminal.from (listProd P l.entries) := by
  rfl

theorem listProdProj_cons_left (p : P.C × Λ) (l₁ l₂ : ConstList P Λ)
    (hp : p ∉ l₁.entries) (h : ConstList.cons p l₁ hp ≤ l₂) :
    listProdProj P h =
      prod.lift
        (listProdProj P ((ConstList.le_cons p l₁ hp).trans h))
        (listProdCoord P l₂.entries p (h p List.mem_cons_self)) := by
  rfl

@[simp] theorem listProdProj_comp_coord {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂)
    (p : P.C × Λ) (hp : p ∈ l₁.entries) :
    listProdProj P h ≫ listProdCoord P l₁.entries p hp =
      listProdCoord P l₂.entries p (h p hp) :=
  listProdProjList_comp_coord P l₁.entries l₂.entries h p hp

/-- Extensionality for morphisms into `listProd P l.entries`: two morphisms are equal iff they
agree after postcomposition with every coordinate projection `listProdCoord`. -/
theorem listProdProj_ext {Z : P.C} {l : ConstList P Λ} {f g : Z ⟶ listProd P l.entries}
    (h : ∀ p (hp : p ∈ l.entries),
      f ≫ listProdCoord P l.entries p hp = g ≫ listProdCoord P l.entries p hp) :
    f = g :=
  listProd_hom_ext P l.nodup h

theorem listProdProj_ext_iff {Z : P.C} {l : ConstList P Λ} {f g : Z ⟶ listProd P l.entries} :
    f = g ↔ ∀ p (hp : p ∈ l.entries),
      f ≫ listProdCoord P l.entries p hp = g ≫ listProdCoord P l.entries p hp :=
  ⟨fun h _ _ ↦ h ▸ rfl, listProdProj_ext P⟩

@[simp] theorem listProdProj_refl (l : ConstList P Λ) :
    listProdProj P (le_rfl : l ≤ l) = 𝟙 (listProd P l.entries) := by
  apply listProdProj_ext P
  intro p hp
  simp

@[simp] theorem listProdProj_comp {l₁ l₂ l₃ : ConstList P Λ}
    (h₁₂ : l₁ ≤ l₂) (h₂₃ : l₂ ≤ l₃) :
    listProdProj P h₂₃ ≫ listProdProj P h₁₂ = listProdProj P (h₁₂.trans h₂₃) := by
  apply listProdProj_ext P
  intro p hp
  simp [Category.assoc]

@[simp] theorem listProdProj_comp_assoc {l₁ l₂ l₃ : ConstList P Λ} {Z : P.C}
    (h₁₂ : l₁ ≤ l₂) (h₂₃ : l₂ ≤ l₃) (f : listProd P l₁.entries ⟶ Z) :
    listProdProj P h₂₃ ≫ listProdProj P h₁₂ ≫ f = listProdProj P (h₁₂.trans h₂₃) ≫ f := by
  rw [← Category.assoc, listProdProj_comp]

@[simp] theorem listProdProj_le_cons (p : P.C × Λ) (l : ConstList P Λ) (hp : p ∉ l.entries) :
    listProdProj P (ConstList.le_cons p l hp) = prod.fst := by
  apply listProdProj_ext P
  intro q hq
  rw [listProdProj_comp_coord]
  exact listProdCoord_tail_of_nodup P p q l.entries (ConstList.cons p l hp).nodup hq

@[simp] theorem listProdProj_singleton {l : ConstList P Λ} (p : P.C × Λ)
    (h : ConstList.singleton p ≤ l) :
    listProdProj P h ≫ prod.snd = listProdCoord P l.entries p (h p List.mem_cons_self) := by
  simpa using listProdProj_comp_coord P h p List.mem_cons_self

/-- Permutation isomorphism `listProd P l₁.entries ≅ listProd P l₂.entries` induced by mutually
comparable duplicate-free lists `l₁ ≤ l₂` and `l₂ ≤ l₁`. -/
def listProdPermIso {l₁ l₂ : ConstList P Λ} (h₁₂ : l₁ ≤ l₂) (h₂₁ : l₂ ≤ l₁) :
    listProd P l₁.entries ≅ listProd P l₂.entries where
  hom := listProdProj P h₂₁
  inv := listProdProj P h₁₂
  hom_inv_id := by rw [listProdProj_comp, listProdProj_refl]
  inv_hom_id := by rw [listProdProj_comp, listProdProj_refl]

@[simp] theorem listProdPermIso_hom {l₁ l₂ : ConstList P Λ} (h₁₂ : l₁ ≤ l₂) (h₂₁ : l₂ ≤ l₁) :
    (listProdPermIso P h₁₂ h₂₁).hom = listProdProj P h₂₁ := by
  rfl

@[simp] theorem listProdPermIso_inv {l₁ l₂ : ConstList P Λ} (h₁₂ : l₁ ≤ l₂) (h₂₁ : l₂ ≤ l₁) :
    (listProdPermIso P h₁₂ h₂₁).inv = listProdProj P h₁₂ := by
  rfl

/-- Canonical isomorphism `listProd P (l₁ ++ l₂) ≅ listProd P l₂ ⨯ listProd P l₁`. -/
def listProdAppendIso :
    (l₁ l₂ : List (P.C × Λ)) → (listProd P (l₁ ++ l₂) ≅ listProd P l₂ ⨯ listProd P l₁)
  | [], l₂ => (prod.rightUnitor (listProd P l₂)).symm
  | p :: l₁, l₂ =>
    prod.mapIso (listProdAppendIso l₁ l₂) (Iso.refl p.1) ≪≫
      prod.associator (listProd P l₂) (listProd P l₁) p.1

@[simp] theorem listProdAppendIso_hom_snd_coord :
    ∀ (l₁ l₂ : List (P.C × Λ)) (p : P.C × Λ) (hp : p ∈ l₁),
      (listProdAppendIso P l₁ l₂).hom ≫ prod.snd ≫ listProdCoord P l₁ p hp =
        listProdCoord P (l₁ ++ l₂) p (List.mem_append_left l₂ hp)
  | [], _, _, hp => absurd hp List.not_mem_nil
  | q :: l₁, l₂, p, hp => by
    by_cases hpq : p = q
    · subst hpq
      dsimp only [listProdAppendIso, List.cons_append]
      rw [listProdCoord_head, listProdCoord_head]
      simp [prod.associator]
    · have h1 : (listProdAppendIso P (q :: l₁) l₂).hom ≫ prod.snd ≫ prod.fst =
          prod.fst ≫ (listProdAppendIso P l₁ l₂).hom ≫ prod.snd := by
        dsimp only [listProdAppendIso, List.cons_append]
        simp [prod.associator]
      dsimp only [List.cons_append]
      rw [listProdCoord_tail P q p l₁ hpq hp, listProdCoord_tail P q p (l₁ ++ l₂) hpq _,
        ← Category.assoc (prod.snd), ← Category.assoc ((listProdAppendIso P (q :: l₁) l₂).hom),
        h1, Category.assoc, Category.assoc,
        listProdAppendIso_hom_snd_coord l₁ l₂ p ((List.mem_cons.mp hp).resolve_left hpq)]

theorem listProdAppendIso_hom_fst_coord :
    ∀ (l₁ l₂ : List (P.C × Λ)) (p : P.C × Λ) (hp : p ∈ l₂) (_hnot : p ∉ l₁),
      (listProdAppendIso P l₁ l₂).hom ≫ prod.fst ≫ listProdCoord P l₂ p hp =
        listProdCoord P (l₁ ++ l₂) p (List.mem_append_right l₁ hp)
  | [], l₂, p, hp, _ => by
    dsimp only [listProdAppendIso, List.nil_append]
    simp [Limits.prod.rightUnitor]
  | q :: l₁, l₂, p, hp, hnot => by
    have hpq : p ≠ q := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hnot' : p ∉ l₁ := fun h ↦ hnot (List.mem_cons_of_mem q h)
    have h1 : (listProdAppendIso P (q :: l₁) l₂).hom ≫ prod.fst =
        prod.fst ≫ (listProdAppendIso P l₁ l₂).hom ≫ prod.fst := by
      dsimp only [listProdAppendIso, List.cons_append]
      simp [prod.associator]
    dsimp only [List.cons_append]
    rw [listProdCoord_tail P q p (l₁ ++ l₂) hpq _,
      ← Category.assoc ((listProdAppendIso P (q :: l₁) l₂).hom), h1,
      Category.assoc, Category.assoc, listProdAppendIso_hom_fst_coord l₁ l₂ p hp hnot']

theorem listProdAppendIso_hom_fst_appendDisjoint (l₁ l₂ : ConstList P Λ)
    (h : ∀ p ∈ l₁.entries, p ∉ l₂.entries) :
    (listProdAppendIso P l₁.entries l₂.entries).hom ≫ prod.fst =
      listProdProj P (ConstList.le_appendDisjoint_right l₁ l₂ h) := by
  apply listProdProj_ext P
  intro p hp
  rw [Category.assoc, listProdAppendIso_hom_fst_coord P l₁.entries l₂.entries p hp
    (fun h₁ ↦ h p h₁ hp)]
  exact (listProdProj_comp_coord P (ConstList.le_appendDisjoint_right l₁ l₂ h) p hp).symm

theorem listProdAppendIso_hom_snd_appendDisjoint (l₁ l₂ : ConstList P Λ)
    (h : ∀ p ∈ l₁.entries, p ∉ l₂.entries) :
    (listProdAppendIso P l₁.entries l₂.entries).hom ≫ prod.snd =
      listProdProj P (ConstList.le_appendDisjoint_left l₁ l₂ h) := by
  apply listProdProj_ext P
  intro p hp
  rw [Category.assoc, listProdAppendIso_hom_snd_coord P l₁.entries l₂.entries p hp]
  exact (listProdProj_comp_coord P (ConstList.le_appendDisjoint_left l₁ l₂ h) p hp).symm

/-! ### Evaluating a constant family along a product-preserving functor -/

/-- Evaluate a family of constants `c p : ⊤_ D ⟶ H.obj p.1` on a list `l` to obtain a morphism
`⊤_ D ⟶ H.obj (listProd P l)`. -/
def evalConstList {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1) :
    (l : List (P.C × Λ)) → (⊤_ D ⟶ H.obj (listProd P l))
  | [] => inv (terminalComparison H)
  | p :: l =>
    prod.lift (evalConstList H c l) (c p) ≫ inv (prodComparison H (listProd P l) p.1)

@[simp] theorem evalConstList_nil {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1) :
    evalConstList P H c [] = inv (terminalComparison H) := by
  rfl

@[simp] theorem evalConstList_cons {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1) (p : P.C × Λ) (l : List (P.C × Λ)) :
    evalConstList P H c (p :: l) =
      prod.lift (evalConstList P H c l) (c p) ≫
        inv (prodComparison H (listProd P l) p.1) := by
  rfl

@[simp] theorem evalConstList_comp_map_coord {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1) :
    ∀ (l : List (P.C × Λ)) (p : P.C × Λ) (hp : p ∈ l),
      evalConstList P H c l ≫ H.map (listProdCoord P l p hp) = c p
  | [], _, hp => absurd hp List.not_mem_nil
  | q :: l, p, hp => by
    by_cases hpq : p = q
    · subst hpq
      rw [evalConstList_cons, listProdCoord_head, Category.assoc,
        inv_prodComparison_map_snd, prod.lift_snd]
    · rw [evalConstList_cons, listProdCoord_tail P q p l hpq hp, H.map_comp,
        Category.assoc, inv_prodComparison_map_fst_assoc, prod.lift_fst_assoc]
      exact evalConstList_comp_map_coord H c l p ((List.mem_cons.mp hp).resolve_left hpq)

private lemma evalConstList_comp_map_projList {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1) :
    ∀ (l₁ l₂ : List (P.C × Λ)) (h : ∀ p ∈ l₁, p ∈ l₂),
      evalConstList P H c l₂ ≫ H.map (listProdProjList P l₁ l₂ h) = evalConstList P H c l₁
  | [], l₂, _ => by
    exact (cancel_mono (terminalComparison H)).mp (terminal.hom_ext _ _)
  | p :: l₁, l₂, h => by
    apply (cancel_mono (prodComparison H (listProd P l₁) p.1)).mp
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prodComparison_fst, ← H.map_comp]
      change evalConstList P H c l₂ ≫ H.map (prod.lift _ _ ≫ prod.fst) = _
      rw [prod.lift_fst, evalConstList_comp_map_projList H c l₁ l₂ _, evalConstList_cons,
        Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_fst]
    · rw [Category.assoc, Category.assoc, prodComparison_snd, ← H.map_comp]
      change evalConstList P H c l₂ ≫ H.map (prod.lift _ _ ≫ prod.snd) = _
      rw [prod.lift_snd, evalConstList_comp_map_coord, evalConstList_cons,
        Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_snd]

@[simp] theorem evalConstList_comp_map_proj {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1)
    {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    evalConstList P H c l₂.entries ≫ H.map (listProdProj P h) =
      evalConstList P H c l₁.entries :=
  evalConstList_comp_map_projList P H c l₁.entries l₂.entries h

/-- Naturality of `evalConstList` with respect to any natural transformation `γ : H ⟶ K` between
finite-product-preserving functors. -/
theorem evalConstList_natural {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    {H K : P.C ⥤ D} [PreservesFiniteProducts H] [PreservesFiniteProducts K]
    (γ : H ⟶ K) (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1) :
    ∀ (l : List (P.C × Λ)),
      evalConstList P H c l ≫ γ.app (listProd P l) =
        evalConstList P K (fun p ↦ c p ≫ γ.app p.1) l
  | [] => by
    exact (cancel_mono (terminalComparison K)).mp (terminal.hom_ext _ _)
  | p :: l => by
    apply (cancel_mono (prodComparison K (listProd P l) p.1)).mp
    apply prod.hom_ext
    · rw [evalConstList_cons, evalConstList_cons, Category.assoc, Category.assoc,
        prodComparison_fst, ← γ.naturality (prod.fst : listProd P l ⨯ p.1 ⟶ listProd P l),
        Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_fst]
      rw [← Category.assoc (inv (prodComparison H _ _)), inv_prodComparison_map_fst,
        prod.lift_fst_assoc, evalConstList_natural γ c l]
    · rw [evalConstList_cons, evalConstList_cons, Category.assoc, Category.assoc,
        prodComparison_snd, ← γ.naturality (prod.snd : listProd P l ⨯ p.1 ⟶ p.1),
        Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_snd]
      rw [← Category.assoc (inv (prodComparison H _ _)), inv_prodComparison_map_snd,
        prod.lift_snd_assoc]

/-- Naturality of `addConstSubst` with respect to a natural transformation `γ : φ.base ⟶ ψ.base`
between doctrine morphisms `φ, ψ : P → R`. -/
theorem addConstSubst_natural {R : Doctrine.{u', v', w'}}
    {φ ψ : Doctrine.Hom P R} (γ : φ.base ⟶ ψ.base)
    (X : P.C) (c : ⊤_ R.C ⟶ φ.base.obj X) (A : P.C) :
    addConstSubst X φ c A ≫ γ.app (X ⨯ A) =
      γ.app A ≫ addConstSubst X ψ (c ≫ γ.app X) A := by
  rw [← cancel_mono (prodComparison ψ.base X A)]
  apply prod.hom_ext
  · have hterm : γ.app A ≫ terminal.from (ψ.base.obj A) = terminal.from (φ.base.obj A) :=
      terminal.hom_ext _ _
    rw [Category.assoc, Category.assoc, prodComparison_fst,
      ← γ.naturality (prod.fst : X ⨯ A ⟶ X),
      ← Category.assoc (addConstSubst X φ c A), addConstSubst_comp_map_fst,
      Category.assoc, Category.assoc, prodComparison_fst, Category.assoc,
      addConstSubst_comp_map_fst, ← Category.assoc, ← Category.assoc, hterm, Category.assoc]
  · rw [Category.assoc, Category.assoc, prodComparison_snd,
      ← γ.naturality (prod.snd : X ⨯ A ⟶ A),
      ← Category.assoc (addConstSubst X φ c A), addConstSubst_comp_map_snd, Category.id_comp,
      Category.assoc, Category.assoc, prodComparison_snd,
      addConstSubst_comp_map_snd, Category.comp_id]

end IteratedProducts

/-! ### Transition morphisms `addConstMap` and the diagram `constDiagram` -/

section AddConstMap

variable (P : Doctrine.{u, v, w})

private lemma doctrineHom_ext_of_base_eq {P₁ : Doctrine.{u, v, w}} {R₁ : Doctrine.{u', v', w'}}
    {ξ₁ ξ₂ : Doctrine.Hom P₁ R₁} (hbase : ξ₁.base = ξ₂.base) (happ : HEq ξ₁.app ξ₂.app) :
    ξ₁ = ξ₂ := by
  cases ξ₁; cases ξ₂; cases hbase; cases happ; rfl

/-- Base functor `AddConstCat P X ⥤ AddConstCat P Y` induced contravariantly by a base arrow
`p : Y ⟶ X`, acting as the identity on objects and precomposing by `p ⨯ 𝟙 A` on morphisms. -/
@[expose] def addConstMapFunctor {X Y : P.C} (p : Y ⟶ X) :
    AddConstCat P X ⥤ AddConstCat P Y where
  obj A := ⟨A.obj⟩
  map {A B} f := AddConstCat.fromBase (prod.map p (𝟙 A.obj) ≫ AddConstCat.toBase f)
  map_id A := by
    change prod.map p (𝟙 A.obj) ≫ (prod.snd : X ⨯ A.obj ⟶ A.obj) = prod.snd
    simp
  map_comp {A B C} f g := by
    change prod.map p (𝟙 A.obj) ≫
        (prod.lift prod.fst (AddConstCat.toBase f) ≫ AddConstCat.toBase g) =
      prod.lift prod.fst (prod.map p (𝟙 A.obj) ≫ AddConstCat.toBase f) ≫
        (prod.map p (𝟙 B.obj) ≫ AddConstCat.toBase g)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply prod.hom_ext <;> simp

private lemma addConstSubst_addConstHom_proj {X Y : P.C} (p : Y ⟶ X) (A : P.C) :
    AddConstCat.toBase
      (addConstSubst X (addConstHom P Y)
        (AddConstCat.fromBase (A := ⊤_ (AddConstCat P Y)) (B := ⟨X⟩) (prod.fst ≫ p)) A) =
    prod.map p (𝟙 A) := by
  rw [addConstSubst_def, inv_prodComparison_addConstHom, addConstProd_lift_comp_iso_hom]
  apply prod.hom_ext
  · simp only [prod.lift_fst, prod.map_fst]
    rw [AddConstCat.comp_toBase]
    change prod.lift prod.fst _ ≫ prod.fst ≫ p = prod.fst ≫ p
    rw [prod.lift_fst_assoc]
  · simp [AddConstCat.id_toBase]

theorem addConstMapFunctor_eq_addConstDescFunctor {X Y : P.C} (p : Y ⟶ X) :
    addConstMapFunctor P p =
      addConstDescFunctor X (addConstHom P Y)
        (AddConstCat.fromBase (A := ⊤_ (AddConstCat P Y)) (B := ⟨X⟩) (prod.fst ≫ p)) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun A B f ↦ ?_)
  change prod.map p (𝟙 A.obj) ≫ AddConstCat.toBase f =
    AddConstCat.toBase
      (𝟙 (⟨A.obj⟩ : AddConstCat P Y) ≫
        (addConstSubst X (addConstHom P Y)
          (AddConstCat.fromBase (A := ⊤_ (AddConstCat P Y)) (B := ⟨X⟩) (prod.fst ≫ p)) A.obj ≫
          AddConstCat.ofHom (P := P) (X := Y) (A := ⟨X ⨯ A.obj⟩) (B := ⟨B.obj⟩)
            (AddConstCat.toBase f)) ≫
        𝟙 (⟨B.obj⟩ : AddConstCat P Y))
  rw [Category.id_comp, Category.comp_id, AddConstCat.comp_ofHom_toBase,
    addConstSubst_addConstHom_proj]

/-- The Kleisli transition functor `addConstMapFunctor P p` preserves finite products. -/
instance preservesFiniteProducts_addConstMapFunctor {X Y : P.C} (p : Y ⟶ X) :
    PreservesFiniteProducts (addConstMapFunctor P p) := by
  rw [addConstMapFunctor_eq_addConstDescFunctor]
  exact preservesFiniteProducts_addConstDescFunctor X (addConstHom P Y)
    (AddConstCat.fromBase (A := ⊤_ (AddConstCat P Y)) (B := ⟨X⟩) (prod.fst ≫ p))

/-- Contravariant doctrine morphism `addConst P X ⟶ addConst P Y` induced by `p : Y ⟶ X`. -/
@[expose] def addConstMap {X Y : P.C} (p : Y ⟶ X) :
    Doctrine.Hom (addConst P X) (addConst P Y) where
  base := addConstMapFunctor P p
  preservesFiniteProducts := preservesFiniteProducts_addConstMapFunctor P p
  app A := P.reindex (prod.map p (𝟙 A.obj))
  naturality {A B} f α := by
    change P.reindex (prod.map p (𝟙 A.obj))
        (P.reindex (prod.lift prod.fst (AddConstCat.toBase f)) α) =
      P.reindex (prod.lift prod.fst (prod.map p (𝟙 A.obj) ≫ AddConstCat.toBase f))
        (P.reindex (prod.map p (𝟙 B.obj)) α)
    rw [← P.reindex_comp, ← P.reindex_comp]
    have hm : prod.map p (𝟙 A.obj) ≫ prod.lift prod.fst (AddConstCat.toBase f) =
        prod.lift prod.fst (prod.map p (𝟙 A.obj) ≫ AddConstCat.toBase f) ≫
          prod.map p (𝟙 B.obj) := by
      apply prod.hom_ext <;> simp
    rw [hm]

theorem addConstMap_base_obj {X Y : P.C} (p : Y ⟶ X) (A : AddConstCat P X) :
    (addConstMap P p).base.obj A = ⟨A.obj⟩ := rfl

@[simp] theorem addConstMap_base_map {X Y : P.C} (p : Y ⟶ X)
    {A B : AddConstCat P X} (f : A ⟶ B) :
    AddConstCat.toBase ((addConstMap P p).base.map f) =
      prod.map p (𝟙 A.obj) ≫ AddConstCat.toBase f := rfl

@[simp] theorem addConstMap_app {X Y : P.C} (p : Y ⟶ X)
    (A : AddConstCat P X) (α : P.fiber (X ⨯ A.obj)) :
    (addConstMap P p).app A α = P.reindex (prod.map p (𝟙 A.obj)) α := rfl

/-- `addConstMap P p` coincides with the universal factorization `addConstDesc` of
`addConstHom P Y` at the constant `prod.fst ≫ p`. -/
theorem addConstMap_eq_addConstDesc {X Y : P.C} (p : Y ⟶ X) :
    addConstMap P p =
      addConstDesc P X (addConstHom P Y)
        (AddConstCat.fromBase (A := ⊤_ (AddConstCat P Y)) (B := ⟨X⟩) (prod.fst ≫ p)) := by
  apply doctrineHom_ext_of_base_eq
  · exact addConstMapFunctor_eq_addConstDescFunctor P p
  · refine heq_of_eq (funext fun A ↦ ?_)
    ext α
    change P.reindex (prod.map p (𝟙 A.obj)) α =
      P.reindex
        (prod.lift prod.fst (AddConstCat.toBase
          (addConstSubst X (addConstHom P Y)
            (AddConstCat.fromBase (A := ⊤_ (AddConstCat P Y)) (B := ⟨X⟩) (prod.fst ≫ p)) A.obj)))
        (P.reindex prod.snd α)
    rw [← P.reindex_comp, prod.lift_snd, addConstSubst_addConstHom_proj]

@[simp] theorem addConstMap_id (X : P.C) :
    addConstMap P (𝟙 X) = Doctrine.Hom.id (addConst P X) := by
  apply doctrineHom_ext_of_base_eq
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun A B f ↦ ?_)
    change prod.map (𝟙 X) (𝟙 A.obj) ≫ AddConstCat.toBase f =
      AddConstCat.toBase (𝟙 A ≫ f ≫ 𝟙 B)
    rw [prod.map_id_id, Category.id_comp, Category.id_comp, Category.comp_id]
  · refine heq_of_eq (funext fun A ↦ ?_)
    ext α
    change P.reindex (prod.map (𝟙 X) (𝟙 A.obj)) α = α
    rw [prod.map_id_id, P.reindex_id]

@[simp] theorem addConstMap_comp {X Y Z : P.C} (p : Y ⟶ X) (q : Z ⟶ Y) :
    (addConstMap P p).comp (addConstMap P q) = addConstMap P (q ≫ p) := by
  apply doctrineHom_ext_of_base_eq
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun A B f ↦ ?_)
    change prod.map q (𝟙 A.obj) ≫ prod.map p (𝟙 A.obj) ≫ AddConstCat.toBase f =
      AddConstCat.toBase
        (𝟙 (⟨A.obj⟩ : AddConstCat P Z) ≫
          AddConstCat.fromBase (prod.map (q ≫ p) (𝟙 A.obj) ≫ AddConstCat.toBase f) ≫
          𝟙 (⟨B.obj⟩ : AddConstCat P Z))
    rw [Category.id_comp, Category.comp_id, ← Category.assoc, prod.map_map, Category.comp_id]
  · refine heq_of_eq (funext fun A ↦ ?_)
    ext α
    change P.reindex (prod.map q (𝟙 A.obj)) (P.reindex (prod.map p (𝟙 A.obj)) α) =
      P.reindex (prod.map (q ≫ p) (𝟙 A.obj)) α
    rw [← P.reindex_comp, prod.map_map, Category.comp_id]

@[simp] theorem addConstHom_comp_addConstMap {X Y : P.C} (p : Y ⟶ X) :
    (addConstHom P X).comp (addConstMap P p) = addConstHom P Y := by
  rw [addConstMap_eq_addConstDesc, addConstHom_comp_addConstDesc]

theorem addConstMap_isPrimary [P.IsPrimary] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsPrimary := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isPrimary P X (addConstHom P Y) _ (addConstHom_isPrimary P Y)

theorem addConstMap_hasBot [P.HasBot] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).HasBot := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_hasBot P X (addConstHom P Y) _ (addConstHom_hasBot P Y)

theorem addConstMap_isBounded [P.IsBounded] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsBounded := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isBounded P X (addConstHom P Y) _ (addConstHom_isBounded P Y)

theorem addConstMap_hasFiniteJoins [P.HasFiniteJoins] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).HasFiniteJoins := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_hasFiniteJoins P X (addConstHom P Y) _ (addConstHom_hasFiniteJoins P Y)

theorem addConstMap_isImplicative [P.IsImplicative] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsImplicative := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isImplicative P X (addConstHom P Y) _ (addConstHom_isImplicative P Y)

theorem addConstMap_isHeyting [P.IsHeyting] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsHeyting := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isHeyting P X (addConstHom P Y) _ (addConstHom_isHeyting P Y)

theorem addConstMap_isBoolean [P.IsBoolean] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsBoolean := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isBoolean P X (addConstHom P Y) _ (addConstHom_isBoolean P Y)

theorem addConstMap_isElementary [P.IsElementary] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsElementary := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isElementary P X (addConstHom P Y) _ (addConstHom_isElementary P Y)

theorem addConstMap_isExistential [P.IsExistential] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsExistential := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isExistential P X (addConstHom P Y) _ (addConstHom_isExistential P Y)

theorem addConstMap_isUniversal [P.IsUniversal] {X Y : P.C} (p : Y ⟶ X) :
    (addConstMap P p).IsUniversal := by
  rw [addConstMap_eq_addConstDesc]
  exact addConstDesc_isUniversal P X (addConstHom P Y) _ (addConstHom_isUniversal P Y)

end AddConstMap

section ConstDiagram

variable (P : Doctrine.{u, v, w}) {Λ : Type uL}

/-- Transition doctrine morphism `(F_{l₁, l₂}, 𝔣_{l₁, l₂}) : P_{∏ l₁} → P_{∏ l₂}` for
`h : l₁ ≤ l₂`. -/
@[expose] def constDiagramMap {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    Doctrine.Hom (addConst P (listProd P l₁.entries)) (addConst P (listProd P l₂.entries)) :=
  addConstMap P (listProdProj P h)

theorem constDiagramMap_base_obj {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂)
    (A : AddConstCat P (listProd P l₁.entries)) :
    (constDiagramMap P h).base.obj A = ⟨A.obj⟩ := rfl

@[simp] theorem constDiagramMap_base_map {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂)
    {A B : AddConstCat P (listProd P l₁.entries)} (f : A ⟶ B) :
    AddConstCat.toBase ((constDiagramMap P h).base.map f) =
      prod.map (listProdProj P h) (𝟙 A.obj) ≫ AddConstCat.toBase f := rfl

@[simp] theorem constDiagramMap_app {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂)
    (A : AddConstCat P (listProd P l₁.entries))
    (α : P.fiber (listProd P l₁.entries ⨯ A.obj)) :
    (constDiagramMap P h).app A α =
      P.reindex (prod.map (listProdProj P h) (𝟙 A.obj)) α := rfl

theorem constDiagramMap_eq_addConstDesc {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    constDiagramMap P h =
      addConstDesc P (listProd P l₁.entries) (addConstHom P (listProd P l₂.entries))
        (AddConstCat.fromBase (A := ⊤_ (AddConstCat P (listProd P l₂.entries)))
          (B := ⟨listProd P l₁.entries⟩) (prod.fst ≫ listProdProj P h)) :=
  addConstMap_eq_addConstDesc P (listProdProj P h)

@[simp] theorem constDiagramMap_refl (l : ConstList P Λ) :
    constDiagramMap P (le_rfl : l ≤ l) =
      Doctrine.Hom.id (addConst P (listProd P l.entries)) := by
  change addConstMap P (listProdProj P (le_rfl : l ≤ l)) = _
  rw [listProdProj_refl, addConstMap_id]

@[simp] theorem constDiagramMap_comp {l₁ l₂ l₃ : ConstList P Λ}
    (h₁₂ : l₁ ≤ l₂) (h₂₃ : l₂ ≤ l₃) :
    (constDiagramMap P h₁₂).comp (constDiagramMap P h₂₃) =
      constDiagramMap P (h₁₂.trans h₂₃) := by
  change (addConstMap P (listProdProj P h₁₂)).comp (addConstMap P (listProdProj P h₂₃)) =
    addConstMap P (listProdProj P (h₁₂.trans h₂₃))
  rw [addConstMap_comp, listProdProj_comp]

@[simp] theorem addConstHom_comp_constDiagramMap {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (addConstHom P (listProd P l₁.entries)).comp (constDiagramMap P h) =
      addConstHom P (listProd P l₂.entries) :=
  addConstHom_comp_addConstMap P (listProdProj P h)

/-- The diagram `D : ConstList P Λ ⥤ Doctrine` sending each constant list `l` to the doctrine
`addConst P (listProd P l.entries)`. -/
@[expose] def constDiagram (Λ : Type uL) : ConstList P Λ ⥤ Doctrine.{u, v, w} where
  obj l := addConst P (listProd P l.entries)
  map h := constDiagramMap P (leOfHom h)
  map_id l := constDiagramMap_refl P l
  map_comp f g := (constDiagramMap_comp P (leOfHom f) (leOfHom g)).symm

@[simp] theorem constDiagram_obj (Λ : Type uL) (l : ConstList P Λ) :
    (constDiagram P Λ).obj l = addConst P (listProd P l.entries) := rfl

@[simp] theorem constDiagram_map (Λ : Type uL) {l₁ l₂ : ConstList P Λ} (h : l₁ ⟶ l₂) :
    (constDiagram P Λ).map h = constDiagramMap P (leOfHom h) := rfl

/-- Canonical isomorphism `P ≅ addConst P (⊤_ P.C)` in `Doctrine`. -/
def addConstTerminalDoctrineIso : P ≅ addConst P (⊤_ P.C) where
  hom := addConstHom P (⊤_ P.C)
  inv := addConstDesc P (⊤_ P.C) (Doctrine.Hom.id P)
    (𝟙 (⊤_ P.C) : ⊤_ P.C ⟶ (Doctrine.Hom.id P).base.obj (⊤_ P.C))
  hom_inv_id := addConstHom_comp_addConstDesc P (⊤_ P.C) (Doctrine.Hom.id P)
    (𝟙 (⊤_ P.C) : ⊤_ P.C ⟶ (Doctrine.Hom.id P).base.obj (⊤_ P.C))
  inv_hom_id := by
    let c₀ : ⊤_ P.C ⟶ (Doctrine.Hom.id P).base.obj (⊤_ P.C) := 𝟙 (⊤_ P.C)
    have hsub : ∀ A : P.C,
        (addConstSubst (⊤_ P.C) (Doctrine.Hom.id P) c₀ A : A ⟶ (⊤_ P.C) ⨯ A) =
          prod.lift (terminal.from A) (𝟙 A) := fun A ↦ by
      rw [addConstSubst_def]
      have hc : inv (prodComparison (𝟭 P.C) (⊤_ P.C) A) = 𝟙 ((⊤_ P.C) ⨯ A) := by
        apply IsIso.inv_eq_of_hom_inv_id
        apply prod.hom_ext <;> simp [prodComparison]
      change prod.lift (terminal.from A ≫ 𝟙 (⊤_ P.C)) (𝟙 A) ≫
          inv (prodComparison (𝟭 P.C) (⊤_ P.C) A) = _
      rw [Category.comp_id, hc, Category.comp_id]
    have hcomp : ∀ A : P.C,
        (prod.snd : (⊤_ P.C) ⨯ A ⟶ A) ≫ prod.lift (terminal.from A) (𝟙 A) =
          𝟙 ((⊤_ P.C) ⨯ A) := fun A ↦ by
      apply prod.hom_ext
      · exact terminal.hom_ext _ _
      · simp
    apply doctrineHom_ext_of_base_eq
    · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun A B f ↦ ?_)
      change (prod.snd : (⊤_ P.C) ⨯ A.obj ⟶ A.obj) ≫
          (addConstSubst (⊤_ P.C) (Doctrine.Hom.id P) c₀ A.obj :
            A.obj ⟶ (⊤_ P.C) ⨯ A.obj) ≫ AddConstCat.toBase f =
        AddConstCat.toBase (𝟙 A ≫ f ≫ 𝟙 B)
      rw [hsub A.obj]
      change (prod.snd : (⊤_ P.C) ⨯ A.obj ⟶ A.obj) ≫
          prod.lift (terminal.from A.obj) (𝟙 A.obj) ≫ AddConstCat.toBase f = _
      rw [← Category.assoc, hcomp A.obj, Category.id_comp, Category.id_comp, Category.comp_id]
    · refine heq_of_eq (funext fun A ↦ ?_)
      ext α
      change P.reindex (prod.snd : (⊤_ P.C) ⨯ A.obj ⟶ A.obj)
          (P.reindex (addConstSubst (⊤_ P.C) (Doctrine.Hom.id P) c₀ A.obj :
            A.obj ⟶ (⊤_ P.C) ⨯ A.obj) α) = α
      rw [hsub A.obj]
      change P.reindex (prod.snd : (⊤_ P.C) ⨯ A.obj ⟶ A.obj)
          (P.reindex (prod.lift (terminal.from A.obj) (𝟙 A.obj)) α) = α
      rw [← P.reindex_comp, hcomp A.obj, P.reindex_id]

/-- Canonical isomorphism `P ≅ (constDiagram P Λ).obj ConstList.nil` identifying `P` with
`addConst P (⊤_ P.C)`. -/
def addConstNilIso (Λ : Type uL) : P ≅ (constDiagram P Λ).obj ConstList.nil :=
  addConstTerminalDoctrineIso P

/-- Cocone compatibility for `addConstDesc` evaluated on a family of constants `c` along the
diagram `constDiagram P Λ`. -/
theorem constDiagramMap_comp_addConstDesc {R : Doctrine.{u', v', w'}}
    (φ : Doctrine.Hom P R) (c : ∀ p : P.C × Λ, ⊤_ R.C ⟶ φ.base.obj p.1)
    {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).comp
        (addConstDesc P (listProd P l₂.entries) φ (evalConstList P φ.base c l₂.entries)) =
      addConstDesc P (listProd P l₁.entries) φ (evalConstList P φ.base c l₁.entries) := by
  let ψ₂ := addConstDesc P (listProd P l₂.entries) φ (evalConstList P φ.base c l₂.entries)
  have hcomp :
      (addConstHom P (listProd P l₁.entries)).comp ((constDiagramMap P h).comp ψ₂) = φ := by
    rw [← Doctrine.Hom.comp_assoc, addConstHom_comp_constDiagramMap,
      addConstHom_comp_addConstDesc]
  refine addConstDesc_eq P (listProd P l₁.entries) φ (evalConstList P φ.base c l₁.entries)
    ((constDiagramMap P h).comp ψ₂) hcomp ?_
  change ψ₂.base.map ((constDiagramMap P h).base.map (addConstNewConst P _)) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  let T₁ : AddConstCat P (listProd P l₂.entries) :=
    ⟨(⊤_ (AddConstCat P (listProd P l₁.entries))).obj⟩
  let X₁ : AddConstCat P (listProd P l₂.entries) := ⟨listProd P l₁.entries⟩
  have hnew :
      ((constDiagramMap P h).base.map (addConstNewConst P (listProd P l₁.entries)) : T₁ ⟶ X₁) =
      terminal.from T₁ ≫ addConstNewConst P (listProd P l₂.entries) ≫
        (addConstHom P (listProd P l₂.entries)).base.map (listProdProj P h) := by
    rw [← Category.assoc]
    change prod.map (listProdProj P h) (𝟙 _) ≫ prod.fst =
      AddConstCat.toBase
        ((terminal.from T₁ ≫ addConstNewConst P _) ≫ AddConstCat.ofHom (listProdProj P h))
    rw [AddConstCat.comp_ofHom_toBase, terminal_from_comp_addConstNewConst, prod.map_fst]
  have hmap : ψ₂.base.map
      ((addConstHom P (listProd P l₂.entries)).base.map (listProdProj P h)) =
      φ.base.map (listProdProj P h) := by
    dsimp only [ψ₂]
    rw [AddConstCat.ofHom_toBase, φ.base.map_comp, ← Category.assoc,
      addConstSubst_comp_map_snd, Category.id_comp]
  have hrhs : ψ₂.base.map (terminal.from T₁ ≫ addConstNewConst P (listProd P l₂.entries) ≫
        (addConstHom P (listProd P l₂.entries)).base.map (listProdProj P h)) =
      terminal.from (ψ₂.base.obj T₁) ≫ evalConstList P φ.base c l₁.entries := by
    rw [ψ₂.base.map_comp, ψ₂.base.map_comp, addConstDesc_map_newConst, hmap,
      Category.assoc (terminalComparison _), evalConstList_comp_map_proj, ← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _
  exact (congrArg (fun f : T₁ ⟶ X₁ ↦ ψ₂.base.map f) hnew).trans hrhs

theorem constDiagramMap_isPrimary [P.IsPrimary] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsPrimary :=
  addConstMap_isPrimary P (listProdProj P h)

theorem constDiagramMap_hasBot [P.HasBot] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).HasBot :=
  addConstMap_hasBot P (listProdProj P h)

theorem constDiagramMap_isBounded [P.IsBounded] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsBounded :=
  addConstMap_isBounded P (listProdProj P h)

theorem constDiagramMap_hasFiniteJoins [P.HasFiniteJoins] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).HasFiniteJoins :=
  addConstMap_hasFiniteJoins P (listProdProj P h)

theorem constDiagramMap_isImplicative [P.IsImplicative] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsImplicative :=
  addConstMap_isImplicative P (listProdProj P h)

theorem constDiagramMap_isHeyting [P.IsHeyting] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsHeyting :=
  addConstMap_isHeyting P (listProdProj P h)

theorem constDiagramMap_isBoolean [P.IsBoolean] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsBoolean :=
  addConstMap_isBoolean P (listProdProj P h)

theorem constDiagramMap_isElementary [P.IsElementary] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsElementary :=
  addConstMap_isElementary P (listProdProj P h)

theorem constDiagramMap_isExistential [P.IsExistential] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsExistential :=
  addConstMap_isExistential P (listProdProj P h)

theorem constDiagramMap_isUniversal [P.IsUniversal] {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    (constDiagramMap P h).IsUniversal :=
  addConstMap_isUniversal P (listProdProj P h)

end ConstDiagram

/-! ### Remark 3.9: Object-dependent index families (`DepConstList`) -/

/-- A duplicate-free finite list of pairs `⟨X, λ⟩` indexed by an object-dependent family of types
`Λ : P.C → Type uL`. -/
@[ext]
structure DepConstList (P : Doctrine.{u, v, w}) (Λ : P.C → Type uL) : Type (max u uL) where
  /-- The underlying list of dependent `(object, index)` pairs. -/
  entries : List (Σ X : P.C, Λ X)
  /-- All entries in the list are pairwise distinct. -/
  nodup : entries.Nodup

section DepConstList

variable {P : Doctrine.{u, v, w}} {Λ : P.C → Type uL}

/-- Preorder on dependent constant lists by membership inclusion. -/
instance DepConstList.instPreorder : Preorder (DepConstList P Λ) where
  le l₁ l₂ := ∀ p ∈ l₁.entries, p ∈ l₂.entries
  le_refl _ _ hp := hp
  le_trans _ _ _ h₁₂ h₂₃ p hp := h₂₃ p (h₁₂ p hp)

@[simp] theorem depConstList_le_iff {l₁ l₂ : DepConstList P Λ} :
    l₁ ≤ l₂ ↔ ∀ p ∈ l₁.entries, p ∈ l₂.entries :=
  Iff.rfl

namespace DepConstList

/-- The empty dependent constant list. -/
@[expose] def nil : DepConstList P Λ where
  entries := []
  nodup := List.nodup_nil

@[simp] theorem nil_entries : (nil (P := P) (Λ := Λ)).entries = [] := rfl

/-- Prepend a fresh dependent pair `p ∉ l.entries` to `l`. -/
@[expose] def cons (p : Σ X : P.C, Λ X) (l : DepConstList P Λ)
    (hp : p ∉ l.entries) : DepConstList P Λ where
  entries := p :: l.entries
  nodup := List.nodup_cons.mpr ⟨hp, l.nodup⟩

@[simp] theorem cons_entries (p : Σ X : P.C, Λ X) (l : DepConstList P Λ)
    (hp : p ∉ l.entries) : (cons p l hp).entries = p :: l.entries := rfl

/-- Juxtaposition of `l₁` with all entries of `l₂` not already occurring in `l₁`. -/
def union (l₁ l₂ : DepConstList P Λ) : DepConstList P Λ :=
  let _ : DecidableEq (Σ X : P.C, Λ X) := Classical.decEq (Σ X : P.C, Λ X)
  { entries := l₁.entries ++ l₂.entries.filter (fun p ↦ decide (p ∉ l₁.entries))
    nodup := List.nodup_append.mpr
      ⟨l₁.nodup, l₂.nodup.filter _, fun a ha _ hb hab ↦ by
        rw [List.mem_filter, decide_eq_true_eq] at hb
        exact hb.2 (hab ▸ ha)⟩ }

theorem union_entries (l₁ l₂ : DepConstList P Λ) :
    (l₁.union l₂).entries =
      let _ : DecidableEq (Σ X : P.C, Λ X) := Classical.decEq (Σ X : P.C, Λ X)
      l₁.entries ++ l₂.entries.filter (fun p ↦ decide (p ∉ l₁.entries)) := by
  rfl

@[simp] theorem mem_union_iff (l₁ l₂ : DepConstList P Λ) (p : Σ X : P.C, Λ X) :
    p ∈ (l₁.union l₂).entries ↔ p ∈ l₁.entries ∨ p ∈ l₂.entries := by
  let _ : DecidableEq (Σ X : P.C, Λ X) := Classical.decEq (Σ X : P.C, Λ X)
  rw [union_entries, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases hp : p ∈ l₁.entries <;> simp [hp]

theorem le_union_left (l₁ l₂ : DepConstList P Λ) : l₁ ≤ l₁.union l₂ := fun p hp ↦
  (mem_union_iff l₁ l₂ p).mpr (Or.inl hp)

theorem le_union_right (l₁ l₂ : DepConstList P Λ) : l₂ ≤ l₁.union l₂ := fun p hp ↦
  (mem_union_iff l₁ l₂ p).mpr (Or.inr hp)

/-- Nonemptiness of `DepConstList P Λ` via the empty list. -/
instance instNonempty : Nonempty (DepConstList P Λ) := ⟨nil⟩

/-- Directedness of `DepConstList P Λ` under list union. -/
instance instIsDirectedOrder : IsDirectedOrder (DepConstList P Λ) :=
  ⟨fun l₁ l₂ ↦ ⟨l₁.union l₂, le_union_left l₁ l₂, le_union_right l₁ l₂⟩⟩

end DepConstList

variable (P)

/-- Iterated product `depListProd P l : P.C` associated to a dependent constant list. -/
abbrev depListProd : List (Σ X : P.C, Λ X) → P.C
  | [] => ⊤_ P.C
  | p :: l => depListProd l ⨯ p.1

theorem depListProd_nil : depListProd P ([] : List (Σ X : P.C, Λ X)) = ⊤_ P.C := rfl

theorem depListProd_cons (p : Σ X : P.C, Λ X) (l : List (Σ X : P.C, Λ X)) :
    depListProd P (p :: l) = (depListProd P l ⨯ p.1) := rfl

/-- Coordinate projection `depListProd P l ⟶ p.1` for `p ∈ l`. -/
def depListProdCoord :
    (l : List (Σ X : P.C, Λ X)) → (p : Σ X : P.C, Λ X) → p ∈ l → (depListProd P l ⟶ p.1)
  | [], _, hp => absurd hp List.not_mem_nil
  | q :: l, p, hp =>
    let _ : DecidableEq (Σ X : P.C, Λ X) := Classical.decEq (Σ X : P.C, Λ X)
    if h : p = q then
      prod.snd ≫ eqToHom (congrArg Sigma.fst h.symm)
    else
      prod.fst ≫ depListProdCoord l p ((List.mem_cons.mp hp).resolve_left h)

@[simp] theorem depListProdCoord_head (p : Σ X : P.C, Λ X) (l : List (Σ X : P.C, Λ X))
    (hp : p ∈ p :: l) :
    depListProdCoord P (p :: l) p hp = prod.snd := by
  simp [depListProdCoord]

@[simp] theorem depListProdCoord_tail (q p : Σ X : P.C, Λ X) (l : List (Σ X : P.C, Λ X))
    (hne : p ≠ q) (hp : p ∈ q :: l) :
    depListProdCoord P (q :: l) p hp =
      prod.fst ≫ depListProdCoord P l p ((List.mem_cons.mp hp).resolve_left hne) := by
  simp [depListProdCoord, hne]

@[simp] theorem depListProdCoord_tail_of_nodup (q p : Σ X : P.C, Λ X)
    (l : List (Σ X : P.C, Λ X)) (hnd : (q :: l).Nodup) (hp : p ∈ l) {hp' : p ∈ q :: l} :
    depListProdCoord P (q :: l) p hp' = prod.fst ≫ depListProdCoord P l p hp := by
  have hne : p ≠ q := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hp)
  exact depListProdCoord_tail P q p l hne hp'

private def depListProdProjList :
    (l₁ l₂ : List (Σ X : P.C, Λ X)) → (∀ p ∈ l₁, p ∈ l₂) →
      (depListProd P l₂ ⟶ depListProd P l₁)
  | [], _, _ => terminal.from _
  | p :: l₁, l₂, h =>
    prod.lift
      (depListProdProjList l₁ l₂ fun q hq ↦ h q (List.mem_cons_of_mem p hq))
      (depListProdCoord P l₂ p (h p List.mem_cons_self))

private lemma depListProdProjList_comp_coord :
    ∀ (l₁ l₂ : List (Σ X : P.C, Λ X)) (h : ∀ p ∈ l₁, p ∈ l₂)
      (p : Σ X : P.C, Λ X) (hp : p ∈ l₁),
      depListProdProjList P l₁ l₂ h ≫ depListProdCoord P l₁ p hp =
        depListProdCoord P l₂ p (h p hp)
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | q :: l₁, l₂, h, p, hp => by
    by_cases hpq : p = q
    · subst hpq
      rw [depListProdCoord_head]
      exact prod.lift_snd _ _
    · rw [depListProdCoord_tail P q p l₁ hpq hp]
      change prod.lift _ _ ≫ prod.fst ≫ depListProdCoord P l₁ p _ = _
      rw [prod.lift_fst_assoc]
      exact depListProdProjList_comp_coord l₁ l₂ (fun r hr ↦ h r (List.mem_cons_of_mem q hr)) p
        ((List.mem_cons.mp hp).resolve_left hpq)

/-- Contravariant projection `depListProd P l₂.entries ⟶ depListProd P l₁.entries` induced by
`h : l₁ ≤ l₂`. -/
def depListProdProj {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂) :
    depListProd P l₂.entries ⟶ depListProd P l₁.entries :=
  depListProdProjList P l₁.entries l₂.entries h

@[simp] theorem depListProdProj_comp_coord {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂)
    (p : Σ X : P.C, Λ X) (hp : p ∈ l₁.entries) :
    depListProdProj P h ≫ depListProdCoord P l₁.entries p hp =
      depListProdCoord P l₂.entries p (h p hp) :=
  depListProdProjList_comp_coord P l₁.entries l₂.entries h p hp

theorem depListProdProj_ext {Z : P.C} {l : DepConstList P Λ}
    {f g : Z ⟶ depListProd P l.entries}
    (h : ∀ p (hp : p ∈ l.entries),
      f ≫ depListProdCoord P l.entries p hp = g ≫ depListProdCoord P l.entries p hp) :
    f = g := by
  rcases l with ⟨entries, hnd⟩
  induction entries with
  | nil => exact terminal.hom_ext f g
  | cons q l ih =>
    dsimp only [depListProd] at f g h ⊢
    apply prod.hom_ext
    · apply ih (List.nodup_cons.mp hnd).2
      intro p hp
      have hq := h p (List.mem_cons_of_mem q hp)
      rw [depListProdCoord_tail_of_nodup P q p l hnd hp] at hq
      simpa only [Category.assoc] using hq
    · have hq := h q List.mem_cons_self
      rwa [depListProdCoord_head] at hq

@[simp] theorem depListProdProj_refl (l : DepConstList P Λ) :
    depListProdProj P (le_rfl : l ≤ l) = 𝟙 (depListProd P l.entries) := by
  apply depListProdProj_ext P
  intro p hp
  simp

@[simp] theorem depListProdProj_comp {l₁ l₂ l₃ : DepConstList P Λ}
    (h₁₂ : l₁ ≤ l₂) (h₂₃ : l₂ ≤ l₃) :
    depListProdProj P h₂₃ ≫ depListProdProj P h₁₂ = depListProdProj P (h₁₂.trans h₂₃) := by
  apply depListProdProj_ext P
  intro p hp
  simp [Category.assoc]

/-- Transition morphism for the dependent constant diagram `depConstDiagram P Λ`. -/
@[expose] def depConstDiagramMap {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂) :
    Doctrine.Hom (addConst P (depListProd P l₁.entries))
      (addConst P (depListProd P l₂.entries)) :=
  addConstMap P (depListProdProj P h)

@[simp] theorem depConstDiagramMap_refl (l : DepConstList P Λ) :
    depConstDiagramMap P (le_rfl : l ≤ l) =
      Doctrine.Hom.id (addConst P (depListProd P l.entries)) := by
  change addConstMap P (depListProdProj P (le_rfl : l ≤ l)) = _
  rw [depListProdProj_refl, addConstMap_id]

@[simp] theorem depConstDiagramMap_comp {l₁ l₂ l₃ : DepConstList P Λ}
    (h₁₂ : l₁ ≤ l₂) (h₂₃ : l₂ ≤ l₃) :
    (depConstDiagramMap P h₁₂).comp (depConstDiagramMap P h₂₃) =
      depConstDiagramMap P (h₁₂.trans h₂₃) := by
  change (addConstMap P (depListProdProj P h₁₂)).comp (addConstMap P (depListProdProj P h₂₃)) =
    addConstMap P (depListProdProj P (h₁₂.trans h₂₃))
  rw [addConstMap_comp, depListProdProj_comp]

/-- The diagram `DepConstList P Λ ⥤ Doctrine` for an object-dependent index family
`Λ : P.C → Type uL`. -/
@[expose] def depConstDiagram (Λ : P.C → Type uL) :
    DepConstList P Λ ⥤ Doctrine.{u, v, w} where
  obj l := addConst P (depListProd P l.entries)
  map h := depConstDiagramMap P (leOfHom h)
  map_id l := depConstDiagramMap_refl P l
  map_comp f g := (depConstDiagramMap_comp P (leOfHom f) (leOfHom g)).symm

@[simp] theorem depConstDiagram_obj (Λ : P.C → Type uL) (l : DepConstList P Λ) :
    (depConstDiagram P Λ).obj l = addConst P (depListProd P l.entries) := rfl

@[simp] theorem depConstDiagram_map (Λ : P.C → Type uL) {l₁ l₂ : DepConstList P Λ}
    (h : l₁ ⟶ l₂) :
    (depConstDiagram P Λ).map h = depConstDiagramMap P (leOfHom h) := rfl

@[simp] theorem addConstHom_comp_depConstDiagramMap {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂) :
    (addConstHom P (depListProd P l₁.entries)).comp (depConstDiagramMap P h) =
      addConstHom P (depListProd P l₂.entries) :=
  addConstHom_comp_addConstMap P (depListProdProj P h)

end DepConstList

end Papers.arxiv_2310_08374
