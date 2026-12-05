module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17218.ResourceBounded
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite Branching of Resource-Bounded MeTTa Transitions (§6.3 / §7.3)

This module proves that every five-register resource-bounded MeTTa state `S = ⟨i, k, w, o; eos⟩`
has finitely many enabled transition actions (`finite_enabledRBAction`) and exports the finite
enumeration `enabledRBActionsList` needed to form the finite guarded summation `⟦S⟧_E` in the
rholang compiler (`ResourceBoundedToRho.lean`).

## Main definitions

- `enabledRBActionsList`: noncomputable finite list of all enabled `RBAction`s out of `S`.

## Main results

- `finite_enabledRBAction`: `{ act | EnabledRBAction cs S act }.Finite`.
- `mem_enabledRBActionsList_iff`: exact membership characterization of `enabledRBActionsList`.
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w

section Finiteness

variable {Key : Type u} {KeyHash : Type v} {EO : Type w}

private theorem rb_finite_prod {α β : Type*} {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) : (A ×ˢ B).Finite := by
  refine (hA.biUnion fun a _ ↦ hB.image fun b ↦ (a, b)).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨a, ha, b, hb, rfl⟩

private theorem rb_finite_multiset_mem {α : Type*} (m : Multiset α) :
    {x | x ∈ m}.Finite := by
  classical
  exact m.toFinset.finite_toSet.subset (fun _ hx ↦ Multiset.mem_toFinset.mpr hx)

private theorem rb_finite_lists_length_le {α : Type*} {A : Set α} (hA : A.Finite) :
    ∀ n : ℕ, { l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ A }.Finite
  | 0 => by
      refine (Set.finite_singleton ([] : List α)).subset ?_
      intro l ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  | n + 1 => by
      have ih := rb_finite_lists_length_le hA n
      refine ((Set.finite_singleton ([] : List α)).union
        ((rb_finite_prod hA ih).image fun p ↦ p.1 :: p.2)).subset ?_
      intro l ⟨hlen, hmem⟩
      cases l with
      | nil => exact Or.inl rfl
      | cons x xs =>
          refine Or.inr ⟨(x, xs), ⟨hmem x (by simp), Nat.le_of_succ_le_succ hlen,
            fun y hy ↦ hmem y (by simp [hy])⟩, rfl⟩

private def builtinPairPool {α : Type*} (b₀ : Builtin) (body : Term → Term → Set α) :
    Term → Set α
  | .list [.atom (.builtin b), t₁, u₁] => if b = b₀ then body t₁ u₁ else ∅
  | _ => ∅

private theorem builtinPairPool_eq {α : Type*} (b₀ : Builtin) (body : Term → Term → Set α)
    (t₁ u₁ : Term) :
    builtinPairPool b₀ body (.list [.atom (.builtin b₀), t₁, u₁]) = body t₁ u₁ := by
  simp [builtinPairPool]

private theorem finite_builtinPairPool {α : Type*} (b₀ : Builtin)
    (body : Term → Term → Set α) (hbody : ∀ t₁ u₁, (body t₁ u₁).Finite) (t : Term) :
    (builtinPairPool b₀ body t).Finite := by
  unfold builtinPairPool
  split
  · split_ifs
    · exact hbody _ _
    · exact Set.finite_empty
  · exact Set.finite_empty

private theorem builtinPairPool_mono {α : Type*} (b₀ : Builtin)
    {body₁ body₂ : Term → Term → Set α} (h : ∀ t₁ u₁, body₁ t₁ u₁ ⊆ body₂ t₁ u₁) (t : Term) :
    builtinPairPool b₀ body₁ t ⊆ builtinPairPool b₀ body₂ t := by
  unfold builtinPairPool
  split
  · split_ifs
    · exact h _ _
    · exact Set.Subset.rfl
  · exact Set.Subset.rfl

private def rbEqOutPool (p : Key) (dc : TermContext × Term) : Term → Set (RBItem Key EO) :=
  builtinPairPool .eq fun t₁ u₁ ↦
    match unify dc.2 t₁ with
    | some σ => {.signed (dc.1.fill (applySubst σ u₁)) p none}
    | none => ∅

private def rbTransformOutPool (k : Multiset (RBItem Key EO)) (p : Key) :
    Term → Set (RBItem Key EO) :=
  builtinPairPool .transform fun t u ↦
    ⋃ kItem ∈ {x | x ∈ k},
      ⋃ dc ∈ {q | q ∈ TermContext.contextDecomps kItem.term},
        match unify t dc.2 with
        | some σ => {.signed (dc.1.fill (applySubst σ u)) p none}
        | none => ∅

private def rbEqWorkFromItem (k : Multiset (RBItem Key EO)) : RBItem Key EO → Set (RBItem Key EO)
  | .unsigned _ => ∅
  | .signed t p _ =>
      ⋃ dc ∈ {q | q ∈ TermContext.contextDecomps t},
        ⋃ kItem ∈ {x | x ∈ k}, rbEqOutPool p dc kItem.term

private def rbTransformWorkFromItem (k : Multiset (RBItem Key EO)) :
    RBItem Key EO → Set (RBItem Key EO)
  | .unsigned _ => ∅
  | .signed t p _ => rbTransformOutPool k p t

private def rbWorkOutPool (S : RBState Key KeyHash EO) : Set (RBItem Key EO) :=
  (⋃ trig ∈ ({x | x ∈ S.i} ∪ {x | x ∈ S.w}), rbEqWorkFromItem S.k trig) ∪
  (⋃ tr ∈ {x | x ∈ S.i}, rbTransformWorkFromItem S.k tr)

private theorem finite_rbEqOutPool (p : Key) (dc : TermContext × Term) (t : Term) :
    (rbEqOutPool (EO := EO) p dc t).Finite := by
  refine finite_builtinPairPool .eq _ (fun t₁ _ ↦ ?_) t
  cases unify dc.2 t₁
  · exact Set.finite_empty
  · exact Set.finite_singleton _

private theorem finite_rbTransformOutPool (k : Multiset (RBItem Key EO)) (p : Key) (t : Term) :
    (rbTransformOutPool k p t).Finite := by
  refine finite_builtinPairPool .transform _ (fun t₁ _ ↦ ?_) t
  refine (rb_finite_multiset_mem k).biUnion fun kItem _ ↦ ?_
  refine (TermContext.contextDecomps kItem.term).finite_toSet.biUnion fun dc _ ↦ ?_
  cases unify t₁ dc.2
  · exact Set.finite_empty
  · exact Set.finite_singleton _

private theorem finite_rbWorkOutPool (S : RBState Key KeyHash EO) :
    (rbWorkOutPool S).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine ((rb_finite_multiset_mem S.i).union (rb_finite_multiset_mem S.w)).biUnion
      fun trig _ ↦ ?_
    cases trig with
    | unsigned _ => exact Set.finite_empty
    | signed t p _ =>
        dsimp only [rbEqWorkFromItem]
        refine (TermContext.contextDecomps t).finite_toSet.biUnion fun dc _ ↦ ?_
        exact (rb_finite_multiset_mem S.k).biUnion fun kItem _ ↦
          finite_rbEqOutPool p dc kItem.term
  · refine (rb_finite_multiset_mem S.i).biUnion fun tr _ ↦ ?_
    cases tr with
    | unsigned _ => exact Set.finite_empty
    | signed t p _ => exact finite_rbTransformOutPool S.k p t

private theorem rbTransformOutPool_mono_k {k₁ k₂ : Multiset (RBItem Key EO)}
    (hk : ∀ x ∈ k₁, x ∈ k₂) (p : Key) (t : Term) :
    rbTransformOutPool k₁ p t ⊆ rbTransformOutPool k₂ p t := by
  refine builtinPairPool_mono .transform (fun _ _ x hx ↦ ?_) t
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
  rcases hx with ⟨kItem, hkItem, dc, hdc, hx'⟩
  exact ⟨kItem, hk kItem hkItem, dc, hdc, hx'⟩

private theorem rbWorkOutPool_mono_k {i k₁ k₂ w o : Multiset (RBItem Key EO)}
    {eos₁ eos₂ : Multiset (KeyHash × EO)} (hk : ∀ x ∈ k₁, x ∈ k₂) :
    rbWorkOutPool ⟨i, k₁, w, o, eos₁⟩ ⊆ rbWorkOutPool ⟨i, k₂, w, o, eos₂⟩ := by
  intro x hx
  rcases hx with hq | ht
  · left
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at hq ⊢
    rcases hq with ⟨trig, htrig, hrest⟩
    refine ⟨trig, htrig, ?_⟩
    cases trig with
    | unsigned _ => exact hrest
    | signed t p eo =>
        simp only [rbEqWorkFromItem, Set.mem_iUnion, Set.mem_ofPred_eq] at hrest ⊢
        rcases hrest with ⟨dc, hdc, kItem, hkItem, hx'⟩
        exact ⟨dc, hdc, kItem, hk kItem hkItem, hx'⟩
  · right
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at ht ⊢
    rcases ht with ⟨tr, htr, hrest⟩
    refine ⟨tr, htr, ?_⟩
    cases tr with
    | unsigned _ => exact hrest
    | signed t p _ => exact rbTransformOutPool_mono_k hk p t hrest

private def rbEqCostPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (dc : TermContext × Term) : Term → Set EO :=
  builtinPairPool .eq fun t₁ u₁ ↦
    match unify dc.2 t₁ with
    | some σ => {cs.costSubst σ + cs.costTerm (applySubst σ u₁)}
    | none => ∅

private def rbTransformCostPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (k : Multiset (RBItem Key EO)) : Term → Set EO :=
  builtinPairPool .transform fun t u ↦
    ⋃ kItem ∈ {x | x ∈ k},
      ⋃ dc ∈ {q | q ∈ TermContext.contextDecomps kItem.term},
        match unify t dc.2 with
        | some σ => {cs.costSubst σ + cs.costTerm (applySubst σ u)}
        | none => ∅

private def rbMatchCostAtomPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) : Set EO :=
  (⋃ trig ∈ ({x | x ∈ S.i} ∪ {x | x ∈ S.w}),
    ⋃ dc ∈ {q | q ∈ TermContext.contextDecomps trig.term},
      ⋃ kItem ∈ {x | x ∈ S.k}, rbEqCostPool cs dc kItem.term) ∪
  (⋃ tr ∈ {x | x ∈ S.i}, rbTransformCostPool cs S.k tr.term)

private def rbAddRemCostPool (cs : CostSpec Key KeyHash EO) : Term → Set EO
  | .list [.atom (.builtin .addAtom), t] => {cs.costTerm t}
  | .list [.atom (.builtin .remAtom), t] => {cs.costTerm t}
  | _ => ∅

private def rbBuiltinCostOfItem [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (item : RBItem Key EO) : Set EO :=
  match evalBuiltinCost cs item.term with
  | none => ∅
  | some (_, c) => {c}

private def rbStepCostPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) : Set EO :=
  ((List.sum '' { l : List EO | l.length ≤ S.k.card ∧ ∀ x ∈ l, x ∈ rbMatchCostAtomPool cs S }) ∪
    (⋃ item ∈ ({x | x ∈ S.i} ∪ {x | x ∈ S.k}), rbAddRemCostPool cs item.term)) ∪
  (((fun item : RBItem Key EO ↦ cs.costTerm item.term) '' {x | x ∈ S.w}) ∪
    (⋃ item ∈ ({x | x ∈ S.i} ∪ {x | x ∈ S.w}), rbBuiltinCostOfItem cs item))

private def rbAttOfItem : RBItem Key EO → Set EO
  | .signed _ _ (some e) => {e}
  | _ => ∅

private def rbAttPool [Zero EO] (S : RBState Key KeyHash EO) : Set EO :=
  {0} ∪ (⋃ item ∈ {x | x ∈ S.i}, rbAttOfItem item)

private def rbNewBalPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) : Set EO :=
  (fun t : (EO × EO) × EO ↦ (t.1.1 + t.1.2) - t.2) ''
    (((Prod.snd '' {e | e ∈ S.eos}) ×ˢ rbAttPool S) ×ˢ rbStepCostPool cs S)

private theorem finite_rbEqCostPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (dc : TermContext × Term) (t : Term) : (rbEqCostPool cs dc t).Finite := by
  refine finite_builtinPairPool .eq _ (fun t₁ _ ↦ ?_) t
  cases unify dc.2 t₁
  · exact Set.finite_empty
  · exact Set.finite_singleton _

private theorem finite_rbTransformCostPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (k : Multiset (RBItem Key EO)) (t : Term) : (rbTransformCostPool cs k t).Finite := by
  refine finite_builtinPairPool .transform _ (fun t₁ _ ↦ ?_) t
  refine (rb_finite_multiset_mem k).biUnion fun kItem _ ↦ ?_
  refine (TermContext.contextDecomps kItem.term).finite_toSet.biUnion fun dc _ ↦ ?_
  cases unify t₁ dc.2
  · exact Set.finite_empty
  · exact Set.finite_singleton _

private theorem finite_rbAddRemCostPool (cs : CostSpec Key KeyHash EO) (t : Term) :
    (rbAddRemCostPool cs t).Finite := by
  cases t with
  | list l =>
      rcases l with _ | ⟨a, l₁⟩
      · exact Set.finite_empty
      · cases a with
        | atom a' =>
            cases a' with
            | builtin b =>
                cases b <;> try exact Set.finite_empty
                · rcases l₁ with _ | ⟨_, l₂⟩
                  · exact Set.finite_empty
                  · cases l₂ <;> simp [rbAddRemCostPool]
                · rcases l₁ with _ | ⟨_, l₂⟩
                  · exact Set.finite_empty
                  · cases l₂ <;> simp [rbAddRemCostPool]
            | ground _ | var _ => exact Set.finite_empty
        | list _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty
  | atom _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty

private theorem finite_rbNewBalPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) : (rbNewBalPool cs S).Finite := by
  have hmatch : (rbMatchCostAtomPool cs S).Finite := by
    refine Set.Finite.union ?_ ?_
    · refine ((rb_finite_multiset_mem S.i).union (rb_finite_multiset_mem S.w)).biUnion
        fun trig _ ↦ ?_
      refine (TermContext.contextDecomps trig.term).finite_toSet.biUnion fun dc _ ↦ ?_
      exact (rb_finite_multiset_mem S.k).biUnion fun kItem _ ↦
        finite_rbEqCostPool cs dc kItem.term
    · exact (rb_finite_multiset_mem S.i).biUnion fun tr _ ↦
        finite_rbTransformCostPool cs S.k tr.term
  have hstep : (rbStepCostPool cs S).Finite := by
    refine Set.Finite.union ?_ ?_
    · refine ((rb_finite_lists_length_le hmatch S.k.card).image List.sum).union ?_
      exact ((rb_finite_multiset_mem S.i).union (rb_finite_multiset_mem S.k)).biUnion
        fun item _ ↦ finite_rbAddRemCostPool cs item.term
    · refine ((rb_finite_multiset_mem S.w).image _).union ?_
      refine ((rb_finite_multiset_mem S.i).union (rb_finite_multiset_mem S.w)).biUnion
        fun item _ ↦ ?_
      dsimp only [rbBuiltinCostOfItem]
      cases evalBuiltinCost cs item.term with
      | none => exact Set.finite_empty
      | some p => exact Set.finite_singleton p.2
  have hatt : (rbAttPool S).Finite := by
    refine (Set.finite_singleton 0).union ((rb_finite_multiset_mem S.i).biUnion fun item _ ↦ ?_)
    cases item with
    | unsigned _ => exact Set.finite_empty
    | signed _ _ eo =>
        cases eo with
        | none => exact Set.finite_empty
        | some e => exact Set.finite_singleton e
  have heo : (Prod.snd '' {e | e ∈ S.eos}).Finite := (rb_finite_multiset_mem S.eos).image Prod.snd
  exact (rb_finite_prod (rb_finite_prod heo hatt) hstep).image _

private theorem rbTransformCostPool_mono_k [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    {k₁ k₂ : Multiset (RBItem Key EO)} (hk : ∀ x ∈ k₁, x ∈ k₂) (t : Term) :
    rbTransformCostPool cs k₁ t ⊆ rbTransformCostPool cs k₂ t := by
  refine builtinPairPool_mono .transform (fun _ _ c hc ↦ ?_) t
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hc ⊢
  rcases hc with ⟨kItem, hkItem, dc, hdc, hc'⟩
  exact ⟨kItem, hk kItem hkItem, dc, hdc, hc'⟩

private theorem rbNewBalPool_mono [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    {i k₁ k₂ w o : Multiset (RBItem Key EO)} {eos₁ eos₂ : Multiset (KeyHash × EO)}
    (hk : ∀ x ∈ k₁, x ∈ k₂) (hkcard : k₁.card ≤ k₂.card)
    (heos : ∀ e ∈ eos₁, e ∈ eos₂) :
    rbNewBalPool cs ⟨i, k₁, w, o, eos₁⟩ ⊆ rbNewBalPool cs ⟨i, k₂, w, o, eos₂⟩ := by
  have hmatchMono : rbMatchCostAtomPool cs ⟨i, k₁, w, o, eos₁⟩ ⊆
      rbMatchCostAtomPool cs ⟨i, k₂, w, o, eos₂⟩ := by
    intro c hc
    rcases hc with hq | ht
    · left
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at hq ⊢
      rcases hq with ⟨trig, htrig, dc, hdc, kItem, hkItem, hc'⟩
      exact ⟨trig, htrig, dc, hdc, kItem, hk kItem hkItem, hc'⟩
    · right
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at ht ⊢
      rcases ht with ⟨tr, htr, hrest⟩
      exact ⟨tr, htr, rbTransformCostPool_mono_k cs hk tr.term hrest⟩
  have hstepMono : rbStepCostPool cs ⟨i, k₁, w, o, eos₁⟩ ⊆
      rbStepCostPool cs ⟨i, k₂, w, o, eos₂⟩ := by
    intro c hc
    rcases hc with (⟨l, ⟨hlen, hmem⟩, rfl⟩ | har) | (hw | hb)
    · exact Or.inl (Or.inl ⟨l,
        ⟨le_trans hlen hkcard, fun x hx ↦ hmatchMono (hmem x hx)⟩, rfl⟩)
    · refine Or.inl (Or.inr ?_)
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at har ⊢
      rcases har with ⟨item, hitem, hc'⟩
      exact ⟨item, hitem.elim Or.inl (fun h ↦ Or.inr (hk item h)), hc'⟩
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr hb)
  rintro _ ⟨⟨⟨eOld, eAtt⟩, c⟩, ⟨⟨⟨⟨h, e⟩, he, rfl⟩, hatt⟩, hc⟩, rfl⟩
  exact ⟨⟨⟨e, eAtt⟩, c⟩, ⟨⟨⟨(h, e), heos _ he, rfl⟩, hatt⟩, hstepMono hc⟩, rfl⟩

private def rbAddFromItem : RBItem Key EO → Set (RBItem Key EO)
  | .signed (.list [.atom (.builtin .addAtom), t]) p _ => {.unsigned t, .signed t p none}
  | _ => ∅

private def rbAddPool (S : RBState Key KeyHash EO) : Set (RBItem Key EO) :=
  {x | x ∈ S.k} ∪
  (⋃ item ∈ ({x | x ∈ S.i} ∪ {x | x ∈ S.k}), rbAddFromItem item)

private theorem finite_rbAddPool (S : RBState Key KeyHash EO) : (rbAddPool S).Finite := by
  refine (rb_finite_multiset_mem S.k).union ?_
  refine ((rb_finite_multiset_mem S.i).union (rb_finite_multiset_mem S.k)).biUnion fun item _ ↦ ?_
  cases item with
  | unsigned _ => exact Set.finite_empty
  | signed t p _ =>
      cases t with
      | list l =>
          rcases l with _ | ⟨a, l₁⟩
          · exact Set.finite_empty
          · cases a with
            | atom a' =>
                cases a' with
                | builtin b =>
                    cases b <;> try exact Set.finite_empty
                    rcases l₁ with _ | ⟨t', l₂⟩
                    · exact Set.finite_empty
                    · cases l₂ with
                      | nil =>
                          exact (Set.finite_singleton _).union (Set.finite_singleton _)
                      | cons _ _ => exact Set.finite_empty
                | ground _ | var _ => exact Set.finite_empty
            | list _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty
      | atom _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty

private theorem rbAddPool_mono_k {i k₁ k₂ w o : Multiset (RBItem Key EO)}
    {eos₁ eos₂ : Multiset (KeyHash × EO)} (hk : ∀ x ∈ k₁, x ∈ k₂) :
    rbAddPool ⟨i, k₁, w, o, eos₁⟩ ⊆ rbAddPool ⟨i, k₂, w, o, eos₂⟩ := by
  intro x hx
  rcases hx with hk' | hbi
  · exact Or.inl (hk x hk')
  · right
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at hbi ⊢
    rcases hbi with ⟨item, hitem, hx'⟩
    exact ⟨item, hitem.elim Or.inl (fun h ↦ Or.inr (hk item h)), hx'⟩

private def rbBuiltinOutOfItem [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (item : RBItem Key EO) : Set (RBItem Key EO) :=
  match evalBuiltinCost cs item.term with
  | none => ∅
  | some (res, _) => {.unsigned res}

private def rbOutPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) : Set (RBItem Key EO) :=
  {.unsigned Term.unit} ∪
  ((fun item : RBItem Key EO ↦ RBItem.unsigned item.term) '' {x | x ∈ S.w}) ∪
  (⋃ item ∈ ({x | x ∈ S.i} ∪ {x | x ∈ S.w}), rbBuiltinOutOfItem cs item)

private theorem finite_rbOutPool [AddCommGroup EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) : (rbOutPool cs S).Finite := by
  refine ((Set.finite_singleton _).union ((rb_finite_multiset_mem S.w).image _)).union ?_
  refine ((rb_finite_multiset_mem S.i).union (rb_finite_multiset_mem S.w)).biUnion fun item _ ↦ ?_
  dsimp only [rbBuiltinOutOfItem]
  cases evalBuiltinCost cs item.term with
  | none => exact Set.finite_empty
  | some p => exact Set.finite_singleton _

private theorem enabledRBAction_bounds [AddCommGroup EO] [LT EO]
    {cs : CostSpec Key KeyHash EO} {S : RBState Key KeyHash EO} {act : RBAction Key KeyHash EO}
    (h : EnabledRBAction cs S act) :
    (act.trigItem ∈ S.i ∨ act.trigItem ∈ S.w) ∧
    act.eosUpdates.length ≤ S.k.card + 1 ∧
    (∀ u ∈ act.eosUpdates, (u.1, u.2.1) ∈ S.eos ∧ u.2.2 ∈ rbNewBalPool cs S) ∧
    act.kbReads.length ≤ S.k.card ∧
    (∀ p ∈ act.kbReads, p.1 ∈ S.k ∧ p.2 ∈ rbWorkOutPool S) ∧
    act.kbDels.length ≤ 2 * S.k.card ∧
    (∀ d ∈ act.kbDels, d ∈ S.k) ∧
    act.kbAdds.length ≤ 2 * S.k.card + 1 ∧
    (∀ a ∈ act.kbAdds, a ∈ rbAddPool S) ∧
    act.outAdds.length ≤ S.k.card + 1 ∧
    (∀ x ∈ act.outAdds, x ∈ rbOutPool cs S) := by
  induction h with
  | query K t' p e e' iRem ms kRem w o eosRem _ hmatch _ _ =>
      refine ⟨Or.inl (by simp), by simp, ?_, by simp, ?_, by simp, by simp, by simp,
        by simp, by simp, by simp⟩
      · intro u hu
        simp only [List.mem_singleton] at hu; subst hu
        refine ⟨by simp, ?_⟩
        refine ⟨((e', e), _), ⟨⟨⟨(cs.hash p, e'), by simp, rfl⟩, ?_⟩, ?_⟩, rfl⟩
        · right
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨.signed (K.fill t') p (some e), by simp, rfl⟩
        · refine Or.inl (Or.inl ⟨_, ⟨by simp, ?_⟩, rfl⟩)
          intro x hx
          rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
          rcases hmatch m hm with ⟨hmterm, hmu⟩
          left
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
          refine ⟨.signed (K.fill t') p (some e), Or.inl (by simp), (K, t'),
            (TermContext.mem_contextDecomps_iff _ _ _).mpr rfl, m.1,
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))), ?_⟩
          simp [hmterm, Term.eqTerm_eq_list, rbEqCostPool, builtinPairPool_eq, hmu]
      · intro rw hrw
        rcases List.mem_map.mp hrw with ⟨m, hm, rfl⟩
        rcases hmatch m hm with ⟨hmterm, hmu⟩
        refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))),
          Or.inl ?_⟩
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        refine ⟨.signed (K.fill t') p (some e), Or.inl (by simp), ?_⟩
        simp only [rbEqWorkFromItem, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨(K, t'), (TermContext.mem_contextDecomps_iff _ _ _).mpr rfl, m.1,
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))), ?_⟩
        simp [hmterm, Term.eqTerm_eq_list, rbEqOutPool, builtinPairPool_eq, hmu]
  | chain K u p e i ms kRem wRem o eosRem _ hmatch _ _ =>
      refine ⟨Or.inr (by simp), by simp, ?_, by simp, ?_, by simp, by simp, by simp,
        by simp, by simp, by simp⟩
      · intro u' hu'
        simp only [List.mem_singleton] at hu'; subst hu'
        refine ⟨by simp, ?_⟩
        refine ⟨((e, 0),
          (ms.map fun m ↦ cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum),
          ⟨⟨⟨(cs.hash p, e), by simp, rfl⟩, Or.inl rfl⟩, ?_⟩, by simp only [add_zero]⟩
        refine Or.inl (Or.inl ⟨_, ⟨by simp, ?_⟩, rfl⟩)
        intro x hx
        rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
        rcases hmatch m hm with ⟨hmterm, hmu⟩
        left
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        refine ⟨.signed (K.fill u) p none, Or.inr (by simp), (K, u),
          (TermContext.mem_contextDecomps_iff _ _ _).mpr rfl, m.1,
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))), ?_⟩
        simp [hmterm, Term.eqTerm_eq_list, rbEqCostPool, builtinPairPool_eq, hmu]
      · intro rw hrw
        rcases List.mem_map.mp hrw with ⟨m, hm, rfl⟩
        rcases hmatch m hm with ⟨hmterm, hmu⟩
        refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))),
          Or.inl ?_⟩
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        refine ⟨.signed (K.fill u) p none, Or.inr (by simp), ?_⟩
        simp only [rbEqWorkFromItem, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨(K, u), (TermContext.mem_contextDecomps_iff _ _ _).mpr rfl, m.1,
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))), ?_⟩
        simp [hmterm, Term.eqTerm_eq_list, rbEqOutPool, builtinPairPool_eq, hmu]
  | transform t u p e e' iRem ms kRem w o eosRem _ hmatch _ _ =>
      refine ⟨Or.inl (by simp), by simp, ?_, by simp, ?_, by simp, by simp, by simp,
        by simp, by simp, by simp⟩
      · intro u' hu'
        simp only [List.mem_singleton] at hu'; subst hu'
        refine ⟨by simp, ?_⟩
        refine ⟨((e', e), _), ⟨⟨⟨(cs.hash p, e'), by simp, rfl⟩, ?_⟩, ?_⟩, rfl⟩
        · right
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.transformTerm t u) p (some e), by simp, rfl⟩
        · refine Or.inl (Or.inl ⟨_, ⟨by simp, ?_⟩, rfl⟩)
          intro x hx
          rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
          rcases hmatch m hm with ⟨hmterm, hmu⟩
          right
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          refine ⟨.signed (Term.transformTerm t u) p (some e), by simp, ?_⟩
          simp only [RBItem.term_signed, Term.transformTerm_eq_list, rbTransformCostPool,
            builtinPairPool_eq, Set.mem_iUnion, Set.mem_ofPred_eq]
          refine ⟨m.1,
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))),
            (m.2.1, m.2.2.1), (TermContext.mem_contextDecomps_iff _ _ _).mpr hmterm.symm, ?_⟩
          simp [hmu]
      · intro rw hrw
        rcases List.mem_map.mp hrw with ⟨m, hm, rfl⟩
        rcases hmatch m hm with ⟨hmterm, hmu⟩
        refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))),
          Or.inr ?_⟩
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨.signed (Term.transformTerm t u) p (some e), by simp, ?_⟩
        simp only [rbTransformWorkFromItem, Term.transformTerm_eq_list, rbTransformOutPool,
          builtinPairPool_eq, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨m.1,
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hm))),
          (m.2.1, m.2.2.1), (TermContext.mem_contextDecomps_iff _ _ _).mpr hmterm.symm, ?_⟩
        simp [hmu]
  | addAtom1 t p e e' iRem k w o eosRem _ =>
      refine ⟨Or.inl (by simp), by simp, ?_, by simp, by simp, by simp, by simp, by simp, ?_,
        by simp, ?_⟩
      · intro u hu
        simp only [List.mem_singleton] at hu; subst hu
        refine ⟨by simp, ?_⟩
        refine ⟨((e', e), cs.costTerm t), ⟨⟨⟨(cs.hash p, e'), by simp, rfl⟩, ?_⟩, ?_⟩,
          by simp [add_comm]⟩
        · right
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.addAtomTerm t) p (some e), by simp, rfl⟩
        · refine Or.inl (Or.inr ?_)
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.addAtomTerm t) p (some e), Or.inl (by simp),
            by simp [Term.addAtomTerm_eq_list, rbAddRemCostPool]⟩
      · intro a ha
        simp only [List.mem_singleton] at ha; subst ha
        right
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨.signed (Term.addAtomTerm t) p (some e), Or.inl (by simp),
          by simp [rbAddFromItem, Term.addAtomTerm_eq_list]⟩
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        exact Or.inl (Or.inl rfl)
  | addAtom2 t p e _hsub _hpos ih =>
      rename_i i₁ k₁ w₁ o₁ eos₁ act₁
      rcases ih with ⟨htrig, heosLen, heosMem, hrl, hrm, hdl, hdm, hal, ham, hol, hom⟩
      have hksub : ∀ x ∈ k₁, x ∈ ({RBItem.signed (Term.addAtomTerm t) p none} + k₁) :=
        fun x hx ↦ Multiset.mem_add.mpr (Or.inr hx)
      have heosSub : ∀ x ∈ eos₁, x ∈ ({(cs.hash p, e)} + eos₁) :=
        fun x hx ↦ Multiset.mem_add.mpr (Or.inr hx)
      have hcard : ({RBItem.signed (Term.addAtomTerm t) p none} + k₁ :
          Multiset (RBItem Key EO)).card = k₁.card + 1 := by
        rw [Multiset.card_add, Multiset.card_singleton]; omega
      dsimp only [RBState.k] at heosLen hrl hdl hal hol
      refine ⟨htrig, by simp only [List.length_cons]; omega, ?_, by dsimp only; omega, ?_,
        by simp only [List.length_cons]; omega, ?_, by simp only [List.length_cons]; omega, ?_,
        by simp only [List.length_cons]; omega, ?_⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · refine ⟨by simp, ?_⟩
          refine ⟨((e, 0), cs.costTerm t), ⟨⟨⟨(cs.hash p, e), by simp, rfl⟩, Or.inl rfl⟩, ?_⟩,
            by simp⟩
          refine Or.inl (Or.inr ?_)
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.addAtomTerm t) p none, Or.inr (by simp),
            by simp [Term.addAtomTerm_eq_list, rbAddRemCostPool]⟩
        · exact ⟨heosSub _ (heosMem u hu').1,
            rbNewBalPool_mono cs hksub (by omega) heosSub (heosMem u hu').2⟩
      · intro rw hrw
        exact ⟨hksub _ (hrm rw hrw).1, rbWorkOutPool_mono_k hksub (hrm rw hrw).2⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact Multiset.mem_add.mpr (Or.inl (by simp))
        · exact hksub _ (hdm d hd')
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha'
        · exact Or.inl (Multiset.mem_add.mpr (Or.inl (by simp)))
        · right
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.addAtomTerm t) p none, Or.inr (by simp),
            by simp [rbAddFromItem, Term.addAtomTerm_eq_list]⟩
        · exact rbAddPool_mono_k hksub (ham a ha')
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Or.inl (Or.inl rfl)
        · exact hom x hx'
  | remAtom1 t kItem p e e' iRem kRem w o eosRem _ _ =>
      have hkpos : 1 ≤ ({kItem} + kRem).card := by
        rw [Multiset.card_add, Multiset.card_singleton]; omega
      refine ⟨Or.inl (by simp), by simp, ?_, by simp, by simp, by simp; omega, ?_, by simp,
        by simp, by simp, ?_⟩
      · intro u hu
        simp only [List.mem_singleton] at hu; subst hu
        refine ⟨by simp, ?_⟩
        refine ⟨((e', e), cs.costTerm t), ⟨⟨⟨(cs.hash p, e'), by simp, rfl⟩, ?_⟩, ?_⟩,
          by simp [add_comm]⟩
        · right
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.remAtomTerm t) p (some e), by simp, rfl⟩
        · refine Or.inl (Or.inr ?_)
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.remAtomTerm t) p (some e), Or.inl (by simp),
            by simp [Term.remAtomTerm_eq_list, rbAddRemCostPool]⟩
      · intro d hd; simp only [List.mem_singleton] at hd; subst hd; simp
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Or.inl (Or.inl rfl)
  | remAtom2 t kItem p e _hkterm _hsub _hpos ih =>
      rename_i i₁ k₁ w₁ o₁ eos₁ act₁
      rcases ih with ⟨htrig, heosLen, heosMem, hrl, hrm, hdl, hdm, hal, ham, hol, hom⟩
      have hksub : ∀ x ∈ k₁,
          x ∈ ({RBItem.signed (Term.remAtomTerm t) p none} + {kItem} + k₁) :=
        fun x hx ↦ Multiset.mem_add.mpr (Or.inr hx)
      have heosSub : ∀ x ∈ eos₁, x ∈ ({(cs.hash p, e)} + eos₁) :=
        fun x hx ↦ Multiset.mem_add.mpr (Or.inr hx)
      have hcard : ({RBItem.signed (Term.remAtomTerm t) p none} + {kItem} + k₁ :
          Multiset (RBItem Key EO)).card = k₁.card + 2 := by
        rw [Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
          Multiset.card_singleton]; omega
      dsimp only [RBState.k] at heosLen hrl hdl hal hol
      refine ⟨htrig, by simp only [List.length_cons]; omega, ?_, by dsimp only; omega, ?_,
        by simp only [List.length_cons]; omega, ?_, by simp only [List.length_cons]; omega, ?_,
        by simp only [List.length_cons]; omega, ?_⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · refine ⟨by simp, ?_⟩
          refine ⟨((e, 0), cs.costTerm t), ⟨⟨⟨(cs.hash p, e), by simp, rfl⟩, Or.inl rfl⟩, ?_⟩,
            by simp⟩
          refine Or.inl (Or.inr ?_)
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨.signed (Term.remAtomTerm t) p none, Or.inr (by simp),
            by simp [Term.remAtomTerm_eq_list, rbAddRemCostPool]⟩
        · exact ⟨heosSub _ (heosMem u hu').1,
            rbNewBalPool_mono cs hksub (by omega) heosSub (heosMem u hu').2⟩
      · intro rw hrw
        exact ⟨hksub _ (hrm rw hrw).1, rbWorkOutPool_mono_k hksub (hrm rw hrw).2⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd'
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (by simp))))
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simp))))
        · exact hksub _ (hdm d hd')
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha'
        · exact Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (by simp)))))
        · exact rbAddPool_mono_k hksub (ham a ha')
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Or.inl (Or.inl rfl)
        · exact hom x hx'
  | output u p e i k wRem o eosRem _ _ =>
      refine ⟨Or.inr (by simp), by simp, ?_, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, ?_⟩
      · intro u' hu'
        simp only [List.mem_singleton] at hu'; subst hu'
        refine ⟨by simp, ?_⟩
        refine ⟨((e, 0), cs.costTerm u), ⟨⟨⟨(cs.hash p, e), by simp, rfl⟩, Or.inl rfl⟩, ?_⟩,
          by simp⟩
        exact Or.inr (Or.inl ⟨.signed u p none, by simp, rfl⟩)
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        exact Or.inl (Or.inr ⟨.signed u p none, by simp, rfl⟩)
  | builtinIn expr res cost p e e' iRem k w o eosRem heval _ =>
      refine ⟨Or.inl (by simp), by simp, ?_, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, ?_⟩
      · intro u hu
        simp only [List.mem_singleton] at hu; subst hu
        refine ⟨by simp, ?_⟩
        refine ⟨((e', e), cost), ⟨⟨⟨(cs.hash p, e'), by simp, rfl⟩, ?_⟩, ?_⟩,
          by simp [add_comm]⟩
        · right
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨.signed expr p (some e), by simp, rfl⟩
        · refine Or.inr (Or.inr ?_)
          simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨.signed expr p (some e), Or.inl (by simp),
            by simp [rbBuiltinCostOfItem, heval]⟩
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        refine Or.inr ?_
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨.signed expr p (some e), Or.inl (by simp),
          by simp [rbBuiltinOutOfItem, heval]⟩
  | builtinWork expr res cost p e i k wRem o eosRem heval _ =>
      refine ⟨Or.inr (by simp), by simp, ?_, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, ?_⟩
      · intro u hu
        simp only [List.mem_singleton] at hu; subst hu
        refine ⟨by simp, ?_⟩
        refine ⟨((e, 0), cost), ⟨⟨⟨(cs.hash p, e), by simp, rfl⟩, Or.inl rfl⟩, ?_⟩, by simp⟩
        refine Or.inr (Or.inr ?_)
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨.signed expr p none, Or.inr (by simp),
          by simp [rbBuiltinCostOfItem, heval]⟩
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        refine Or.inr ?_
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨.signed expr p none, Or.inr (by simp),
          by simp [rbBuiltinOutOfItem, heval]⟩

private def rbActionKey (act : RBAction Key KeyHash EO) :
    TriggerReg × RBItem Key EO × List (KeyHash × EO × EO) ×
      List (RBItem Key EO × RBItem Key EO) × List (RBItem Key EO) ×
      List (RBItem Key EO) × List (RBItem Key EO) :=
  (act.trigReg, act.trigItem, act.eosUpdates, act.kbReads, act.kbDels, act.kbAdds, act.outAdds)

private theorem enabledRBAction_injOn_key [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S : RBState Key KeyHash EO) :
    Set.InjOn rbActionKey { act : RBAction Key KeyHash EO | EnabledRBAction cs S act } := by
  intro a₁ ha₁ a₂ ha₂ hkey
  have h1 := EnabledRBAction.accounting ha₁
  have h2 := EnabledRBAction.accounting ha₂
  simp only [rbActionKey, Prod.mk.injEq] at hkey
  rcases hkey with ⟨hr, ht, heos, hreads, hdels, hadds, houts⟩
  have htar : a₁.target = a₂.target := by
    ext : 1
    · rcases hreg : a₁.trigReg with _ | _
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        have hi : {a₁.trigItem} + a₁.target.i = {a₁.trigItem} + a₂.target.i := by
          rw [← h1.1.1, ht, h2.1.1]
        exact add_left_cancel hi
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        rw [h1.1.1, h2.1.1]
    · rcases h1.2.2.1 with ⟨kRem₁, hk1a, hk1b⟩
      rcases h2.2.2.1 with ⟨kRem₂, hk2a, hk2b⟩
      have hkrem : kRem₁ = kRem₂ := by
        have hEq : (a₁.kbReads.map Prod.fst : List (RBItem Key EO)) +
              (a₁.kbDels : List (RBItem Key EO)) + kRem₁ =
            (a₁.kbReads.map Prod.fst : List (RBItem Key EO)) +
              (a₁.kbDels : List (RBItem Key EO)) + kRem₂ := by
          rw [← hk1a, hreads, hdels, ← hk2a]
        exact add_left_cancel hEq
      rw [hk1b, hk2b, hreads, hadds, hkrem]
    · rcases hreg : a₁.trigReg with _ | _
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        rw [h1.1.2, h2.1.2, hreads]
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        rcases h1.1.2 with ⟨wRem₁, hw1a, hw1b⟩
        rcases h2.1.2 with ⟨wRem₂, hw2a, hw2b⟩
        have hwrem : wRem₁ = wRem₂ := by
          have hEq : {a₁.trigItem} + wRem₁ = {a₁.trigItem} + wRem₂ := by
            rw [← hw1a, ht, hw2a]
          exact add_left_cancel hEq
        rw [hw1b, hw2b, hreads, hwrem]
    · rw [h1.2.1, h2.2.1, houts]
    · rcases h1.2.2.2 with ⟨eosRem₁, he1a, he1b⟩
      rcases h2.2.2.2 with ⟨eosRem₂, he2a, he2b⟩
      have herem : eosRem₁ = eosRem₂ := by
        have hEq : (a₁.eosUpdates.map fun u ↦ (u.1, u.2.1) : List (KeyHash × EO)) + eosRem₁ =
            (a₁.eosUpdates.map fun u ↦ (u.1, u.2.1) : List (KeyHash × EO)) + eosRem₂ := by
          rw [← he1a, heos, ← he2a]
        exact add_left_cancel hEq
      rw [he1b, he2b, heos, herem]
  cases a₁; cases a₂
  simp only at hr ht heos hreads hdels hadds houts htar
  subst hr ht heos hreads hdels hadds houts htar
  rfl

/-- Every finite resource-bounded MeTTa state `S` has finitely many enabled transition actions. -/
theorem finite_enabledRBAction [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S : RBState Key KeyHash EO) :
    { act : RBAction Key KeyHash EO | EnabledRBAction cs S act }.Finite := by
  have htrigReg : (Set.univ : Set TriggerReg).Finite := by
    refine ({TriggerReg.inReg, TriggerReg.workReg} : Set TriggerReg).toFinite.subset ?_
    intro r _; cases r <;> simp
  have htrig : {x | x ∈ S.i ∨ x ∈ S.w}.Finite :=
    (rb_finite_multiset_mem S.i).union (rb_finite_multiset_mem S.w)
  have heosEntry :
      { u : KeyHash × EO × EO | (u.1, u.2.1) ∈ S.eos ∧ u.2.2 ∈ rbNewBalPool cs S }.Finite := by
    have hprod := rb_finite_prod (rb_finite_multiset_mem S.eos) (finite_rbNewBalPool cs S)
    refine (hprod.image fun p : (KeyHash × EO) × EO ↦ (p.1.1, p.1.2, p.2)).subset ?_
    rintro ⟨h, e1, e2⟩ ⟨he, hnb⟩
    exact ⟨((h, e1), e2), ⟨he, hnb⟩, rfl⟩
  have heos : { l : List (KeyHash × EO × EO) |
      l.length ≤ S.k.card + 1 ∧
      ∀ u ∈ l, (u.1, u.2.1) ∈ S.eos ∧ u.2.2 ∈ rbNewBalPool cs S }.Finite :=
    rb_finite_lists_length_le heosEntry (S.k.card + 1)
  have hreads : { l : List (RBItem Key EO × RBItem Key EO) |
      l.length ≤ S.k.card ∧ ∀ p ∈ l, p.1 ∈ S.k ∧ p.2 ∈ rbWorkOutPool S }.Finite :=
    rb_finite_lists_length_le (rb_finite_prod (rb_finite_multiset_mem S.k)
      (finite_rbWorkOutPool S)) S.k.card
  have hdels : { l : List (RBItem Key EO) | l.length ≤ 2 * S.k.card ∧ ∀ d ∈ l, d ∈ S.k }.Finite :=
    rb_finite_lists_length_le (rb_finite_multiset_mem S.k) (2 * S.k.card)
  have hadds : { l : List (RBItem Key EO) |
      l.length ≤ 2 * S.k.card + 1 ∧ ∀ a ∈ l, a ∈ rbAddPool S }.Finite :=
    rb_finite_lists_length_le (finite_rbAddPool S) (2 * S.k.card + 1)
  have houts : { l : List (RBItem Key EO) |
      l.length ≤ S.k.card + 1 ∧ ∀ x ∈ l, x ∈ rbOutPool cs S }.Finite :=
    rb_finite_lists_length_le (finite_rbOutPool cs S) (S.k.card + 1)
  have hkeyFin :
      (rbActionKey '' { act : RBAction Key KeyHash EO | EnabledRBAction cs S act }).Finite := by
    refine (rb_finite_prod htrigReg (rb_finite_prod htrig (rb_finite_prod heos
      (rb_finite_prod hreads (rb_finite_prod hdels (rb_finite_prod hadds houts)))))).subset ?_
    rintro _ ⟨act, hact, rfl⟩
    have hb := enabledRBAction_bounds hact
    exact ⟨trivial, hb.1, ⟨hb.2.1, hb.2.2.1⟩, ⟨hb.2.2.2.1, hb.2.2.2.2.1⟩,
      ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩, ⟨hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1⟩,
      ⟨hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2⟩⟩
  exact Set.Finite.of_finite_image hkeyFin (enabledRBAction_injOn_key cs S)

/-- Noncomputable finite list of all enabled resource-bounded MeTTa transition actions out of
state `S`. -/
noncomputable def enabledRBActionsList [AddCommGroup EO] [LT EO]
    (cs : CostSpec Key KeyHash EO) (S : RBState Key KeyHash EO) :
    List (RBAction Key KeyHash EO) :=
  (finite_enabledRBAction cs S).toFinset.toList

theorem mem_enabledRBActionsList_iff [AddCommGroup EO] [LT EO]
    {cs : CostSpec Key KeyHash EO} {S : RBState Key KeyHash EO} {act : RBAction Key KeyHash EO} :
    act ∈ enabledRBActionsList cs S ↔ EnabledRBAction cs S act := by
  simp [enabledRBActionsList]

end Finiteness

end Papers.arxiv_2305_17218
