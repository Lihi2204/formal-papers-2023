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


public import Papers.arxiv_2310_04118.JoinTreeSurgery
import Mathlib.Data.Fin.VecNotation

/-!
# Free-Connex Binary CQs and Syntactic Query Plans

Formalizes `prop:free-connex-iff-query-plan` (`prop_free_connex_iff_syntactic_qp`)
and the semantic-vs-syntactic query plan counterexample
(`semantic_qp_non_free_connex_counterexample`) from Section 4 and Appendix A of
arXiv:2310.04118.
-/

namespace Papers.arxiv_2310_04118

public section

section FreeConnexIffQP

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Canonical bijection `Fin l₁.length ⊕ Fin l₂.length ≃ Fin (l₁ ++ l₂).length`. -/
private def finAppendEquiv {α : Type*} (l₁ l₂ : List α) :
    Fin l₁.length ⊕ Fin l₂.length ≃ Fin (l₁ ++ l₂).length where
  toFun
    | .inl i => ⟨i.val, by simp [Nat.lt_add_right _ i.isLt]⟩
    | .inr j => ⟨l₁.length + j.val, by simp [Nat.add_lt_add_left j.isLt]⟩
  invFun k :=
    if h : k.val < l₁.length then .inl ⟨k.val, h⟩
    else .inr ⟨k.val - l₁.length, by
      have hk := k.isLt; simp only [List.length_append] at hk; omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j =>
      have h : ¬ l₁.length + j.val < l₁.length := by omega
      simp [h]
  right_inv k := by
    apply Fin.ext
    dsimp only
    split_ifs with h
    · rfl
    · dsimp only; omega

private theorem finAppendEquiv_getElem_symm {α : Type*} (l₁ l₂ : List α)
    (k : Fin (l₁ ++ l₂).length) :
    Sum.elim (fun i : Fin l₁.length => l₁[i]) (fun j : Fin l₂.length => l₂[j])
      ((finAppendEquiv l₁ l₂).symm k) = (l₁ ++ l₂)[k] := by
  dsimp only [finAppendEquiv, Equiv.coe_fn_symm_mk]
  split_ifs with h
  · simp [List.getElem_append_left h]
  · have hge : l₁.length ≤ k.val := by omega
    simp [List.getElem_append_right hge]

omit [DecidableEq R] [DecidableEq C] in
/-- Forward direction `(←)` part 1: every valid `GJTTree t` yields a join tree on
`Fin t.atoms.length` together with a designated guard leaf `g` satisfying
`t.rootVars ⊆ (t.atoms[g]).vars`. -/
private theorem gjt_to_joinTree (t : GJTTree arity C) (hval : t.IsValid) :
    ∃ (T : SimpleGraph (Fin t.atoms.length)) (g : Fin t.atoms.length),
      CQ.IsJoinTree (fun i => (t.atoms[i]).vars) T ∧ t.rootVars ⊆ (t.atoms[g]).vars := by
  classical
  induction t with
  | leaf a =>
    refine ⟨⊥, ⟨0, by simp⟩, ⟨?_, fun z i j hi hj => ?_⟩, Finset.Subset.rfl⟩
    · have : Nonempty (Fin (GJTTree.leaf a).atoms.length) := ⟨⟨0, by simp⟩⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨⟨fun i j => by
        have hij : i = j := Fin.ext (by
          have hi' := i.isLt; have hj' := j.isLt
          simp only [GJTTree.atoms_leaf, List.length_singleton] at hi' hj'; omega)
        subst hij; exact SimpleGraph.Reachable.refl i⟩, ?_⟩
      rw [SimpleGraph.edgeSet_bot]; simp [Nat.card_eq_fintype_card]
    · have hij : i = j := Fin.ext (by
        have hi' := i.isLt; have hj' := j.isLt
        simp only [GJTTree.atoms_leaf, List.length_singleton] at hi' hj'; omega)
      subst hij
      exact ⟨.nil, fun u hu => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu; exact hi⟩
  | unary vs c ih =>
    rcases ih ⟨hval.1.2, hval.2.2⟩ with ⟨T, g, hjt, hsub⟩
    exact ⟨T, g, hjt, hval.1.1.trans hsub⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    rcases ih₁ ⟨hval.1.2.1, hval.2.2.2.2.1⟩ with ⟨T₁, g₁, hjt₁, hsub₁⟩
    rcases ih₂ ⟨hval.1.2.2, hval.2.2.2.2.2⟩ with ⟨T₂, g₂, hjt₂, hsub₂⟩
    let bags₁ : Fin c₁.atoms.length → Finset Var := fun i => (c₁.atoms[i]).vars
    let bags₂ : Fin c₂.atoms.length → Finset Var := fun i => (c₂.atoms[i]).vars
    let bagsS : Fin c₁.atoms.length ⊕ Fin c₂.atoms.length → Finset Var := Sum.elim bags₁ bags₂
    have hbr_jt : IsJoinTreeOn bagsS (bridgeGraph T₁ T₂ g₁ g₂) := by
      refine ⟨bridgeGraph_isTree hjt₁.1 hjt₂.1 g₁ g₂, fun z i j hi hj => ?_⟩
      have hlift₁ : ∀ {a b : Fin c₁.atoms.length} (w : T₁.Walk a b),
          (∀ u ∈ w.support, z ∈ bags₁ u) →
          ∃ w' : (bridgeGraph T₁ T₂ g₁ g₂).Walk (.inl a) (.inl b),
            ∀ u ∈ w'.support, z ∈ bagsS u := by
        intro a b w hw
        refine ⟨w.map ⟨Sum.inl, fun h => h⟩, fun u hu => ?_⟩
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        rcases hu with ⟨v, hv, rfl⟩; exact hw v hv
      have hlift₂ : ∀ {a b : Fin c₂.atoms.length} (w : T₂.Walk a b),
          (∀ u ∈ w.support, z ∈ bags₂ u) →
          ∃ w' : (bridgeGraph T₁ T₂ g₁ g₂).Walk (.inr a) (.inr b),
            ∀ u ∈ w'.support, z ∈ bagsS u := by
        intro a b w hw
        refine ⟨w.map ⟨Sum.inr, fun h => h⟩, fun u hu => ?_⟩
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        rcases hu with ⟨v, hv, rfl⟩; exact hw v hv
      have hadj : (bridgeGraph T₁ T₂ g₁ g₂).Adj (.inl g₁) (.inr g₂) := ⟨rfl, rfl⟩
      have hmem₁ : ∀ a : Fin c₁.atoms.length, z ∈ bags₁ a → z ∈ c₁.allVars := by
        intro a ha
        rw [GJTTree.allVars_eq_atomsVars hval.1.2.1]
        exact mem_atomsVars_iff.mpr ⟨c₁.atoms[a], List.getElem_mem .., ha⟩
      have hmem₂ : ∀ b : Fin c₂.atoms.length, z ∈ bags₂ b → z ∈ c₂.allVars := by
        intro b hb
        rw [GJTTree.allVars_eq_atomsVars hval.1.2.2]
        exact mem_atomsVars_iff.mpr ⟨c₂.atoms[b], List.getElem_mem .., hb⟩
      cases i with
      | inl a =>
        cases j with
        | inl b => rcases hjt₁.2 z a b hi hj with ⟨w, hw⟩; exact hlift₁ w hw
        | inr b =>
          have hzv : z ∈ vs := hval.2.2.2.1 (Finset.mem_inter.mpr ⟨hmem₁ a hi, hmem₂ b hj⟩)
          have hzg₁ : z ∈ bags₁ g₁ := hsub₁ (hval.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₁ a hi⟩))
          have hzg₂ : z ∈ bags₂ g₂ := hsub₂ (hval.2.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₂ b hj⟩))
          rcases hjt₁.2 z a g₁ hi hzg₁ with ⟨w₁, hw₁⟩
          rcases hjt₂.2 z g₂ b hzg₂ hj with ⟨w₂, hw₂⟩
          rcases hlift₁ w₁ hw₁ with ⟨w₁', hw₁'⟩
          rcases hlift₂ w₂ hw₂ with ⟨w₂', hw₂'⟩
          refine ⟨w₁'.append (.cons hadj w₂'), fun u hu => ?_⟩
          rcases (SimpleGraph.Walk.mem_support_append_iff w₁' _).mp hu with h1 | h2
          · exact hw₁' u h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hzg₁
            · exact hw₂' u h2'
      | inr a =>
        cases j with
        | inl b =>
          have hzv : z ∈ vs := hval.2.2.2.1 (Finset.mem_inter.mpr ⟨hmem₁ b hj, hmem₂ a hi⟩)
          have hzg₁ : z ∈ bags₁ g₁ := hsub₁ (hval.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₁ b hj⟩))
          have hzg₂ : z ∈ bags₂ g₂ := hsub₂ (hval.2.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₂ a hi⟩))
          rcases hjt₂.2 z a g₂ hi hzg₂ with ⟨w₂, hw₂⟩
          rcases hjt₁.2 z g₁ b hzg₁ hj with ⟨w₁, hw₁⟩
          rcases hlift₂ w₂ hw₂ with ⟨w₂', hw₂'⟩
          rcases hlift₁ w₁ hw₁ with ⟨w₁', hw₁'⟩
          refine ⟨w₂'.append (.cons hadj.symm w₁'), fun u hu => ?_⟩
          rcases (SimpleGraph.Walk.mem_support_append_iff w₂' _).mp hu with h1 | h2
          · exact hw₂' u h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hzg₂
            · exact hw₁' u h2'
        | inr b => rcases hjt₂.2 z a b hi hj with ⟨w, hw⟩; exact hlift₂ w hw
    let e := finAppendEquiv c₁.atoms c₂.atoms
    have hbags : bagsS ∘ e.symm = fun i => ((c₁.atoms ++ c₂.atoms)[i]).vars := by
      funext i
      have h := congrArg CQAtom.vars (finAppendEquiv_getElem_symm c₁.atoms c₂.atoms i)
      cases he : e.symm i <;> simp_all [Function.comp_apply, bagsS, bags₁, bags₂, e]
    have hjt_app : CQ.IsJoinTree (fun i => ((c₁.atoms ++ c₂.atoms)[i]).vars)
        ((bridgeGraph T₁ T₂ g₁ g₂).map e.toEmbedding) := by
      rw [← hbags]; exact hbr_jt.mapEquiv e
    rcases hval.1.1 with hl | hr
    · refine ⟨_, e (.inl g₁), hjt_app, ?_⟩
      have hge : ((c₁.atoms ++ c₂.atoms)[e (.inl g₁)]).vars = bags₁ g₁ := by
        simpa [bagsS] using (congrFun hbags (e (.inl g₁))).symm
      change vs ⊆ ((c₁.atoms ++ c₂.atoms)[e (.inl g₁)]).vars
      rw [hge]; exact hl.trans hsub₁
    · refine ⟨_, e (.inr g₂), hjt_app, ?_⟩
      have hge : ((c₁.atoms ++ c₂.atoms)[e (.inr g₂)]).vars = bags₂ g₂ := by
        simpa [bagsS] using (congrFun hbags (e (.inr g₂))).symm
      change vs ⊆ ((c₁.atoms ++ c₂.atoms)[e (.inr g₂)]).vars
      rw [hge]; exact hr.trans hsub₂

omit [DecidableEq R] [DecidableEq C] in
/-- Forward direction `(←)` part 2: every valid `ConnexTree ct` yields a join tree for its atoms
extended by a head bag `ct.connexVars` at `Option.none`. -/
private theorem connexTree_to_headJoinTree (ct : ConnexTree arity C) (hval : ct.IsValid) :
    ∃ T : SimpleGraph (Option (Fin ct.toGJT.atoms.length)),
      IsJoinTreeOn (Option.elim' ct.connexVars (fun i => (ct.toGJT.atoms[i]).vars)) T := by
  classical
  induction ct with
  | frontier t =>
    rcases gjt_to_joinTree t hval with ⟨T, g, hjt, hsub⟩
    refine ⟨addLeafGraph T g, addLeafGraph_isJoinTreeOn hjt g t.rootVars fun z hz _ => hsub hz⟩
  | unary vs c ih =>
    have hc_val : c.IsValid := ⟨hval.1.2, hval.2.2⟩
    have hcon : (ConnexTree.unary vs c).connexVars = c.connexVars :=
      Finset.union_eq_right.mpr (hval.1.1.trans c.rootVars_subset_connexVars)
    rw [hcon]
    exact ih hc_val
  | binary vs c₁ c₂ ih₁ ih₂ =>
    have hval₁ : c₁.IsValid := ⟨hval.1.2.1, hval.2.2.2.2.1⟩
    have hval₂ : c₂.IsValid := ⟨hval.1.2.2, hval.2.2.2.2.2⟩
    rcases ih₁ hval₁ with ⟨T₁, hjt₁⟩
    rcases ih₂ hval₂ with ⟨T₂, hjt₂⟩
    let V₁ := Fin c₁.toGJT.atoms.length
    let V₂ := Fin c₂.toGJT.atoms.length
    let bags₁ : V₁ → Finset Var := fun i => (c₁.toGJT.atoms[i]).vars
    let bags₂ : V₂ → Finset Var := fun i => (c₂.toGJT.atoms[i]).vars
    let bagsH : Option (V₁ ⊕ V₂) → Finset Var :=
      Option.elim' (ConnexTree.binary vs c₁ c₂).connexVars (Sum.elim bags₁ bags₂)
    let G : SimpleGraph (Option (V₁ ⊕ V₂)) := {
      Adj := fun u v => match u, v with
        | none, none => False
        | none, some (.inl a) => T₁.Adj none (some a)
        | some (.inl a), none => T₁.Adj (some a) none
        | some (.inl a), some (.inl b) => T₁.Adj (some a) (some b)
        | none, some (.inr a) => T₂.Adj none (some a)
        | some (.inr a), none => T₂.Adj (some a) none
        | some (.inr a), some (.inr b) => T₂.Adj (some a) (some b)
        | some (.inl _), some (.inr _) => False
        | some (.inr _), some (.inl _) => False
      symm := ⟨fun u v h => by
        rcases u with _ | (a | a) <;> rcases v with _ | (b | b) <;>
          first | exact h | exact h.symm⟩
      loopless := ⟨fun u h => by
        rcases u with _ | (a | a)
        · exact h
        · exact T₁.loopless.irrefl (some a) h
        · exact T₂.loopless.irrefl (some a) h⟩ }
    let hmap₁ : Option V₁ → Option (V₁ ⊕ V₂) := Option.map Sum.inl
    let hmap₂ : Option V₂ → Option (V₁ ⊕ V₂) := Option.map Sum.inr
    let hhom₁ : T₁ →g G := ⟨hmap₁, by
      intro a b hab; cases a <;> cases b
      · exact absurd hab (T₁.loopless.irrefl none)
      · exact hab
      · exact hab
      · exact hab⟩
    let hhom₂ : T₂ →g G := ⟨hmap₂, by
      intro a b hab; cases a <;> cases b
      · exact absurd hab (T₂.loopless.irrefl none)
      · exact hab
      · exact hab
      · exact hab⟩
    have htreeG : G.IsTree := by
      have hreach_none : ∀ u : Option (V₁ ⊕ V₂), G.Reachable u none := by
        rintro (_ | (a | a))
        · exact SimpleGraph.Reachable.refl none
        · rcases hjt₁.1.connected (some a) none with ⟨w⟩; exact ⟨w.map hhom₁⟩
        · rcases hjt₂.1.connected (some a) none with ⟨w⟩; exact ⟨w.map hhom₂⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨⟨fun u v => (hreach_none u).trans (hreach_none v).symm⟩, ?_⟩
      let f₁ : T₁.edgeSet → G.edgeSet := fun ⟨e, he⟩ =>
        ⟨Sym2.map hmap₁ e, by induction e using Sym2.ind with | _ a b => exact hhom₁.map_rel he⟩
      let f₂ : T₂.edgeSet → G.edgeSet := fun ⟨e, he⟩ =>
        ⟨Sym2.map hmap₂ e, by induction e using Sym2.ind with | _ a b => exact hhom₂.map_rel he⟩
      let eqE : G.edgeSet ≃ T₁.edgeSet ⊕ T₂.edgeSet := {
        toFun := fun ⟨e, he⟩ =>
          if h1 : ∃ x : T₁.edgeSet, (f₁ x).1 = e then .inl h1.choose
          else .inr (by
            have h2 : ∃ x : T₂.edgeSet, (f₂ x).1 = e := by
              induction e using Sym2.ind with
              | _ u v =>
                rcases u with _ | (a | a) <;> rcases v with _ | (b | b)
                · exact absurd he id
                · exact absurd ⟨⟨s(none, some b), he⟩, rfl⟩ h1
                · exact ⟨⟨s(none, some b), he⟩, rfl⟩
                · exact absurd ⟨⟨s(some a, none), he⟩, rfl⟩ h1
                · exact absurd ⟨⟨s(some a, some b), he⟩, rfl⟩ h1
                · exact absurd he id
                · exact ⟨⟨s(some a, none), he⟩, rfl⟩
                · exact absurd he id
                · exact ⟨⟨s(some a, some b), he⟩, rfl⟩
            exact h2.choose)
        invFun := fun | .inl x => f₁ x | .inr x => f₂ x
        left_inv := fun ⟨e, he⟩ => by
          dsimp only
          split_ifs with h1
          · exact Subtype.ext h1.choose_spec
          · apply Subtype.ext
            have h2 : ∃ x : T₂.edgeSet, (f₂ x).1 = e := by
              induction e using Sym2.ind with
              | _ u v =>
                rcases u with _ | (a | a) <;> rcases v with _ | (b | b)
                · exact absurd he id
                · exact absurd ⟨⟨s(none, some b), he⟩, rfl⟩ h1
                · exact ⟨⟨s(none, some b), he⟩, rfl⟩
                · exact absurd ⟨⟨s(some a, none), he⟩, rfl⟩ h1
                · exact absurd ⟨⟨s(some a, some b), he⟩, rfl⟩ h1
                · exact absurd he id
                · exact ⟨⟨s(some a, none), he⟩, rfl⟩
                · exact absurd he id
                · exact ⟨⟨s(some a, some b), he⟩, rfl⟩
            exact h2.choose_spec
        right_inv := fun x => by
          rcases x with ⟨e₁, he₁⟩ | ⟨e₂, he₂⟩
          · have h1 : ∃ y : T₁.edgeSet, (f₁ y).1 = (f₁ ⟨e₁, he₁⟩).1 := ⟨⟨e₁, he₁⟩, rfl⟩
            simp only [h1, ↓reduceDIte]
            congr 1; apply Subtype.ext
            have hinj : Function.Injective hmap₁ := Option.map_injective Sum.inl_injective
            exact Sym2.map.injective hinj h1.choose_spec
          · have hnot : ¬ ∃ y : T₁.edgeSet, (f₁ y).1 = (f₂ ⟨e₂, he₂⟩).1 := by
              rintro ⟨⟨e₁, he₁⟩, h⟩
              induction e₁ using Sym2.ind with
              | _ a b =>
                induction e₂ using Sym2.ind with
                | _ c d =>
                  cases a <;> cases b <;> cases c <;> cases d <;>
                    simp [f₁, f₂, hmap₁, hmap₂] at h
                  · exact T₁.loopless.irrefl none he₁
            simp only [hnot, ↓reduceDIte]
            congr 1; apply Subtype.ext
            have h2 : ∃ y : T₂.edgeSet, (f₂ y).1 = (f₂ ⟨e₂, he₂⟩).1 := ⟨⟨e₂, he₂⟩, rfl⟩
            have hinj : Function.Injective hmap₂ := Option.map_injective Sum.inr_injective
            exact Sym2.map.injective hinj h2.choose_spec }
      have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp hjt₁.1).2
      have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp hjt₂.1).2
      have hcardE : Nat.card G.edgeSet = Nat.card T₁.edgeSet + Nat.card T₂.edgeSet := by
        rw [Nat.card_congr eqE]
        simp only [Nat.card_eq_fintype_card, Fintype.card_sum]
      simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum,
        V₁, V₂] at hc1 hc2 ⊢
      rw [← Nat.card_eq_fintype_card, hcardE, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      omega
    have hjtG : IsJoinTreeOn bagsH G := by
      have hsub1 : c₁.connexVars ⊆ (ConnexTree.binary vs c₁ c₂).connexVars :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hsub2 : c₂.connexVars ⊆ (ConnexTree.binary vs c₁ c₂).connexVars :=
        Finset.subset_union_right
      have hmem₁ : ∀ a : V₁, ∀ z ∈ bags₁ a, z ∈ c₁.toGJT.allVars := fun a z hz => by
        rw [GJTTree.allVars_eq_atomsVars hval₁.1]
        exact mem_atomsVars_iff.mpr ⟨c₁.toGJT.atoms[a], List.getElem_mem .., hz⟩
      have hmem₂ : ∀ a : V₂, ∀ z ∈ bags₂ a, z ∈ c₂.toGJT.allVars := fun a z hz => by
        rw [GJTTree.allVars_eq_atomsVars hval₂.1]
        exact mem_atomsVars_iff.mpr ⟨c₂.toGJT.atoms[a], List.getElem_mem .., hz⟩
      have hcon₁ : ∀ z, z ∈ (ConnexTree.binary vs c₁ c₂).connexVars →
          z ∈ c₁.toGJT.allVars → z ∈ c₁.connexVars := by
        intro z hzb hz1
        simp only [
          ConnexTree.connexVars_binary, Finset.mem_union] at hzb
        rcases hzb with (hzv | hzc1) | hzc2
        · exact c₁.rootVars_subset_connexVars (hval.2.1 (Finset.mem_inter.mpr ⟨hzv, hz1⟩))
        · exact hzc1
        · have hzv : z ∈ vs := hval.2.2.2.1
            (Finset.mem_inter.mpr ⟨hz1, c₂.connexVars_subset_allVars hzc2⟩)
          exact c₁.rootVars_subset_connexVars (hval.2.1 (Finset.mem_inter.mpr ⟨hzv, hz1⟩))
      have hcon₂ : ∀ z, z ∈ (ConnexTree.binary vs c₁ c₂).connexVars →
          z ∈ c₂.toGJT.allVars → z ∈ c₂.connexVars := by
        intro z hzb hz2
        simp only [
          ConnexTree.connexVars_binary, Finset.mem_union] at hzb
        rcases hzb with (hzv | hzc1) | hzc2
        · exact c₂.rootVars_subset_connexVars (hval.2.2.1 (Finset.mem_inter.mpr ⟨hzv, hz2⟩))
        · have hzv : z ∈ vs := hval.2.2.2.1
            (Finset.mem_inter.mpr ⟨c₁.connexVars_subset_allVars hzc1, hz2⟩)
          exact c₂.rootVars_subset_connexVars (hval.2.2.1 (Finset.mem_inter.mpr ⟨hzv, hz2⟩))
        · exact hzc2
      have hlift₁ : ∀ {z : Var} {x y : Option V₁} (w : T₁.Walk x y),
          (∀ u ∈ w.support, z ∈ Option.elim' c₁.connexVars bags₁ u) →
          ∃ w' : G.Walk (hmap₁ x) (hmap₁ y), ∀ u ∈ w'.support, z ∈ bagsH u := by
        intro z x y w hw
        refine ⟨w.map hhom₁, fun u hu => ?_⟩
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        rcases hu with ⟨v, hv, rfl⟩
        cases v with
        | none => exact hsub1 (hw none hv)
        | some a => exact hw (some a) hv
      have hlift₂ : ∀ {z : Var} {x y : Option V₂} (w : T₂.Walk x y),
          (∀ u ∈ w.support, z ∈ Option.elim' c₂.connexVars bags₂ u) →
          ∃ w' : G.Walk (hmap₂ x) (hmap₂ y), ∀ u ∈ w'.support, z ∈ bagsH u := by
        intro z x y w hw
        refine ⟨w.map hhom₂, fun u hu => ?_⟩
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        rcases hu with ⟨v, hv, rfl⟩
        cases v with
        | none => exact hsub2 (hw none hv)
        | some a => exact hw (some a) hv
      refine ⟨htreeG, fun z i j hi hj => ?_⟩
      rcases i with _ | (a | a) <;> rcases j with _ | (b | b)
      · exact ⟨.nil, fun u hu => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu; exact hi⟩
      · have hzc1 := hcon₁ z hi (hmem₁ b z hj)
        rcases hjt₁.2 z none (some b) hzc1 hj with ⟨w, hw⟩; exact hlift₁ w hw
      · have hzc2 := hcon₂ z hi (hmem₂ b z hj)
        rcases hjt₂.2 z none (some b) hzc2 hj with ⟨w, hw⟩; exact hlift₂ w hw
      · have hzc1 := hcon₁ z hj (hmem₁ a z hi)
        rcases hjt₁.2 z (some a) none hi hzc1 with ⟨w, hw⟩; exact hlift₁ w hw
      · rcases hjt₁.2 z (some a) (some b) hi hj with ⟨w, hw⟩; exact hlift₁ w hw
      · have hzv : z ∈ vs := hval.2.2.2.1 (Finset.mem_inter.mpr ⟨hmem₁ a z hi, hmem₂ b z hj⟩)
        have hzc1 : z ∈ c₁.connexVars :=
          c₁.rootVars_subset_connexVars (hval.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₁ a z hi⟩))
        have hzc2 : z ∈ c₂.connexVars :=
          c₂.rootVars_subset_connexVars (hval.2.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₂ b z hj⟩))
        rcases hjt₁.2 z (some a) none hi hzc1 with ⟨w₁, hw₁⟩
        rcases hjt₂.2 z none (some b) hzc2 hj with ⟨w₂, hw₂⟩
        rcases hlift₁ w₁ hw₁ with ⟨w₁', hw₁'⟩
        rcases hlift₂ w₂ hw₂ with ⟨w₂', hw₂'⟩
        refine ⟨w₁'.append w₂', fun u hu => ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff w₁' w₂').mp hu with h1 | h2
        · exact hw₁' u h1
        · exact hw₂' u h2
      · have hzc2 := hcon₂ z hj (hmem₂ a z hi)
        rcases hjt₂.2 z (some a) none hi hzc2 with ⟨w, hw⟩; exact hlift₂ w hw
      · have hzv : z ∈ vs := hval.2.2.2.1 (Finset.mem_inter.mpr ⟨hmem₁ b z hj, hmem₂ a z hi⟩)
        have hzc1 : z ∈ c₁.connexVars :=
          c₁.rootVars_subset_connexVars (hval.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₁ b z hj⟩))
        have hzc2 : z ∈ c₂.connexVars :=
          c₂.rootVars_subset_connexVars (hval.2.2.1 (Finset.mem_inter.mpr ⟨hzv, hmem₂ a z hi⟩))
        rcases hjt₂.2 z (some a) none hi hzc2 with ⟨w₂, hw₂⟩
        rcases hjt₁.2 z none (some b) hzc1 hj with ⟨w₁, hw₁⟩
        rcases hlift₂ w₂ hw₂ with ⟨w₂', hw₂'⟩
        rcases hlift₁ w₁ hw₁ with ⟨w₁', hw₁'⟩
        refine ⟨w₂'.append w₁', fun u hu => ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff w₂' w₁').mp hu with h1 | h2
        · exact hw₂' u h1
        · exact hw₁' u h2
      · rcases hjt₂.2 z (some a) (some b) hi hj with ⟨w, hw⟩; exact hlift₂ w hw
    let eInner := finAppendEquiv c₁.toGJT.atoms c₂.toGJT.atoms
    let e : Option (V₁ ⊕ V₂) ≃ Option (Fin (c₁.toGJT.atoms ++ c₂.toGJT.atoms).length) :=
      Equiv.optionCongr eInner
    have hbags : bagsH ∘ e.symm =
        Option.elim' (ConnexTree.binary vs c₁ c₂).connexVars
          (fun i => ((c₁.toGJT.atoms ++ c₂.toGJT.atoms)[i]).vars) := by
      funext u
      cases u with
      | none => rfl
      | some i =>
        have h := congrArg CQAtom.vars
          (finAppendEquiv_getElem_symm c₁.toGJT.atoms c₂.toGJT.atoms i)
        change Option.elim' (ConnexTree.binary vs c₁ c₂).connexVars (Sum.elim bags₁ bags₂)
          (Option.map eInner.symm (some i)) = _
        simp only [Option.map_some, Option.elim'_some]
        cases he : eInner.symm i with
        | inl a =>
          change (Sum.elim (fun i => c₁.toGJT.atoms[i]) (fun j => c₂.toGJT.atoms[j])
            (eInner.symm i)).vars = _ at h
          rw [he, Sum.elim_inl] at h
          exact h
        | inr b =>
          change (Sum.elim (fun i => c₁.toGJT.atoms[i]) (fun j => c₂.toGJT.atoms[j])
            (eInner.symm i)).vars = _ at h
          rw [he, Sum.elim_inr] at h
          exact h
    refine ⟨G.map e.toEmbedding, ?_⟩
    change IsJoinTreeOn (Option.elim' (ConnexTree.binary vs c₁ c₂).connexVars
      (fun i => ((c₁.toGJT.atoms ++ c₂.toGJT.atoms)[i]).vars)) (G.map e.toEmbedding)
    rw [← hbags]; exact hjtG.mapEquiv e

/-- Convert any subtree rooted at an atom vertex `u` (strictly below the head vertex `h`) of a join
tree `T'` for `Q.headExtBags` into a valid binary `GJTTree` whose atoms are a permutation of the
atoms in `treeDescendants u` and whose `rootVars = (Q.atoms[u]).vars`. -/
private theorem subtree_to_gjt (Q : CQ arity C Voc)
    {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hjt : CQ.IsJoinTree Q.headExtBags T')
    (k : ℕ) (u : Fin (Q.atoms.length + 1)) (hu_ne : u ≠ Fin.last Q.atoms.length)
    (hcard : (treeDescendants hjt.1 (Fin.last Q.atoms.length) u).card ≤ k) :
    ∃ t : GJTTree arity C, t.IsValid ∧
      t.rootVars = Q.headExtBags u ∧
      (∀ w, w ∈ t.allVars ↔ ∃ v ∈ treeDescendants hjt.1 (Fin.last Q.atoms.length) u,
        w ∈ Q.headExtBags v) ∧
      t.atoms.Perm ((treeDescendants hjt.1 (Fin.last Q.atoms.length) u).toList.filterMap fun v =>
        if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) := by
  classical
  let h := Fin.last Q.atoms.length
  let hjtOn : IsJoinTreeOn Q.headExtBags T' := hjt
  induction k generalizing u with
  | zero =>
    have hpos : 0 < (treeDescendants hjt.1 h u).card :=
      Finset.card_pos.mpr ⟨u, mem_treeDescendants_self hjt.1 h u⟩
    change (treeDescendants hjt.1 h u).card ≤ 0 at hcard
    omega
  | succ m ih =>
    have hu_lt : u.val < Q.atoms.length := by
      have := u.isLt
      have hne : u.val ≠ Q.atoms.length := fun heq => hu_ne (Fin.ext heq)
      omega
    let a_u : CQAtom arity C := Q.atoms[u.val]
    have hbag_u : Q.headExtBags u = a_u.vars := by
      have hu_eq : u = Fin.castSucc ⟨u.val, hu_lt⟩ := Fin.ext rfl
      rw [hu_eq, CQ.headExtBags_eq, Fin.snoc_castSucc]; rfl
    have hchild_lt : ∀ v ∈ treeChildren hjt.1 h u,
        v ≠ h ∧ (treeDescendants hjt.1 h v).card ≤ m := by
      intro v hv
      have hv_ne : v ≠ h := by
        intro hvh; subst hvh
        have hpc := path_child_eq hjt.1 h u h hv
        have hlen := congrArg SimpleGraph.Walk.length hpc
        have hnil : (treePath hjt.1 h h).1 = SimpleGraph.Walk.nil :=
          congrArg Subtype.val (treePath_unique hjt.1 ⟨.nil, .nil⟩).symm
        have h0 : (treePath hjt.1 h h).1.length = 0 := by rw [hnil]; rfl
        rw [h0, SimpleGraph.Walk.length_concat] at hlen
        omega
      have hsub : treeDescendants hjt.1 h v ⊂ treeDescendants hjt.1 h u := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨u, mem_treeDescendants_self hjt.1 h u,
            (treeDescendants_child_props hjt.1 h u).1 v hv⟩
        · intro w hw
          exact (mem_treeDescendants_iff hjt.1 h u w).mpr (Or.inr ⟨v, hv, hw⟩)
      have hlt := Finset.card_lt_card hsub
      change (treeDescendants hjt.1 h u).card ≤ m + 1 at hcard
      exact ⟨hv_ne, by omega⟩
    -- Build GJTs for each child `v ∈ (treeChildren hjt.1 h u).toList` and fold onto `leaf a_u`.
    have hfold : ∀ (cs : List (Fin (Q.atoms.length + 1))),
        cs.Nodup → (∀ v ∈ cs, v ∈ treeChildren hjt.1 h u) →
        ∃ t : GJTTree arity C, t.IsValid ∧
          t.rootVars = Q.headExtBags u ∧
          (∀ w, w ∈ t.allVars ↔
            w ∈ Q.headExtBags u ∨ ∃ v ∈ cs, ∃ x ∈ treeDescendants hjt.1 h v, w ∈ Q.headExtBags x) ∧
          t.atoms.Perm (a_u :: (cs.flatMap fun v =>
            (treeDescendants hjt.1 h v).toList.filterMap fun x =>
              if hx : x.val < Q.atoms.length then some Q.atoms[x.val] else none)) := by
      intro cs hnd hsub
      induction cs with
      | nil =>
        refine ⟨.leaf a_u, ⟨trivial, trivial⟩, hbag_u.symm, fun w => by simp [hbag_u],
          by simp⟩
      | cons v rest ihc =>
        have hv_mem : v ∈ treeChildren hjt.1 h u := hsub v (List.mem_cons_self ..)
        have hrest_sub : ∀ x ∈ rest, x ∈ treeChildren hjt.1 h u :=
          fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hnd).1
        rcases ihc (List.nodup_cons.mp hnd).2 hrest_sub with
          ⟨t_acc, hval_acc, hr_acc, hall_acc, hp_acc⟩
        rcases hchild_lt v hv_mem with ⟨hv_ne, hv_card⟩
        rcases ih v hv_ne hv_card with ⟨t_v, hval_v, hr_v, hall_v, hp_v⟩
        have hsep := joinTree_rooted_separation hjtOn h u
        refine ⟨.binary (Q.headExtBags u) t_acc t_v,
          ⟨⟨Or.inl (by rw [hr_acc]), hval_acc.1, hval_v.1⟩,
          ?_, ?_, ?_, hval_acc.2, hval_v.2⟩, rfl, fun w => ?_, ?_⟩
        · intro w hw; rw [hr_acc]; exact (Finset.mem_inter.mp hw).1
        · intro w hw
          rw [hr_v]
          rcases (hall_v w).mp (Finset.mem_inter.mp hw).2 with ⟨x, hx, hwx⟩
          exact hsep.1 v hv_mem x hx w (Finset.mem_inter.mp hw).1 hwx
        · intro w hw
          have h1 := (hall_acc w).mp (Finset.mem_inter.mp hw).1
          have h2 := (hall_v w).mp (Finset.mem_inter.mp hw).2
          rcases h2 with ⟨x₂, hx₂, hwx₂⟩
          rcases h1 with hwu | ⟨v₁, hv₁, x₁, hx₁, hwx₁⟩
          · exact hwu
          · have hv1_ne : v₁ ≠ v := fun heq => hv_not_rest (heq ▸ hv₁)
            exact hsep.2 v₁ (hrest_sub v₁ hv₁) v hv_mem hv1_ne x₁ hx₁ x₂ hx₂ w hwx₁ hwx₂
        · simp only [GJTTree.allVars_binary, Finset.mem_union, hall_acc, hall_v, List.mem_cons]
          constructor
          · rintro ((hwu | (hwu | ⟨v₁, hv₁, x, hx, hwx⟩)) | ⟨x, hx, hwx⟩)
            · exact Or.inl hwu
            · exact Or.inl hwu
            · exact Or.inr ⟨v₁, Or.inr hv₁, x, hx, hwx⟩
            · exact Or.inr ⟨v, Or.inl rfl, x, hx, hwx⟩
          · rintro (hwu | ⟨v₁, rfl | hv₁, x, hx, hwx⟩)
            · exact Or.inl (Or.inl hwu)
            · exact Or.inr ⟨x, hx, hwx⟩
            · exact Or.inl (Or.inr (Or.inr ⟨v₁, hv₁, x, hx, hwx⟩))
        · simp only [GJTTree.atoms_binary, List.flatMap_cons]
          exact (hp_acc.append hp_v).trans (by
            rw [List.cons_append]
            exact List.Perm.cons a_u List.perm_append_comm)
    rcases hfold (treeChildren hjt.1 h u).toList (Finset.nodup_toList _)
      (fun v hv => Finset.mem_toList.mp hv) with ⟨t, hval_t, hr_t, hall_t, hp_t⟩
    refine ⟨t, hval_t, hr_t, fun w => ?_, ?_⟩
    · rw [hall_t]
      constructor
      · rintro (hwu | ⟨v, hv, x, hx, hwx⟩)
        · exact ⟨u, mem_treeDescendants_self hjt.1 h u, hwu⟩
        · exact ⟨x, (mem_treeDescendants_iff hjt.1 h u x).mpr
            (Or.inr ⟨v, Finset.mem_toList.mp hv, hx⟩), hwx⟩
      · rintro ⟨x, hx, hwx⟩
        rcases (mem_treeDescendants_iff hjt.1 h u x).mp hx with rfl | ⟨v, hv, hxv⟩
        · exact Or.inl hwx
        · exact Or.inr ⟨v, Finset.mem_toList.mpr hv, x, hxv, hwx⟩
    · -- Relate `u :: flatMap (children u)` to `(treeDescendants u).toList` as permutations!
      have hdesc_perm : (u :: (treeChildren hjt.1 h u).toList.flatMap
          (fun v => (treeDescendants hjt.1 h v).toList)).Perm
          (treeDescendants hjt.1 h u).toList := by
        refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
        · rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            rcases List.mem_flatMap.mp hmem with ⟨v, hv, hxv⟩
            exact (treeDescendants_child_props hjt.1 h u).1 v (Finset.mem_toList.mp hv)
              (Finset.mem_toList.mp hxv)
          · rw [List.nodup_flatMap]
            refine ⟨fun v _ => Finset.nodup_toList _, ?_⟩
            exact (Finset.nodup_toList _).pairwise_of_forall_ne fun v₁ hv₁ v₂ hv₂ hne => by
              intro x hx₁ hx₂
              exact Finset.disjoint_left.mp
                ((treeDescendants_child_props hjt.1 h u).2 v₁ (Finset.mem_toList.mp hv₁)
                  v₂ (Finset.mem_toList.mp hv₂) hne)
                (Finset.mem_toList.mp hx₁) (Finset.mem_toList.mp hx₂)
        · simp only [List.mem_cons, List.mem_flatMap, Finset.mem_toList]
          exact (mem_treeDescendants_iff hjt.1 h u x).symm
      have hfm := hdesc_perm.filterMap (fun v : Fin (Q.atoms.length + 1) =>
        if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none)
      simp only [List.filterMap_cons, hu_lt, ↓reduceDIte, List.filterMap_flatMap] at hfm
      exact hp_t.trans hfm

/-- **Proposition (`prop:free-connex-iff-query-plan`)**: A binary CQ `Q` is free-connex if and
only if it admits a syntactic query plan `(T, N)`. -/
public theorem prop_free_connex_iff_syntactic_qp (Q : CQ arity C Voc) (hbin : Q.IsBinary) :
    Q.IsFreeConnex ↔ Q.HasSyntacticQP := by
  classical
  constructor
  · rintro ⟨_, T', hjt'⟩
    -- Root `T'` at `h = Fin.last Q.atoms.length`. Every child `c` of `h` gives a GJT `t_c`;
    -- project each `t_c` to `p_c = t_c.rootVars ∩ Q.freeVars`.
    let h := Fin.last Q.atoms.length
    have hjtOn : IsJoinTreeOn Q.headExtBags T' := hjt'
    have hsep := joinTree_rooted_separation hjtOn h h
    have hchild_gjt : ∀ c ∈ treeChildren hjt'.1 h h, ∃ t : GJTTree arity C,
          t.IsValid ∧
          t.rootVars = Q.headExtBags c ∩ Q.freeVars ∧
          (∀ w, w ∈ t.allVars ↔ ∃ v ∈ treeDescendants hjt'.1 h c, w ∈ Q.headExtBags v) ∧
          t.atoms.Perm ((treeDescendants hjt'.1 h c).toList.filterMap fun v =>
            if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) := by
      intro c hc
      have hc_ne : c ≠ h := T'.ne_of_adj (mem_treeChildren.mp hc).1.symm
      rcases subtree_to_gjt Q hjt' _ c hc_ne le_rfl with ⟨t₀, hval₀, hr₀, hall₀, hp₀⟩
      let p := Q.headExtBags c ∩ Q.freeVars
      refine ⟨.unary p t₀, ⟨⟨by rw [hr₀]; exact Finset.inter_subset_left, hval₀.1⟩,
        ⟨fun w hw => by rw [hr₀]; exact (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1,
          hval₀.2⟩⟩, rfl, fun w => ?_, hp₀⟩
      simp only [GJTTree.allVars_unary, Finset.mem_union, hall₀]
      exact ⟨fun h1 => h1.elim (fun hp => ⟨c, mem_treeDescendants_self hjt'.1 h c,
        (Finset.mem_inter.mp hp).1⟩) id, Or.inr⟩
    -- Build the list of projected child trees `ts` tagged with their child vertex `c`.
    let cs := (treeChildren hjt'.1 h h).toList
    have hcs_nd : cs.Nodup := Finset.nodup_toList _
    have hcs_ne : cs ≠ [] := by
      intro hnil
      have h0_mem : (⟨0, Nat.lt_succ_of_lt (List.length_pos_of_ne_nil Q.atoms_nonempty)⟩ :
          Fin (Q.atoms.length + 1)) ∈ treeDescendants hjt'.1 h h := by
        simp [treeDescendants_eq, SimpleGraph.Walk.start_mem_support]
      rcases (mem_treeDescendants_iff hjt'.1 h h _).mp h0_mem with heq | ⟨c, hc, _⟩
      · have := congrArg Fin.val heq; simp [h] at this
        exact Q.atoms_nonempty (List.eq_nil_of_length_eq_zero this.symm)
      · have : c ∈ cs := Finset.mem_toList.mpr hc
        rw [hnil] at this; simp at this
    -- Key property: every vertex `v ≠ h` belongs to `treeDescendants c` for a unique `c ∈ cs`,
    -- and every `w ∈ Q.freeVars` appears in `Q.headExtBags c` for some `c ∈ cs`.
    have hcs_atoms : (cs.flatMap fun c =>
        (treeDescendants hjt'.1 h c).toList.filterMap fun v =>
          if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none).Perm Q.atoms := by
      have hall_v : (cs.flatMap fun c => (treeDescendants hjt'.1 h c).toList).Perm
          (Finset.univ.erase h).toList := by
        refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
        · rw [List.nodup_flatMap]
          refine ⟨fun _ _ => Finset.nodup_toList _,
            hcs_nd.pairwise_of_forall_ne fun c₁ hc₁ c₂ hc₂ hne => fun x hx₁ hx₂ =>
              Finset.disjoint_left.mp
                ((treeDescendants_child_props hjt'.1 h h).2 c₁ (Finset.mem_toList.mp hc₁)
                  c₂ (Finset.mem_toList.mp hc₂) hne)
                (Finset.mem_toList.mp hx₁) (Finset.mem_toList.mp hx₂)⟩
        · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ,
            and_true, cs]
          constructor
          · rintro ⟨c, hc, hxc⟩ hxh
            subst hxh
            exact (treeDescendants_child_props hjt'.1 h h).1 c hc hxc
          · intro hne
            have hx_all : x ∈ treeDescendants hjt'.1 h h := by
              simp [treeDescendants_eq, SimpleGraph.Walk.start_mem_support]
            rcases (mem_treeDescendants_iff hjt'.1 h h x).mp hx_all with rfl | ⟨c, hc, hxc⟩
            · exact absurd rfl hne
            · exact ⟨c, hc, hxc⟩
      have hfm := hall_v.filterMap (fun v : Fin (Q.atoms.length + 1) =>
        if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none)
      rw [List.filterMap_flatMap] at hfm
      refine hfm.trans ?_
      -- `(Finset.univ.erase h).toList.filterMap ...` is a permutation of `Q.atoms`.
      have heq_list : ((List.finRange Q.atoms.length).map Fin.castSucc).Perm
          (Finset.univ.erase h).toList := by
        refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
        · exact (List.nodup_finRange _).map (fun _ _ h => Fin.castSucc_injective _ h)
        · simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_toList,
            Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨i, rfl⟩; exact Fin.castSucc_ne_last i
          · intro hne
            have hlt : x.val < Q.atoms.length := by
              have := x.isLt; have : x.val ≠ Q.atoms.length := fun e => hne (Fin.ext e); omega
            exact ⟨⟨x.val, hlt⟩, Fin.ext rfl⟩
      have hfm2 := heq_list.symm.filterMap (fun v : Fin (Q.atoms.length + 1) =>
        if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none)
      refine hfm2.trans ?_
      have hmap : ((List.finRange Q.atoms.length).map Fin.castSucc).filterMap
          (fun v : Fin (Q.atoms.length + 1) =>
            if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) =
          (List.finRange Q.atoms.length).map (fun i => Q.atoms[i.val]) := by
        rw [List.filterMap_map]; simp
      rw [hmap, List.ofFn_eq_map.symm, List.ofFn_getElem]
    -- Helper: fold a nonempty list of child indices whose projected roots all equal `S` into a
    -- valid `ConnexTree` with `rootVars = S`, `connexVars = S`, and allVars = union of descendants.
    have hbucket : ∀ (S : Finset Var) (l : List (Fin (Q.atoms.length + 1))), l ≠ [] → l.Nodup →
        (∀ c ∈ l, c ∈ treeChildren hjt'.1 h h ∧ Q.headExtBags c ∩ Q.freeVars = S) →
        ∃ ct : ConnexTree arity C, ct.IsValid ∧ ct.toGJT.rootVars = S ∧ ct.connexVars = S ∧
          (∀ w, w ∈ ct.toGJT.allVars ↔ ∃ c ∈ l, ∃ v ∈ treeDescendants hjt'.1 h c,
            w ∈ Q.headExtBags v) ∧
          ct.toGJT.atoms.Perm (l.flatMap fun c =>
            (treeDescendants hjt'.1 h c).toList.filterMap fun v =>
              if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) := by
      intro S l hne hnd hprops
      induction l with
      | nil => exact absurd rfl hne
      | cons c rest ih =>
        have hc := hprops c (List.mem_cons_self ..)
        rcases hchild_gjt c hc.1 with ⟨t_c, hval_c, hr_c, hall_c, hp_c⟩
        cases rest with
        | nil =>
          refine ⟨.frontier t_c, hval_c, hr_c.trans hc.2, hr_c.trans hc.2, fun w => ?_, by
            simpa [List.flatMap_cons, List.flatMap_nil] using hp_c⟩
          simp [hall_c]
        | cons c' rest' =>
          have hnd_r := (List.nodup_cons.mp hnd).2
          have hc_not : c ∉ c' :: rest' := (List.nodup_cons.mp hnd).1
          rcases ih (List.cons_ne_nil c' rest') hnd_r
            (fun x hx => hprops x (List.mem_cons_of_mem _ hx)) with
            ⟨ct_r, hval_r, hr_r, hcon_r, hall_r, hp_r⟩
          refine ⟨.binary S (.frontier t_c) ct_r,
            ⟨⟨Or.inl (by rw [ConnexTree.toGJT_frontier, hr_c, hc.2]), hval_c.1, hval_r.1⟩,
              ?_, ?_, ?_, hval_c.2, hval_r.2⟩, rfl, by simp [hr_c, hc.2, hcon_r], fun w => ?_, ?_⟩
          · intro w hw; rw [ConnexTree.toGJT_frontier, hr_c, hc.2]; exact (Finset.mem_inter.mp hw).1
          · intro w hw; rw [hr_r]; exact (Finset.mem_inter.mp hw).1
          · intro w hw
            rcases (hall_c w).mp (Finset.mem_inter.mp hw).1 with ⟨v₁, hv₁, hw₁⟩
            rcases (hall_r w).mp (Finset.mem_inter.mp hw).2 with ⟨c₂, hc₂, v₂, hv₂, hw₂⟩
            have hne12 : c ≠ c₂ := fun e => hc_not (e ▸ hc₂)
            have hwf : w ∈ Q.freeVars := by
              have hbh := hsep.2 c hc.1 c₂ (hprops c₂ (List.mem_cons_of_mem _ hc₂)).1 hne12
                v₁ hv₁ v₂ hv₂ w hw₁ hw₂
              simpa [CQ.headExtBags_eq, h] using hbh
            have hwc : w ∈ Q.headExtBags c :=
              hsep.1 c hc.1 v₁ hv₁ w (by simpa [CQ.headExtBags_eq, h] using hwf) hw₁
            rw [← hc.2]; exact Finset.mem_inter.mpr ⟨hwc, hwf⟩
          · simp only [ConnexTree.toGJT_frontier, ConnexTree.toGJT_binary,
            GJTTree.allVars_binary, Finset.mem_union, hall_c, hall_r,
              List.mem_cons]
            constructor
            · rintro ((hwS | ⟨v, hv, hwv⟩) | ⟨c₂, hc₂, v, hv, hwv⟩)
              · rw [← hc.2] at hwS
                exact ⟨c, Or.inl rfl, c, mem_treeDescendants_self hjt'.1 h c,
                  (Finset.mem_inter.mp hwS).1⟩
              · exact ⟨c, Or.inl rfl, v, hv, hwv⟩
              · exact ⟨c₂, Or.inr hc₂, v, hv, hwv⟩
            · rintro ⟨c₂, rfl | hc₂, v, hv, hwv⟩
              · exact Or.inl (Or.inr ⟨v, hv, hwv⟩)
              · exact Or.inr ⟨c₂, hc₂, v, hv, hwv⟩
          · simp only [ConnexTree.toGJT_frontier, ConnexTree.toGJT_binary,
            GJTTree.atoms_binary, List.flatMap_cons]
            exact hp_c.append hp_r
    -- Helper: combine two `ConnexTree`s built from disjoint sublists `l₁, l₂` of `cs` under `V`
    -- whenever `V` is guarded by one of them, `l₁, l₂` only share variables in `V`, and
    -- `V ∩ allVars_i ⊆ rootVars_i`.
    have hcombine : ∀ (V : Finset Var) (ct₁ ct₂ : ConnexTree arity C)
        (l₁ l₂ : List (Fin (Q.atoms.length + 1))), ct₁.IsValid → ct₂.IsValid →
        (V ⊆ ct₁.toGJT.rootVars ∨ V ⊆ ct₂.toGJT.rootVars) →
        (∀ c ∈ l₁, c ∈ treeChildren hjt'.1 h h) →
        (∀ c ∈ l₂, c ∈ treeChildren hjt'.1 h h) →
        (∀ c₁ ∈ l₁, ∀ c₂ ∈ l₂, c₁ ≠ c₂) →
        (∀ w, w ∈ ct₁.toGJT.allVars ↔ ∃ c ∈ l₁, ∃ v ∈ treeDescendants hjt'.1 h c,
          w ∈ Q.headExtBags v) →
        (∀ w, w ∈ ct₂.toGJT.allVars ↔ ∃ c ∈ l₂, ∃ v ∈ treeDescendants hjt'.1 h c,
          w ∈ Q.headExtBags v) →
        (∀ c ∈ l₁, Q.headExtBags c ∩ Q.freeVars ⊆ ct₁.toGJT.rootVars) →
        (∀ c ∈ l₂, Q.headExtBags c ∩ Q.freeVars ⊆ ct₂.toGJT.rootVars) →
        (∀ c₁ ∈ l₁, ∀ c₂ ∈ l₂, (Q.headExtBags c₁ ∩ Q.freeVars) ∩
          (Q.headExtBags c₂ ∩ Q.freeVars) ⊆ V) →
        V ⊆ Q.freeVars →
        (ConnexTree.binary V ct₁ ct₂).IsValid := by
      intro V ct₁ ct₂ l₁ l₂ hv1 hv2 hgd hl1 hl2 hdisj ha1 ha2 hs1 hs2 hinter hVf
      refine ⟨⟨hgd, hv1.1, hv2.1⟩, ?_, ?_, ?_, hv1.2, hv2.2⟩
      · intro w hw
        rcases (ha1 w).mp (Finset.mem_inter.mp hw).2 with ⟨c, hc, v, hv, hwv⟩
        have hwf : w ∈ Q.freeVars := hVf (Finset.mem_inter.mp hw).1
        have hwc : w ∈ Q.headExtBags c :=
          hsep.1 c (hl1 c hc) v hv w (by simpa [CQ.headExtBags_eq, h] using hwf) hwv
        exact hs1 c hc (Finset.mem_inter.mpr ⟨hwc, hwf⟩)
      · intro w hw
        rcases (ha2 w).mp (Finset.mem_inter.mp hw).2 with ⟨c, hc, v, hv, hwv⟩
        have hwf : w ∈ Q.freeVars := hVf (Finset.mem_inter.mp hw).1
        have hwc : w ∈ Q.headExtBags c :=
          hsep.1 c (hl2 c hc) v hv w (by simpa [CQ.headExtBags_eq, h] using hwf) hwv
        exact hs2 c hc (Finset.mem_inter.mpr ⟨hwc, hwf⟩)
      · intro w hw
        rcases (ha1 w).mp (Finset.mem_inter.mp hw).1 with ⟨c₁, hc₁, v₁, hv₁, hw₁⟩
        rcases (ha2 w).mp (Finset.mem_inter.mp hw).2 with ⟨c₂, hc₂, v₂, hv₂, hw₂⟩
        have hwf : w ∈ Q.freeVars := by
          have hbh := hsep.2 c₁ (hl1 c₁ hc₁) c₂ (hl2 c₂ hc₂) (hdisj c₁ hc₁ c₂ hc₂)
            v₁ hv₁ v₂ hv₂ w hw₁ hw₂
          simpa [CQ.headExtBags_eq, h] using hbh
        have hwc1 := hsep.1 c₁ (hl1 c₁ hc₁) v₁ hv₁ w (by simpa [CQ.headExtBags_eq, h] using hwf) hw₁
        have hwc2 := hsep.1 c₂ (hl2 c₂ hc₂) v₂ hv₂ w (by simpa [CQ.headExtBags_eq, h] using hwf) hw₂
        exact hinter c₁ hc₁ c₂ hc₂ (Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hwc1, hwf⟩, Finset.mem_inter.mpr ⟨hwc2, hwf⟩⟩)
    -- Every `w ∈ Q.freeVars` lies in `Q.headExtBags c ∩ Q.freeVars` for some `c ∈ cs`.
    have hfv_cov : ∀ w ∈ Q.freeVars, ∃ c ∈ cs, w ∈ Q.headExtBags c ∩ Q.freeVars := by
      intro w hw
      have hwb : w ∈ atomsVars Q.atoms := by
        have hwf : w ∈ Finset.univ.image Q.headVars := hw
        rw [Q.headVars_eq_free] at hwf
        exact (Finset.mem_sdiff.mp hwf).1
      rcases mem_atomsVars_iff.mp hwb with ⟨a, ha, hwa⟩
      rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
      let vk : Fin (Q.atoms.length + 1) := Fin.castSucc ⟨k, hk⟩
      have hvk_ne : vk ≠ h := Fin.castSucc_ne_last _
      have hvk_all : vk ∈ treeDescendants hjt'.1 h h := by
        simp [treeDescendants_eq, SimpleGraph.Walk.start_mem_support]
      rcases (mem_treeDescendants_iff hjt'.1 h h vk).mp hvk_all with heq | ⟨c, hc, hvkc⟩
      · exact absurd heq hvk_ne
      · have hbag_vk : Q.headExtBags vk = (Q.atoms[k]).vars := by
          change Fin.snoc _ _ (Fin.castSucc ⟨k, hk⟩) = _; rw [Fin.snoc_castSucc]; rfl
        have hwc := hsep.1 c hc vk hvkc w (by simpa [CQ.headExtBags_eq, h] using hw) (hbag_vk ▸ hwa)
        exact ⟨c, Finset.mem_toList.mpr hc, Finset.mem_inter.mpr ⟨hwc, hw⟩⟩
    -- Now case split on `Q.freeVars.card ≤ 2`!
    have hfv_card : Q.freeVars.card ≤ 2 := by
      calc (Finset.univ.image Q.headVars).card ≤ (Finset.univ : Finset (Fin (arity Q.head))).card :=
            Finset.card_image_le
        _ = arity Q.head := by simp
        _ ≤ 2 := hbin.1
    -- Helper to partition `cs` by `Q.headExtBags c ∩ Q.freeVars`.
    let pOf : Fin (Q.atoms.length + 1) → Finset Var := fun c => Q.headExtBags c ∩ Q.freeVars
    have hcase01 : Q.freeVars = ∅ ∨ (∃ x, Q.freeVars = {x}) ∨
        (∃ x y, x ≠ y ∧ Q.freeVars = {x, y}) := by
      rcases Nat.le_iff_lt_or_eq.mp hfv_card with hlt | heq2
      · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
        · left; exact Finset.card_eq_zero.mp (by omega)
        · right; left; exact Finset.card_eq_one.mp heq1
      · right; right; exact Finset.card_eq_two.mp heq2
    rcases hcase01 with h0 | ⟨x, hx⟩ | ⟨x, y, hxy, hxy_eq⟩
    · -- Case 0: `Q.freeVars = ∅`. Every `pOf c = ∅`.
      rcases hbucket ∅ cs hcs_ne hcs_nd (fun c hc => ⟨Finset.mem_toList.mp hc, by simp [h0]⟩)
        with ⟨ct, hval, _, hcon, _, hperm⟩
      exact ⟨ct, hval, hperm.trans hcs_atoms, hcon.trans h0.symm⟩
    · -- Case 1: `Q.freeVars = {x}`. Split into `l_x` (`pOf c = {x}`) and `l_0` (`pOf c = ∅`).
      let lx := cs.filter fun c => pOf c = {x}
      let l0 := cs.filter fun c => pOf c ≠ {x}
      have hlx_ne : lx ≠ [] := by
        rcases hfv_cov x (by simp [hx]) with ⟨c, hc, hxc⟩
        have hpc : pOf c = {x} := by
          apply Finset.Subset.antisymm
          · exact Finset.inter_subset_right.trans (by rw [hx])
          · exact Finset.singleton_subset_iff.mpr hxc
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true hpc⟩)
      have hl0_eq : ∀ c ∈ l0, pOf c = ∅ := by
        intro c hc
        have hne : pOf c ≠ {x} := of_decide_eq_false (by simpa [l0] using (List.mem_filter.mp hc).2)
        have hsub : pOf c ⊆ {x} := Finset.inter_subset_right.trans (by rw [hx])
        rcases Finset.subset_singleton_iff.mp hsub with h | h
        · exact h
        · exact absurd h hne
      have hperm_cs : (lx ++ l0).Perm cs := by
        refine (List.perm_ext_iff_of_nodup ?_ hcs_nd).mpr fun c => ?_
        · rw [List.nodup_append]
          refine ⟨hcs_nd.filter _, hcs_nd.filter _, fun a ha b hb heq => by
            subst heq
            have h1 : pOf a = {x} := of_decide_eq_true (List.mem_filter.mp ha).2
            have h2 : pOf a ≠ {x} := of_decide_eq_true (List.mem_filter.mp hb).2
            exact h2 h1⟩
        · simp only [List.mem_append, lx, l0, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hc; by_cases hpx : pOf c = {x}
            · exact Or.inl ⟨hc, hpx⟩
            · exact Or.inr ⟨hc, hpx⟩
      rcases hbucket {x} lx hlx_ne (hcs_nd.filter _) (fun c hc =>
        ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
          of_decide_eq_true (List.mem_filter.mp hc).2⟩) with ⟨ctx, hvx, hrx, hcx, hax, hpx⟩
      by_cases hl0 : l0 = []
      · have hp_all : lx.Perm cs := by simpa [hl0] using hperm_cs
        exact ⟨ctx, hvx, (hpx.trans (hp_all.flatMap (fun _ _ => .refl _))).trans hcs_atoms,
          hcx.trans hx.symm⟩
      · rcases hbucket ∅ l0 hl0 (hcs_nd.filter _) (fun c hc =>
          ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1, hl0_eq c hc⟩)
          with ⟨ct0, hv0, hr0, hc0, ha0, hp0⟩
        have hval := hcombine ∅ ctx ct0 lx l0 hvx hv0 (Or.inl (Finset.empty_subset _))
          (fun c hc => Finset.mem_toList.mp (List.mem_filter.mp hc).1)
          (fun c hc => Finset.mem_toList.mp (List.mem_filter.mp hc).1)
          (fun c₁ hc₁ c₂ hc₂ heq => by
            subst heq
            have h1 : pOf c₁ = {x} := of_decide_eq_true (List.mem_filter.mp hc₁).2
            have h2 : pOf c₁ = ∅ := hl0_eq c₁ hc₂
            rw [h1] at h2; exact Finset.singleton_ne_empty x h2)
          hax ha0
          (fun c hc => by
            have h1 : Q.headExtBags c ∩ Q.freeVars = {x} :=
              of_decide_eq_true (List.mem_filter.mp hc).2
            rw [hrx, h1])
          (fun c hc => by
            have h1 : Q.headExtBags c ∩ Q.freeVars = ∅ := hl0_eq c hc
            rw [hr0, h1])
          (fun c₁ _ c₂ hc₂ => by
            have h1 : Q.headExtBags c₂ ∩ Q.freeVars = ∅ := hl0_eq c₂ hc₂
            rw [h1]; simp)
          (Finset.empty_subset _)
        refine ⟨.binary ∅ ctx ct0, hval, ?_, ?_⟩
        · have hpa : (ctx.toGJT.atoms ++ ct0.toGJT.atoms).Perm
              ((lx ++ l0).flatMap fun c =>
                (treeDescendants hjt'.1 h c).toList.filterMap fun v =>
                  if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) := by
            rw [List.flatMap_append]; exact hpx.append hp0
          exact (hpa.trans (hperm_cs.flatMap (fun _ _ => .refl _))).trans hcs_atoms
        · simp [hcx, hc0, hx]
    · -- Case 2: `Q.freeVars = {x, y}` with `x ≠ y`. Partition `cs` into 4 buckets!
      let lxy := cs.filter fun c => pOf c = {x, y}
      let lx := cs.filter fun c => pOf c = {x}
      let ly := cs.filter fun c => pOf c = {y}
      let l0 := cs.filter fun c => pOf c = ∅
      have hpart_class : ∀ c ∈ cs, pOf c = {x, y} ∨ pOf c = {x} ∨ pOf c = {y} ∨ pOf c = ∅ := by
        intro c _
        have hsub : pOf c ⊆ {x, y} := Finset.inter_subset_right.trans (by rw [hxy_eq])
        by_cases hx' : x ∈ pOf c <;> by_cases hy' : y ∈ pOf c
        · left; ext w; constructor
          · intro hw; exact hsub hw
          · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
        · right; left; ext w; constructor
          · intro hw
            have := hsub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · simp
            · exact absurd hw hy'
          · intro hw; simp only [Finset.mem_singleton] at hw; subst hw; exact hx'
        · right; right; left; ext w; constructor
          · intro hw
            have := hsub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact absurd hw hx'
            · simp
          · intro hw; simp only [Finset.mem_singleton] at hw; subst hw; exact hy'
        · right; right; right; ext w; simp only [Finset.notMem_empty, iff_false]
          intro hw
          have := hsub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
      have hdisj_sets : ({x, y} : Finset Var) ≠ {x} ∧ ({x, y} : Finset Var) ≠ {y} ∧
          ({x, y} : Finset Var) ≠ ∅ ∧ ({x} : Finset Var) ≠ {y} ∧
          ({x} : Finset Var) ≠ ∅ ∧ ({y} : Finset Var) ≠ ∅ := by
        refine ⟨?_, ?_, ?_, ?_, Finset.singleton_ne_empty x, Finset.singleton_ne_empty y⟩
        · intro h; have : y ∈ ({x} : Finset Var) := h ▸ by simp
          simp only [Finset.mem_singleton] at this; exact hxy this.symm
        · intro h; have : x ∈ ({y} : Finset Var) := h ▸ by simp
          simp only [Finset.mem_singleton] at this; exact hxy this
        · intro h; have : x ∈ (∅ : Finset Var) := h ▸ by simp
          simp at this
        · intro h; have : x ∈ ({y} : Finset Var) := h ▸ by simp
          simp only [Finset.mem_singleton] at this; exact hxy this
      have hperm4 : (lxy ++ lx ++ ly ++ l0).Perm cs := by
        refine (List.perm_ext_iff_of_nodup ?_ hcs_nd).mpr fun c => ?_
        · have hd : ∀ (A B : Finset Var), A ≠ B →
              ∀ a ∈ cs.filter (fun c => pOf c = A), ∀ b ∈ cs.filter (fun c => pOf c = B),
                a ≠ b := by
            intro A B hAB a ha b hb heq; subst heq
            have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
            have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
            exact hAB (h1.symm.trans h2)
          rw [List.nodup_append, List.nodup_append, List.nodup_append]
          refine ⟨⟨⟨hcs_nd.filter _, hcs_nd.filter _, hd _ _ hdisj_sets.1⟩,
            hcs_nd.filter _, fun a ha b hb => by
              rcases List.mem_append.mp ha with h1 | h2
              · exact hd _ _ hdisj_sets.2.1 a h1 b hb
              · exact hd _ _ hdisj_sets.2.2.2.1 a h2 b hb⟩, hcs_nd.filter _, fun a ha b hb => by
              rcases List.mem_append.mp ha with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact hd _ _ hdisj_sets.2.2.1 a h1 b hb
                · exact hd _ _ hdisj_sets.2.2.2.2.1 a h2 b hb
              · exact hd _ _ hdisj_sets.2.2.2.2.2 a h3 b hb⟩
        · simp only [List.mem_append, lxy, lx, ly, l0, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro hc
            rcases hpart_class c hc with h1 | h2 | h3 | h4
            · exact Or.inl (Or.inl (Or.inl ⟨hc, h1⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hc, h2⟩))
            · exact Or.inl (Or.inr ⟨hc, h3⟩)
            · exact Or.inr ⟨hc, h4⟩
      -- Fold an optional extra bucket `ct₂` (`rootVars = S₂ ⊆ V`) onto `ct₁` (`rootVars = V`).
      have hfold_opt : ∀ (V S₂ : Finset Var) (ct₁ : ConnexTree arity C)
          (l₁ l₂ : List (Fin (Q.atoms.length + 1))),
          ct₁.IsValid → ct₁.toGJT.rootVars = V → V ⊆ Q.freeVars → S₂ ⊆ V →
          (∀ c ∈ l₁, c ∈ treeChildren hjt'.1 h h ∧ pOf c ⊆ V) →
          (∀ c ∈ l₂, c ∈ treeChildren hjt'.1 h h ∧ pOf c = S₂) →
          l₂.Nodup → (∀ c₁ ∈ l₁, ∀ c₂ ∈ l₂, c₁ ≠ c₂) →
          (∀ w, w ∈ ct₁.toGJT.allVars ↔ ∃ c ∈ l₁, ∃ v ∈ treeDescendants hjt'.1 h c,
            w ∈ Q.headExtBags v) →
          ct₁.toGJT.atoms.Perm (l₁.flatMap fun c =>
            (treeDescendants hjt'.1 h c).toList.filterMap fun v =>
              if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) →
          ∃ ct' : ConnexTree arity C,
            ct'.IsValid ∧ ct'.toGJT.rootVars = V ∧ ct'.connexVars = ct₁.connexVars ∧
            (∀ w, w ∈ ct'.toGJT.allVars ↔ ∃ c ∈ l₁ ++ l₂, ∃ v ∈ treeDescendants hjt'.1 h c,
              w ∈ Q.headExtBags v) ∧
            ct'.toGJT.atoms.Perm ((l₁ ++ l₂).flatMap fun c =>
              (treeDescendants hjt'.1 h c).toList.filterMap fun v =>
                if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) := by
        intro V S₂ ct₁ l₁ l₂ hv1 hr1 hVf hS2V hl1 hl2 hnd2 hdisj ha1 hp1
        by_cases hl2_nil : l₂ = []
        · subst hl2_nil
          exact ⟨ct₁, hv1, hr1, rfl, by simpa using ha1, by simpa using hp1⟩
        · rcases hbucket S₂ l₂ hl2_nil hnd2 hl2 with ⟨ct₂, hv2, hr2, hc2, ha2, hp2⟩
          have hv' := hcombine V ct₁ ct₂ l₁ l₂ hv1 hv2 (Or.inl (by rw [hr1]))
            (fun c hc => (hl1 c hc).1) (fun c hc => (hl2 c hc).1) hdisj ha1 ha2
            (fun c hc => by rw [hr1]; exact (hl1 c hc).2)
            (fun c hc => by
              have h2 : Q.headExtBags c ∩ Q.freeVars = S₂ := (hl2 c hc).2
              rw [hr2, h2])
            (fun c₁ _ c₂ hc₂ => Finset.inter_subset_right.trans (by
              have h2 : Q.headExtBags c₂ ∩ Q.freeVars = S₂ := (hl2 c₂ hc₂).2
              rw [h2]; exact hS2V))
            hVf
          refine ⟨.binary V ct₁ ct₂, hv', rfl, ?_, fun w => ?_, ?_⟩
          · simp only [
            ConnexTree.connexVars_binary, hc2]
            have hVsub : V ⊆ ct₁.connexVars := hr1 ▸ ct₁.rootVars_subset_connexVars
            rw [Finset.union_eq_right.mpr hVsub, Finset.union_eq_left.mpr (hS2V.trans hVsub)]
          · simp only [ConnexTree.toGJT_binary, GJTTree.allVars_binary, Finset.mem_union,
            ha1, ha2, List.mem_append]
            constructor
            · rintro ((hwV | ⟨c, hc, v, hv, hwv⟩) | ⟨c, hc, v, hv, hwv⟩)
              · rcases (ha1 w).mp (ct₁.toGJT.rootVars_subset_allVars (hr1.symm ▸ hwV))
                  with ⟨c, hc, v, hv, hwv⟩
                exact ⟨c, Or.inl hc, v, hv, hwv⟩
              · exact ⟨c, Or.inl hc, v, hv, hwv⟩
              · exact ⟨c, Or.inr hc, v, hv, hwv⟩
            · rintro ⟨c, hc1 | hc2, v, hv, hwv⟩
              · exact Or.inl (Or.inr ⟨c, hc1, v, hv, hwv⟩)
              · exact Or.inr ⟨c, hc2, v, hv, hwv⟩
          · rw [List.flatMap_append]; exact hp1.append hp2
      -- Now split on whether `lxy` is empty or nonempty!
      by_cases hlxy : lxy ≠ []
      · rcases hbucket {x, y} lxy hlxy (hcs_nd.filter _) (fun c hc =>
          ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
            of_decide_eq_true (List.mem_filter.mp hc).2⟩) with ⟨ct1, hv1, hr1, hc1, ha1, hp1⟩
        rcases hfold_opt {x, y} {x} ct1 lxy lx hv1 hr1 (by rw [hxy_eq])
          (by simp)
          (fun c hc => ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
            by rw [of_decide_eq_true (List.mem_filter.mp hc).2]⟩)
          (fun c hc => ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
            of_decide_eq_true (List.mem_filter.mp hc).2⟩)
          (hcs_nd.filter _)
          (fun c₁ hc₁ c₂ hc₂ heq => by
            subst heq
            exact hdisj_sets.1 ((of_decide_eq_true (List.mem_filter.mp hc₁).2).symm.trans
              (of_decide_eq_true (List.mem_filter.mp hc₂).2)))
          ha1 hp1 with ⟨ct2, hv2, hr2, hc2, ha2, hp2⟩
        rcases hfold_opt {x, y} {y} ct2 (lxy ++ lx) ly hv2 hr2 (by rw [hxy_eq])
          (by simp)
          (fun c hc => by
            rcases List.mem_append.mp hc with h1 | h2
            · exact ⟨Finset.mem_toList.mp (List.mem_filter.mp h1).1,
                by rw [of_decide_eq_true (List.mem_filter.mp h1).2]⟩
            · exact ⟨Finset.mem_toList.mp (List.mem_filter.mp h2).1,
                by rw [of_decide_eq_true (List.mem_filter.mp h2).2]; simp⟩)
          (fun c hc => ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
            of_decide_eq_true (List.mem_filter.mp hc).2⟩)
          (hcs_nd.filter _)
          (fun c₁ hc₁ c₂ hc₂ heq => by
            subst heq
            rcases List.mem_append.mp hc₁ with h1 | h2
            · exact hdisj_sets.2.1 ((of_decide_eq_true (List.mem_filter.mp h1).2).symm.trans
                (of_decide_eq_true (List.mem_filter.mp hc₂).2))
            · exact hdisj_sets.2.2.2.1 ((of_decide_eq_true (List.mem_filter.mp h2).2).symm.trans
                (of_decide_eq_true (List.mem_filter.mp hc₂).2)))
          ha2 hp2 with ⟨ct3, hv3, hr3, hc3, ha3, hp3⟩
        rcases hfold_opt {x, y} ∅ ct3 (lxy ++ lx ++ ly) l0 hv3 hr3 (by rw [hxy_eq])
          (Finset.empty_subset _)
          (fun c hc => by
            rcases List.mem_append.mp hc with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact ⟨Finset.mem_toList.mp (List.mem_filter.mp h1).1,
                  by rw [of_decide_eq_true (List.mem_filter.mp h1).2]⟩
              · exact ⟨Finset.mem_toList.mp (List.mem_filter.mp h2).1,
                  by rw [of_decide_eq_true (List.mem_filter.mp h2).2]; simp⟩
            · exact ⟨Finset.mem_toList.mp (List.mem_filter.mp h3).1,
                by rw [of_decide_eq_true (List.mem_filter.mp h3).2]; simp⟩)
          (fun c hc => ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
            of_decide_eq_true (List.mem_filter.mp hc).2⟩)
          (hcs_nd.filter _)
          (fun c₁ hc₁ c₂ hc₂ heq => by
            subst heq
            rcases List.mem_append.mp hc₁ with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact hdisj_sets.2.2.1 ((of_decide_eq_true (List.mem_filter.mp h1).2).symm.trans
                  (of_decide_eq_true (List.mem_filter.mp hc₂).2))
              · exact hdisj_sets.2.2.2.2.1 ((of_decide_eq_true (List.mem_filter.mp h2).2).symm.trans
                  (of_decide_eq_true (List.mem_filter.mp hc₂).2))
            · exact hdisj_sets.2.2.2.2.2 ((of_decide_eq_true (List.mem_filter.mp h3).2).symm.trans
                (of_decide_eq_true (List.mem_filter.mp hc₂).2)))
          ha3 hp3 with ⟨ct4, hv4, _, hc4, _, hp4⟩
        exact ⟨ct4, hv4, (hp4.trans (hperm4.flatMap (fun _ _ => .refl _))).trans hcs_atoms,
          by rw [hc4, hc3, hc2, hc1, hxy_eq]⟩
      · -- `lxy = []`: both `lx` and `ly` MUST be nonempty!
        push Not at hlxy
        have hlx_ne : lx ≠ [] := by
          rcases hfv_cov x (by simp [hxy_eq]) with ⟨c, hc, hxc⟩
          rcases hpart_class c hc with h1 | h2 | h3 | h4
          · have hmem : c ∈ lxy := List.mem_filter.mpr ⟨hc, decide_eq_true h1⟩
            rw [hlxy] at hmem; simp at hmem
          · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true h2⟩)
          · have h3' : Q.headExtBags c ∩ Q.freeVars = {y} := h3
            rw [h3'] at hxc; simp only [Finset.mem_singleton] at hxc; exact absurd hxc hxy
          · have h4' : Q.headExtBags c ∩ Q.freeVars = ∅ := h4
            rw [h4'] at hxc; simp at hxc
        have hly_ne : ly ≠ [] := by
          rcases hfv_cov y (by simp [hxy_eq]) with ⟨c, hc, hyc⟩
          rcases hpart_class c hc with h1 | h2 | h3 | h4
          · have hmem : c ∈ lxy := List.mem_filter.mpr ⟨hc, decide_eq_true h1⟩
            rw [hlxy] at hmem; simp at hmem
          · have h2' : Q.headExtBags c ∩ Q.freeVars = {x} := h2
            rw [h2'] at hyc; simp only [Finset.mem_singleton] at hyc; exact absurd hyc.symm hxy
          · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true h3⟩)
          · have h4' : Q.headExtBags c ∩ Q.freeVars = ∅ := h4
            rw [h4'] at hyc; simp at hyc
        rcases hbucket {x} lx hlx_ne (hcs_nd.filter _) (fun c hc =>
          ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
            of_decide_eq_true (List.mem_filter.mp hc).2⟩) with ⟨ctx, hvx, hrx, hcx, hax, hpx⟩
        rcases hbucket {y} ly hly_ne (hcs_nd.filter _) (fun c hc =>
          ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
            of_decide_eq_true (List.mem_filter.mp hc).2⟩) with ⟨cty, hvy, hry, hcy, hay, hpy⟩
        have hvxy := hcombine ∅ ctx cty lx ly hvx hvy (Or.inl (Finset.empty_subset _))
          (fun c hc => Finset.mem_toList.mp (List.mem_filter.mp hc).1)
          (fun c hc => Finset.mem_toList.mp (List.mem_filter.mp hc).1)
          (fun c₁ hc₁ c₂ hc₂ heq => by
            subst heq
            exact hdisj_sets.2.2.2.1 ((of_decide_eq_true (List.mem_filter.mp hc₁).2).symm.trans
              (of_decide_eq_true (List.mem_filter.mp hc₂).2)))
          hax hay
          (fun c hc => by
            have h1 : Q.headExtBags c ∩ Q.freeVars = {x} :=
              of_decide_eq_true (List.mem_filter.mp hc).2
            rw [hrx, h1])
          (fun c hc => by
            have h1 : Q.headExtBags c ∩ Q.freeVars = {y} :=
              of_decide_eq_true (List.mem_filter.mp hc).2
            rw [hry, h1])
          (fun c₁ hc₁ c₂ hc₂ => by
            have h1 : Q.headExtBags c₁ ∩ Q.freeVars = {x} :=
              of_decide_eq_true (List.mem_filter.mp hc₁).2
            have h2 : Q.headExtBags c₂ ∩ Q.freeVars = {y} :=
              of_decide_eq_true (List.mem_filter.mp hc₂).2
            rw [h1, h2]
            intro w hw; simp only [Finset.mem_inter, Finset.mem_singleton] at hw
            exact absurd (hw.1.symm.trans hw.2) hxy)
          (Finset.empty_subset _)
        let ctxy : ConnexTree arity C := .binary ∅ ctx cty
        have haxy : ∀ w, w ∈ ctxy.toGJT.allVars ↔
            ∃ c ∈ lx ++ ly, ∃ v ∈ treeDescendants hjt'.1 h c, w ∈ Q.headExtBags v := by
          intro w
          simp only [ctxy, ConnexTree.toGJT_binary,
            GJTTree.allVars_binary, Finset.empty_union, Finset.mem_union, hax, hay, List.mem_append]
          exact ⟨fun h1 => h1.elim (fun ⟨c, hc, v, hv, hw⟩ => ⟨c, Or.inl hc, v, hv, hw⟩)
              (fun ⟨c, hc, v, hv, hw⟩ => ⟨c, Or.inr hc, v, hv, hw⟩),
            fun ⟨c, hc, v, hv, hw⟩ => hc.elim (fun h1 => Or.inl ⟨c, h1, v, hv, hw⟩)
              (fun h2 => Or.inr ⟨c, h2, v, hv, hw⟩)⟩
        have hcxy : ctxy.connexVars = {x, y} := by
          simp [ctxy, hcx, hcy]
        have hpxy : ctxy.toGJT.atoms.Perm ((lx ++ ly).flatMap fun c =>
            (treeDescendants hjt'.1 h c).toList.filterMap fun v =>
              if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) := by
          rw [List.flatMap_append]; exact hpx.append hpy
        by_cases hl0_nil : l0 = []
        · have hp_all : (lx ++ ly).Perm cs := by simpa [hlxy, hl0_nil] using hperm4
          exact ⟨ctxy, hvxy, (hpxy.trans (hp_all.flatMap (fun _ _ => .refl _))).trans hcs_atoms,
            hcxy.trans hxy_eq.symm⟩
        · rcases hbucket ∅ l0 hl0_nil (hcs_nd.filter _) (fun c hc =>
            ⟨Finset.mem_toList.mp (List.mem_filter.mp hc).1,
              of_decide_eq_true (List.mem_filter.mp hc).2⟩) with ⟨ct0, hv0, hr0, hc0, ha0, hp0⟩
          have hvall' : (ConnexTree.binary ∅ ctxy ct0).IsValid := by
            refine ⟨⟨Or.inl (Finset.empty_subset _), hvxy.1, hv0.1⟩,
              by simp, by simp, ?_, hvxy.2, hv0.2⟩
            intro w hw
            rcases (haxy w).mp (Finset.mem_inter.mp hw).1 with ⟨c₁, hc₁, v₁, hv₁, hw₁⟩
            rcases (ha0 w).mp (Finset.mem_inter.mp hw).2 with ⟨c₂, hc₂, v₂, hv₂, hw₂⟩
            have hc1_mem : c₁ ∈ treeChildren hjt'.1 h h := by
              rcases List.mem_append.mp hc₁ with h1 | h2
              · exact Finset.mem_toList.mp (List.mem_filter.mp h1).1
              · exact Finset.mem_toList.mp (List.mem_filter.mp h2).1
            have hc2_mem : c₂ ∈ treeChildren hjt'.1 h h :=
              Finset.mem_toList.mp (List.mem_filter.mp hc₂).1
            have hne12 : c₁ ≠ c₂ := by
              intro heq; subst heq
              rcases List.mem_append.mp hc₁ with h1 | h2
              · exact hdisj_sets.2.2.2.2.1 ((of_decide_eq_true (List.mem_filter.mp h1).2).symm.trans
                  (of_decide_eq_true (List.mem_filter.mp hc₂).2))
              · exact hdisj_sets.2.2.2.2.2 ((of_decide_eq_true (List.mem_filter.mp h2).2).symm.trans
                  (of_decide_eq_true (List.mem_filter.mp hc₂).2))
            have hwf : w ∈ Q.freeVars := by
              have hbh := hsep.2 c₁ hc1_mem c₂ hc2_mem hne12 v₁ hv₁ v₂ hv₂ w hw₁ hw₂
              simpa [CQ.headExtBags_eq, h] using hbh
            have hwc2 := hsep.1 c₂ hc2_mem v₂ hv₂ w (by simpa [CQ.headExtBags_eq, h] using hwf) hw₂
            have hmem0 : w ∈ pOf c₂ := Finset.mem_inter.mpr ⟨hwc2, hwf⟩
            rw [of_decide_eq_true (List.mem_filter.mp hc₂).2] at hmem0
            exact hmem0
          have hp_all : ((lx ++ ly) ++ l0).Perm cs := by simpa [hlxy] using hperm4
          refine ⟨.binary ∅ ctxy ct0, hvall', ?_, by simp [hcxy, hc0, hxy_eq]⟩
          have hpa : (ctxy.toGJT.atoms ++ ct0.toGJT.atoms).Perm
              (((lx ++ ly) ++ l0).flatMap fun c =>
                (treeDescendants hjt'.1 h c).toList.filterMap fun v =>
                  if hv : v.val < Q.atoms.length then some Q.atoms[v.val] else none) := by
            rw [List.flatMap_append]; exact hpxy.append hp0
          exact (hpa.trans (hp_all.flatMap (fun _ _ => .refl _))).trans hcs_atoms
  · -- `(←)`: Syntactic QP → `Q.IsFreeConnex`!
    rintro ⟨ct, hval, hperm, hcon⟩
    rcases perm_to_finEquiv hperm with ⟨e, he⟩
    -- 1. `Q.IsAcyclic` via `gjt_to_joinTree` transported along `e`.
    rcases gjt_to_joinTree ct.toGJT hval with ⟨T, _, hjt, _⟩
    have hbags₁ : (fun i : Fin ct.toGJT.atoms.length => (ct.toGJT.atoms[i]).vars) ∘ e.symm =
        fun i : Fin Q.atoms.length => (Q.atoms[i]).vars := by
      funext i; dsimp only [Function.comp_apply]
      have := he (e.symm i); simp only [Equiv.apply_symm_apply] at this; rw [this]
    have hacyc : Q.IsAcyclic := by
      refine ⟨T.map e.toEmbedding, ?_⟩
      rw [← isJoinTreeOn_iff_cq, ← hbags₁]; exact (isJoinTreeOn_iff_cq.mpr hjt).mapEquiv e
    -- 2. `Q.headExtBags` join tree via `connexTree_to_headJoinTree` transported along `e`.
    rcases connexTree_to_headJoinTree ct hval with ⟨T', hjt'⟩
    let eH : Option (Fin ct.toGJT.atoms.length) ≃ Fin (Q.atoms.length + 1) :=
      (Equiv.optionCongr e).trans
        { toFun := fun | none => Fin.last Q.atoms.length | some i => i.castSucc
          invFun := fun i =>
            if h : i.val < Q.atoms.length then some ⟨i.val, h⟩ else none
          left_inv := fun x => by
            cases x with
            | none => simp
            | some i => simp [i.isLt]
          right_inv := fun i => by
            dsimp only; split_ifs with h
            · exact Fin.ext rfl
            · apply Fin.ext; have := i.isLt; simp; omega }
    have hbags₂ : Option.elim' ct.connexVars (fun i => (ct.toGJT.atoms[i]).vars) ∘ eH.symm =
        Q.headExtBags := by
      funext i
      dsimp only [Function.comp_apply, eH, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
      split_ifs with hlt
      · dsimp only [Equiv.optionCongr, Equiv.coe_fn_symm_mk]
        simp only [Option.map_some, Option.elim'_some]
        let j : Fin Q.atoms.length := ⟨i.val, hlt⟩
        have hi_eq : i = Fin.castSucc j := Fin.ext rfl
        have hbag : Q.headExtBags i = (Q.atoms[j]).vars := by
          rw [hi_eq, CQ.headExtBags_eq, Fin.snoc_castSucc]
        rw [hbag]
        have := he (e.symm j); simp only [Equiv.apply_symm_apply] at this; rw [this]
      · dsimp only [Equiv.optionCongr, Equiv.coe_fn_symm_mk]
        simp only [Option.map_none, Option.elim'_none]
        have hi_eq : i = Fin.last Q.atoms.length := by
          apply Fin.ext; have := i.isLt; simp; omega
        rw [hi_eq, CQ.headExtBags_eq, Fin.snoc_last, hcon]
    refine ⟨hacyc, T'.map eH.toEmbedding, ?_⟩
    rw [← isJoinTreeOn_iff_cq, ← hbags₂]; exact hjt'.mapEquiv eH

end FreeConnexIffQP

section Counterexamples

/-- Concrete relation symbols for the counterexamples (`H, R, S` all binary). -/
public inductive CexRel where | H | R | S deriving DecidableEq

/-- Arity map for `CexRel` (all binary). -/
public abbrev cexArity : CexRel → ℕ := fun _ => 2

/-- Vocabulary for the semantic-QP vs free-connex counterexample. -/
@[expose] public def cexVoc : Vocab cexArity Unit where
  rels := {.R, .S}
  consts := {.one, .sym ()}
  one_mem := by simp

/-- **Counterexample to Literal Semantic `prop:free-connex-iff-query-plan`**:
The binary CQ `Q : H(x,y) ← ∃ z. R(x,z) ∧ S(z,y) ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1` is NOT free-connex
(the bags `{x,z}, {z,y}, {x,y}` form a 3-cycle in `Q.headExtBags`), yet admits a valid guarded
semantic query plan over every commutative semiring `K` (via `R(x,x) ∧ S(y,y) ∧ x ≤ 1 ∧ y ≤ 1`). -/
public theorem semantic_qp_non_free_connex_counterexample :
    ∃ (Q : CQ cexArity Unit cexVoc), Q.IsBinary ∧ ¬ Q.IsFreeConnex ∧ Q.HasSemanticQP := by
  let x : Var := 0; let y : Var := 1; let z : Var := 2
  let aR : CQAtom cexArity Unit := .rel .R ![x, z]
  let aS : CQAtom cexArity Unit := .rel .S ![z, y]
  let ax : CQAtom cexArity Unit := .le x .one
  let ay : CQAtom cexArity Unit := .le y .one
  let az : CQAtom cexArity Unit := .le z .one
  let Q : CQ cexArity Unit cexVoc := {
    head := .H
    head_not_mem := by simp [cexVoc]
    headVars := ![x, y]
    boundVars := [z]
    atoms := [aR, aS, ax, ay, az]
    atoms_nonempty := by simp
    atoms_overVoc := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        simp [aR, aS, ax, ay, az, CQAtom.OverVoc_eq, cexVoc]
    headVars_eq_free := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        List.foldr_cons, List.foldr_nil, Finset.mem_union, Finset.notMem_empty,
        aR, aS, ax, ay, az, CQAtom.vars_eq, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> simp [x, y, z]
      · rintro ⟨(rfl | rfl) | (rfl | rfl) | rfl | rfl | rfl, hne⟩ <;> simp [x, y, z] at hne ⊢ }
  have hbin : Q.IsBinary := by
    refine ⟨le_rfl, fun a ha => ?_⟩
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [aR, aS, ax, ay, az, CQAtom.IsBinary_eq, cexArity]
  have hnot_fc : ¬ Q.IsFreeConnex := by
    rintro ⟨_, T, hjt⟩
    have hjtOn : IsJoinTreeOn Q.headExtBags T := hjt
    let iR : Fin (Q.atoms.length + 1) := Fin.castSucc ⟨0, by decide⟩
    let iS : Fin (Q.atoms.length + 1) := Fin.castSucc ⟨1, by decide⟩
    let iH : Fin (Q.atoms.length + 1) := Fin.last Q.atoms.length
    have hbagR : x ∈ Q.headExtBags iR ∧ z ∈ Q.headExtBags iR := by
      simp only [iR, CQ.headExtBags_eq, Fin.snoc_castSucc]
      simp [Q, aR, CQAtom.vars_eq, x, z, Fin.exists_fin_two]
    have hbagS : z ∈ Q.headExtBags iS ∧ y ∈ Q.headExtBags iS := by
      simp only [iS, CQ.headExtBags_eq, Fin.snoc_castSucc]
      simp [Q, aS, CQAtom.vars_eq, z, y, Fin.exists_fin_two]
    have hbagH : x ∈ Q.headExtBags iH ∧ y ∈ Q.headExtBags iH := by
      simp only [iH, CQ.headExtBags_eq, Fin.snoc_last]
      simp [Q, CQ.freeVars_eq, x, y, Fin.exists_fin_two]
    rcases tree_median hjt.1 iR iS iH with ⟨m, hmRS, hmRH, hmSH⟩
    have hxm : x ∈ Q.headExtBags m :=
      hjtOn.mem_of_mem_path hbagR.1 hbagH.1 (treePath hjt.1 iR iH) m hmRH
    have hym : y ∈ Q.headExtBags m :=
      hjtOn.mem_of_mem_path hbagS.2 hbagH.2 (treePath hjt.1 iS iH) m hmSH
    have hzm : z ∈ Q.headExtBags m :=
      hjtOn.mem_of_mem_path hbagR.2 hbagS.1 (treePath hjt.1 iR iS) m hmRS
    have hcard3 : 3 ≤ (Q.headExtBags m).card := by
      have hsub : ({x, y, z} : Finset Var) ⊆ Q.headExtBags m := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 : ({x, y, z} : Finset Var).card = 3 := by decide
      exact h3 ▸ Finset.card_le_card hsub
    have hcard2 : (Q.headExtBags m).card ≤ 2 := by
      refine Fin.lastCases
        (motive := fun k : Fin (Q.atoms.length + 1) => (Q.headExtBags k).card ≤ 2) ?_ ?_ m
      · simp only [CQ.headExtBags_eq, Fin.snoc_last]
        exact Finset.card_image_le.trans (by simp)
      · intro i
        simp only [CQ.headExtBags_eq, Fin.snoc_castSucc]
        cases Q.atoms[i] with
        | rel r args =>
          simp only [CQAtom.vars_eq]
          exact Finset.card_image_le.trans (by simp)
        | le v c => simp [CQAtom.vars_eq]
    omega
  -- Now construct the semantic guarded query plan for `Q`:
  -- `R(x,x) ∧ x ≤ 1 ∧ S(y,y) ∧ y ≤ 1`!
  let bR : CQAtom cexArity Unit := .rel .R ![x, x]
  let bS : CQAtom cexArity Unit := .rel .S ![y, y]
  let tx : GJTTree cexArity Unit := .binary {x} (.leaf bR) (.leaf ax)
  let ty : GJTTree cexArity Unit := .binary {y} (.leaf bS) (.leaf ay)
  let ct : ConnexTree cexArity Unit := .binary ∅ (.frontier tx) (.frontier ty)
  have hval : ct.IsValid := by
    refine ⟨⟨Or.inl (Finset.empty_subset _), ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Or.inl (by simp [bR, CQAtom.vars_eq, x, Fin.exists_fin_two]), trivial, trivial⟩
    · exact ⟨Or.inl (by simp [bS, CQAtom.vars_eq, y, Fin.exists_fin_two]), trivial, trivial⟩
    · simp
    · simp
    · intro w hw
      simp only [ConnexTree.toGJT_frontier, tx,
        ty, GJTTree.allVars_leaf, GJTTree.allVars_binary, bR, bS, ax, ay, CQAtom.vars_eq,
        Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, x, y, or_self] at hw
      have h1 : w = 0 := by rcases hw.1 with (h | h) | h <;> (first | exact h.symm | exact h)
      have h2 : w = 1 := by rcases hw.2 with (h | h) | h <;> (first | exact h.symm | exact h)
      exact absurd (h1.symm.trans h2) (by decide)
    · refine ⟨by simp [bR, CQAtom.vars_eq, x, Fin.exists_fin_two], by simp [ax, CQAtom.vars_eq, x],
        ?_, trivial, trivial⟩
      intro w hw
      simp only [GJTTree.allVars_leaf, bR, ax,
        CQAtom.vars_eq, Finset.mem_inter, Finset.mem_singleton] at hw
      exact Finset.mem_singleton.mpr hw.2
    · refine ⟨by simp [bS, CQAtom.vars_eq, y, Fin.exists_fin_two], by simp [ay, CQAtom.vars_eq, y],
        ?_, trivial, trivial⟩
      intro w hw
      simp only [GJTTree.allVars_leaf, bS, ay,
        CQAtom.vars_eq, Finset.mem_inter, Finset.mem_singleton] at hw
      exact Finset.mem_singleton.mpr hw.2
  have hov : ct.toGJT.OverVoc cexVoc := by
    intro a ha
    simp only [ct, ConnexTree.toGJT_frontier, ConnexTree.toGJT_binary, tx,
      ty, GJTTree.atoms_leaf, GJTTree.atoms_binary, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | (rfl | rfl) <;>
      simp [bR, bS, ax, ay, CQAtom.OverVoc_eq, cexVoc]
  refine ⟨Q, hbin, hnot_fc, ct, hval, hov, fun K _ => ?_⟩
  have hfv_ct : ct.formula.freeVars = {x, y} := by
    rw [ct.formula_freeVars hval.1]
    ext w; simp [ct, tx, ty, x, y]
  have hfv_Q : Q.bodyFormula.freeVars = {x, y} := by
    rw [CQ.bodyFormula_eq, FOFormula.exList_freeVars, CQ.atomsFormula_freeVars Q.atoms_nonempty,
      ← Q.headVars_eq_free]
    ext w; simp [Q, x, y, Fin.exists_fin_two, eq_comm]
  refine ⟨hfv_ct.trans hfv_Q.symm, fun db ν => ?_⟩
  -- Both sides evaluate to `R(1,1) * S(1,1)` if `ν x = 1 ∧ ν y = 1`, else `0`!
  have hct_empty : ct.toGJT.allVars \ ct.connexVars = ∅ := by
    ext w
    simp only [ct, tx, ty, ConnexTree.toGJT_frontier,
      ConnexTree.toGJT_binary, ConnexTree.connexVars_frontier,
      ConnexTree.connexVars_binary, GJTTree.allVars_leaf, GJTTree.allVars_binary,
      GJTTree.rootVars_binary, bR, bS, ax, ay, CQAtom.vars_eq, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty,
      false_or, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, x, y, or_self,
      iff_false, not_and]
    intro h
    rcases h with ((h | h) | h) | ((h | h) | h) <;> simp [h]
  have hR_mem : CexRel.R ∈ cexVoc.rels := by simp [cexVoc]
  have hS_mem : CexRel.S ∈ cexVoc.rels := by simp [cexVoc]
  have heval_ct : ct.formula.eval db ν =
      (if ν x = 1 ∧ ν y = 1 then
        db.relVal .R hR_mem ![1, 1] * db.relVal .S hS_mem ![1, 1]
      else 0) := by
    rw [ConnexTree.formula_eq, hct_empty, Finset.toList_empty, FOFormula.exList_nil]
    simp only [ct, ConnexTree.toGJT_frontier, ConnexTree.toGJT_binary, tx,
      ty, GJTTree.atoms_leaf, GJTTree.atoms_binary, List.cons_append, List.nil_append,
      CQ.atomsFormula_singleton, CQ.atomsFormula_cons_cons,
        CQAtom.toFormula_eq, FOFormula.eval_rel, FOFormula.eval_le, FOFormula.eval_and,
        bR, bS, ax, ay, hR_mem, hS_mem, cexVoc.one_mem, ↓reduceDIte, db.constVal_one]
    by_cases h1 : ν x = 1 ∧ ν y = 1
    · rcases h1 with ⟨hx1, hy1⟩
      have htx : ν ∘ ![x, x] = ![1, 1] := by
        funext i; fin_cases i <;> simp [hx1]
      have hty : ν ∘ ![y, y] = ![1, 1] := by
        funext i; fin_cases i <;> simp [hy1]
      simp [hx1, hy1, htx, hty]
    · simp only [h1, ↓reduceIte]
      by_cases hx1 : ν x ≤ 1
      · have hxe : ν x = 1 := le_antisymm hx1 one_le
        have hyn : ¬ ν y ≤ 1 := fun hy1 => h1 ⟨hxe, le_antisymm hy1 one_le⟩
        simp [hyn]
      · simp [hx1]
  have heval_Q : Q.bodyFormula.eval db ν =
      (if ν x = 1 ∧ ν y = 1 then
        db.relVal .R hR_mem ![1, 1] * db.relVal .S hS_mem ![1, 1]
      else 0) := by
    have hz_fv : z ∈ (CQ.atomsFormula Q.atoms).freeVars := by
      rw [CQ.atomsFormula_freeVars Q.atoms_nonempty]
      simp [Q, aR, CQAtom.vars_eq, z, Fin.exists_fin_two]
    rw [CQ.bodyFormula_eq]
    simp only [Q, FOFormula.exList_nil, FOFormula.exList_cons]
    rw [FOFormula.eval_ex_eq_sum db (CQ.atomsFormula_isConj _).isSafe hz_fv ν]
    have h0_lt : 0 < (db.maxVal : ℕ) := db.maxVal.pos
    let d0 : Fin db.maxVal := ⟨0, h0_lt⟩
    rw [Finset.sum_eq_single d0]
    · change FOFormula.eval db (CQ.atomsFormula Q.atoms) (Function.update ν z 1) = _
      simp only [Q, CQ.atomsFormula_singleton, CQ.atomsFormula_cons_cons,
        CQAtom.toFormula_eq, FOFormula.eval_rel, FOFormula.eval_le, FOFormula.eval_and,
        aR, aS, ax, ay, az, hR_mem, hS_mem, cexVoc.one_mem, ↓reduceDIte, db.constVal_one]
      have hxz : x ≠ z := by decide
      have hyz : y ≠ z := by decide
      simp only [Function.update_self, Function.update_of_ne hxz, Function.update_of_ne hyz]
      by_cases h1 : ν x = 1 ∧ ν y = 1
      · rcases h1 with ⟨hx1, hy1⟩
        have htR : (Function.update ν z 1) ∘ ![x, z] = ![1, 1] := by
          funext i; fin_cases i <;> simp [hxz, hx1]
        have htS : (Function.update ν z 1) ∘ ![z, y] = ![1, 1] := by
          funext i; fin_cases i <;> simp [hyz, hy1]
        simp [hx1, hy1, htR, htS]
      · simp only [h1, ↓reduceIte]
        by_cases hx1 : ν x ≤ 1
        · have hxe : ν x = 1 := le_antisymm hx1 one_le
          have hyn : ¬ ν y ≤ 1 := fun hy1 => h1 ⟨hxe, le_antisymm hy1 one_le⟩
          simp [hyn]
        · simp [hx1]
    · intro d _ hne
      let dv : ℕ+ := ⟨d.val + 1, Nat.succ_pos d.val⟩
      have hd_gt : ¬ dv ≤ 1 := by
        intro hle
        apply hne; apply Fin.ext
        have : d.val + 1 ≤ 1 := hle
        change d.val = 0; omega
      change FOFormula.eval db (CQ.atomsFormula Q.atoms) (Function.update ν z dv) = 0
      simp [Q, CQAtom.toFormula_eq, aR, aS, ax, ay, az,
        hR_mem, hS_mem, cexVoc.one_mem, db.constVal_one, hd_gt]
    · intro h; exact absurd (Finset.mem_univ d0) h
  rw [heval_ct, heval_Q]

public theorem cexArity_eq (r : CexRel) : cexArity r = 2 := rfl
public theorem cexVoc_rels : cexVoc.rels = {.R, .S} := rfl
public theorem cexVoc_consts : cexVoc.consts = {.one, .sym ()} := rfl

end Counterexamples

end

end Papers.arxiv_2310_04118
