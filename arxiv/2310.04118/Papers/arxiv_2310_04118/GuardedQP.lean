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


public import Papers.arxiv_2310_04118.QueryPlanEquiv
import Mathlib.Data.Fin.VecNotation

/-!
# Guarded Query Plans, q-Hierarchical CQs, and Split Invariance

Formalizes:
- `prop_allAtom_q_hierarchical_iff_guarded_qp` (sharp `prop:q-hierarchical-iff-guarded-query-plan`)
- `covered_ineq_q_hierarchical_counterexample`
- `prop_free_connex_equivalence` (`prop:free-connex-equivalence`)
- `cor_query_with_ineq_covered_q_hierarchical_iff`,
  `cor_query_with_ineq_q_hierarchical_if_rel_is`, and
  `uncovered_free_q_hierarchical_counterexample`
  (sharp `cor:query-with-ineq-q-hierarhical-if-rel-is`).
-/

namespace Papers.arxiv_2310_04118

public section

section QHierarchicalIffGuardedQP

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: in a valid guarded GJT `t`, if `x ∈ t.allVars` then there is a node subtree whose leaf
atoms are precisely `{ a ∈ t.atoms | x ∈ a.vars }` — and for any two variables `x, y`, their sets
of containing leaf positions in `t.atoms` are comparable or disjoint. -/
private theorem guarded_gjt_laminar (t : GJTTree arity C) (hval : t.IsValidGuarded) :
    ∀ x y : Var, (∀ i : Fin t.atoms.length, x ∈ (t.atoms[i]).vars → y ∈ (t.atoms[i]).vars) ∨
      (∀ i : Fin t.atoms.length, y ∈ (t.atoms[i]).vars → x ∈ (t.atoms[i]).vars) ∨
      (∀ i : Fin t.atoms.length, ¬ (x ∈ (t.atoms[i]).vars ∧ y ∈ (t.atoms[i]).vars)) := by
  induction t with
  | leaf a =>
    intro x y
    by_cases hx : x ∈ a.vars
    · by_cases hy : y ∈ a.vars
      · left; intro i _; fin_cases i; exact hy
      · right; left; intro i h; fin_cases i; exact absurd h hy
    · left; intro i h; fin_cases i; exact absurd h hx
  | unary vs c ih =>
    exact ih ⟨hval.1.2, hval.2.2⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    intro x y
    have hv1 : c₁.IsValidGuarded := ⟨hval.1.2.2.1, hval.2.2.2.2.1⟩
    have hv2 : c₂.IsValidGuarded := ⟨hval.1.2.2.2, hval.2.2.2.2.2⟩
    by_cases hxv : x ∈ vs
    · by_cases hyv : y ∈ vs
      · -- Both `x` and `y` appear in EVERY leaf atom of `c₁` and `c₂`!
        left; intro i _
        exact hval.1.rootVars_subset_leaf _ (List.getElem_mem ..) hyv
      · -- `x` appears in EVERY leaf atom; `y` may appear in some subset.
        right; left; intro i _
        exact hval.1.rootVars_subset_leaf _ (List.getElem_mem ..) hxv
    · by_cases hyv : y ∈ vs
      · left; intro i _
        exact hval.1.rootVars_subset_leaf _ (List.getElem_mem ..) hyv
      · -- Neither `x` nor `y` is in `vs`, so by connectedness each appears in at most one of
        -- `c₁.allVars`, `c₂.allVars`!
        have hx12 : ¬ (x ∈ c₁.allVars ∧ x ∈ c₂.allVars) := fun h =>
          hxv (hval.2.2.2.1 (Finset.mem_inter.mpr h))
        have hy12 : ¬ (y ∈ c₁.allVars ∧ y ∈ c₂.allVars) := fun h =>
          hyv (hval.2.2.2.1 (Finset.mem_inter.mpr h))
        have hlift : ∀ (i : Fin (GJTTree.binary vs c₁ c₂).atoms.length),
            (∃ j : Fin c₁.atoms.length, (GJTTree.binary vs c₁ c₂).atoms[i] = c₁.atoms[j]) ∨
            (∃ j : Fin c₂.atoms.length, (GJTTree.binary vs c₁ c₂).atoms[i] = c₂.atoms[j]) := by
          intro ⟨k, hk⟩
          simp only [GJTTree.atoms_binary] at hk ⊢
          by_cases h1 : k < c₁.atoms.length
          · exact Or.inl ⟨⟨k, h1⟩, List.getElem_append_left h1⟩
          · have hge : c₁.atoms.length ≤ k := Nat.le_of_not_lt h1
            have h2 : k - c₁.atoms.length < c₂.atoms.length := by
              rw [List.length_append] at hk; omega
            exact Or.inr ⟨⟨k - c₁.atoms.length, h2⟩, List.getElem_append_right hge⟩
        have hmem1 : ∀ j : Fin c₁.atoms.length, ∀ w ∈ (c₁.atoms[j]).vars, w ∈ c₁.allVars := by
          intro j w hw; rw [GJTTree.allVars_eq_atomsVars hv1.1.isGuardValid]
          exact mem_atomsVars_iff.mpr ⟨c₁.atoms[j], List.getElem_mem .., hw⟩
        have hmem2 : ∀ j : Fin c₂.atoms.length, ∀ w ∈ (c₂.atoms[j]).vars, w ∈ c₂.allVars := by
          intro j w hw; rw [GJTTree.allVars_eq_atomsVars hv2.1.isGuardValid]
          exact mem_atomsVars_iff.mpr ⟨c₂.atoms[j], List.getElem_mem .., hw⟩
        by_cases hx1 : x ∈ c₁.allVars
        · have hx2 : x ∉ c₂.allVars := fun h => hx12 ⟨hx1, h⟩
          by_cases hy1 : y ∈ c₁.allVars
          · have hy2 : y ∉ c₂.allVars := fun h => hy12 ⟨hy1, h⟩
            rcases ih₁ hv1 x y with h | h | h
            · left; intro i hxi
              rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
              · rw [hj] at hxi ⊢; exact h j hxi
              · rw [hj] at hxi; exact absurd (hmem2 j x hxi) hx2
            · right; left; intro i hyi
              rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
              · rw [hj] at hyi ⊢; exact h j hyi
              · rw [hj] at hyi; exact absurd (hmem2 j y hyi) hy2
            · right; right; intro i ⟨hxi, hyi⟩
              rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
              · rw [hj] at hxi hyi; exact h j ⟨hxi, hyi⟩
              · rw [hj] at hxi; exact absurd (hmem2 j x hxi) hx2
          · right; right; intro i ⟨hxi, hyi⟩
            rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
            · rw [hj] at hyi; exact hy1 (hmem1 j y hyi)
            · rw [hj] at hxi; exact hx2 (hmem2 j x hxi)
        · by_cases hy2 : y ∈ c₂.allVars
          · have hy1 : y ∉ c₁.allVars := fun h => hy12 ⟨h, hy2⟩
            rcases ih₂ hv2 x y with h | h | h
            · left; intro i hxi
              rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
              · rw [hj] at hxi; exact absurd (hmem1 j x hxi) hx1
              · rw [hj] at hxi ⊢; exact h j hxi
            · right; left; intro i hyi
              rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
              · rw [hj] at hyi; exact absurd (hmem1 j y hyi) hy1
              · rw [hj] at hyi ⊢; exact h j hyi
            · right; right; intro i ⟨hxi, hyi⟩
              rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
              · rw [hj] at hxi; exact absurd (hmem1 j x hxi) hx1
              · rw [hj] at hxi hyi; exact h j ⟨hxi, hyi⟩
          · right; right; intro i ⟨hxi, hyi⟩
            rcases hlift i with ⟨j, hj⟩ | ⟨j, hj⟩
            · rw [hj] at hxi; exact hx1 (hmem1 j x hxi)
            · rw [hj] at hyi; exact hy2 (hmem2 j y hyi)

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: in a valid guarded `ConnexTree ct`, if `x ∈ ct.connexVars` and `y` appears in every
leaf atom where `x` appears plus at least one leaf atom where `x` does not appear, then
`y ∈ ct.connexVars`. -/
private theorem guarded_connex_strict_sup (ct : ConnexTree arity C) (hval : ct.IsValidGuarded)
    {x y : Var} (hx : x ∈ ct.connexVars)
    (hsub : ∀ i : Fin ct.toGJT.atoms.length, x ∈ (ct.toGJT.atoms[i]).vars →
      y ∈ (ct.toGJT.atoms[i]).vars)
    (hstrict : ∃ i : Fin ct.toGJT.atoms.length, y ∈ (ct.toGJT.atoms[i]).vars ∧
      x ∉ (ct.toGJT.atoms[i]).vars) :
    y ∈ ct.connexVars := by
  induction ct with
  | frontier t =>
    -- `x ∈ t.rootVars`, so by guardedness `x` appears in EVERY leaf atom of `t`!
    rcases hstrict with ⟨i, _, hxnot⟩
    exact absurd (hval.1.rootVars_subset_leaf _ (List.getElem_mem ..) hx) hxnot
  | unary vs c ih =>
    have hc_val : c.IsValidGuarded := ⟨hval.1.2, hval.2.2⟩
    have hcon : (ConnexTree.unary vs c).connexVars = c.connexVars :=
      Finset.union_eq_right.mpr (hval.1.1.trans c.rootVars_subset_connexVars)
    rw [hcon] at hx ⊢
    exact ih hc_val hx hsub hstrict
  | binary vs c₁ c₂ ih₁ ih₂ =>
    have hv1 : c₁.IsValidGuarded := ⟨hval.1.2.2.1, hval.2.2.2.2.1⟩
    have hv2 : c₂.IsValidGuarded := ⟨hval.1.2.2.2, hval.2.2.2.2.2⟩
    by_cases hyv : y ∈ vs
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyv)
    · -- Since `y ∉ vs`, `y` appears in at most one of `c₁`, `c₂`!
      have hxv : x ∉ vs := by
        intro hxv'
        rcases hstrict with ⟨i, _, hxnot⟩
        exact hxnot (hval.1.rootVars_subset_leaf _ (List.getElem_mem ..) hxv')
      have hy12 : ¬ (y ∈ c₁.toGJT.allVars ∧ y ∈ c₂.toGJT.allVars) := fun h =>
        hyv (hval.2.2.2.1 (Finset.mem_inter.mpr h))
      -- `x ∈ c₁.connexVars` or `x ∈ c₂.connexVars`.
      have hx_lr : x ∈ c₁.connexVars ∨ x ∈ c₂.connexVars := by
        simp only [
          ConnexTree.connexVars_binary, Finset.mem_union] at hx
        rcases hx with (h | h) | h
        · exact absurd h hxv
        · exact Or.inl h
        · exact Or.inr h
      -- Also `x` appears in some leaf of the side where `x ∈ connexVars`, so `y` is in that side!
      have hex_leaf : ∀ (t : GJTTree arity C), t.IsGuardValid → ∀ w ∈ t.allVars,
          ∃ j : Fin t.atoms.length, w ∈ (t.atoms[j]).vars := by
        intro t hg w hw
        rw [GJTTree.allVars_eq_atomsVars hg] at hw
        rcases mem_atomsVars_iff.mp hw with ⟨a, ha, hwa⟩
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, hwa⟩
      rcases hx_lr with hx1 | hx2
      · rcases hex_leaf c₁.toGJT hv1.1.isGuardValid x (c₁.connexVars_subset_allVars hx1) with ⟨j₀,
        hj₀⟩
        have hyj0 : y ∈ (c₁.toGJT.atoms[j₀]).vars := by
          have := hsub ⟨j₀.val, by simp; omega⟩
          simpa [List.getElem_append_left j₀.isLt] using
            this (by simpa [
              List.getElem_append_left j₀.isLt] using hj₀)
        have hy1 : y ∈ c₁.toGJT.allVars := by
          rw [GJTTree.allVars_eq_atomsVars hv1.1.isGuardValid]
          exact mem_atomsVars_iff.mpr ⟨c₁.toGJT.atoms[j₀], List.getElem_mem .., hyj0⟩
        have hy2 : y ∉ c₂.toGJT.allVars := fun h => hy12 ⟨hy1, h⟩
        have hstrict1 : ∃ j : Fin c₁.toGJT.atoms.length,
            y ∈ (c₁.toGJT.atoms[j]).vars ∧ x ∉ (c₁.toGJT.atoms[j]).vars := by
          rcases hstrict with ⟨⟨k, hk⟩, hyk, hxk⟩
          simp only [ConnexTree.toGJT_binary,
            GJTTree.atoms_binary, List.length_append] at hk
          by_cases h1 : k < c₁.toGJT.atoms.length
          · refine ⟨⟨k, h1⟩, ?_, ?_⟩
            · simpa [List.getElem_append_left h1] using hyk
            · simpa [List.getElem_append_left h1] using hxk
          · exfalso
            have hge : c₁.toGJT.atoms.length ≤ k := Nat.le_of_not_lt h1
            have h2 : k - c₁.toGJT.atoms.length < c₂.toGJT.atoms.length := by omega
            have hyk' : y ∈ (c₂.toGJT.atoms[k - c₁.toGJT.atoms.length]).vars := by
              simpa [List.getElem_append_right hge] using hyk
            exact hy2 (by
              rw [GJTTree.allVars_eq_atomsVars hv2.1.isGuardValid]
              exact mem_atomsVars_iff.mpr ⟨_, List.getElem_mem .., hyk'⟩)
        have hsub1 : ∀ j : Fin c₁.toGJT.atoms.length, x ∈ (c₁.toGJT.atoms[j]).vars →
            y ∈ (c₁.toGJT.atoms[j]).vars := fun j hj => by
          have := hsub ⟨j.val, by simp; omega⟩
          simpa [List.getElem_append_left j.isLt] using
            this (by simpa [
              List.getElem_append_left j.isLt] using hj)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (ih₁ hv1 hx1 hsub1 hstrict1))
      · rcases hex_leaf c₂.toGJT hv2.1.isGuardValid x (c₂.connexVars_subset_allVars hx2) with ⟨j₀,
        hj₀⟩
        have hyj0 : y ∈ (c₂.toGJT.atoms[j₀]).vars := by
          have := hsub ⟨c₁.toGJT.atoms.length + j₀.val, by simp⟩
          simpa [
            List.getElem_append_right (Nat.le_add_right _ _)] using
            this (by simpa [
              List.getElem_append_right (Nat.le_add_right _ _)] using hj₀)
        have hy2 : y ∈ c₂.toGJT.allVars := by
          rw [GJTTree.allVars_eq_atomsVars hv2.1.isGuardValid]
          exact mem_atomsVars_iff.mpr ⟨c₂.toGJT.atoms[j₀], List.getElem_mem .., hyj0⟩
        have hy1 : y ∉ c₁.toGJT.allVars := fun h => hy12 ⟨h, hy2⟩
        have hstrict2 : ∃ j : Fin c₂.toGJT.atoms.length,
            y ∈ (c₂.toGJT.atoms[j]).vars ∧ x ∉ (c₂.toGJT.atoms[j]).vars := by
          rcases hstrict with ⟨⟨k, hk⟩, hyk, hxk⟩
          simp only [ConnexTree.toGJT_binary,
            GJTTree.atoms_binary, List.length_append] at hk
          by_cases h1 : k < c₁.toGJT.atoms.length
          · exfalso
            have hyk' : y ∈ (c₁.toGJT.atoms[k]).vars := by
              simpa [List.getElem_append_left h1] using hyk
            exact hy1 (by
              rw [GJTTree.allVars_eq_atomsVars hv1.1.isGuardValid]
              exact mem_atomsVars_iff.mpr ⟨_, List.getElem_mem .., hyk'⟩)
          · have hge : c₁.toGJT.atoms.length ≤ k := Nat.le_of_not_lt h1
            have h2 : k - c₁.toGJT.atoms.length < c₂.toGJT.atoms.length := by omega
            refine ⟨⟨k - c₁.toGJT.atoms.length, h2⟩, ?_, ?_⟩
            · simpa [List.getElem_append_right hge] using hyk
            · simpa [List.getElem_append_right hge] using hxk
        have hsub2 : ∀ j : Fin c₂.toGJT.atoms.length, x ∈ (c₂.toGJT.atoms[j]).vars →
            y ∈ (c₂.toGJT.atoms[j]).vars := fun j hj => by
          have := hsub ⟨c₁.toGJT.atoms.length + j.val, by simp⟩
          simpa [
            List.getElem_append_right (Nat.le_add_right _ _)] using
            this (by simpa [
              List.getElem_append_right (Nat.le_add_right _ _)] using hj)
        exact Finset.mem_union_right _ (ih₂ hv2 hx2 hsub2 hstrict2)

/-- Helper: build a valid guarded `GJTTree` on a nonempty subset `S ⊆ Fin Q.atoms.length` with root
variables `V` from a laminar atom family (`Q.IsAllAtomQHierarchical.1`). -/
private theorem build_guarded_gjt (Q : CQ arity C Voc)
    (hlam : ∀ x y : Var, Q.allAtomIndices x ⊆ Q.allAtomIndices y ∨
      Q.allAtomIndices y ⊆ Q.allAtomIndices x ∨ Disjoint (Q.allAtomIndices x) (Q.allAtomIndices y))
    (m : ℕ) (S : Finset (Fin Q.atoms.length)) (V : Finset Var)
    (hSne : S.Nonempty) (hVsub : V ⊆ Q.bodyVars)
    (hVin : ∀ x ∈ V, S ⊆ Q.allAtomIndices x)
    (hVout : ∀ x, x ∉ V → (Q.allAtomIndices x ∩ S).Nonempty → Q.allAtomIndices x ⊆ S)
    (hmeas : S.card * (Q.bodyVars.card + 1) + (Q.bodyVars.card - V.card) ≤ m) :
    ∃ t : GJTTree arity C, t.IsValidGuarded ∧ t.rootVars = V ∧
      (∀ w, w ∈ t.allVars ↔ ∃ i ∈ S, w ∈ (Q.atoms[i]).vars) ∧
      t.atoms.Perm (S.toList.map fun i => Q.atoms[i]) := by
  classical
  induction m generalizing S V with
  | zero =>
    have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    have hge : 1 ≤ S.card * (Q.bodyVars.card + 1) := Nat.mul_pos hpos (Nat.succ_pos _)
    omega
  | succ k ih =>
    -- Case 1: there is `x ∈ Q.bodyVars \ V` with `S ⊆ Q.allAtomIndices x`.
    by_cases hex_full : ∃ x ∈ Q.bodyVars \ V, S ⊆ Q.allAtomIndices x
    · rcases hex_full with ⟨x, hx, hSx⟩
      have hxB := (Finset.mem_sdiff.mp hx).1
      have hxV := (Finset.mem_sdiff.mp hx).2
      let V' := insert x V
      have hV'sub : V' ⊆ Q.bodyVars := Finset.insert_subset hxB hVsub
      have hV'card : V'.card = V.card + 1 := Finset.card_insert_of_notMem hxV
      have hVlt : V.card < Q.bodyVars.card := by
        have := Finset.card_le_card hV'sub; omega
      have hmeas' : S.card * (Q.bodyVars.card + 1) + (Q.bodyVars.card - V'.card) ≤ k := by omega
      rcases ih S V' hSne hV'sub
        (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hyV
                        · exact hSx
                        · exact hVin y hyV)
        (fun y hyV' hne => hVout y (fun hyV => hyV' (Finset.mem_insert_of_mem hyV)) hne)
        hmeas' with ⟨t', hval', hr', hall', hp'⟩
      refine ⟨.unary V t', ⟨⟨by rw [hr']; exact Finset.subset_insert x V, hval'.1⟩,
        ⟨fun w hw => by rw [hr']; exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).1,
          hval'.2⟩⟩, rfl, fun w => ?_, hp'⟩
      simp only [GJTTree.allVars_unary,
        Finset.mem_union, hall']
      exact ⟨fun h => h.elim (fun hwV => by
        rcases hSne with ⟨i₀, hi₀⟩
        exact ⟨i₀, hi₀, (Finset.mem_filter.mp (hVin w hwV hi₀)).2⟩) id, Or.inr⟩
    · -- Case 2: no `x ∉ V` covers all of `S`.
      by_cases hcard1 : S.card = 1
      · rcases Finset.card_eq_one.mp hcard1 with ⟨i₀, rfl⟩
        have hVeq : V = (Q.atoms[i₀]).vars := by
          apply Finset.Subset.antisymm
          · intro w hw; exact (Finset.mem_filter.mp (hVin w hw (Finset.mem_singleton_self i₀))).2
          · intro w hw
            by_contra hwV
            have hwB : w ∈ Q.bodyVars :=
              mem_atomsVars_iff.mpr ⟨Q.atoms[i₀], List.getElem_mem .., hw⟩
            exact hex_full ⟨w, Finset.mem_sdiff.mpr ⟨hwB, hwV⟩,
              Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
        refine ⟨.leaf Q.atoms[i₀], ⟨trivial, trivial⟩, hVeq.symm, fun w => by simp, by simp⟩
      · -- `|S| ≥ 2`: split `S` into nonempty `S₁ ⊂ S` and `S₂ = S \ S₁` with no `y ∉ V` straddling!
        have hSge2 : 2 ≤ S.card := by
          have := Finset.card_pos.mpr hSne; omega
        let cands := (Q.bodyVars \ V).filter fun x => (Q.allAtomIndices x ∩ S).Nonempty
        have hsplit : ∃ S₁ : Finset (Fin Q.atoms.length), S₁.Nonempty ∧ S₁ ⊂ S ∧
            (∀ y, y ∉ V → ¬ ((Q.allAtomIndices y ∩ S₁).Nonempty ∧
              (Q.allAtomIndices y ∩ (S \ S₁)).Nonempty)) := by
          by_cases hcne : cands.Nonempty
          · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
              Finset.exists_max_image cands (fun x => (Q.allAtomIndices x).card) hcne
            have hx₀_sdiff := (Finset.mem_filter.mp hx₀_mem).1
            have hx₀_inter := (Finset.mem_filter.mp hx₀_mem).2
            have hx₀_sub : Q.allAtomIndices x₀ ⊆ S :=
              hVout x₀ (Finset.mem_sdiff.mp hx₀_sdiff).2 hx₀_inter
            have hx₀_ne : (Q.allAtomIndices x₀).Nonempty :=
              hx₀_inter.mono Finset.inter_subset_left
            have hx₀_ssub : Q.allAtomIndices x₀ ⊂ S :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hx₀_sub, fun heq =>
                hex_full ⟨x₀, hx₀_sdiff, heq.symm.subset⟩⟩
            refine ⟨Q.allAtomIndices x₀, hx₀_ne, hx₀_ssub, fun y hyV ⟨h1, h2⟩ => ?_⟩
            have hy_not_sub : ¬ Q.allAtomIndices y ⊆ Q.allAtomIndices x₀ := fun hs => by
              rcases h2 with ⟨i, hi⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).2).2
                (hs (Finset.mem_inter.mp hi).1)
            have hnot_disj : ¬ Disjoint (Q.allAtomIndices x₀) (Q.allAtomIndices y) := by
              rw [Finset.not_disjoint_iff]
              rcases h1 with ⟨i, hi⟩
              exact ⟨i, (Finset.mem_inter.mp hi).2, (Finset.mem_inter.mp hi).1⟩
            rcases hlam x₀ y with hxy | hyx | hd
            · have hss : Q.allAtomIndices x₀ ⊂ Q.allAtomIndices y :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hxy, fun heq => hy_not_sub heq.symm.subset⟩
              have hy_in_S : (Q.allAtomIndices y ∩ S).Nonempty :=
                h1.mono (Finset.inter_subset_inter_left hx₀_sub)
              rcases h1 with ⟨i, hi⟩
              have hyB : y ∈ Q.bodyVars := mem_atomsVars_iff.mpr
                ⟨Q.atoms[i], List.getElem_mem ..,
                  (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2⟩
              have hy_cand : y ∈ cands :=
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyB, hyV⟩, hy_in_S⟩
              have hle := hx₀_max y hy_cand
              have hlt := Finset.card_lt_card hss
              omega
            · exact hy_not_sub hyx
            · exact hnot_disj hd
          · -- No variable outside `V` occurs in `S` at all! Pick any singleton `S₁ = {i₀}`.
            rcases hSne with ⟨i₀, hi₀⟩
            refine ⟨{i₀}, Finset.singleton_nonempty i₀, ?_, fun y hyV ⟨⟨i, hi⟩, _⟩ => ?_⟩
            · rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.singleton_subset_iff.mpr hi₀, fun heq => ?_⟩
              rw [← heq] at hSge2; simp at hSge2
            · have hy_i := (Finset.mem_inter.mp hi).1
              have hyB : y ∈ Q.bodyVars := mem_atomsVars_iff.mpr
                ⟨Q.atoms[i], List.getElem_mem .., (Finset.mem_filter.mp hy_i).2⟩
              have hi_S : i ∈ S := (Finset.singleton_subset_iff.mpr hi₀) (Finset.mem_inter.mp hi).2
              exact hcne ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyB, hyV⟩,
                ⟨i, Finset.mem_inter.mpr ⟨hy_i, hi_S⟩⟩⟩⟩
        rcases hsplit with ⟨S₁, hS₁_ne, hS₁_ssub, hnostr⟩
        let S₂ := S \ S₁
        have hS₁_sub : S₁ ⊆ S := hS₁_ssub.subset
        have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
        have hS₂_ne : S₂.Nonempty := Finset.sdiff_nonempty.mpr (fun hs => hS₁_ssub.not_subset hs)
        have hcard1_lt : S₁.card < S.card := Finset.card_lt_card hS₁_ssub
        have hcard2_lt : S₂.card < S.card := by
          have : S₂.card + S₁.card = S.card := Finset.card_sdiff_add_card_eq_card hS₁_sub
          have := Finset.card_pos.mpr hS₁_ne; omega
        have hmeas1 : S₁.card * (Q.bodyVars.card + 1) + (Q.bodyVars.card - V.card) ≤ k := by
          have : (S₁.card + 1) * (Q.bodyVars.card + 1) ≤ S.card * (Q.bodyVars.card + 1) :=
            Nat.mul_le_mul_right _ hcard1_lt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hmeas2 : S₂.card * (Q.bodyVars.card + 1) + (Q.bodyVars.card - V.card) ≤ k := by
          have : (S₂.card + 1) * (Q.bodyVars.card + 1) ≤ S.card * (Q.bodyVars.card + 1) :=
            Nat.mul_le_mul_right _ hcard2_lt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hVout1 : ∀ y, y ∉ V → (Q.allAtomIndices y ∩ S₁).Nonempty →
          Q.allAtomIndices y ⊆ S₁ := by
          intro y hyV hne i hi
          have hiS : i ∈ S := hVout y hyV (hne.mono (Finset.inter_subset_inter_left hS₁_sub)) hi
          by_contra hi1
          exact hnostr y hyV ⟨hne, ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hiS, hi1⟩⟩⟩⟩
        have hVout2 : ∀ y, y ∉ V → (Q.allAtomIndices y ∩ S₂).Nonempty →
          Q.allAtomIndices y ⊆ S₂ := by
          intro y hyV hne i hi
          have hiS : i ∈ S := hVout y hyV (hne.mono (Finset.inter_subset_inter_left hS₂_sub)) hi
          by_contra hi2
          have hi1 : i ∈ S₁ := by
            by_contra h; exact hi2 (Finset.mem_sdiff.mpr ⟨hiS, h⟩)
          exact hnostr y hyV ⟨⟨i, Finset.mem_inter.mpr ⟨hi, hi1⟩⟩, hne⟩
        rcases ih S₁ V hS₁_ne hVsub (fun x hx => hS₁_sub.trans (hVin x hx)) hVout1 hmeas1 with
          ⟨t₁, hval₁, hr₁, hall₁, hp₁⟩
        rcases ih S₂ V hS₂_ne hVsub (fun x hx => hS₂_sub.trans (hVin x hx)) hVout2 hmeas2 with
          ⟨t₂, hval₂, hr₂, hall₂, hp₂⟩
        refine ⟨.binary V t₁ t₂, ⟨⟨by rw [hr₁], by rw [hr₂], hval₁.1, hval₂.1⟩,
            by rw [hr₁]; exact Finset.inter_subset_left,
            by rw [hr₂]; exact Finset.inter_subset_left,
            ?_, hval₁.2, hval₂.2⟩, rfl, fun w => ?_, ?_⟩
        · intro w hw
          by_contra hwV
          rcases (hall₁ w).mp (Finset.mem_inter.mp hw).1 with ⟨i₁, hi₁, hwi₁⟩
          rcases (hall₂ w).mp (Finset.mem_inter.mp hw).2 with ⟨i₂, hi₂, hwi₂⟩
          exact hnostr w hwV
            ⟨⟨i₁, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi₁⟩, hi₁⟩⟩,
              ⟨i₂, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi₂⟩, hi₂⟩⟩⟩
        · simp only [GJTTree.allVars_binary,
          Finset.mem_union, hall₁, hall₂]
          constructor
          · rintro ((hwV | ⟨i, hi, hwi⟩) | ⟨i, hi, hwi⟩)
            · rcases hSne with ⟨i₀, hi₀⟩
              exact ⟨i₀, hi₀, (Finset.mem_filter.mp (hVin w hwV hi₀)).2⟩
            · exact ⟨i, hS₁_sub hi, hwi⟩
            · exact ⟨i, hS₂_sub hi, hwi⟩
          · rintro ⟨i, hi, hwi⟩
            by_cases hi1 : i ∈ S₁
            · exact Or.inl (Or.inr ⟨i, hi1, hwi⟩)
            · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi1⟩, hwi⟩
        · have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
          have hun : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁_sub
          have hpermS : (S₁.toList ++ S₂.toList).Perm S.toList := by
            refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun i => ?_
            · rw [List.nodup_append]
              exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb heq => by
                subst heq
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)⟩
            · simp only [List.mem_append, Finset.mem_toList, ← hun, Finset.mem_union]
          simp only [GJTTree.atoms_binary]
          exact (hp₁.append hp₂).trans (by rw [← List.map_append]; exact hpermS.map _)

/-- Helper: build a valid guarded `ConnexTree` on `S ⊆ Fin Q.atoms.length` with root
`V ⊆ Q.freeVars` and `connexVars = V ∪ { x ∈ Q.freeVars | ∃ i ∈ S, x ∈ (Q.atoms[i]).vars }`. -/
private theorem build_guarded_qp (Q : CQ arity C Voc) (hqh : Q.IsAllAtomQHierarchical)
    (m : ℕ) (S : Finset (Fin Q.atoms.length)) (V : Finset Var)
    (hSne : S.Nonempty) (hVsub : V ⊆ Q.freeVars)
    (hVin : ∀ x ∈ V, S ⊆ Q.allAtomIndices x)
    (hVout : ∀ x, x ∉ V → (Q.allAtomIndices x ∩ S).Nonempty → Q.allAtomIndices x ⊆ S)
    (hmeas : S.card * (Q.freeVars.card + 1) + (Q.freeVars.card - V.card) ≤ m) :
    ∃ ct : ConnexTree arity C, ct.IsValidGuarded ∧ ct.toGJT.rootVars = V ∧
      (∀ w, w ∈ ct.connexVars ↔ w ∈ V ∨ (w ∈ Q.freeVars ∧ ∃ i ∈ S, w ∈ (Q.atoms[i]).vars)) ∧
      (∀ w, w ∈ ct.toGJT.allVars ↔ ∃ i ∈ S, w ∈ (Q.atoms[i]).vars) ∧
      ct.toGJT.atoms.Perm (S.toList.map fun i => Q.atoms[i]) := by
  classical
  have hfv_sub_body : Q.freeVars ⊆ Q.bodyVars := by
    intro w hw; rw [CQ.freeVars_eq, Q.headVars_eq_free] at hw
    exact (Finset.mem_sdiff.mp hw).1
  induction m generalizing S V with
  | zero =>
    have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    have hge : 1 ≤ S.card * (Q.freeVars.card + 1) := Nat.mul_pos hpos (Nat.succ_pos _)
    omega
  | succ k ih =>
    -- Case 1: there is a free variable `x ∈ Q.freeVars \ V` covering all of `S`.
    by_cases hex_full : ∃ x ∈ Q.freeVars \ V, S ⊆ Q.allAtomIndices x
    · rcases hex_full with ⟨x, hx, hSx⟩
      have hxF := (Finset.mem_sdiff.mp hx).1
      have hxV := (Finset.mem_sdiff.mp hx).2
      let V' := insert x V
      have hV'sub : V' ⊆ Q.freeVars := Finset.insert_subset hxF hVsub
      have hV'card : V'.card = V.card + 1 := Finset.card_insert_of_notMem hxV
      have hVlt : V.card < Q.freeVars.card := by
        have := Finset.card_le_card hV'sub; omega
      have hmeas' : S.card * (Q.freeVars.card + 1) + (Q.freeVars.card - V'.card) ≤ k := by omega
      rcases ih S V' hSne hV'sub
        (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hyV
                        · exact hSx
                        · exact hVin y hyV)
        (fun y hyV' hne => hVout y (fun hyV => hyV' (Finset.mem_insert_of_mem hyV)) hne)
        hmeas' with ⟨ct', hval', hr', hcon', hall', hp'⟩
      refine ⟨.unary V ct', ⟨⟨by rw [hr']; exact Finset.subset_insert x V, hval'.1⟩,
        ⟨fun w hw => by rw [hr']; exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).1,
          hval'.2⟩⟩, rfl, fun w => ?_, fun w => ?_, hp'⟩
      · simp only [ConnexTree.connexVars_unary,
        Finset.mem_union, hcon', V', Finset.mem_insert]
        constructor
        · rintro (hwV | (rfl | hwV) | h)
          · exact Or.inl hwV
          · rcases hSne with ⟨i₀, hi₀⟩
            exact Or.inr ⟨hxF, i₀, hi₀, (Finset.mem_filter.mp (hSx hi₀)).2⟩
          · exact Or.inl hwV
          · exact Or.inr h
        · rintro (hwV | h)
          · exact Or.inl hwV
          · exact Or.inr (Or.inr h)
      · simp only [ConnexTree.toGJT_unary,
        GJTTree.allVars_unary, Finset.mem_union,
        hall']
        exact ⟨fun h => h.elim (fun hwV => by
          rcases hSne with ⟨i₀, hi₀⟩
          exact ⟨i₀, hi₀, (Finset.mem_filter.mp (hVin w hwV hi₀)).2⟩) id, Or.inr⟩
    · -- Case 2: check if any free variable in `Q.freeVars \ V` occurs in `S`.
      let cands := (Q.freeVars \ V).filter fun x => (Q.allAtomIndices x ∩ S).Nonempty
      by_cases hcne : cands.Nonempty
      · -- Pick a free variable `x₀ ∈ cands` maximizing `|allAtomIndices x₀|`.
        obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
          Finset.exists_max_image cands (fun x => (Q.allAtomIndices x).card) hcne
        have hx₀_sdiff := (Finset.mem_filter.mp hx₀_mem).1
        have hx₀_F := (Finset.mem_sdiff.mp hx₀_sdiff).1
        have hx₀_inter := (Finset.mem_filter.mp hx₀_mem).2
        let S₁ := Q.allAtomIndices x₀
        have hS₁_sub : S₁ ⊆ S := hVout x₀ (Finset.mem_sdiff.mp hx₀_sdiff).2 hx₀_inter
        have hS₁_ne : S₁.Nonempty := hx₀_inter.mono Finset.inter_subset_left
        have hS₁_ssub : S₁ ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hS₁_sub, fun heq =>
          hex_full ⟨x₀, hx₀_sdiff, heq.symm.subset⟩⟩
        let S₂ := S \ S₁
        have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
        have hS₂_ne : S₂.Nonempty := Finset.sdiff_nonempty.mpr (fun hs => hS₁_ssub.not_subset hs)
        -- Key: NO variable `y ∉ V` (free OR bound!) can straddle `S₁` and `S₂`, by
        -- q-hierarchicality!
        have hnostr : ∀ y, y ∉ V →
            ¬ ((Q.allAtomIndices y ∩ S₁).Nonempty ∧ (Q.allAtomIndices y ∩ S₂).Nonempty) := by
          intro y hyV ⟨h1, h2⟩
          have hy_not_sub : ¬ Q.allAtomIndices y ⊆ S₁ := fun hs => by
            rcases h2 with ⟨i, hi⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).2).2 (hs (Finset.mem_inter.mp hi).1)
          have hnot_disj : ¬ Disjoint S₁ (Q.allAtomIndices y) := by
            rw [Finset.not_disjoint_iff]
            rcases h1 with ⟨i, hi⟩
            exact ⟨i, (Finset.mem_inter.mp hi).2, (Finset.mem_inter.mp hi).1⟩
          rcases hqh.1 x₀ y with hxy | hyx | hd
          · have hss : S₁ ⊂ Q.allAtomIndices y :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hxy, fun heq => hy_not_sub heq.symm.subset⟩
            have hyF : y ∈ Q.freeVars := hqh.2 x₀ y hx₀_F hss
            have hy_cand : y ∈ cands := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hyF, hyV⟩, h1.mono (Finset.inter_subset_inter_left hS₁_sub)⟩
            have hle := hx₀_max y hy_cand
            have hlt : (Q.allAtomIndices x₀).card < (Q.allAtomIndices y).card :=
              Finset.card_lt_card hss
            omega
          · exact hy_not_sub hyx
          · exact hnot_disj hd
        have hcard1_lt : S₁.card < S.card := Finset.card_lt_card hS₁_ssub
        have hcard2_lt : S₂.card < S.card := by
          have : S₂.card + S₁.card = S.card := Finset.card_sdiff_add_card_eq_card hS₁_sub
          have := Finset.card_pos.mpr hS₁_ne; omega
        have hmeas1 : S₁.card * (Q.freeVars.card + 1) + (Q.freeVars.card - V.card) ≤ k := by
          have : (S₁.card + 1) * (Q.freeVars.card + 1) ≤ S.card * (Q.freeVars.card + 1) :=
            Nat.mul_le_mul_right _ hcard1_lt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hmeas2 : S₂.card * (Q.freeVars.card + 1) + (Q.freeVars.card - V.card) ≤ k := by
          have : (S₂.card + 1) * (Q.freeVars.card + 1) ≤ S.card * (Q.freeVars.card + 1) :=
            Nat.mul_le_mul_right _ hcard2_lt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hVout1 : ∀ y, y ∉ V → (Q.allAtomIndices y ∩ S₁).Nonempty →
          Q.allAtomIndices y ⊆ S₁ := by
          intro y hyV hne i hi
          have hiS : i ∈ S := hVout y hyV (hne.mono (Finset.inter_subset_inter_left hS₁_sub)) hi
          by_contra hi1
          exact hnostr y hyV ⟨hne, ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hiS, hi1⟩⟩⟩⟩
        have hVout2 : ∀ y, y ∉ V → (Q.allAtomIndices y ∩ S₂).Nonempty →
          Q.allAtomIndices y ⊆ S₂ := by
          intro y hyV hne i hi
          have hiS : i ∈ S := hVout y hyV (hne.mono (Finset.inter_subset_inter_left hS₂_sub)) hi
          by_contra hi2
          have hi1 : i ∈ S₁ := by
            by_contra h; exact hi2 (Finset.mem_sdiff.mpr ⟨hiS, h⟩)
          exact hnostr y hyV ⟨⟨i, Finset.mem_inter.mpr ⟨hi, hi1⟩⟩, hne⟩
        rcases ih S₁ V hS₁_ne hVsub (fun x hx => hS₁_sub.trans (hVin x hx)) hVout1 hmeas1 with
          ⟨ct₁, hv1, hr1, hc1, ha1, hp1⟩
        rcases ih S₂ V hS₂_ne hVsub (fun x hx => hS₂_sub.trans (hVin x hx)) hVout2 hmeas2 with
          ⟨ct₂, hv2, hr2, hc2, ha2, hp2⟩
        refine ⟨.binary V ct₁ ct₂, ⟨⟨by rw [hr1], by rw [hr2], hv1.1, hv2.1⟩,
            by rw [hr1]; exact Finset.inter_subset_left,
            by rw [hr2]; exact Finset.inter_subset_left,
            ?_, hv1.2, hv2.2⟩, rfl, fun w => ?_, fun w => ?_, ?_⟩
        · intro w hw
          by_contra hwV
          rcases (ha1 w).mp (Finset.mem_inter.mp hw).1 with ⟨i₁, hi₁, hwi₁⟩
          rcases (ha2 w).mp (Finset.mem_inter.mp hw).2 with ⟨i₂, hi₂, hwi₂⟩
          exact hnostr w hwV
            ⟨⟨i₁, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi₁⟩, hi₁⟩⟩,
              ⟨i₂, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi₂⟩, hi₂⟩⟩⟩
        · simp only [
          ConnexTree.connexVars_binary, Finset.mem_union, hc1, hc2]
          constructor
          · rintro ((hwV | (hwV | ⟨hwF, i, hi, hwi⟩)) | (hwV | ⟨hwF, i, hi, hwi⟩))
            · exact Or.inl hwV
            · exact Or.inl hwV
            · exact Or.inr ⟨hwF, i, hS₁_sub hi, hwi⟩
            · exact Or.inl hwV
            · exact Or.inr ⟨hwF, i, hS₂_sub hi, hwi⟩
          · rintro (hwV | ⟨hwF, i, hi, hwi⟩)
            · exact Or.inl (Or.inl hwV)
            · by_cases hi1 : i ∈ S₁
              · exact Or.inl (Or.inr (Or.inr ⟨hwF, i, hi1, hwi⟩))
              · exact Or.inr (Or.inr ⟨hwF, i, Finset.mem_sdiff.mpr ⟨hi, hi1⟩, hwi⟩)
        · simp only [ConnexTree.toGJT_binary,
          GJTTree.allVars_binary, Finset.mem_union,
          ha1, ha2]
          constructor
          · rintro ((hwV | ⟨i, hi, hwi⟩) | ⟨i, hi, hwi⟩)
            · rcases hSne with ⟨i₀, hi₀⟩
              exact ⟨i₀, hi₀, (Finset.mem_filter.mp (hVin w hwV hi₀)).2⟩
            · exact ⟨i, hS₁_sub hi, hwi⟩
            · exact ⟨i, hS₂_sub hi, hwi⟩
          · rintro ⟨i, hi, hwi⟩
            by_cases hi1 : i ∈ S₁
            · exact Or.inl (Or.inr ⟨i, hi1, hwi⟩)
            · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi1⟩, hwi⟩
        · have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
          have hun : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁_sub
          have hpermS : (S₁.toList ++ S₂.toList).Perm S.toList := by
            refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun i => ?_
            · rw [List.nodup_append]
              exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb heq => by
                subst heq
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)⟩
            · simp only [List.mem_append, Finset.mem_toList, ← hun, Finset.mem_union]
          rw [ConnexTree.toGJT_binary, GJTTree.atoms_binary]
          exact (hp1.append hp2).trans (by rw [← List.map_append]; exact hpermS.map _)
      · -- No free variables remain in `S \ V`! Make a frontier guarded GJT with root `V`.
        rcases build_guarded_gjt Q hqh.1 _ S V hSne (hVsub.trans hfv_sub_body) hVin hVout le_rfl
          with ⟨t, hval, hr, hall, hp⟩
        refine ⟨.frontier t, hval, hr, fun w => ?_, hall, hp⟩
        simp only [ConnexTree.connexVars_frontier,
          hr]
        constructor
        · exact Or.inl
        · rintro (hwV | ⟨hwF, i, hi, hwi⟩)
          · exact hwV
          · by_contra hwV
            exact hcne ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwF, hwV⟩,
              ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩, hi⟩⟩⟩⟩

/-- **Sharp Characterization of `prop:q-hierarchical-iff-guarded-query-plan`**: A CQ `Q` (of any
arity!) satisfies all-atom q-hierarchicality (`Q.IsAllAtomQHierarchical`) if and only if it admits
a syntactic guarded query plan. -/
public theorem prop_allAtom_q_hierarchical_iff_guarded_qp (Q : CQ arity C Voc) :
    Q.IsAllAtomQHierarchical ↔ Q.HasSyntacticGuardedQP := by
  classical
  constructor
  · intro hqh
    have hSne : (Finset.univ : Finset (Fin Q.atoms.length)).Nonempty :=
      ⟨⟨0, List.length_pos_of_ne_nil Q.atoms_nonempty⟩, Finset.mem_univ _⟩
    rcases build_guarded_qp Q hqh _ Finset.univ ∅ hSne (Finset.empty_subset _)
      (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ _ _ => Finset.subset_univ _) le_rfl
      with ⟨ct, hval, _, hcon, _, hp⟩
    refine ⟨ct, hval, ?_, ?_⟩
    · have huniv : (Finset.univ : Finset (Fin Q.atoms.length)).toList.Perm
          (List.finRange Q.atoms.length) := by
        refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          (List.nodup_finRange _)).mpr fun i => by simp
      have hmap :
          (Finset.univ.toList.map fun i : Fin Q.atoms.length => Q.atoms[i]).Perm Q.atoms := by
        simpa [List.ofFn_eq_map, Fin.getElem_fin] using
          huniv.map fun i : Fin Q.atoms.length => Q.atoms[i.val]
      exact hp.trans hmap
    · ext w; rw [hcon]
      simp only [Finset.notMem_empty, Finset.mem_univ, true_and, false_or]
      constructor
      · exact And.left
      · intro hw
        have hwb : w ∈ atomsVars Q.atoms := by
          have hw' := hw; rw [CQ.freeVars_eq, Q.headVars_eq_free] at hw'
          exact (Finset.mem_sdiff.mp hw').1
        rcases mem_atomsVars_iff.mp hwb with ⟨a, ha, hwa⟩
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
        exact ⟨hw, ⟨k, hk⟩, hwa⟩
  · rintro ⟨ct, hval, hperm, hcon⟩
    rcases perm_to_finEquiv hperm with ⟨e, he⟩
    have hmem_e : ∀ (i : Fin Q.atoms.length) (x : Var),
        x ∈ (Q.atoms[i]).vars ↔ x ∈ (ct.toGJT.atoms[e.symm i]).vars := by
      intro i x
      have h := he (e.symm i); simp only [Equiv.apply_symm_apply] at h; rw [h]
    constructor
    · intro x y
      rcases guarded_gjt_laminar ct.toGJT hval x y with h | h | h
      · left; intro i hi
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hmem_e i y).mpr (h (e.symm i) ((hmem_e i x).mp hi))
      · right; left; intro i hi
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hmem_e i x).mpr (h (e.symm i) ((hmem_e i y).mp hi))
      · right; right; rw [Finset.disjoint_left]; intro i hxi hyi
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hyi
        exact h (e.symm i) ⟨(hmem_e i x).mp hxi, (hmem_e i y).mp hyi⟩
    · intro x y hx hss
      have hx' : x ∈ ct.connexVars := hcon.symm ▸ hx
      have hsub : ∀ j : Fin ct.toGJT.atoms.length,
          x ∈ (ct.toGJT.atoms[j]).vars → y ∈ (ct.toGJT.atoms[j]).vars := by
        intro j hj
        have hi : e j ∈ Q.allAtomIndices x := by
          simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and, he j]
          exact hj
        have hyi := hss.subset hi
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and, he j] at hyi
        exact hyi
      have hstrict : ∃ j : Fin ct.toGJT.atoms.length,
          y ∈ (ct.toGJT.atoms[j]).vars ∧ x ∉ (ct.toGJT.atoms[j]).vars := by
        rcases Finset.exists_of_ssubset hss with ⟨i, hyi, hxi⟩
        simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hyi hxi
        exact ⟨e.symm i, (hmem_e i y).mp hyi, fun h => hxi ((hmem_e i x).mpr h)⟩
      exact hcon ▸ guarded_connex_strict_sup ct hval hx' hsub hstrict

end QHierarchicalIffGuardedQP

section CoveredIneqCounterexample

/-- **Counterexample to Literal `prop:q-hierarchical-iff-guarded-query-plan`**:
The binary CQ `Q : H(x,y) ← R(x,y) ∧ x ≤ c ∧ y ≤ c` is relationally q-hierarchical
(`Q.IsQHierarchical`), yet has NO syntactic guarded query plan (since `allAtomIndices x = {0, 1}`
and `allAtomIndices y = {0, 2}` are neither comparable nor disjoint). -/
public theorem covered_ineq_q_hierarchical_counterexample :
    ∃ (Q : CQ cexArity Unit cexVoc),
      Q.IsBinary ∧ Q.IsQHierarchical ∧ ¬ Q.HasSyntacticGuardedQP := by
  let x : Var := 0; let y : Var := 1
  let aR : CQAtom cexArity Unit := .rel .R ![x, y]
  let ax : CQAtom cexArity Unit := .le x (.sym ())
  let ay : CQAtom cexArity Unit := .le y (.sym ())
  let Q : CQ cexArity Unit cexVoc := {
    head := .H
    head_not_mem := by simp [cexVoc_rels]
    headVars := ![x, y]
    boundVars := []
    atoms := [aR, ax, ay]
    atoms_nonempty := by simp
    atoms_overVoc := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [aR, ax, ay, CQAtom.OverVoc_eq, cexVoc_rels,
        cexVoc_consts]
    headVars_eq_free := by
      ext w; simp [aR, ax, ay, CQAtom.vars_eq, x, y, Fin.exists_fin_two] }
  have hbin : Q.IsBinary := by
    refine ⟨le_rfl, fun a ha => ?_⟩
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [aR, ax, ay, CQAtom.IsBinary_eq, cexArity_eq]
  have hqh : Q.IsQHierarchical := by
    have hrel : ∀ w : Var, Q.relAtomIndices w = if w = x ∨ w = y then {⟨0, by decide⟩} else ∅ := by
      intro w; ext i; fin_cases i
      · simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hw : w = x ∨ w = y
        · rcases hw with rfl | rfl <;>
            simp [Q, aR, CQAtom.isRel_eq, CQAtom.vars_eq, x, y]
        · push Not at hw
          simp [Q, aR, CQAtom.isRel_eq, CQAtom.vars_eq, x, y, hw.1, hw.2, hw.1.symm, hw.2.symm]
      · simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp [Q, ax, CQAtom.isRel_eq]
      · simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp [Q, ay, CQAtom.isRel_eq]
    refine ⟨fun u v => ?_, fun u v _ hss => ?_⟩
    · rw [hrel u, hrel v]; split_ifs <;> simp
    · rw [hrel u, hrel v] at hss
      by_cases hu : u = x ∨ u = y <;> by_cases hv : v = x ∨ v = y <;>
        simp only [hu, hv, ↓reduceIte] at hss
      · exact absurd hss (lt_irrefl _)
      · exact absurd hss (by simp)
      · rcases hv with rfl | rfl <;> simp [Q, CQ.freeVars_eq, x, y]
      · exact absurd hss (lt_irrefl _)
  have hnot_gqp : ¬ Q.HasSyntacticGuardedQP := by
    intro hgqp
    have hall := (prop_allAtom_q_hierarchical_iff_guarded_qp Q).mpr hgqp
    have hx0 : (⟨0, by decide⟩ : Fin 3) ∈ Q.allAtomIndices x := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Q, aR, CQAtom.vars_eq, x]
    have hy0 : (⟨0, by decide⟩ : Fin 3) ∈ Q.allAtomIndices y := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Q, aR, CQAtom.vars_eq, y]
    have hx1 : (⟨1, by decide⟩ : Fin 3) ∈ Q.allAtomIndices x := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Q, ax, CQAtom.vars_eq, x]
    have hy1 : (⟨1, by decide⟩ : Fin 3) ∉ Q.allAtomIndices y := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Q, ax, CQAtom.vars_eq, x, y]
    have hx2 : (⟨2, by decide⟩ : Fin 3) ∉ Q.allAtomIndices x := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Q, ay, CQAtom.vars_eq, x, y]
    have hy2 : (⟨2, by decide⟩ : Fin 3) ∈ Q.allAtomIndices y := by
      simp only [CQ.allAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Q, ay, CQAtom.vars_eq, x, y]
    rcases hall.1 x y with hxy | hyx | hd
    · exact hy1 (hxy hx1)
    · exact hx2 (hyx hy2)
    · exact Finset.disjoint_left.mp hd hx0 hy0
  exact ⟨Q, hbin, hqh, hnot_gqp⟩

end CoveredIneqCounterexample

section SplitInvariance

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Helper: every list is a permutation of `l.filter p ++ l.filter (!p ·)`. -/
private theorem list_perm_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter fun a => !p a) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

/-- Helper: adding a finite list of unary (`|bag| ≤ 1`) bags to a nonempty join tree preserves
existence of a join tree. -/
private theorem joinTree_append_unary {n m : ℕ} (base : Fin n → Finset Var)
    (extra : Fin m → Finset Var) (hn : 0 < n) (hunary : ∀ j : Fin m, (extra j).card ≤ 1)
    (hjt : ∃ T : SimpleGraph (Fin n), CQ.IsJoinTree base T) :
    ∃ T' : SimpleGraph (Fin (n + m)), CQ.IsJoinTree (Fin.append base extra) T' := by
  classical
  induction m with
  | zero =>
    rcases hjt with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    convert hT using 1
    funext i
    have hi : i = Fin.castAdd 0 i := Fin.ext rfl
    conv_lhs => rw [hi, Fin.append_left]
  | succ k ih =>
    let extra' : Fin k → Finset Var := fun j => extra j.castSucc
    rcases ih extra' (fun j => hunary j.castSucc) with ⟨Tk, hTk⟩
    let b := extra (Fin.last k)
    let hasShare := ∃ u : Fin (n + k), (b ∩ Fin.append base extra' u).Nonempty
    let u₀ : Fin (n + k) := if h : hasShare then h.choose else ⟨0, by omega⟩
    have hshared : ∀ z ∈ b, (∃ v : Fin (n + k), z ∈ Fin.append base extra' v) →
        z ∈ Fin.append base extra' u₀ := by
      intro z hz ⟨v, hv⟩
      have hs : hasShare := ⟨v, ⟨z, Finset.mem_inter.mpr ⟨hz, hv⟩⟩⟩
      have hu : (b ∩ Fin.append base extra' u₀).Nonempty := by
        simp only [u₀, hs, ↓reduceDIte]; exact hs.choose_spec
      rcases hu with ⟨z', hz'⟩
      have hzz' : z = z' :=
        Finset.card_le_one.mp (hunary (Fin.last k)) z hz z' (Finset.mem_inter.mp hz').1
      exact hzz' ▸ (Finset.mem_inter.mp hz').2
    have hjt_opt := addLeafGraph_isJoinTreeOn hTk u₀ b hshared
    let e : Option (Fin (n + k)) ≃ Fin (n + (k + 1)) := {
      toFun := fun | none => Fin.last (n + k) | some i => i.castSucc
      invFun := fun i => if h : i.val < n + k then some ⟨i.val, h⟩ else none
      left_inv := fun x => by cases x with | none => simp | some i => simp [i.isLt]
      right_inv := fun i => by
        dsimp only; split_ifs with h
        · exact Fin.ext rfl
        · apply Fin.ext; have := i.isLt; simp; omega }
    have hbags : Option.elim' b (Fin.append base extra') ∘ e.symm = Fin.append base extra := by
      funext i
      dsimp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk]
      split_ifs with hlt
      · simp only [Option.elim'_some]
        by_cases h1 : i.val < n
        · have hL1 : (⟨i.val, hlt⟩ : Fin (n + k)) = Fin.castAdd k ⟨i.val, h1⟩ := Fin.ext rfl
          have hL2 : i = Fin.castAdd (k + 1) ⟨i.val, h1⟩ := Fin.ext rfl
          rw [hL1, Fin.append_left]
          conv_rhs => rw [hL2, Fin.append_left]
        · have hk1 : i.val - n < k := by omega
          have hk2 : i.val - n < k + 1 := by omega
          have hR1 : (⟨i.val, hlt⟩ : Fin (n + k)) = Fin.natAdd n ⟨i.val - n, hk1⟩ :=
            Fin.ext (by dsimp; omega)
          have hR2 : i = Fin.natAdd n ⟨i.val - n, hk2⟩ := Fin.ext (by dsimp; omega)
          rw [hR1, Fin.append_right]
          conv_rhs => rw [hR2, Fin.append_right]
          rfl
      · simp only [Option.elim'_none, b]
        have hi : i.val = n + k := by have := i.isLt; omega
        have hR : i = Fin.natAdd n (Fin.last k) := Fin.ext (by simp [hi])
        rw [hR, Fin.append_right]
    refine ⟨(addLeafGraph Tk u₀).map e.toEmbedding, ?_⟩
    rw [← isJoinTreeOn_iff_cq, ← hbags]; exact hjt_opt.mapEquiv e

/-- Helper: erasing all vertices outside a nonempty subset `K ⊆ Fin n` whose complement consists
entirely of unary (`|bag| ≤ 1`) vertices preserves existence of a join tree. -/
private theorem joinTree_filter_unary {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (bags : V → Finset Var) (K : Finset V) (hKne : K.Nonempty)
    (hunary : ∀ v, v ∉ K → (bags v).card ≤ 1)
    (hcard : (Finset.univ \ K).card ≤ k)
    (hjt : ∃ T : SimpleGraph V, IsJoinTreeOn bags T) :
    ∃ T' : SimpleGraph { v : V // v ∈ K }, IsJoinTreeOn (fun v => bags v.1) T' := by
  classical
  induction k generalizing V with
  | zero =>
    have hall : ∀ v : V, v ∈ K := by
      intro v; by_contra hv
      have hpos : 0 < (Finset.univ \ K).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
      omega
    rcases hjt with ⟨T, hT⟩
    let e : V ≃ { v : V // v ∈ K } := {
      toFun := fun v => ⟨v, hall v⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact ⟨T.map e.toEmbedding, hT.mapEquiv e⟩
  | succ m ih =>
    by_cases hne : (Finset.univ \ K).Nonempty
    · rcases hne with ⟨v₀, hv₀⟩
      have hv₀_not : v₀ ∉ K := (Finset.mem_sdiff.mp hv₀).2
      rcases hKne with ⟨k₀, hk₀⟩
      have hgt : 1 < Fintype.card V := by
        have hne_vk : v₀ ≠ k₀ := fun h => hv₀_not (h ▸ hk₀)
        exact Fintype.one_lt_card_iff.mpr ⟨v₀, k₀, hne_vk⟩
      rcases hjt with ⟨T, hT⟩
      rcases eraseUnaryVertex_isJoinTreeOn hT v₀ (hunary v₀ hv₀_not) hgt with ⟨T₁, hT₁⟩
      let K₁ : Finset { v : V // v ≠ v₀ } := Finset.univ.filter fun x => x.1 ∈ K
      have hK₁_ne : K₁.Nonempty := ⟨⟨k₀, fun h => hv₀_not (h ▸ hk₀)⟩, by simp [K₁, hk₀]⟩
      have hcard₁ : (Finset.univ \ K₁).card ≤ m := by
        have hsub : (Finset.univ \ K₁).image Subtype.val ⊆ (Finset.univ \ K).erase v₀ := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have hy_not : y.1 ∉ K := by simpa [K₁] using (Finset.mem_sdiff.mp hy).2
          exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_not⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_of_mem hv₀] at hle
        omega
      rcases ih (fun x => bags x.1) K₁ hK₁_ne
        (fun x hx => hunary x.1 (by simpa [K₁] using hx)) hcard₁ ⟨T₁, hT₁⟩ with ⟨T', hT'⟩
      let e : { x : { v : V // v ≠ v₀ } // x ∈ K₁ } ≃ { v : V // v ∈ K } := {
        toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun v => ⟨⟨v.1, fun h => hv₀_not (h ▸ v.2)⟩, by simp [K₁, v.2]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      exact ⟨T'.map e.toEmbedding, hT'.mapEquiv e⟩
    · have hall : ∀ v : V, v ∈ K := by
        intro v; by_contra hv
        exact hne ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
      rcases hjt with ⟨T, hT⟩
      let e : V ≃ { v : V // v ∈ K } := {
        toFun := fun v => ⟨v, hall v⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      exact ⟨T.map e.toEmbedding, hT.mapEquiv e⟩

/-- The relational part `Q_rel` of a CQ `Q` (Definition `def:split`), paired with any CQ `Qrel`
whose atoms are a permutation of `Q.atoms.filter CQAtom.isRel` and whose free variables are
precisely the covered free variables of `Q`. -/
@[expose] public def IsRelPart (Q Qrel : CQ arity C Voc) : Prop :=
  Qrel.atoms.Perm (Q.atoms.filter fun a => a.isRel) ∧
  ∀ x : Var, x ∈ Qrel.freeVars ↔ x ∈ Q.freeVars ∧ Q.IsCoveredVar x

/-- **Proposition (`prop:free-connex-equivalence`)**: If `Qrel` is the relational part of `Q`
(`Split(Q) = (Qrel, Qineq)`), then `Q` is free-connex if and only if `Qrel` is free-connex. -/
public theorem prop_free_connex_equivalence (Q Qrel : CQ arity C Voc)
    (hrel : IsRelPart Q Qrel) : Q.IsFreeConnex ↔ Qrel.IsFreeConnex := by
  classical
  have hrel_perm : Q.atoms.Perm (Qrel.atoms ++ Q.atoms.filter fun a => !a.isRel) :=
    (list_perm_filter_not (fun a : CQAtom arity C => a.isRel) Q.atoms).trans
      (hrel.1.symm.append_right _)
  rcases perm_to_finEquiv hrel_perm with ⟨eAll, heAll⟩
  let nR := Qrel.atoms.length
  let nI := (Q.atoms.filter fun a => !a.isRel).length
  have hnR_pos : 0 < nR := List.length_pos_of_ne_nil Qrel.atoms_nonempty
  have hlen_eq : Q.atoms.length = nR + nI := by
    have := hrel_perm.length_eq; rw [List.length_append] at this; exact this
  have hbag_ineq : ∀ j : Fin nI, ((Q.atoms.filter fun a => !a.isRel)[j]).vars.card ≤ 1 := by
    intro j
    have hj := List.mem_filter.mp (List.getElem_mem j.isLt)
    cases h : (Q.atoms.filter fun a => !a.isRel)[j.val] with
    | rel _ _ => rw [h] at hj; simp [CQAtom.isRel_eq] at hj
    | le _ _ => simp [CQAtom.vars_eq]
  let bagsR : Fin nR → Finset Var := fun i => (Qrel.atoms[i]).vars
  let bagsI : Fin nI → Finset Var := fun j => ((Q.atoms.filter fun a => !a.isRel)[j]).vars
  let bagsRQ : Fin (nR + 1) → Finset Var := Fin.snoc (α := fun _ => Finset Var) bagsR Q.freeVars
  have hhead_swap : (∃ T : SimpleGraph (Fin (nR + 1)), CQ.IsJoinTree bagsRQ T) ↔
      (∃ T : SimpleGraph (Fin (nR + 1)), CQ.IsJoinTree Qrel.headExtBags T) := by
    have hdiff_disj : ∀ z ∈ Q.freeVars, z ∉ Qrel.freeVars →
        ∀ i : Fin nR, z ∉ (Qrel.atoms[i]).vars := by
      intro z hz hnot i hzi
      apply hnot
      rw [hrel.2]
      have hmem : Qrel.atoms[i] ∈ Q.atoms.filter fun a => a.isRel :=
        hrel.1.subset (List.getElem_mem ..)
      exact ⟨hz, Qrel.atoms[i], (List.mem_filter.mp hmem).1, (List.mem_filter.mp hmem).2, hzi⟩
    have hsub : Qrel.freeVars ⊆ Q.freeVars := fun z hz => ((hrel.2 z).mp hz).1
    constructor
    · rintro ⟨T, hT⟩
      refine ⟨T, hT.1, fun z i j hi hj => ?_⟩
      have hi' : z ∈ bagsRQ i := by
        cases i using Fin.lastCases with
        | last =>
          change z ∈ Fin.snoc (α := fun _ => Finset Var) bagsR Q.freeVars (Fin.last nR)
          rw [Fin.snoc_last]
          exact hsub (by simpa [CQ.headExtBags_eq] using hi)
        | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hi
      have hj' : z ∈ bagsRQ j := by
        cases j using Fin.lastCases with
        | last =>
          change z ∈ Fin.snoc (α := fun _ => Finset Var) bagsR Q.freeVars (Fin.last nR)
          rw [Fin.snoc_last]
          exact hsub (by simpa [CQ.headExtBags_eq] using hj)
        | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hj
      rcases hT.2 z i j hi' hj' with ⟨w, hw⟩
      refine ⟨w, fun u hu => ?_⟩
      have hzu := hw u hu
      cases u using Fin.lastCases with
      | last =>
        simp only [CQ.headExtBags_eq, Fin.snoc_last]
        by_cases hzf : z ∈ Qrel.freeVars
        · exact hzf
        · exfalso
          have hzu' : z ∈ Q.freeVars := by
            change z ∈ Fin.snoc (α := fun _ => Finset Var) bagsR Q.freeVars (Fin.last nR) at hzu
            rwa [Fin.snoc_last] at hzu
          cases i using Fin.lastCases with
          | last => exact hzf (by simpa [CQ.headExtBags_eq] using hi)
          | cast k =>
            exact hdiff_disj z hzu' hzf k (by simpa [CQ.headExtBags_eq, nR] using hi)
      | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hzu
    · rintro ⟨T, hT⟩
      refine ⟨T, hT.1, fun z i j hi hj => ?_⟩
      by_cases hzf : z ∈ Qrel.freeVars
      · have hi' : z ∈ Qrel.headExtBags i := by
          cases i using Fin.lastCases with
          | last => simpa [CQ.headExtBags_eq, nR] using hzf
          | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hi
        have hj' : z ∈ Qrel.headExtBags j := by
          cases j using Fin.lastCases with
          | last => simpa [CQ.headExtBags_eq, nR] using hzf
          | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hj
        rcases hT.2 z i j hi' hj' with ⟨w, hw⟩
        refine ⟨w, fun u hu => ?_⟩
        have hzu := hw u hu
        cases u using Fin.lastCases with
        | last =>
          simp only [bagsRQ, Fin.snoc_last]
          exact hsub (by simpa [CQ.headExtBags_eq, nR] using hzu)
        | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hzu
      · by_cases hzq : z ∈ Q.freeVars
        · have hiL : i = Fin.last nR := by
            cases i using Fin.lastCases with
            | last => rfl
            | cast k => exact absurd (by simpa [bagsRQ, bagsR] using hi) (hdiff_disj z hzq hzf k)
          have hjL : j = Fin.last nR := by
            cases j using Fin.lastCases with
            | last => rfl
            | cast k => exact absurd (by simpa [bagsRQ, bagsR] using hj) (hdiff_disj z hzq hzf k)
          subst hiL; subst hjL
          exact ⟨.nil, fun u hu => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu; exact hi⟩
        · have hi' : z ∈ Qrel.headExtBags i := by
            cases i using Fin.lastCases with
            | last => exact absurd (by simpa [bagsRQ] using hi) hzq
            | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hi
          have hj' : z ∈ Qrel.headExtBags j := by
            cases j using Fin.lastCases with
            | last => exact absurd (by simpa [bagsRQ] using hj) hzq
            | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hj
          rcases hT.2 z i j hi' hj' with ⟨w, hw⟩
          refine ⟨w, fun u hu => ?_⟩
          have hzu := hw u hu
          cases u using Fin.lastCases with
          | last => exact absurd (hsub (by simpa [CQ.headExtBags_eq, nR] using hzu)) hzq
          | cast k => simpa [bagsRQ, bagsR, CQ.headExtBags_eq, nR] using hzu
  let eFin : Fin Q.atoms.length ≃ Fin (nR + nI) :=
    eAll.trans (finCongr (List.length_append ..))
  have hbags_app : (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) ∘ eFin.symm =
      Fin.append bagsR bagsI := by
    funext i
    dsimp only [Function.comp_apply]
    rw [← heAll (eFin.symm i)]
    have hval : (eAll (eFin.symm i)).val = i.val := by simp [eFin]
    by_cases h1 : i.val < nR
    · have hiL : i = Fin.castAdd nI ⟨i.val, h1⟩ := Fin.ext rfl
      conv_rhs => rw [hiL, Fin.append_left]
      simp only [Fin.getElem_fin, bagsR, hval]
      rw [List.getElem_append_left h1]
    · have hge : nR ≤ i.val := Nat.le_of_not_lt h1
      have h2 : i.val - nR < nI := by have := i.isLt; omega
      have hiR : i = Fin.natAdd nR ⟨i.val - nR, h2⟩ := Fin.ext (by dsimp; omega)
      conv_rhs => rw [hiR, Fin.append_right]
      simp only [Fin.getElem_fin, bagsI, hval]
      rw [List.getElem_append_right hge]
  let eHead : Fin (Q.atoms.length + 1) ≃ Fin ((nR + 1) + nI) := {
    toFun := fun i =>
      if h : i.val < Q.atoms.length then
        let j := eFin ⟨i.val, h⟩
        if hj : j.val < nR then ⟨j.val, by omega⟩
        else ⟨j.val + 1, by have := j.isLt; omega⟩
      else ⟨nR, by omega⟩
    invFun := fun i =>
      if h1 : i.val < nR then (eFin.symm ⟨i.val, by omega⟩).castSucc
      else if h2 : i.val = nR then Fin.last Q.atoms.length
      else (eFin.symm ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc
    left_inv := fun i => by
      dsimp only
      by_cases h : i.val < Q.atoms.length
      · simp only [h, ↓reduceDIte]
        by_cases hj : (eFin ⟨i.val, h⟩).val < nR
        · simp only [hj, ↓reduceDIte]
          apply Fin.ext; dsimp only [Fin.val_castSucc]
          have : (⟨(eFin ⟨i.val, h⟩).val, by omega⟩ : Fin (nR + nI)) = eFin ⟨i.val, h⟩ :=
            Fin.ext rfl
          rw [this, Equiv.symm_apply_apply]
        · have hne : ¬ (eFin ⟨i.val, h⟩).val + 1 = nR := by omega
          have hlt : ¬ (eFin ⟨i.val, h⟩).val + 1 < nR := by omega
          simp only [hj, hlt, hne, ↓reduceDIte]
          apply Fin.ext; dsimp only [Fin.val_castSucc]
          have : (⟨(eFin ⟨i.val, h⟩).val + 1 - 1, by have := (eFin ⟨i.val, h⟩).isLt; omega⟩ :
              Fin (nR + nI)) = eFin ⟨i.val, h⟩ := Fin.ext (by dsimp)
          rw [this, Equiv.symm_apply_apply]
      · simp only [h, ↓reduceDIte, lt_self_iff_false]
        apply Fin.ext; have := i.isLt; simp; omega
    right_inv := fun i => by
      dsimp only
      by_cases h1 : i.val < nR
      · simp only [h1, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, Fin.eta, Equiv.apply_symm_apply]
      · by_cases h2 : i.val = nR
        · simp only [h2, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
          exact Fin.ext h2.symm
        · have hnot : ¬ (i.val - 1 < nR) := by omega
          simp only [h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, Fin.eta,
            Equiv.apply_symm_apply, hnot]
          apply Fin.ext; dsimp only; omega }
  have hbags_head : Q.headExtBags ∘ eHead.symm = Fin.append bagsRQ bagsI := by
    funext i
    dsimp only [Function.comp_apply, eHead, Equiv.coe_fn_symm_mk]
    by_cases h1 : i.val < nR
    · simp only [h1, ↓reduceDIte, CQ.headExtBags_eq, Fin.snoc_castSucc]
      have hba := congrFun hbags_app ⟨i.val, by omega⟩
      dsimp only [Function.comp_apply] at hba
      have hL1 : (⟨i.val, by omega⟩ : Fin (nR + nI)) = Fin.castAdd nI ⟨i.val, h1⟩ := Fin.ext rfl
      conv_rhs at hba => rw [hL1, Fin.append_left]
      have hL2 : i = Fin.castAdd nI (Fin.castSucc ⟨i.val, h1⟩) := Fin.ext rfl
      conv_rhs => rw [hL2, Fin.append_left]; dsimp only [bagsRQ]; rw [Fin.snoc_castSucc]
      exact hba
    · by_cases h2 : i.val = nR
      · simp only [h2, ↓reduceDIte, lt_self_iff_false, CQ.headExtBags_eq, Fin.snoc_last]
        have hL2 : i = Fin.castAdd nI (Fin.last nR) := Fin.ext (by simp [h2])
        conv_rhs => rw [hL2, Fin.append_left]; dsimp only [bagsRQ]; rw [Fin.snoc_last]
      · simp only [h1, h2, ↓reduceDIte, CQ.headExtBags_eq, Fin.snoc_castSucc]
        have h2' : i.val - 1 - nR < nI := by have := i.isLt; omega
        have hba := congrFun hbags_app ⟨i.val - 1, by have := i.isLt; omega⟩
        dsimp only [Function.comp_apply] at hba
        have hR1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (nR + nI)) =
            Fin.natAdd nR ⟨i.val - 1 - nR, h2'⟩ := Fin.ext (by dsimp; omega)
        conv_rhs at hba => rw [hR1, Fin.append_right]
        have hR2 : i = Fin.natAdd (nR + 1) ⟨i.val - 1 - nR, h2'⟩ := Fin.ext (by dsimp; omega)
        conv_rhs => rw [hR2, Fin.append_right]
        exact hba
  constructor
  · rintro ⟨⟨T, hT⟩, ⟨T', hT'⟩⟩
    have hT_app : IsJoinTreeOn (Fin.append bagsR bagsI) (T.map eFin.toEmbedding) := by
      rw [← hbags_app]; exact (isJoinTreeOn_iff_cq.mpr hT).mapEquiv eFin
    let KR : Finset (Fin (nR + nI)) := Finset.univ.filter fun i => i.val < nR
    have hKR_ne : KR.Nonempty := ⟨⟨0, by omega⟩, by simp [KR, hnR_pos]⟩
    rcases joinTree_filter_unary _ _ KR hKR_ne (fun v hv => by
        have hge : ¬ v.val < nR := by simpa [KR] using hv
        have h2 : v.val - nR < nI := by have := v.isLt; omega
        have hvR : v = Fin.natAdd nR ⟨v.val - nR, h2⟩ := Fin.ext (by dsimp; omega)
        rw [hvR, Fin.append_right]
        exact hbag_ineq _) le_rfl ⟨_, hT_app⟩ with ⟨TR, hTR⟩
    let eR : { v : Fin (nR + nI) // v ∈ KR } ≃ Fin nR := {
      toFun := fun v => ⟨v.1.val, (Finset.mem_filter.mp v.2).2⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, by simp [KR, i.isLt]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have hacyc_rel : Qrel.IsAcyclic := by
      refine ⟨TR.map eR.toEmbedding, ?_⟩
      rw [← isJoinTreeOn_iff_cq]
      convert hTR.mapEquiv eR using 1
      funext i
      have hiL : (eR.symm i).1 = Fin.castAdd nI i := Fin.ext rfl
      dsimp only [Function.comp_apply]
      rw [hiL, Fin.append_left]
    have hT'_app : IsJoinTreeOn (Fin.append bagsRQ bagsI) (T'.map eHead.toEmbedding) := by
      rw [← hbags_head]; exact (isJoinTreeOn_iff_cq.mpr hT').mapEquiv eHead
    let KRH : Finset (Fin ((nR + 1) + nI)) := Finset.univ.filter fun i => i.val < nR + 1
    have hKRH_ne : KRH.Nonempty := ⟨⟨0, by omega⟩, by simp [KRH]⟩
    rcases joinTree_filter_unary _ _ KRH hKRH_ne (fun v hv => by
        have hge : ¬ v.val < nR + 1 := by simpa [KRH] using hv
        have h2 : v.val - (nR + 1) < nI := by have := v.isLt; omega
        have hvR : v = Fin.natAdd (nR + 1) ⟨v.val - (nR + 1), h2⟩ := Fin.ext (by dsimp; omega)
        rw [hvR, Fin.append_right]
        exact hbag_ineq _) le_rfl ⟨_, hT'_app⟩ with ⟨TRH, hTRH⟩
    let eRH : { v : Fin ((nR + 1) + nI) // v ∈ KRH } ≃ Fin (nR + 1) := {
      toFun := fun v => ⟨v.1.val, (Finset.mem_filter.mp v.2).2⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, by have := i.isLt; simp [KRH]; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have hhead_rel_Q : ∃ T : SimpleGraph (Fin (nR + 1)), CQ.IsJoinTree bagsRQ T := by
      refine ⟨TRH.map eRH.toEmbedding, ?_⟩
      rw [← isJoinTreeOn_iff_cq]
      convert hTRH.mapEquiv eRH using 1
      funext i
      have hiL : (eRH.symm i).1 = Fin.castAdd nI i := Fin.ext rfl
      dsimp only [Function.comp_apply]
      rw [hiL, Fin.append_left]
    exact ⟨hacyc_rel, hhead_swap.mp hhead_rel_Q⟩
  · rintro ⟨hacyc_rel, hhead_rel⟩
    rcases joinTree_append_unary bagsR bagsI hnR_pos hbag_ineq hacyc_rel with ⟨T, hT⟩
    have hacyc_Q : Q.IsAcyclic := by
      refine ⟨T.map eFin.symm.toEmbedding, ?_⟩
      rw [← isJoinTreeOn_iff_cq]
      have h := (isJoinTreeOn_iff_cq.mpr hT).mapEquiv eFin.symm
      rw [Equiv.symm_symm] at h
      convert h using 1
      funext i; rw [← hbags_app]; simp
    have hhead_Q0 := hhead_swap.mpr hhead_rel
    rcases joinTree_append_unary bagsRQ bagsI (Nat.succ_pos _) hbag_ineq hhead_Q0 with ⟨T', hT'⟩
    refine ⟨hacyc_Q, T'.map eHead.symm.toEmbedding, ?_⟩
    rw [← isJoinTreeOn_iff_cq]
    have h := (isJoinTreeOn_iff_cq.mpr hT').mapEquiv eHead.symm
    rw [Equiv.symm_symm] at h
    convert h using 1
    funext i; rw [← hbags_head]; simp

/-- Covered q-hierarchical condition: `Q` is hierarchical on relational atoms, and for every
covered free variable `x` (`(Q.relAtomIndices x).Nonempty`), any variable `y` strictly containing
`x`'s relational atoms is also free. -/
@[expose] public def CQ.IsCoveredQHierarchical (Q : CQ arity C Voc) : Prop :=
  (∀ x y : Var, Q.relAtomIndices x ⊆ Q.relAtomIndices y ∨
    Q.relAtomIndices y ⊆ Q.relAtomIndices x ∨
    Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y)) ∧
  (∀ x y : Var, x ∈ Q.freeVars → (Q.relAtomIndices x).Nonempty →
    Q.relAtomIndices x ⊂ Q.relAtomIndices y → y ∈ Q.freeVars)

/-- **Sharp Corollary (`cor:query-with-ineq-q-hierarhical-if-rel-is`, covered version)**:
If `Qrel` is the relational part of `Q` (`Split(Q) = (Qrel, Qineq)`), then `Q` satisfies
`IsCoveredQHierarchical` if and only if `Qrel` is q-hierarchical. -/
public theorem cor_query_with_ineq_covered_q_hierarchical_iff (Q Qrel : CQ arity C Voc)
    (hrel : IsRelPart Q Qrel) : Q.IsCoveredQHierarchical ↔ Qrel.IsQHierarchical := by
  classical
  rcases perm_to_finEquiv hrel.1 with ⟨e, he⟩
  have hrel_all : ∀ i : Fin Qrel.atoms.length, (Qrel.atoms[i]).isRel = true := fun i =>
    (List.mem_filter.mp (hrel.1.subset (List.getElem_mem i.isLt))).2
  have hbij : ∃ f : { i : Fin Q.atoms.length // (Q.atoms[i]).isRel = true } ≃ Fin Qrel.atoms.length,
      ∀ i, Qrel.atoms[f i] = Q.atoms[i.1] := by
    have hflt : ∀ (l : List (CQAtom arity C)),
        ∃ g : { i : Fin l.length // (l[i]).isRel = true } ≃ Fin (l.filter fun a => a.isRel).length,
          ∀ i, (l.filter fun a => a.isRel)[g i] = l[i.1] := by
      intro l
      induction l with
      | nil => exact ⟨⟨fun i => Fin.elim0 i.1, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i.1, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i.1⟩
      | cons a rest ih =>
        rcases ih with ⟨g, hg⟩
        have hget : ∀ (l₁ l₂ : List (CQAtom arity C)) (hl : l₁ = l₂) (j : Fin l₁.length),
            l₂[finCongr (congrArg List.length hl) j] = l₁[j] := by
          rintro l₁ _ rfl j; rfl
        cases ha : a.isRel
        · have hfl : (a :: rest).filter (fun x => x.isRel) = rest.filter (fun x => x.isRel) := by
            simp [ha]
          let g' : { i : Fin (a :: rest).length // ((a :: rest)[i]).isRel = true } ≃
              Fin (rest.filter fun x => x.isRel).length := {
            toFun := fun ⟨⟨k, hk⟩, hi⟩ =>
              match k with
              | 0 => absurd (ha.symm.trans hi) Bool.false_ne_true
              | m + 1 => g ⟨⟨m, by simp at hk; omega⟩, hi⟩
            invFun := fun i =>
              let j := g.symm i
              ⟨j.1.succ, j.2⟩
            left_inv := fun ⟨⟨k, hk⟩, hi⟩ => by
              match k with
              | 0 => exact absurd (ha.symm.trans hi) Bool.false_ne_true
              | m + 1 => simp
            right_inv := fun i => by simp }
          refine ⟨g'.trans (finCongr (congrArg List.length hfl.symm)), fun ⟨⟨k, hk⟩, hi⟩ => ?_⟩
          refine (hget _ _ hfl.symm (g' ⟨⟨k, hk⟩, hi⟩)).trans ?_
          cases k with
          | zero => exact absurd (ha.symm.trans hi) Bool.false_ne_true
          | succ m => exact hg ⟨⟨m, by simp at hk; omega⟩, hi⟩
        · have hfl : (a :: rest).filter (fun x => x.isRel) =
              a :: rest.filter (fun x => x.isRel) := by simp [ha]
          let g' : { i : Fin (a :: rest).length // ((a :: rest)[i]).isRel = true } ≃
              Fin (a :: rest.filter fun x => x.isRel).length := {
            toFun := fun ⟨i, hi⟩ =>
              if h0 : i.val = 0 then ⟨0, by simp⟩
              else (g ⟨⟨i.val - 1, by have := i.isLt; simp at this; omega⟩, by
                have := i.isLt; simp at this
                cases i with
                | mk k hk =>
                  match k with
                  | 0 => exact absurd rfl h0
                  | m + 1 => exact hi⟩).succ
            invFun := fun i =>
              if h0 : i.val = 0 then ⟨⟨0, by simp⟩, ha⟩
              else
                let j := g.symm ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩
                ⟨j.1.succ, j.2⟩
            left_inv := fun ⟨⟨k, hk⟩, hi⟩ => by
              apply Subtype.ext; apply Fin.ext
              match k with
              | 0 => simp
              | m + 1 => simp
            right_inv := fun ⟨k, hk⟩ => by
              apply Fin.ext
              match k with
              | 0 => simp
              | m + 1 => simp }
          refine ⟨g'.trans (finCongr (congrArg List.length hfl.symm)), fun ⟨⟨k, hk⟩, hi⟩ => ?_⟩
          refine (hget _ _ hfl.symm (g' ⟨⟨k, hk⟩, hi⟩)).trans ?_
          cases k with
          | zero => rfl
          | succ m => exact hg ⟨⟨m, by simp at hk; omega⟩, hi⟩
    rcases hflt Q.atoms with ⟨g, hg⟩
    refine ⟨g.trans e.symm, fun i => ?_⟩
    have h := he (e.symm (g i))
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm.trans (hg i)
  rcases hbij with ⟨f, hf⟩
  have hsub_iff : ∀ x y, Q.relAtomIndices x ⊆ Q.relAtomIndices y ↔
      Qrel.relAtomIndices x ⊆ Qrel.relAtomIndices y := by
    intro x y; constructor
    · intro h j hj
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hi : (f.symm j).1 ∈ Q.relAtomIndices x := by
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq := hf (f.symm j); simp only [Equiv.apply_symm_apply] at heq
        exact ⟨(f.symm j).2, heq ▸ hj.2⟩
      have hyi := h hi
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hyi
      have heq := hf (f.symm j); simp only [Equiv.apply_symm_apply] at heq
      exact ⟨hrel_all j, heq.symm ▸ hyi.2⟩
    · intro h i hi
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hj : f ⟨i, hi.1⟩ ∈ Qrel.relAtomIndices x := by
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and, hf]
        exact ⟨hi.1, hi.2⟩
      have hyj := h hj
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and, hf] at hyj
      exact ⟨hi.1, hyj.2⟩
  have hdisj_iff : ∀ x y, Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y) ↔
      Disjoint (Qrel.relAtomIndices x) (Qrel.relAtomIndices y) := by
    intro x y; rw [Finset.disjoint_left, Finset.disjoint_left]; constructor
    · intro h j hjx hjy
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hjx hjy
      have heq := hf (f.symm j); simp only [Equiv.apply_symm_apply] at heq
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.symm j).2, heq ▸ hjx.2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.symm j).2, heq ▸ hjy.2⟩)
    · intro h i hix hiy
      simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_all _, (hf ⟨i, hix.1⟩).symm ▸ hix.2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_all _, (hf ⟨i, hix.1⟩).symm ▸ hiy.2⟩)
  have hss_iff : ∀ x y, Q.relAtomIndices x ⊂ Q.relAtomIndices y ↔
      Qrel.relAtomIndices x ⊂ Qrel.relAtomIndices y := fun x y => by
    rw [Finset.ssubset_def, Finset.ssubset_def, hsub_iff x y, hsub_iff y x]
  have hcov_of_ne : ∀ y, (Q.relAtomIndices y).Nonempty → Q.IsCoveredVar y := by
    rintro y ⟨i, hi⟩
    simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨Q.atoms[i], List.getElem_mem .., hi.1, hi.2⟩
  have hne_of_cov : ∀ y, Q.IsCoveredVar y → (Q.relAtomIndices y).Nonempty := by
    rintro y ⟨a, ha, hrel_a, hya⟩
    rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_a, hya⟩⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y => ?_, fun x y hx hss => ?_⟩
    · rcases h1 x y with h | h | h
      · exact Or.inl ((hsub_iff x y).mp h)
      · exact Or.inr (Or.inl ((hsub_iff y x).mp h))
      · exact Or.inr (Or.inr ((hdisj_iff x y).mp h))
    · have hxmem := (hrel.2 x).mp hx
      have hssQ := (hss_iff x y).mpr hss
      have hyQ : y ∈ Q.freeVars := h2 x y hxmem.1 (hne_of_cov x hxmem.2) hssQ
      have hy_ne : (Q.relAtomIndices y).Nonempty := by
        rcases Finset.exists_of_ssubset hssQ with ⟨i, hi, _⟩; exact ⟨i, hi⟩
      exact (hrel.2 y).mpr ⟨hyQ, hcov_of_ne y hy_ne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y => ?_, fun x y hx hxne hss => ?_⟩
    · rcases h1 x y with h | h | h
      · exact Or.inl ((hsub_iff x y).mpr h)
      · exact Or.inr (Or.inl ((hsub_iff y x).mpr h))
      · exact Or.inr (Or.inr ((hdisj_iff x y).mpr h))
    · have hxR : x ∈ Qrel.freeVars := (hrel.2 x).mpr ⟨hx, hcov_of_ne x hxne⟩
      have hyR := h2 x y hxR ((hss_iff x y).mp hss)
      exact ((hrel.2 y).mp hyR).1

/-- **Sharp Corollary (`cor:query-with-ineq-q-hierarhical-if-rel-is`)**:
1. Unconditionally, `Q.IsQHierarchical → Qrel.IsQHierarchical`.
2. Conversely, if either every free variable of `Q` is covered or every covered variable of `Q` is
   free, then `Q.IsQHierarchical ↔ Qrel.IsQHierarchical`. -/
public theorem cor_query_with_ineq_q_hierarchical_if_rel_is (Q Qrel : CQ arity C Voc)
    (hrel : IsRelPart Q Qrel) :
    (Q.IsQHierarchical → Qrel.IsQHierarchical) ∧
    (((∀ x ∈ Q.freeVars, Q.IsCoveredVar x) ∨ (∀ y, Q.IsCoveredVar y → y ∈ Q.freeVars)) →
      (Q.IsQHierarchical ↔ Qrel.IsQHierarchical)) := by
  have hcov := cor_query_with_ineq_covered_q_hierarchical_iff Q Qrel hrel
  have hf : Q.IsQHierarchical → Qrel.IsQHierarchical := fun hQ =>
    hcov.mp ⟨hQ.1, fun x y hx _ hss => hQ.2 x y hx hss⟩
  refine ⟨hf, fun hside => ⟨hf, fun hQrel => ?_⟩⟩
  rcases hcov.mpr hQrel with ⟨h1, h2⟩
  refine ⟨h1, fun x y hx hss => ?_⟩
  rcases hside with hall_free | hall_cov
  · rcases hall_free x hx with ⟨a, ha, hrel_a, hxa⟩
    rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
    exact h2 x y hx ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_a, hxa⟩⟩ hss
  · rcases Finset.exists_of_ssubset hss with ⟨i, hi, _⟩
    simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hall_cov y ⟨Q.atoms[i], List.getElem_mem .., hi.1, hi.2⟩

/-- Relation symbols for the uncovered-free-variable q-hierarchical counterexample. -/
public inductive UexRel where | H | Hrel | R deriving DecidableEq

/-- Arities of relation symbols in the uncovered-free-variable counterexample. -/
public abbrev uexArity : UexRel → ℕ := fun | .H => 1 | .Hrel => 0 | .R => 1

/-- Vocabulary for the uncovered-free-variable q-hierarchical counterexample. -/
@[expose] public def uexVoc : Vocab uexArity Unit where
  rels := {.R}
  consts := {.one, .sym ()}
  one_mem := by simp

/-- **Counterexample to Literal `cor:query-with-ineq-q-hierarhical-if-rel-is`**:
The query `Q : H(x) ← ∃ y. R(y) ∧ x ≤ 1` has relational part `Qrel : H_rel() ← ∃ y. R(y)`.
`Qrel` is q-hierarchical (its free variable set is empty), yet `Q` is NOT q-hierarchical under the
literal relational-atom definition because `x ∈ Q.freeVars` has `Q.relAtomIndices x = ∅ ⊂ {0} =
Q.relAtomIndices y` while `y ∉ Q.freeVars`. -/
public theorem uncovered_free_q_hierarchical_counterexample :
    ∃ (Q Qrel : CQ uexArity Unit uexVoc),
      IsRelPart Q Qrel ∧ Qrel.IsQHierarchical ∧ ¬ Q.IsQHierarchical := by
  let x : Var := 0; let y : Var := 1
  let aR : CQAtom uexArity Unit := .rel .R ![y]
  let ax : CQAtom uexArity Unit := .le x .one
  let Q : CQ uexArity Unit uexVoc := {
    head := .H
    head_not_mem := by simp [uexVoc]
    headVars := ![x]
    boundVars := [y]
    atoms := [aR, ax]
    atoms_nonempty := by simp
    atoms_overVoc := by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [aR, ax, CQAtom.OverVoc_eq, uexVoc]
    headVars_eq_free := by
      ext w
      by_cases hw0 : w = 0 <;> by_cases hw1 : w = 1 <;>
        simp [aR, ax, CQAtom.vars_eq, x, y, hw0, hw1] }
  let Qrel : CQ uexArity Unit uexVoc := {
    head := .Hrel
    head_not_mem := by simp [uexVoc]
    headVars := Fin.elim0
    boundVars := [y]
    atoms := [aR]
    atoms_nonempty := by simp
    atoms_overVoc := by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; simp [aR, CQAtom.OverVoc_eq, uexVoc]
    headVars_eq_free := by
      ext w; simp [aR, CQAtom.vars_eq, y] }
  have hpart : IsRelPart Q Qrel := by
    refine ⟨?_, fun w => ?_⟩
    · simp [Q, Qrel, aR, ax, CQAtom.isRel_eq]
    · simp only [Qrel, Q, CQ.freeVars_eq, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, _⟩; exact Fin.elim0 i
      · rintro ⟨⟨i, hi⟩, hcov⟩
        have hwx : w = x := by
          have := Fin.eq_zero i; subst this; simpa using hi.symm
        subst hwx
        rcases hcov with ⟨a, ha, hrel_a, hxa⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · simp [aR, CQAtom.vars_eq, x, y] at hxa
        · simp [ax, CQAtom.isRel_eq] at hrel_a
  have hQrel_qh : Qrel.IsQHierarchical := by
    refine ⟨fun u v => ?_, fun u _ hu => ?_⟩
    · by_cases hu : u = y
      · subst hu; right; left
        intro i hi
        have hi0 : i = 0 := Fin.eq_zero i; subst hi0
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        simp [Qrel, aR, CQAtom.isRel_eq, CQAtom.vars_eq, y]
      · left; intro i hi
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hi0 : i = 0 := Fin.eq_zero i; subst hi0
        have hiy : u = y := by simpa [Qrel, aR, CQAtom.isRel_eq, CQAtom.vars_eq, y] using hi
        exact absurd hiy hu
    · simp [CQ.freeVars_eq, Qrel] at hu
  have hnot_Q_qh : ¬ Q.IsQHierarchical := by
    intro hqh
    have hx_fv : x ∈ Q.freeVars := by
      simp [CQ.freeVars_eq, Q, x]
    have hss : Q.relAtomIndices x ⊂ Q.relAtomIndices y := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi => ?_, fun heq => ?_⟩
      · simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        fin_cases i <;> simp [Q, aR, ax, CQAtom.isRel_eq, CQAtom.vars_eq, x, y] at hi
      · have h0y : (⟨0, by decide⟩ : Fin 2) ∈ Q.relAtomIndices y := by
          simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          simp [Q, aR, CQAtom.isRel_eq, CQAtom.vars_eq, y]
        rw [← heq] at h0y
        simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h0y
        simp [Q, aR, CQAtom.isRel_eq, CQAtom.vars_eq, x, y] at h0y
    have hy_fv : y ∈ Q.freeVars := hqh.2 x y hx_fv hss
    simp [CQ.freeVars_eq, Q, x, y] at hy_fv
  exact ⟨Q, Qrel, hpart, hQrel_qh, hnot_Q_qh⟩

end SplitInvariance

end

end Papers.arxiv_2310_04118
