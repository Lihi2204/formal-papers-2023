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

public import Papers.arxiv_2310_04118.FreeConnexMatlang
public import Papers.arxiv_2310_04118.FO2HToQhLang
public import Papers.arxiv_2310_04118.QhLangToFO2H

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Equivalence of `qh-MATLANG`, `h-FO^∧_2`, and Q-Hierarchical Binary CQs

This module completes Section 5 of arXiv:2310.04118:
- `theo_qhLang_to_foTwoH`, `theo_foTwoH_to_qhLang`, and `theo_qhLang_equiv_foTwoH`
  (`theo:qhLang-equiv-foTwoH`): bidirectional expressibility equivalence between `qh-MATLANG`
  queries and `h-FO^∧_2` queries over every `CommSemiring K`.
- `drop_covered_ineqs_consistent`: on `Mat`-consistent databases, dropping covered inequality
  atoms from any well-typed binary covered-q-hierarchical (hence also relational q-hierarchical)
  CQ preserves semantics over every `CommSemiring K` and yields a well-typed binary all-atom
  q-hierarchical CQ.
- `theo_qhLang_equiv_q_hierarchical_cq` (`theo:qhLang-equiv-q-hierarchical-cq`): exact
  bidirectional expressibility equivalence between `qh-MATLANG` queries and binary all-atom /
  covered q-hierarchical CQs (plus unconditional simulation of all well-typed binary relational
  q-hierarchical CQs) over every `CommSemiring K`.
-/

namespace Papers.arxiv_2310_04118

noncomputable section

/-- Every `h-FO^∧_2` formula is conjunctive (hence safe). -/
public theorem FOFormula.IsHierFO2.isConj {R C : Type*} {arity : R → ℕ}
    {ψ : FOFormula arity C} (h : ψ.IsHierFO2) : ψ.IsConj := by
  rcases h with ⟨fs, hne, rfl, hsimp, _, _⟩
  exact FOFormula.bigAnd_isConj hne fun f hf => (hsimp f hf).1.isConj

section QHMatlangEquiv

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Helper: appending inequality atoms `.le v .one` (`v ∈ {x, y}`) to a nonempty list `fs` of
`simple-FO^∧_2` formulas in `{x, y}` produces an `h-FO^∧_2` formula whenever `fs` has no formula
containing both `x` and `y`. -/
private theorem bigAnd_append_le_one_isHierFO2 {x y : Var} (hxy : x ≠ y)
    {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    (hmem : ∀ f ∈ fs, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y})
    (hno_xy : ∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars))
    {vs : List Var} (hvs : ∀ v ∈ vs, v ∈ ({x, y} : Finset Var)) :
    let fs' := fs ++ vs.map (fun v => FOFormula.le (arity := arity) v (.one : ConstSym C))
    (FOFormula.bigAnd fs').IsHierFO2 ∧ (FOFormula.bigAnd fs').OverVoc Voc := by
  intro fs'
  have hne' : fs' ≠ [] := by simp [fs', hne]
  have hmem' : ∀ f ∈ fs', f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hmem f h
    · rcases List.mem_map.mp h with ⟨v, hv, rfl⟩
      exact ⟨isSimpleFO2_of_subset_pair hxy (.le v .one)
          (Finset.singleton_subset_iff.mpr (hvs v hv)),
        Voc.one_mem, Finset.singleton_subset_iff.mpr (hvs v hv)⟩
  have hno' : ∀ f ∈ fs', ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := by
    intro f hf ⟨hxf, hyf⟩
    rcases List.mem_append.mp hf with h | h
    · exact hno_xy f h ⟨hxf, hyf⟩
    · rcases List.mem_map.mp h with ⟨v, _, rfl⟩
      exact hxy ((Finset.mem_singleton.mp hxf).trans (Finset.mem_singleton.mp hyf).symm)
  exact ⟨isHierFO2_of_list hne' hxy (fun f hf => (hmem' f hf).1) (fun f hf => (hmem' f hf).2.2)
      (Or.inr (Or.inr hno')),
    (FOFormula.bigAnd_overVoc hne').mpr (fun f hf => (hmem' f hf).2.1)⟩

/-- Helper: `h-FO^∧_2` query simulation for `mQ` of binary head arity (`arity H = 2`), uniformly
over every `CommSemiring K`. -/
private theorem theo_qhLang_to_foTwoH_binary (mQ : MatlangQuery M S Sch) (hqh : mQ.IsQh)
    {H : R} (hH : H ∉ Voc.rels) (h2 : arity H = 2)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head) :
    ∃ (Q : FOQuery arity C Voc) (hHq : Q.head = H),
      Q.body.IsHierFO2 ∧ Q.body.OverVoc Voc ∧
      ∀ (K : Type) [CommSemiring K],
        Q.SimulatesMat K mQ.toSumQuery (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase := by
  let x : Var := 0; let y : Var := 1
  have hxy : x ≠ y := by decide
  rcases hty_eq : mQ.outType with ⟨α, β⟩
  have ht : mQ.body.HasType Sch (α, β) := hty_eq ▸ mQ.wellTyped
  rcases qhLang_to_foTwoH_typed encBase hxy hqh ht with
    ⟨fs, hne, hmem, hhier, h11, hx1, h1y, hd, hm⟩
  have hxy_headVars : ∀ (hv : Fin (arity H) → Var),
      (hv ⟨0, by omega⟩ = x ∧ hv ⟨1, by omega⟩ = y) →
      Finset.univ.image hv = {x, y} := by
    intro hv ⟨h0, h1⟩; ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k.val < 2 := h2 ▸ k.isLt
      by_cases hk0 : k.val = 0
      · left; exact (congrArg hv (Fin.ext hk0)).trans h0
      · right; exact (congrArg hv (Fin.ext (by change k.val = 1; omega))).trans h1
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, h0⟩
      · exact ⟨⟨1, by omega⟩, h1⟩
  have hpair_hv : ∀ (hv : Fin (arity H) → Var),
      (hv ⟨0, by omega⟩ = x ∧ hv ⟨1, by omega⟩ = y) →
      ∀ (d : Fin (arity H) → ℕ+),
        TupleMatchesVars d hv ∧
        (valuationOfTuple hv d x = d ⟨0, by omega⟩) ∧
        (valuationOfTuple hv d y = d ⟨1, by omega⟩) := by
    intro hv ⟨h0, h1⟩ d
    have htm : TupleMatchesVars d hv := fun a b hab => by
      have ha : a.val < 2 := h2 ▸ a.isLt; have hb : b.val < 2 := h2 ▸ b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact congrArg d (Fin.ext (ha0.trans hb0.symm))
      · exfalso
        have hax : hv a = x := (congrArg hv (Fin.ext ha0)).trans h0
        have hby : hv b = y := (congrArg hv (Fin.ext (by change b.val = 1; omega))).trans h1
        exact hxy (hax.symm.trans (hab.trans hby))
      · exfalso
        have hay : hv a = y := (congrArg hv (Fin.ext (by change a.val = 1; omega))).trans h1
        have hbx : hv b = x := (congrArg hv (Fin.ext hb0)).trans h0
        exact hxy.symm (hay.symm.trans (hab.trans hbx))
      · exact congrArg d (Fin.ext (by omega))
    exact ⟨htm, h0 ▸ valuationOfTuple_apply htm ⟨0, by omega⟩,
      h1 ▸ valuationOfTuple_apply htm ⟨1, by omega⟩⟩
  let hvPair : Fin (arity H) → Var := fun k => if k.val = 0 then x else y
  have hvPair_eq : hvPair ⟨0, by omega⟩ = x ∧ hvPair ⟨1, by omega⟩ = y := ⟨rfl, rfl⟩
  by_cases hα : α = .one <;> by_cases hβ : β = .one
  · rcases h11 ⟨hα, hβ⟩ with ⟨hfv, hev⟩
    have hno : ∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := fun f hf ⟨hxf, _⟩ => by
      have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, hf, hxf⟩
      rw [hfv] at this; exact Finset.notMem_empty x this
    let fs' := fs ++ [FOFormula.le x .one, FOFormula.le y .one]
    have hne' : fs' ≠ [] := by simp [fs']
    rcases bigAnd_append_le_one_isHierFO2 (Voc := Voc) hxy hne hmem hno (vs := [x, y])
        (by simp) with ⟨hh', hov'⟩
    have hfv' : (FOFormula.bigAnd fs').freeVars = {x, y} := by
      ext w; rw [FOFormula.mem_bigAnd_freeVars hne']
      constructor
      · rintro ⟨f, hf, hwf⟩
        rcases List.mem_append.mp hf with h | h
        · have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hwf⟩
          rw [hfv] at this; exact absurd this (Finset.notMem_empty w)
        · rcases List.mem_cons.mp h with rfl | h'
          · rw [Finset.mem_singleton.mp hwf]; exact Finset.mem_insert_self x {y}
          · rw [List.mem_singleton.mp h'] at hwf; rw [Finset.mem_singleton.mp hwf]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      · intro hw; rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]; exact ⟨.le x .one, List.mem_append_right _ (List.mem_cons_self ..),
            Finset.mem_singleton_self x⟩
        · rw [Finset.mem_singleton.mp hw']
          exact ⟨.le y .one,
            List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
            Finset.mem_singleton_self y⟩
    let Q : FOQuery arity C Voc :=
      { head := H, head_not_mem := hH, headVars := hvPair, body := FOFormula.bigAnd fs',
        safe := FOFormula.isSafe_of_isConj hh'.isConj, overVoc := hov',
        headVars_eq_freeVars := (hxy_headVars hvPair hvPair_eq).trans hfv'.symm }
    refine ⟨Q, rfl, hh', hov', fun K _ =>
      foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
    change Fin (arity H) → ℕ+ at d
    rcases hpair_hv hvPair hvPair_eq d with ⟨htm, hvx, hvy⟩
    rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
    split_ifs
    rw [enc.tupleToCoords_two h2, FOFormula.bigAnd_eval (encBase.toDatabase I) hne']
    simp only [fs', List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one,
      ← FOFormula.bigAnd_eval (encBase.toDatabase I) hne, FOFormula.eval_le,
        Voc.one_mem,
      ↓reduceDIte, Database.constVal_one, hvx, hvy]
    rw [FOFormula.eval_congr (encBase.toDatabase I) (ν₂ := fun _ => 1) fun w hw => by
      rw [hfv] at hw; exact absurd hw (Finset.notMem_empty w), ← hev K I]
    by_cases h11' : d ⟨0, by omega⟩ = 1 ∧ d ⟨1, by omega⟩ = 1
    · rcases h11' with ⟨h0, h1⟩; simp [h0, h1]
    · by_cases hd0 : d ⟨0, by omega⟩ = 1
      · have hd1 : d ⟨1, by omega⟩ ≠ 1 := fun h => h11' ⟨hd0, h⟩
        have hnot1 : ¬ d ⟨1, by omega⟩ ≤ (1 : ℕ+) := fun h => hd1 (le_antisymm h one_le)
        rw [evalEntry_eq_zero_of_snd_one I ht hβ hd1]; simp [hnot1]
      · have hnot0 : ¬ d ⟨0, by omega⟩ ≤ (1 : ℕ+) := fun h => hd0 (le_antisymm h one_le)
        rw [evalEntry_eq_zero_of_fst_one I ht hα hd0]; simp [hnot0]
  · rcases h1y ⟨hα, hβ⟩ with ⟨hfv, hev⟩
    have hno : ∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := fun f hf ⟨hxf, _⟩ => by
      have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, hf, hxf⟩
      rw [hfv, Finset.mem_singleton] at this; exact hxy this
    let fs' := fs ++ [FOFormula.le x .one]
    have hne' : fs' ≠ [] := by simp [fs']
    rcases bigAnd_append_le_one_isHierFO2 (Voc := Voc) hxy hne hmem hno (vs := [x])
        (by simp) with ⟨hh', hov'⟩
    have hfv' : (FOFormula.bigAnd fs').freeVars = {x, y} := by
      ext w; rw [FOFormula.mem_bigAnd_freeVars hne']
      constructor
      · rintro ⟨f, hf, hwf⟩
        rcases List.mem_append.mp hf with h | h
        · have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hwf⟩
          rw [hfv, Finset.mem_singleton] at this; rw [this]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        · rw [List.mem_singleton.mp h] at hwf; rw [Finset.mem_singleton.mp hwf]
          exact Finset.mem_insert_self x {y}
      · intro hw; rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]; exact ⟨.le x .one, List.mem_append_right _ (List.mem_singleton_self _),
            Finset.mem_singleton_self x⟩
        · rw [Finset.mem_singleton.mp hw']
          rcases (FOFormula.mem_bigAnd_freeVars hne).mp (hfv ▸ Finset.mem_singleton_self y) with
            ⟨f, hf, hyf⟩
          exact ⟨f, List.mem_append_left _ hf, hyf⟩
    let Q : FOQuery arity C Voc :=
      { head := H, head_not_mem := hH, headVars := hvPair, body := FOFormula.bigAnd fs',
        safe := FOFormula.isSafe_of_isConj hh'.isConj, overVoc := hov',
        headVars_eq_freeVars := (hxy_headVars hvPair hvPair_eq).trans hfv'.symm }
    refine ⟨Q, rfl, hh', hov', fun K _ =>
      foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
    change Fin (arity H) → ℕ+ at d
    rcases hpair_hv hvPair hvPair_eq d with ⟨htm, hvx, hvy⟩
    rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
    split_ifs
    rw [enc.tupleToCoords_two h2, FOFormula.bigAnd_eval (encBase.toDatabase I) hne']
    simp only [fs', List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← FOFormula.bigAnd_eval (encBase.toDatabase I) hne,
        FOFormula.eval_le,
      Voc.one_mem, ↓reduceDIte, Database.constVal_one, hvx]
    rw [FOFormula.eval_congr (encBase.toDatabase I) (ν₂ := fun _ => d ⟨1, by omega⟩)
      fun w hw => by rw [hfv, Finset.mem_singleton] at hw; rw [hw, hvy],
      ← hev K I (d ⟨1, by omega⟩)]
    by_cases hd0 : d ⟨0, by omega⟩ = 1
    · rw [hd0]; simp
    · have hnot0 : ¬ d ⟨0, by omega⟩ ≤ (1 : ℕ+) := fun h => hd0 (le_antisymm h one_le)
      rw [evalEntry_eq_zero_of_fst_one I ht hα hd0]; simp [hnot0]
  · rcases hx1 ⟨hα, hβ⟩ with ⟨hfv, hev⟩
    have hno : ∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := fun f hf ⟨_, hyf⟩ => by
      have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, hf, hyf⟩
      rw [hfv, Finset.mem_singleton] at this; exact hxy.symm this
    let fs' := fs ++ [FOFormula.le y .one]
    have hne' : fs' ≠ [] := by simp [fs']
    rcases bigAnd_append_le_one_isHierFO2 (Voc := Voc) hxy hne hmem hno (vs := [y])
        (by simp) with ⟨hh', hov'⟩
    have hfv' : (FOFormula.bigAnd fs').freeVars = {x, y} := by
      ext w; rw [FOFormula.mem_bigAnd_freeVars hne']
      constructor
      · rintro ⟨f, hf, hwf⟩
        rcases List.mem_append.mp hf with h | h
        · have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hwf⟩
          rw [hfv, Finset.mem_singleton] at this; rw [this]; exact Finset.mem_insert_self x {y}
        · rw [List.mem_singleton.mp h] at hwf; rw [Finset.mem_singleton.mp hwf]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      · intro hw; rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]
          rcases (FOFormula.mem_bigAnd_freeVars hne).mp (hfv ▸ Finset.mem_singleton_self x) with
            ⟨f, hf, hxf⟩
          exact ⟨f, List.mem_append_left _ hf, hxf⟩
        · rw [Finset.mem_singleton.mp hw']
          exact ⟨.le y .one, List.mem_append_right _ (List.mem_singleton_self _),
            Finset.mem_singleton_self y⟩
    let Q : FOQuery arity C Voc :=
      { head := H, head_not_mem := hH, headVars := hvPair, body := FOFormula.bigAnd fs',
        safe := FOFormula.isSafe_of_isConj hh'.isConj, overVoc := hov',
        headVars_eq_freeVars := (hxy_headVars hvPair hvPair_eq).trans hfv'.symm }
    refine ⟨Q, rfl, hh', hov', fun K _ =>
      foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
    change Fin (arity H) → ℕ+ at d
    rcases hpair_hv hvPair hvPair_eq d with ⟨htm, hvx, hvy⟩
    rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
    split_ifs
    rw [enc.tupleToCoords_two h2, FOFormula.bigAnd_eval (encBase.toDatabase I) hne']
    simp only [fs', List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← FOFormula.bigAnd_eval (encBase.toDatabase I) hne,
        FOFormula.eval_le,
      Voc.one_mem, ↓reduceDIte, Database.constVal_one, hvy]
    rw [FOFormula.eval_congr (encBase.toDatabase I) (ν₂ := fun _ => d ⟨0, by omega⟩)
      fun w hw => by rw [hfv, Finset.mem_singleton] at hw; rw [hw, hvx],
      ← hev K I (d ⟨0, by omega⟩)]
    by_cases hd1 : d ⟨1, by omega⟩ = 1
    · rw [hd1]; simp
    · have hnot1 : ¬ d ⟨1, by omega⟩ ≤ (1 : ℕ+) := fun h => hd1 (le_antisymm h one_le)
      rw [evalEntry_eq_zero_of_snd_one I ht hβ hd1]; simp [hnot1]
  · have hh_orig : (FOFormula.bigAnd fs).IsHierFO2 :=
      isHierFO2_of_list hne hxy (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.2) hhier
    have hov_orig : (FOFormula.bigAnd fs).OverVoc Voc :=
      (FOFormula.bigAnd_overVoc hne).mpr fun f hf => (hmem f hf).2.1
    cases hdiag : mQ.body.hasDiagFactor
    · rcases hm ⟨hα, hβ, hdiag⟩ with ⟨hfv, hev⟩
      let Q : FOQuery arity C Voc :=
        { head := H, head_not_mem := hH, headVars := hvPair, body := FOFormula.bigAnd fs,
          safe := FOFormula.isSafe_of_isConj hh_orig.isConj, overVoc := hov_orig,
          headVars_eq_freeVars := (hxy_headVars hvPair hvPair_eq).trans hfv.symm }
      refine ⟨Q, rfl, hh_orig, hov_orig, fun K _ =>
        foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
      change Fin (arity H) → ℕ+ at d
      rcases hpair_hv hvPair hvPair_eq d with ⟨htm, hvx, hvy⟩
      rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
      split_ifs
      rw [enc.tupleToCoords_two h2, hev K I (d ⟨0, by omega⟩) (d ⟨1, by omega⟩)]
      refine FOFormula.eval_congr (encBase.toDatabase I) fun w hw => ?_
      rw [hfv] at hw
      rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx, hvx]; simp
      · rw [Finset.mem_singleton.mp hw', hvy]; simp
    · rcases hd ⟨hα, hβ, hdiag⟩ with ⟨hfv, hev⟩
      let hvDiag : Fin (arity H) → Var := fun _ => x
      have hhv_diag : Finset.univ.image hvDiag = {x} := by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, hvDiag]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
      let Q : FOQuery arity C Voc :=
        { head := H, head_not_mem := hH, headVars := hvDiag, body := FOFormula.bigAnd fs,
          safe := FOFormula.isSafe_of_isConj hh_orig.isConj, overVoc := hov_orig,
          headVars_eq_freeVars := hhv_diag.trans hfv.symm }
      refine ⟨Q, rfl, hh_orig, hov_orig, fun K _ =>
        foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
      change Fin (arity H) → ℕ+ at d
      rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
      rw [enc.tupleToCoords_two h2]
      by_cases heqd : d ⟨0, by omega⟩ = d ⟨1, by omega⟩
      · have htm : TupleMatchesVars d hvDiag := fun a b _ => by
          have ha : a.val < 2 := h2 ▸ a.isLt; have hb : b.val < 2 := h2 ▸ b.isLt
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
          · exact congrArg d (Fin.ext (ha0.trans hb0.symm))
          · exact (congrArg d (Fin.ext ha0)).trans (heqd.trans
              (congrArg d (Fin.ext (by change 1 = b.val; omega))))
          · exact (congrArg d (Fin.ext (by change a.val = 1; omega))).trans (heqd.symm.trans
              (congrArg d (Fin.ext hb0.symm)))
          · exact congrArg d (Fin.ext (by omega))
        split_ifs
        rw [← heqd, hev K I (d ⟨0, by omega⟩)]
        refine FOFormula.eval_congr (encBase.toDatabase I) fun w hw => ?_
        rw [hfv, Finset.mem_singleton] at hw; rw [hw]
        exact (valuationOfTuple_apply htm ⟨0, by omega⟩).symm
      · have hnotm : ¬ TupleMatchesVars d hvDiag := fun htm =>
          heqd (htm ⟨0, by omega⟩ ⟨1, by omega⟩ rfl)
        split_ifs
        exact hqh.evalEntry_eq_zero_of_ne ht hdiag I heqd

/-- **Theorem (`theo:qhLang-equiv-foTwoH`, Part 1 — `qh-MATLANG → h-FO^∧_2`)**:
Every `qh-MATLANG` query `mQ : H := e` over `Sch` is simulated w.r.t. any schema encoding `enc`
by an `h-FO^∧_2` query `Q` over `Voc`, uniformly over every `CommSemiring K`. -/
public theorem theo_qhLang_to_foTwoH (mQ : MatlangQuery M S Sch) (hqh : mQ.IsQh)
    {H : R} (hH : H ∉ Voc.rels)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head) :
    ∃ (Q : FOQuery arity C Voc) (hHq : Q.head = H),
      Q.body.IsHierFO2 ∧ Q.body.OverVoc Voc ∧
      ∀ (K : Type) [CommSemiring K],
        Q.SimulatesMat K mQ.toSumQuery (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase := by
  have hH_mem : H ∈ (Voc.extend H).rels := Finset.mem_insert_self H Voc.rels
  have har := enc.arity_le_two hH_mem
  have hHty : mQ.extSchema.typeOf (enc.matOf H) = mQ.outType := by
    rw [hHmat]; simp [MatlangQuery.extSchema_eq, MatlangQuery.toSumQuery_head,
      MatlangQuery.toSumQuery_outType,
      SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
  by_cases h2 : arity H = 2
  · exact theo_qhLang_to_foTwoH_binary mQ hqh hH h2 enc encBase hres hHmat
  · let x : Var := 0; let y : Var := 1
    have hxy : x ≠ y := by decide
    rcases hty_eq : mQ.outType with ⟨α, β⟩
    have ht : mQ.body.HasType Sch (α, β) := hty_eq ▸ mQ.wellTyped
    rcases qhLang_to_foTwoH_typed encBase hxy hqh ht with
      ⟨fs, hne, hmem, hhier, h11, hx1, h1y, _, _⟩
    have hh_orig : (FOFormula.bigAnd fs).IsHierFO2 :=
      isHierFO2_of_list hne hxy (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.2) hhier
    have hov_orig : (FOFormula.bigAnd fs).OverVoc Voc :=
      (FOFormula.bigAnd_overVoc hne).mpr fun f hf => (hmem f hf).2.1
    by_cases h0 : arity H = 0
    · have hsc : MatType.IsScalar (α, β) := hty_eq ▸ hHty ▸ enc.nullary_isScalar hH_mem h0
      rcases h11 ⟨congrArg Prod.fst hsc, congrArg Prod.snd hsc⟩ with ⟨hfv, hev⟩
      let Q : FOQuery arity C Voc :=
        { head := H, head_not_mem := hH, headVars := fun k => absurd k.isLt (by omega),
          body := FOFormula.bigAnd fs, safe := FOFormula.isSafe_of_isConj hh_orig.isConj,
          overVoc := hov_orig,
          headVars_eq_freeVars := by
            rw [hfv]; ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_exists]
            intro k; exact absurd k.isLt (by omega) }
      refine ⟨Q, rfl, hh_orig, hov_orig, fun K _ =>
        foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
      change Fin (arity H) → ℕ+ at d
      rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
      have htm : TupleMatchesVars d (fun k : Fin (arity H) => absurd k.isLt (by omega)) :=
        fun a => absurd a.isLt (by omega)
      split_ifs
      rw [enc.tupleToCoords_zero h0, hev K I]
      exact FOFormula.eval_congr (encBase.toDatabase I) fun w hw => by
        rw [hfv] at hw; exact absurd hw (Finset.notMem_empty w)
    · have h1 : arity H = 1 := by omega
      have hvec : MatType.IsVector (α, β) := hty_eq ▸ hHty ▸ enc.unary_isVector hH_mem h1
      have hhv_v : ∀ v : Var, Finset.univ.image (fun _ : Fin (arity H) => v) = {v} := fun v => by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
      have htm_v : ∀ (v : Var) (d : Fin (arity H) → ℕ+),
          TupleMatchesVars d (fun _ : Fin (arity H) => v) := fun _ d a b _ =>
        congrArg d (Fin.ext (by have := a.isLt; have := b.isLt; omega))
      by_cases hα : α = .one
      · by_cases hβ : β = .one
        · rcases h11 ⟨hα, hβ⟩ with ⟨hfv, hev⟩
          have hno : ∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars) := fun f hf ⟨hxf, _⟩ => by
            have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, hf, hxf⟩
            rw [hfv] at this; exact Finset.notMem_empty x this
          let fs' := fs ++ [FOFormula.le x .one]
          have hne' : fs' ≠ [] := by simp [fs']
          rcases bigAnd_append_le_one_isHierFO2 (Voc := Voc) hxy hne hmem hno (vs := [x])
              (by simp) with ⟨hh', hov'⟩
          have hfv' : (FOFormula.bigAnd fs').freeVars = {x} := by
            ext w; rw [FOFormula.mem_bigAnd_freeVars hne']
            constructor
            · rintro ⟨f, hf, hwf⟩
              rcases List.mem_append.mp hf with h | h
              · have := (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, h, hwf⟩
                rw [hfv] at this; exact absurd this (Finset.notMem_empty w)
              · rw [List.mem_singleton.mp h] at hwf; exact hwf
            · intro hw
              exact ⟨.le x .one, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
          let Q : FOQuery arity C Voc :=
            { head := H, head_not_mem := hH, headVars := fun _ => x, body := FOFormula.bigAnd fs',
              safe := FOFormula.isSafe_of_isConj hh'.isConj, overVoc := hov',
              headVars_eq_freeVars := (hhv_v x).trans hfv'.symm }
          refine ⟨Q, rfl, hh', hov', fun K _ =>
            foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
          change Fin (arity H) → ℕ+ at d
          rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
          split_ifs with h
          · rw [enc.tupleToCoords_one h1, hHty, hty_eq, hβ,
              FOFormula.bigAnd_eval (encBase.toDatabase I) hne']
            simp only [↓reduceIte, fs', List.map_append, List.prod_append,
              List.map_singleton, List.prod_singleton,
              ← FOFormula.bigAnd_eval (encBase.toDatabase I) hne,
                FOFormula.eval_le,
                Voc.one_mem,
              ↓reduceDIte, Database.constVal_one]
            have hvx : valuationOfTuple (fun _ : Fin (arity H) => x) d x = d ⟨0, by omega⟩ :=
              valuationOfTuple_apply h ⟨0, by omega⟩
            rw [hvx, FOFormula.eval_congr (encBase.toDatabase I) (ν₂ := fun _ => 1) fun w hw => by
              rw [hfv] at hw; exact absurd hw (Finset.notMem_empty w), ← hev K I]
            by_cases hd0 : d ⟨0, by omega⟩ = 1
            · rw [hd0]; simp
            · have hnot0 : ¬ d ⟨0, by omega⟩ ≤ (1 : ℕ+) := fun h => hd0 (le_antisymm h one_le)
              rw [evalEntry_eq_zero_of_fst_one I ht hα hd0]; simp [hnot0]
          · exact absurd (htm_v x d) h
        · rcases h1y ⟨hα, hβ⟩ with ⟨hfv, hev⟩
          let Q : FOQuery arity C Voc :=
            { head := H, head_not_mem := hH, headVars := fun _ => y, body := FOFormula.bigAnd fs,
              safe := FOFormula.isSafe_of_isConj hh_orig.isConj, overVoc := hov_orig,
              headVars_eq_freeVars := (hhv_v y).trans hfv.symm }
          refine ⟨Q, rfl, hh_orig, hov_orig, fun K _ =>
            foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
          change Fin (arity H) → ℕ+ at d
          rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
          split_ifs with h
          · rw [enc.tupleToCoords_one h1, hHty, hty_eq]
            simp only [hβ, ↓reduceIte]
            rw [hev K I (d ⟨0, by omega⟩)]
            refine FOFormula.eval_congr (encBase.toDatabase I) fun w hw => ?_
            rw [hfv, Finset.mem_singleton] at hw; rw [hw]
            exact (valuationOfTuple_apply h ⟨0, by omega⟩).symm
          · exact absurd (htm_v y d) h
      · have hβ : β = .one := hvec.resolve_left hα
        rcases hx1 ⟨hα, hβ⟩ with ⟨hfv, hev⟩
        let Q : FOQuery arity C Voc :=
          { head := H, head_not_mem := hH, headVars := fun _ => x, body := FOFormula.bigAnd fs,
            safe := FOFormula.isSafe_of_isConj hh_orig.isConj, overVoc := hov_orig,
            headVars_eq_freeVars := (hhv_v x).trans hfv.symm }
        refine ⟨Q, rfl, hh_orig, hov_orig, fun K _ =>
          foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_⟩
        change Fin (arity H) → ℕ+ at d
        rw [Q.evalHead_apply]; dsimp only [Q, FOQuery.extVoc_eq]
        split_ifs with h
        · rw [enc.tupleToCoords_one h1, hHty, hty_eq, hβ]
          simp only [↓reduceIte]
          rw [hev K I (d ⟨0, by omega⟩)]
          refine FOFormula.eval_congr (encBase.toDatabase I) fun w hw => ?_
          rw [hfv, Finset.mem_singleton] at hw; rw [hw]
          exact (valuationOfTuple_apply h ⟨0, by omega⟩).symm
        · exact absurd (htm_v x d) h

/-- **Theorem (`theo:qhLang-equiv-foTwoH`, Part 2 — `h-FO^∧_2 → qh-MATLANG`)**:
Every well-typed `h-FO^∧_2` query `Q` over `Voc` is simulated w.r.t. `enc` by a `qh-MATLANG` query
`mQ` over `Sch`, uniformly over every `CommSemiring K`. -/
public theorem theo_foTwoH_to_qhLang (Q : FOQuery arity C Voc) (hhier : Q.body.IsHierFO2)
    {H : M} {t : MatType S} {ht₁ : t.1 ∈ Sch.sizes} {ht₂ : t.2 ∈ Sch.sizes}
    (hH : H ∉ Sch.mats)
    (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.extVoc)
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hmapH : enc.matOf Q.head = H)
    {τ : Var → SizeSym S} (hwt : WellTypedQuery enc encBase hres τ) :
    ∃ (mQ : MatlangQuery M S Sch) (heqH : mQ.head = H) (heqt : mQ.outType = t),
      mQ.IsQh ∧
      ∀ (K : Type) [CommSemiring K],
        mQ.toSumQuery.SimulatesFO K Q
          (by
            have hsch : mQ.toSumQuery.extSchema = Sch.extend H t ht₁ ht₂ := by
              unfold MatlangQuery.toSumQuery SumMatlangQuery.extSchema
              subst heqH; subst heqt; rfl
            exact hsch.symm ▸ enc)
          encBase := by
  have har : arity Q.head ≤ 2 := enc.arity_le_two (Finset.mem_insert_self _ _)
  have htExt : (Sch.extend H t ht₁ ht₂).typeOf (enc.matOf Q.head) = t := by
    rw [hmapH]; simp [MatSchema.extend_eq]
  rcases prop_from_foTwoH_to_qhLang encBase hhier hwt.body_wt with ⟨e, hqh, hsimp_le1, hsim⟩
  by_cases h0 : arity Q.head = 0
  · have hfv0 : Q.body.freeVars = ∅ := by
      rw [← Q.headVars_eq_freeVars]; ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      intro k; exact absurd k.isLt (by omega)
    rcases hsim.1 hfv0 with ⟨hte, heve⟩
    have ht11 : t = (.one, .one) := htExt ▸ hwt.head_wt.1 h0
    let mQ : MatlangQuery M S Sch :=
      { head := H, head_not_mem := hH, outType := t, body := e, wellTyped := ht11.symm ▸ hte }
    refine ⟨mQ, rfl, rfl, hqh, fun K _ =>
      matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
        enc encBase hres hmapH fun db hcons i j => ?_⟩
    have hi0 : i.val = 0 := by
      have hi : i.val < ((encBase.toMatInstance db).dim t.1 ht₁).val := i.isLt
      have hd : ((encBase.toMatInstance db).dim t.1 ht₁).val = 1 := by
        have h1 : (encBase.toMatInstance db).dim t.1 ht₁ =
            (encBase.toMatInstance db).dim .one Sch.one_mem := by
          congr 1; exact congrArg Prod.fst ht11
        rw [h1]; exact congrArg PNat.val (encBase.toMatInstance db).sizeVal_one
      omega
    have hj0 : j.val = 0 := by
      have hj : j.val < ((encBase.toMatInstance db).dim t.2 ht₂).val := j.isLt
      have hd : ((encBase.toMatInstance db).dim t.2 ht₂).val = 1 := by
        have h1 : (encBase.toMatInstance db).dim t.2 ht₂ =
            (encBase.toMatInstance db).dim .one Sch.one_mem := by
          congr 1; exact congrArg Prod.snd ht11
        rw [h1]; exact congrArg PNat.val (encBase.toMatInstance db).sizeVal_one
      omega
    rw [hi0, hj0, succPNat_zero, Q.evalHead_apply]
    have hm : TupleMatchesVars (enc.coordsToTuple Q.head 1 1) Q.headVars := fun a _ _ =>
      absurd a.isLt (by omega)
    split_ifs
    exact (heve K db hcons (valuationOfTuple Q.headVars _) 1 1).symm
  · by_cases h1 : arity Q.head = 1
    · let x := Q.headVars ⟨0, by omega⟩
      have hfv1 : Q.body.freeVars = {x} := by
        rw [← Q.headVars_eq_freeVars]; ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; exact congrArg Q.headVars (Fin.ext (by have := k.isLt; omega))
        · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
      rcases hsim.2.1 x hfv1 with ⟨hte, heve⟩
      have hs : e.IsSimple Sch := hsimp_le1 (by rw [hfv1]; simp)
      have hty := htExt ▸ hwt.head_wt.2.1 h1
      by_cases hcol : t.2 = .one
      · have htEq : t = (τ x, .one) := by
          rcases hty with hA | hA
          · exact hA
          · rw [hA] at hcol; simp only at hcol; rw [hA, hcol]
        let mQ : MatlangQuery M S Sch :=
          { head := H, head_not_mem := hH, outType := t, body := e, wellTyped := htEq.symm ▸ hte }
        refine ⟨mQ, rfl, rfl, hqh, fun K _ =>
          matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
            enc encBase hres hmapH fun db hcons i j => ?_⟩
        have hj0 : j.val = 0 := by
          have hj : j.val < ((encBase.toMatInstance db).dim t.2 ht₂).val := j.isLt
          have hd : ((encBase.toMatInstance db).dim t.2 ht₂).val = 1 := by
            have h1' : (encBase.toMatInstance db).dim t.2 ht₂ =
                (encBase.toMatInstance db).dim .one Sch.one_mem := by congr 1
            rw [h1']; exact congrArg PNat.val (encBase.toMatInstance db).sizeVal_one
          omega
        rw [hj0, succPNat_zero, Q.evalHead_apply]
        have hm : TupleMatchesVars (enc.coordsToTuple Q.head (succPNat i.val) 1) Q.headVars :=
          fun a b _ => by
            have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
            have hb : b = ⟨0, by omega⟩ := Fin.ext (by have := b.isLt; omega)
            rw [ha, hb]
        split_ifs
        dsimp only [mQ]
        rw [heve K db hcons (succPNat i.val) 1]
        refine FOFormula.eval_congr _ fun w hw => ?_
        rw [hfv1, Finset.mem_singleton] at hw; subst hw
        rw [valuationOfTuple_apply hm ⟨0, by omega⟩]
        simp [SchemaEncoding.coordsToTuple_eq, h1, htExt, hcol]
      · have htEq : t = (.one, τ x) := hty.resolve_left (fun h => hcol (congrArg Prod.snd h))
        let mQ : MatlangQuery M S Sch :=
          { head := H, head_not_mem := hH, outType := t, body := .trans e,
            wellTyped := htEq.symm ▸ .trans hte }
        refine ⟨mQ, rfl, rfl, .simple (.trans hs), fun K _ =>
          matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
            enc encBase hres hmapH fun db hcons i j => ?_⟩
        have hi0 : i.val = 0 := by
          have hi : i.val < ((encBase.toMatInstance db).dim t.1 ht₁).val := i.isLt
          have hd : ((encBase.toMatInstance db).dim t.1 ht₁).val = 1 := by
            have h1' : (encBase.toMatInstance db).dim t.1 ht₁ =
                (encBase.toMatInstance db).dim .one Sch.one_mem := by
              congr 1; exact congrArg Prod.fst htEq
            rw [h1']; exact congrArg PNat.val (encBase.toMatInstance db).sizeVal_one
          omega
        rw [hi0, succPNat_zero, Q.evalHead_apply]
        have hm : TupleMatchesVars (enc.coordsToTuple Q.head 1 (succPNat j.val)) Q.headVars :=
          fun a b _ => by
            have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
            have hb : b = ⟨0, by omega⟩ := Fin.ext (by have := b.isLt; omega)
            rw [ha, hb]
        split_ifs
        dsimp only [mQ]
        rw [MatlangExpr.evalEntry_trans, heve K db hcons (succPNat j.val) 1]
        refine FOFormula.eval_congr _ fun w hw => ?_
        rw [hfv1, Finset.mem_singleton] at hw; subst hw
        rw [valuationOfTuple_apply hm ⟨0, by omega⟩]
        simp [SchemaEncoding.coordsToTuple_eq, h1, htExt, hcol]
    · have h2 : arity Q.head = 2 := by omega
      set x₀ := Q.headVars ⟨0, by omega⟩ with hx₀
      set x₁ := Q.headVars ⟨1, by omega⟩ with hx₁
      have hty := htExt ▸ hwt.head_wt.2.2 h2
      have hfv2 : Q.body.freeVars = {x₀, x₁} := by
        rw [← Q.headVars_eq_freeVars]; ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩
          have hk : k.val < 2 := h2 ▸ k.isLt
          by_cases hk0 : k.val = 0
          · left; exact congrArg Q.headVars (Fin.ext hk0)
          · right; exact congrArg Q.headVars (Fin.ext (by change k.val = 1; omega))
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
      by_cases hxeq : x₀ = x₁
      · have hfv1 : Q.body.freeVars = {x₀} := by rw [hfv2, ← hxeq]; simp
        rcases hsim.2.1 x₀ hfv1 with ⟨hte, heve⟩
        have hs : e.IsSimple Sch := hsimp_le1 (by rw [hfv1]; simp)
        have hτx : τ x₀ ∈ Sch.sizes := hte.sizes_mem.1
        have htEq : t = (τ x₀, τ x₀) := by rw [hty, ← hx₀, ← hx₁, hxeq]
        let body : MatlangExpr M S := .hadamard (.iden (τ x₀)) (.mul e (.trans (.ones (τ x₀))))
        let mQ : MatlangQuery M S Sch :=
          { head := H, head_not_mem := hH, outType := t, body := body,
            wellTyped := htEq.symm ▸ .hadamard (.iden hτx) (.mul hte (.trans (.ones hτx))) }
        refine ⟨mQ, rfl, rfl, .colExpand (.iden hτx) hs hτx, fun K _ =>
          matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
            enc encBase hres hmapH fun db hcons i j => ?_⟩
        rw [Q.evalHead_apply]
        have hj_le : succPNat j.val ≤ (encBase.toMatInstance db).dim (τ x₀) hτx := by
          have hj : j.val < ((encBase.toMatInstance db).dim t.2 ht₂).val := j.isLt
          have hd : ((encBase.toMatInstance db).dim t.2 ht₂).val =
              ((encBase.toMatInstance db).dim (τ x₀) hτx).val := by
            congr 2; exact congrArg Prod.snd htEq
          change j.val + 1 ≤ ((encBase.toMatInstance db).dim (τ x₀) hτx).val; omega
        split_ifs with h
        · dsimp only [mQ, body]
          rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_iden _ hτx,
            evalEntry_mul_ones_trans_col hte hτx, heve K db hcons (succPNat i.val) 1]
          have hij : succPNat i.val = succPNat j.val := by
            have := h ⟨0, by omega⟩ ⟨1, by omega⟩ hxeq
            simp only [SchemaEncoding.coordsToTuple_eq, h1, ↓reduceIte, Nat.one_ne_zero] at this
            exact this
          have h' : TupleMatchesVars
              (enc.coordsToTuple Q.head (succPNat j.val) (succPNat j.val)) Q.headVars :=
            hij ▸ h
          simp only [hj_le, hij, and_self, ↓reduceIte, one_mul]
          refine FOFormula.eval_congr _ fun w hw => ?_
          rw [hfv1, Finset.mem_singleton] at hw; subst hw
          rw [hx₀, valuationOfTuple_apply h' ⟨0, by omega⟩]
          simp [SchemaEncoding.coordsToTuple_eq, h1]
        · dsimp only [mQ, body]
          rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_iden _ hτx,
            evalEntry_mul_ones_trans_col hte hτx]
          have hne : succPNat i.val ≠ succPNat j.val := fun hij => h (by
            intro a b _
            have ha : a.val < 2 := h2 ▸ a.isLt; have hb : b.val < 2 := h2 ▸ b.isLt
            simp only [SchemaEncoding.coordsToTuple_eq, h1, ↓reduceIte]
            split_ifs <;> first | rfl | exact hij | exact hij.symm)
          simp [hne]
      · have hm_pair : ∀ (i j : ℕ+),
            TupleMatchesVars (enc.coordsToTuple Q.head i j) Q.headVars := fun i j a b hab => by
          have ha : a.val < 2 := h2 ▸ a.isLt; have hb : b.val < 2 := h2 ▸ b.isLt
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
          · have : a = b := Fin.ext (ha0.trans hb0.symm); rw [this]
          · exfalso
            have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
            have hb' : b = ⟨1, by omega⟩ := Fin.ext (by change b.val = 1; omega)
            rw [ha', hb'] at hab; exact hxeq hab
          · exfalso
            have ha' : a = ⟨1, by omega⟩ := Fin.ext (by change a.val = 1; omega)
            have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
            rw [ha', hb'] at hab; exact hxeq hab.symm
          · have : a = b := Fin.ext (by omega); rw [this]
        have hval0 : ∀ (i j : ℕ+),
            valuationOfTuple Q.headVars (enc.coordsToTuple Q.head i j) x₀ = i := fun i j => by
          rw [hx₀, valuationOfTuple_apply (hm_pair i j) ⟨0, by omega⟩]
          simp [SchemaEncoding.coordsToTuple_eq, h1]
        have hval1 : ∀ (i j : ℕ+),
            valuationOfTuple Q.headVars (enc.coordsToTuple Q.head i j) x₁ = j := fun i j => by
          rw [hx₁, valuationOfTuple_apply (hm_pair i j) ⟨1, by omega⟩]
          simp [SchemaEncoding.coordsToTuple_eq, h1]
        rcases lt_or_gt_of_ne hxeq with hlt | hgt
        · rcases hsim.2.2 x₀ x₁ hlt hfv2 with ⟨hte, heve⟩
          have htEq : t = (τ x₀, τ x₁) := by rw [hty, ← hx₀, ← hx₁]
          let mQ : MatlangQuery M S Sch :=
            { head := H, head_not_mem := hH, outType := t, body := e, wellTyped := htEq.symm ▸ hte }
          refine ⟨mQ, rfl, rfl, hqh, fun K _ =>
            matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
              enc encBase hres hmapH fun db hcons i j => ?_⟩
          rw [Q.evalHead_apply]; split_ifs with h
          · dsimp only [mQ]
            rw [heve K db hcons (succPNat i.val) (succPNat j.val)]
            refine FOFormula.eval_congr _ fun w hw => ?_
            rw [hfv2] at hw
            rcases Finset.mem_insert.mp hw with hwx | hw'
            · rw [hwx, hval0]; simp
            · rw [Finset.mem_singleton.mp hw', hval1]; simp [Function.update_of_ne (ne_of_gt hlt)]
          · exact absurd (hm_pair (succPNat i.val) (succPNat j.val)) h
        · have hfv2' : Q.body.freeVars = {x₁, x₀} := hfv2.trans (Finset.pair_comm x₀ x₁)
          rcases hsim.2.2 x₁ x₀ hgt hfv2' with ⟨hte, heve⟩
          rcases hqh.transpose hte with ⟨e', hqh', hte', hev'⟩
          have htEq : t = (τ x₀, τ x₁) := by rw [hty, ← hx₀, ← hx₁]
          let mQ : MatlangQuery M S Sch :=
            { head := H, head_not_mem := hH, outType := t, body := e',
              wellTyped := htEq.symm ▸ hte' }
          refine ⟨mQ, rfl, rfl, hqh', fun K _ =>
            matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
              enc encBase hres hmapH fun db hcons i j => ?_⟩
          rw [Q.evalHead_apply]; split_ifs with h
          · dsimp only [mQ]
            rw [hev' K (encBase.toMatInstance db),
              heve K db hcons (succPNat j.val) (succPNat i.val)]
            refine FOFormula.eval_congr _ fun w hw => ?_
            rw [hfv2] at hw
            rcases Finset.mem_insert.mp hw with hwx | hw'
            · rw [hwx, hval0]; simp [Function.update_of_ne (ne_of_gt hgt)]
            · rw [Finset.mem_singleton.mp hw', hval1]; simp
          · exact absurd (hm_pair (succPNat i.val) (succPNat j.val)) h

/-- **Theorem (`theo:qhLang-equiv-foTwoH`)**: `qh-MATLANG` queries and `h-FO^∧_2` queries have the
exact same expressive power over every `CommSemiring K`:
1. Every `qh-MATLANG` query `mQ` over `Sch` is simulated w.r.t. `enc` by an `h-FO^∧_2` query `Q`
   over `Voc`.
2. Every well-typed `h-FO^∧_2` query `Q` over `Voc` is simulated w.r.t. `enc` by a `qh-MATLANG`
   query `mQ` over `Sch`. -/
public theorem theo_qhLang_equiv_foTwoH :
    (∀ (mQ : MatlangQuery M S Sch), mQ.IsQh →
      ∀ (H : R), H ∉ Voc.rels →
      ∀ (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
        (encBase : SchemaEncoding Sch Voc),
        (encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
          encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf) →
        enc.matOf H = mQ.head →
        ∃ (Q : FOQuery arity C Voc) (hHq : Q.head = H),
          Q.body.IsHierFO2 ∧ Q.body.OverVoc Voc ∧
          ∀ (K : Type) [CommSemiring K],
            Q.SimulatesMat K mQ.toSumQuery
              (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) ∧
    (∀ (Q : FOQuery arity C Voc), Q.body.IsHierFO2 →
      ∀ (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes),
        H ∉ Sch.mats →
        ∀ (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.extVoc)
          (encBase : SchemaEncoding Sch Voc)
          (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
                  encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf),
          enc.matOf Q.head = H →
          ∀ (τ : Var → SizeSym S), WellTypedQuery enc encBase hres τ →
            ∃ (mQ : MatlangQuery M S Sch) (heqH : mQ.head = H) (heqt : mQ.outType = t),
              mQ.IsQh ∧
              ∀ (K : Type) [CommSemiring K],
                mQ.toSumQuery.SimulatesFO K Q
                  (by
                    have hsch : mQ.toSumQuery.extSchema = Sch.extend H t ht₁ ht₂ := by
                      unfold MatlangQuery.toSumQuery SumMatlangQuery.extSchema
                      subst heqH; subst heqt; rfl
                    exact hsch.symm ▸ enc)
                  encBase) :=
  ⟨fun mQ hqh _ hH enc encBase hres hHmat =>
      theo_qhLang_to_foTwoH mQ hqh hH enc encBase hres hHmat,
   fun Q hhier _ _ _ _ hH enc encBase hres hmapH _ hwt =>
      theo_foTwoH_to_qhLang Q hhier hH enc encBase hres hmapH hwt⟩


end QHMatlangEquiv

end

end Papers.arxiv_2310_04118
