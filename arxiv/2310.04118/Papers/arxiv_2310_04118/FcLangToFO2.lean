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

public import Papers.arxiv_2310_04118.FO2ToFcLang

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Translation from `fc-MATLANG` to `FO^∧_2`

This module formalizes the `fc-MATLANG → FO^∧_2` direction of Section 4.2 and Appendix A.3
(`appendix-free-connex-matlang-fo2-equals-fcLang.tex`) of arXiv:2310.04118:
`FormulaSimulatesExpr`, `simpFc_to_foTwo_both`, `prop_from_fcLang_exp_to_foTwo_formulas`,
and `cor_from_fcLang_to_foTwo_binary_encoding`.
-/

namespace Papers.arxiv_2310_04118

noncomputable section

section FcLangToFO2

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- **Definition (`def:formula-simulates-expression`)** (non-diagonal & diagonal cases):
- `FormulaSimulatesExprNonDiag`: `φ` simulates `e` at `(x ↦ i, y ↦ j)` for all `(i, j)`.
- `FormulaSimulatesExprDiag`: `φ` simulates the diagonal of `e` at `(x ↦ i)` for all `i`. -/
@[expose] public def FormulaSimulatesExprNonDiag (enc : SchemaEncoding Sch Voc)
    (x y : Var) (e : MatlangExpr M S) (φ : FOFormula arity C) : Prop :=
  φ.freeVars = {x, y} ∧
  ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
    e.evalEntry I i j = φ.eval (enc.toDatabase I) (Function.update (fun _ => j) x i)

/-- `φ` simulates the diagonal of `e` at `(x ↦ i)` for every `i`. -/
@[expose] public def FormulaSimulatesExprDiag (enc : SchemaEncoding Sch Voc)
    (x : Var) (e : MatlangExpr M S) (φ : FOFormula arity C) : Prop :=
  φ.freeVars = {x} ∧
  ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
    e.evalEntry I i i = φ.eval (enc.toDatabase I) (fun _ => i)

/-- **Definition (`def:formula-simulates-expression`)** over a fixed nontrivial semiring `K`:
`φ` simulates `e` w.r.t. `enc` if `φ` simulates `e[i, i]` (with `free(φ) = {x}`) when `e` is
diagonal, and simulates `e[i, j]` (with `free(φ) = {x, y}`) when `e` is not diagonal. -/
@[expose] public def FormulaSimulatesExpr (K : Type*) [CommSemiring K]
    (enc : SchemaEncoding Sch Voc) (x y : Var) (e : MatlangExpr M S)
    (φ : FOFormula arity C) : Prop :=
  (e.IsDiagonal K Sch →
    φ.freeVars = {x} ∧
    ∀ (I : MatInstance K Sch) (i : ℕ+),
      e.evalEntry I i i = φ.eval (enc.toDatabase I) (fun _ => i)) ∧
  (¬ e.IsDiagonal K Sch →
    φ.freeVars = {x, y} ∧
    ∀ (I : MatInstance K Sch) (i j : ℕ+),
      e.evalEntry I i j = φ.eval (enc.toDatabase I) (Function.update (fun _ => j) x i))

/-- Simultaneous capture-free induction for
**Proposition (`prop:from-fcLang-exp-to-foTwo-formulas`)** on simplified `fc-MATLANG`: every
well-typed simplified `fc-MATLANG` expression `e` admits
1. an `FO^∧_2` diagonal formula `φ_diag` (`freeVars = {x}`, `allVars ⊆ {x, y}`) computing `e[i, i]`,
2. whenever `e.hasDiagFactor = false`, an `FO^∧_2` matrix formula `φ_mat` (`freeVars = {x, y}`,
   `allVars ⊆ {x, y}`) computing `e[i, j]`,
both uniformly over every `CommSemiring K`. -/
public theorem simpFc_to_foTwo_both (enc : SchemaEncoding Sch Voc) {x y : Var} (hxy : x ≠ y)
    {e : MatlangExpr M S} {t : MatType S} (hs : e.IsSimpFc Sch) (ht : e.HasType Sch t) :
    (∃ φd : FOFormula arity C,
      φd.IsFO2 ∧ φd.OverVoc Voc ∧ φd.allVars ⊆ {x, y} ∧
      FormulaSimulatesExprDiag enc x e φd) ∧
    (e.hasDiagFactor = false →
      ∃ φm : FOFormula arity C,
        φm.IsFO2 ∧ φm.OverVoc Voc ∧ φm.allVars ⊆ {x, y} ∧
        FormulaSimulatesExprNonDiag enc x y e φm) := by
  induction hs generalizing t with
  | @mat A hA =>
    cases ht
    let r := enc.relOf A
    have hr : r ∈ Voc.rels := enc.relOf_mem hA
    have hmr : enc.matOf r = A := enc.matOf_relOf hA
    have har := enc.arity_le_two hr
    have hcard_le : ∀ (φ : FOFormula arity C), φ.allVars ⊆ {x, y} → φ.allVars.card ≤ 2 :=
      fun _ h => (Finset.card_le_card h).trans (Finset.card_pair hxy).le
    by_cases h0 : arity r = 0
    · have hsc : (Sch.typeOf A).IsScalar := hmr ▸ enc.nullary_isScalar hr h0
      let atom : FOFormula arity C := .rel r (fun k => absurd k.isLt (by omega))
      have ha_fv : atom.freeVars = ∅ := by
        ext w; simp only [atom, FOFormula.freeVars_rel,
          Finset.mem_image,
          Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_exists]
        intro k; exact absurd k.isLt (by omega)
      have ha_all : atom.allVars = ∅ := ha_fv
      have ha_eval : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
          atom.eval (enc.toDatabase I) ν = I.entry A hA 1 1 := fun K _ I ν => by
        simp only [atom, FOFormula.eval_rel,
          hr, ↓reduceDIte, enc.toDatabase_relVal_apply,
          enc.tupleToCoords_zero h0]
        congr 1
      constructor
      · refine ⟨.and atom (.le x .one), ⟨⟨trivial, trivial⟩, ⟨har, trivial⟩,
          hcard_le _ (by simp [ha_all])⟩, ⟨hr, Voc.one_mem⟩,
          by simp [ha_all],
          by simp [ha_fv], fun K _ I i => ?_⟩
        rw [MatlangExpr.evalEntry_mat _ hA, FOFormula.eval_and, ha_eval K I]
        simp only [FOFormula.eval_le,
          Voc.one_mem, ↓reduceDIte, Database.constVal_one]
        by_cases hi : i = 1
        · subst hi; simp
        · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
          simp only [hnot, ↓reduceIte, mul_zero]
          rw [← MatlangExpr.evalEntry_mat I hA]
          refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h => hnot ?_
          have h1 : (Sch.typeOf A).1 = .one := congrArg Prod.fst hsc
          have hd1 : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = 1 := by
            have : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = I.dim .one Sch.one_mem := by
              congr 1
            rw [this]; exact I.sizeVal_one
          exact hd1 ▸ h.1
      · intro _
        refine ⟨.and atom (.and (.le x .one) (.le y .one)),
          ⟨⟨trivial, trivial, trivial⟩, ⟨har, trivial, trivial⟩,
            hcard_le _ (by simp [ha_all])⟩,
          ⟨hr, Voc.one_mem, Voc.one_mem⟩,
          by simp [ha_all],
          by simp [ha_fv], fun K _ I i j => ?_⟩
        rw [MatlangExpr.evalEntry_mat _ hA, FOFormula.eval_and, ha_eval K I, FOFormula.eval_and]
        simp only [FOFormula.eval_le,
          Voc.one_mem, ↓reduceDIte, Database.constVal_one,
          Function.update_self, Function.update_of_ne hxy.symm]
        by_cases h11 : i = 1 ∧ j = 1
        · rcases h11 with ⟨rfl, rfl⟩; simp
        · have hnot : ¬ (i ≤ (1 : ℕ+) ∧ j ≤ (1 : ℕ+)) := fun h =>
            h11 ⟨le_antisymm h.1 one_le, le_antisymm h.2 one_le⟩
          have hmul : (if i ≤ (1 : ℕ+) then (1 : K) else 0) *
              (if j ≤ (1 : ℕ+) then (1 : K) else 0) = 0 := by
            by_cases hi : i ≤ (1 : ℕ+) <;> by_cases hj : j ≤ (1 : ℕ+)
            · exact absurd ⟨hi, hj⟩ hnot
            · simp [hi, hj]
            · simp [hi, hj]
            · simp [hi, hj]
          rw [hmul, mul_zero]
          rw [← MatlangExpr.evalEntry_mat I hA]
          refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h => hnot ?_
          have h1 : (Sch.typeOf A).1 = .one := congrArg Prod.fst hsc
          have h2 : (Sch.typeOf A).2 = .one := congrArg Prod.snd hsc
          have hd1 : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = 1 := by
            have : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = I.dim .one Sch.one_mem := by
              congr 1
            rw [this]; exact I.sizeVal_one
          have hd2 : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = 1 := by
            have : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = I.dim .one Sch.one_mem := by
              congr 1
            rw [this]; exact I.sizeVal_one
          exact ⟨hd1 ▸ h.1, hd2 ▸ h.2⟩
    · by_cases h1 : arity r = 1
      · have hvec : (Sch.typeOf A).IsVector := hmr ▸ enc.unary_isVector hr h1
        have ha_fv : ∀ v : Var,
            (FOFormula.rel (C := C) r (fun _ : Fin (arity r) => v)).freeVars = {v} := fun v => by
          ext w; simp only [FOFormula.freeVars_rel,
            Finset.mem_image, Finset.mem_univ,
            true_and,
            Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
        have ha_all : ∀ v : Var,
            (FOFormula.rel (C := C) r (fun _ : Fin (arity r) => v)).allVars = {v} :=
          fun v => ha_fv v
        by_cases hcol : (Sch.typeOf A).2 = .one
        · constructor
          · refine ⟨.and (.rel r (fun _ => x)) (.le x .one),
              ⟨⟨trivial, trivial⟩, ⟨har, trivial⟩,
                hcard_le _ (by simp [ha_all])⟩,
              ⟨hr, Voc.one_mem⟩, by simp [ha_all],
              by simp [ha_fv], fun K _ I i => ?_⟩
            rw [MatlangExpr.evalEntry_mat _ hA, FOFormula.eval_and]
            simp only [FOFormula.eval_rel, FOFormula.eval_le,
              hr, Voc.one_mem, ↓reduceDIte,
              Database.constVal_one,
              enc.toDatabase_relVal_apply, enc.tupleToCoords_one h1, hmr, hcol, ↓reduceIte]
            by_cases hi : i = 1
            · subst hi; simp
            · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
              simp only [hnot, ↓reduceIte, mul_zero]
              rw [← MatlangExpr.evalEntry_mat I hA]
              refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h => hnot ?_
              have hd2 : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = 1 := by
                have : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = I.dim .one Sch.one_mem := by
                  congr 1
                rw [this]; exact I.sizeVal_one
              exact hd2 ▸ h.2
          · intro _
            refine ⟨.and (.rel r (fun _ => x)) (.le y .one),
              ⟨⟨trivial, trivial⟩, ⟨har, trivial⟩,
                hcard_le _ (by simp [ha_all])⟩,
              ⟨hr, Voc.one_mem⟩, by simp [ha_all],
              by simp [ha_fv], fun K _ I i j => ?_⟩
            rw [MatlangExpr.evalEntry_mat _ hA, FOFormula.eval_and]
            simp only [FOFormula.eval_rel, FOFormula.eval_le,
              hr, Voc.one_mem, ↓reduceDIte,
              Database.constVal_one,
              enc.toDatabase_relVal_apply, enc.tupleToCoords_one h1, hmr, hcol, ↓reduceIte,
              Function.comp_apply, Function.update_self, Function.update_of_ne hxy.symm]
            by_cases hj : j = 1
            · subst hj; simp
            · have hnot : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
              simp only [hnot, ↓reduceIte, mul_zero]
              rw [← MatlangExpr.evalEntry_mat I hA]
              refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h => hnot ?_
              have hd2 : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = 1 := by
                have : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = I.dim .one Sch.one_mem := by
                  congr 1
                rw [this]; exact I.sizeVal_one
              exact hd2 ▸ h.2
        · have hrow : (Sch.typeOf A).1 = .one := hvec.resolve_right hcol
          constructor
          · refine ⟨.and (.rel r (fun _ => x)) (.le x .one),
              ⟨⟨trivial, trivial⟩, ⟨har, trivial⟩,
                hcard_le _ (by simp [ha_all])⟩,
              ⟨hr, Voc.one_mem⟩, by simp [ha_all],
              by simp [ha_fv], fun K _ I i => ?_⟩
            rw [MatlangExpr.evalEntry_mat _ hA, FOFormula.eval_and]
            simp only [FOFormula.eval_rel, FOFormula.eval_le,
              hr, Voc.one_mem, ↓reduceDIte,
              Database.constVal_one,
              enc.toDatabase_relVal_apply, enc.tupleToCoords_one h1, hmr, hcol, ↓reduceIte]
            by_cases hi : i = 1
            · subst hi; simp
            · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
              simp only [hnot, ↓reduceIte, mul_zero]
              rw [← MatlangExpr.evalEntry_mat I hA]
              refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h => hnot ?_
              have hd1 : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = 1 := by
                have : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = I.dim .one Sch.one_mem := by
                  congr 1
                rw [this]; exact I.sizeVal_one
              exact hd1 ▸ h.1
          · intro _
            refine ⟨.and (.le x .one) (.rel r (fun _ => y)),
              ⟨⟨trivial, trivial⟩, ⟨trivial, har⟩,
                hcard_le _ (by simp [ha_all])⟩,
              ⟨Voc.one_mem, hr⟩, by simp [ha_all],
              by simp [ha_fv], fun K _ I i j => ?_⟩
            rw [MatlangExpr.evalEntry_mat _ hA, FOFormula.eval_and]
            simp only [FOFormula.eval_rel, FOFormula.eval_le,
              hr, Voc.one_mem, ↓reduceDIte,
              Database.constVal_one,
              enc.toDatabase_relVal_apply, enc.tupleToCoords_one h1, hmr, hcol, ↓reduceIte,
              Function.comp_apply, Function.update_self, Function.update_of_ne hxy.symm]
            by_cases hi : i = 1
            · subst hi; simp
            · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
              simp only [hnot, ↓reduceIte, zero_mul]
              rw [← MatlangExpr.evalEntry_mat I hA]
              refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h => hnot ?_
              have hd1 : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = 1 := by
                have : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = I.dim .one Sch.one_mem := by
                  congr 1
                rw [this]; exact I.sizeVal_one
              exact hd1 ▸ h.1
      · have h2 : arity r = 2 := by omega
        constructor
        · have hfv : (FOFormula.rel (C := C) r (fun _ : Fin (arity r) => x)).freeVars = {x} := by
            ext w; simp only [FOFormula.freeVars_rel,
              Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
          have hall : (FOFormula.rel (C := C) r (fun _ : Fin (arity r) => x)).allVars = {x} := hfv
          refine ⟨.rel r (fun _ => x),
            ⟨trivial, har, hcard_le _ (by rw [hall]; simp)⟩, hr,
            by rw [hall]; simp, hfv, fun K _ I i => ?_⟩
          rw [MatlangExpr.evalEntry_mat _ hA]
          simp [hr, enc.toDatabase_relVal_apply, enc.tupleToCoords_two h2, hmr]
        · intro _
          let args : Fin (arity r) → Var := fun k => if k.val = 0 then x else y
          have hfv : (FOFormula.rel (C := C) r args).freeVars = {x, y} := by
            ext w; simp only [FOFormula.freeVars_rel,
              Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨k, rfl⟩; dsimp only [args]; split_ifs <;> simp
            · rintro (rfl | rfl)
              · exact ⟨⟨0, by omega⟩, rfl⟩
              · exact ⟨⟨1, by omega⟩, rfl⟩
          have hall : (FOFormula.rel (C := C) r args).allVars = {x, y} := hfv
          refine ⟨.rel r args, ⟨trivial, har, hcard_le _ (by rw [hall])⟩,
            hr, by rw [hall], hfv, fun K _ I i j => ?_⟩
          rw [MatlangExpr.evalEntry_mat _ hA]
          simp only [FOFormula.eval_rel,
            hr, ↓reduceDIte, enc.toDatabase_relVal_apply,
            enc.tupleToCoords_two h2, hmr, Function.comp_apply, args, ↓reduceIte,
            Nat.one_ne_zero, Function.update_self, Function.update_of_ne hxy.symm]
  | @ones α hα =>
    cases ht
    have hcard_le : ∀ (φ : FOFormula arity C), φ.allVars ⊆ {x, y} → φ.allVars.card ≤ 2 :=
      fun _ h => (Finset.card_le_card h).trans (Finset.card_pair hxy).le
    constructor
    · refine ⟨.le x .one, ⟨trivial, trivial, hcard_le _ (by simp)⟩,
        Voc.one_mem, by simp, by simp, fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_ones _ hα]
      simp only [FOFormula.eval_le,
        Voc.one_mem, ↓reduceDIte, Database.constVal_one]
      by_cases hi : i = 1
      · subst hi; simp [one_le]
      · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
        simp [hi, hnot]
    · intro _
      have hc : enc.constOf α ∈ Voc.consts := enc.constOf_mem hα
      refine ⟨.and (.le x (enc.constOf α)) (.le y .one),
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, hcard_le _ (by simp)⟩,
        ⟨hc, Voc.one_mem⟩, by simp, by simp,
        fun K _ I i j => ?_⟩
      rw [MatlangExpr.evalEntry_ones _ hα, FOFormula.eval_and]
      simp only [FOFormula.eval_le,
        hc, Voc.one_mem, ↓reduceDIte,
        SchemaEncoding.toDatabase_constVal,
          Function.update_self, Function.update_of_ne hxy.symm]
      have hd : I.dim (enc.sizeOf (enc.constOf α)) (enc.sizeOf_mem hc) = I.dim α hα := by
        congr 1; exact enc.sizeOf_constOf hα
      have hd1 : I.dim (enc.sizeOf .one) (enc.sizeOf_mem Voc.one_mem) = 1 := by
        have h1 : I.dim (enc.sizeOf .one) (enc.sizeOf_mem Voc.one_mem) =
            I.dim .one Sch.one_mem := by
          congr 1; exact enc.sizeOf_one
        rw [h1]; exact I.sizeVal_one
      rw [hd, hd1]
      by_cases hi : i ≤ I.dim α hα <;> by_cases hj : j = 1
      · subst hj; simp [hi]
      · have hnot : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
        simp [hi, hj, hnot]
      · subst hj; simp [hi]
      · have hnot : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
        simp [hi, hj, hnot]
  | @iden α hα =>
    cases ht
    have hcard_le : ∀ (φ : FOFormula arity C), φ.allVars ⊆ {x, y} → φ.allVars.card ≤ 2 :=
      fun _ h => (Finset.card_le_card h).trans (Finset.card_pair hxy).le
    have hc : enc.constOf α ∈ Voc.consts := enc.constOf_mem hα
    constructor
    · refine ⟨.le x (enc.constOf α),
        ⟨trivial, trivial, hcard_le _ (by simp)⟩, hc,
        by simp, by simp, fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_iden _ hα]
      simp only [FOFormula.eval_le,
        hc, ↓reduceDIte, SchemaEncoding.toDatabase_constVal,
        and_true]
      have hd : I.dim (enc.sizeOf (enc.constOf α)) (enc.sizeOf_mem hc) = I.dim α hα := by
        congr 1; exact enc.sizeOf_constOf hα
      have hle : i ≤ I.dim (enc.sizeOf (enc.constOf α)) (enc.sizeOf_mem hc) ↔ i ≤ I.dim α hα := by
        rw [hd]
      simp [hle]
    · intro hnd
      have hα1 : α = .one := by
        simp only [
          MatlangExpr.hasDiagFactor_iden,


          decide_eq_false_iff_not, not_not] at hnd
        exact hnd
      subst hα1
      refine ⟨.and (.le x .one) (.le y .one),
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, hcard_le _ (by simp)⟩,
        ⟨Voc.one_mem, Voc.one_mem⟩, by simp, by simp,
        fun K _ I i j => ?_⟩
      rw [MatlangExpr.evalEntry_iden _ hα, FOFormula.eval_and]
      simp only [FOFormula.eval_le,
        Voc.one_mem, ↓reduceDIte, Database.constVal_one,
        Function.update_self, Function.update_of_ne hxy.symm, MatInstance.dim_eq, I.sizeVal_one]
      by_cases hi : i = 1 <;> by_cases hj : j = 1
      · subst hi; subst hj; simp
      · subst hi; have hnot : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
        simp [hnot, Ne.symm hj]
      · subst hj; have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
        simp [hi, hnot]
      · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
        simp [hnot]
  | trans hs₁ ih =>
    cases ht with | trans ht₁ =>
    rcases ih ht₁ with ⟨⟨φd, hfo, hov, hall, hfv, hev⟩, hmat⟩
    constructor
    · exact ⟨φd, hfo, hov, hall, hfv, fun K _ I i => hev K I i⟩
    · intro hnd
      rcases hmat hnd with ⟨φm, hfo, hov, hall, hfv, hev⟩
      let σ : Var ≃ Var := Equiv.swap x y
      have hsub : (φm.renameVar σ).allVars ⊆ {x, y} := by
        rw [FOFormula.renameVar_allVars]
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        rcases Finset.mem_insert.mp (hall hu) with rfl | hu'
        · simp [σ]
        · rw [Finset.mem_singleton.mp hu']; simp [σ]
      have hfv' : (φm.renameVar σ).freeVars = {x, y} := by
        rw [FOFormula.renameVar_freeVars_of_inj σ.injective, hfv]
        ext w; simp [σ, or_comm]
      refine ⟨φm.renameVar σ, ⟨FOFormula.renameVar_isConj σ hfo.1,
        FOFormula.renameVar_isBinary σ hfo.2.1,
        (Finset.card_le_card hsub).trans (Finset.card_pair hxy).le⟩,
        FOFormula.renameVar_overVoc σ hov, hsub, hfv', fun K _ I i j => ?_⟩
      rw [MatlangExpr.evalEntry_trans, FOFormula.eval_renameVar_of_bijective _ σ.bijective,
        hev K I j i]
      refine FOFormula.eval_congr _ fun w hw => ?_
      rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp [σ, Function.comp_apply, Function.update_of_ne hxy.symm]
      · simp [σ, Function.comp_apply, Function.update_of_ne hxy.symm]
  | @smul e₁ e₂ hs₁ hs₂ ih₁ ih₂ =>
    cases ht with | smul ht₁ ht₂ =>
    rcases ih₁ ht₁ with ⟨⟨φ₁d, hfo₁, hov₁, hall₁, hfv₁, hev₁⟩, _⟩
    rcases ih₂ ht₂ with ⟨⟨φ₂d, hfo₂, hov₂, hall₂, hfv₂, hev₂⟩, hmat₂⟩
    have hcard_le : ∀ (φ : FOFormula arity C), φ.allVars ⊆ {x, y} → φ.allVars.card ≤ 2 :=
      fun _ h => (Finset.card_le_card h).trans (Finset.card_pair hxy).le
    have hsc_eval : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
        (FOFormula.ex x φ₁d).eval (enc.toDatabase I) ν = e₁.evalEntry I 1 1 := fun K _ I ν => by
      have hx_in : x ∈ φ₁d.freeVars := hfv₁ ▸ Finset.mem_singleton_self x
      simp only [
        FOFormula.eval_ex, hx_in, ↓reduceIte]
      have hzero : ∀ d : ℕ+, (1 : ℕ+) < d →
          φ₁d.eval (enc.toDatabase I) (Function.update ν x d) = 0 := fun d hgt => by
        have hc : φ₁d.eval (enc.toDatabase I) (Function.update ν x d) =
            φ₁d.eval (enc.toDatabase I) (fun _ => d) :=
          FOFormula.eval_congr _ fun w hw => by
            rw [hfv₁, Finset.mem_singleton] at hw; subst hw; simp
        rw [hc, ← hev₁ K I d]
        refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => ?_
        have hd1 : I.dim .one Sch.one_mem = 1 := I.sizeVal_one
        exact not_le_of_gt hgt (hd1 ▸ h.1)
      rw [finsum_pnat_eq_sum_fin 1 (fun d => φ₁d.eval (enc.toDatabase I) (Function.update ν x d))
        hzero]
      change (∑ k : Fin 1, φ₁d.eval (enc.toDatabase I) (Function.update ν x (succPNat k.val))) = _
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, succPNat_zero]
      have hc : φ₁d.eval (enc.toDatabase I) (Function.update ν x 1) =
          φ₁d.eval (enc.toDatabase I) (fun _ => 1) :=
        FOFormula.eval_congr _ fun w hw => by
          rw [hfv₁, Finset.mem_singleton] at hw; subst hw; simp
      rw [hc, ← hev₁ K I 1]
    have hex_all : (FOFormula.ex x φ₁d).allVars ⊆ {x, y} :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self x {y}, hall₁⟩
    have hex_fv : (FOFormula.ex x φ₁d).freeVars = ∅ := by simp [hfv₁]
    constructor
    · refine ⟨.and (.ex x φ₁d) φ₂d,
        ⟨⟨hfo₁.1, hfo₂.1⟩, ⟨hfo₁.2.1, hfo₂.2.1⟩, hcard_le _ (Finset.union_subset hex_all hall₂)⟩,
        ⟨hov₁, hov₂⟩, Finset.union_subset hex_all hall₂,
        by rw [FOFormula.freeVars_and, hex_fv, hfv₂]; simp, fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_smul, FOFormula.eval_and, hsc_eval K I, hev₂ K I i]
    · intro hnd
      rcases hmat₂ hnd with ⟨φ₂m, hfo₂m, hov₂m, hall₂m, hfv₂m, hev₂m⟩
      refine ⟨.and (.ex x φ₁d) φ₂m,
        ⟨⟨hfo₁.1, hfo₂m.1⟩, ⟨hfo₁.2.1, hfo₂m.2.1⟩,
          hcard_le _ (Finset.union_subset hex_all hall₂m)⟩,
        ⟨hov₁, hov₂m⟩, Finset.union_subset hex_all hall₂m,
        by rw [FOFormula.freeVars_and, hex_fv, hfv₂m]; simp, fun K _ I i j => ?_⟩
      rw [MatlangExpr.evalEntry_smul, FOFormula.eval_and, hsc_eval K I, hev₂m K I i j]
  | @hadamard e₁ e₂ hs₁ hs₂ ih₁ ih₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    rcases ih₁ ht₁ with ⟨⟨φ₁d, hfo₁, hov₁, hall₁, hfv₁, hev₁⟩, hmat₁⟩
    rcases ih₂ ht₂ with ⟨⟨φ₂d, hfo₂, hov₂, hall₂, hfv₂, hev₂⟩, hmat₂⟩
    have hcard_le : ∀ (φ : FOFormula arity C), φ.allVars ⊆ {x, y} → φ.allVars.card ≤ 2 :=
      fun _ h => (Finset.card_le_card h).trans (Finset.card_pair hxy).le
    constructor
    · refine ⟨.and φ₁d φ₂d, ⟨⟨hfo₁.1, hfo₂.1⟩, ⟨hfo₁.2.1, hfo₂.2.1⟩,
        hcard_le _ (Finset.union_subset hall₁ hall₂)⟩, ⟨hov₁, hov₂⟩,
        Finset.union_subset hall₁ hall₂, by simp [hfv₁, hfv₂],
        fun K _ I i => by rw [MatlangExpr.evalEntry_hadamard, FOFormula.eval_and,
          hev₁ K I i, hev₂ K I i]⟩
    · intro hnd
      simp only [


        MatlangExpr.hasDiagFactor_hadamard,
        Bool.or_eq_false_iff] at hnd
      rcases hmat₁ hnd.1 with ⟨φ₁m, hfo₁m, hov₁m, hall₁m, hfv₁m, hev₁m⟩
      rcases hmat₂ hnd.2 with ⟨φ₂m, hfo₂m, hov₂m, hall₂m, hfv₂m, hev₂m⟩
      refine ⟨.and φ₁m φ₂m, ⟨⟨hfo₁m.1, hfo₂m.1⟩, ⟨hfo₁m.2.1, hfo₂m.2.1⟩,
        hcard_le _ (Finset.union_subset hall₁m hall₂m)⟩, ⟨hov₁m, hov₂m⟩,
        Finset.union_subset hall₁m hall₂m, by simp [hfv₁m, hfv₂m],
        fun K _ I i j => by rw [MatlangExpr.evalEntry_hadamard, FOFormula.eval_and,
          hev₁m K I i j, hev₂m K I i j]⟩
  | @mul_ones e₁ γ hs₁ hγ ih =>
    cases ht with | mul ht₁ ht₂ =>
    cases ht₂
    rcases ih ht₁ with ⟨⟨φ₁d, hfo₁d, hov₁d, hall₁d, hfv₁d, hev₁d⟩, hmat₁⟩
    have hcard_le : ∀ (φ : FOFormula arity C), φ.allVars ⊆ {x, y} → φ.allVars.card ≤ 2 :=
      fun _ h => (Finset.card_le_card h).trans (Finset.card_pair hxy).le
    cases hd : e₁.hasDiagFactor with
    | false =>
      rcases hmat₁ hd with ⟨φ₁m, hfo₁m, hov₁m, hall₁m, hfv₁m, hev₁m⟩
      have hex_fv : (FOFormula.ex y φ₁m).freeVars = {x} := by
        rw [FOFormula.freeVars_ex, hfv₁m]; ext w
        by_cases hwx : w = x <;> simp [hwx, hxy]
      have hex_all : (FOFormula.ex y φ₁m).allVars ⊆ {x, y} :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), hall₁m⟩
      have hsum_eq : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+) (ν : Var → ℕ+),
          ν x = i →
          (FOFormula.ex y φ₁m).eval (enc.toDatabase I) ν =
            ∑ k : Fin (I.dim γ hγ), e₁.evalEntry I i (succPNat k.val) := fun K _ I i ν hνx => by
        have hy_in : y ∈ φ₁m.freeVars :=
          hfv₁m ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        simp only [
          FOFormula.eval_ex, hy_in, ↓reduceIte]
        have hzero : ∀ d : ℕ+, I.dim γ hγ < d →
            φ₁m.eval (enc.toDatabase I) (Function.update ν y d) = 0 := fun d hgt => by
          have hc : φ₁m.eval (enc.toDatabase I) (Function.update ν y d) =
              φ₁m.eval (enc.toDatabase I) (Function.update (fun _ => d) x i) :=
            FOFormula.eval_congr _ fun w hw => by
              rw [hfv₁m, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · simp [Function.update_of_ne hxy, hνx]
              · simp [Function.update_of_ne hxy.symm]
          rw [hc, ← hev₁m K I i d]
          exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h =>
            not_le_of_gt hgt h.2
        rw [finsum_pnat_eq_sum_fin (I.dim γ hγ) _ hzero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hev₁m K I i (succPNat k.val)]
        exact FOFormula.eval_congr _ fun w hw => by
          rw [hfv₁m, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · simp [Function.update_of_ne hxy, hνx]
          · simp [Function.update_of_ne hxy.symm]
      constructor
      · refine ⟨.and (.ex y φ₁m) (.le x .one),
          ⟨⟨hfo₁m.1, trivial⟩, ⟨hfo₁m.2.1, trivial⟩,
            hcard_le _ (Finset.union_subset hex_all (by simp))⟩,
          ⟨hov₁m, Voc.one_mem⟩, Finset.union_subset hex_all (by simp),
          by simp [hex_fv], fun K _ I i => ?_⟩
        rw [MatlangExpr.evalEntry_mul _ ht₁ (.ones hγ), FOFormula.eval_and,
          hsum_eq K I i (fun _ => i) rfl]
        simp only [FOFormula.eval_le,
          Voc.one_mem, ↓reduceDIte, Database.constVal_one]
        by_cases hi : i = 1
        · subst hi
          simp only [le_refl, ↓reduceIte, mul_one]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [MatlangExpr.evalEntry_ones _ hγ]
          have hk : succPNat k.val ≤ I.dim γ hγ := k.isLt
          simp [hk]
        · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
          simp only [hnot, ↓reduceIte, mul_zero]
          apply Finset.sum_eq_zero; intro k _
          rw [MatlangExpr.evalEntry_ones _ hγ]; simp [hi]
      · intro _
        refine ⟨.and (.ex y φ₁m) (.le y .one),
          ⟨⟨hfo₁m.1, trivial⟩, ⟨hfo₁m.2.1, trivial⟩,
            hcard_le _ (Finset.union_subset hex_all (by simp))⟩,
          ⟨hov₁m, Voc.one_mem⟩, Finset.union_subset hex_all (by simp),
          by simp [hex_fv], fun K _ I i j => ?_⟩
        rw [MatlangExpr.evalEntry_mul _ ht₁ (.ones hγ), FOFormula.eval_and,
          hsum_eq K I i (Function.update (fun _ => j) x i) (by simp)]
        simp only [FOFormula.eval_le,
          Voc.one_mem, ↓reduceDIte, Database.constVal_one,
          Function.update_of_ne hxy.symm]
        by_cases hj : j = 1
        · subst hj
          simp only [le_refl, ↓reduceIte, mul_one]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [MatlangExpr.evalEntry_ones _ hγ]
          have hk : succPNat k.val ≤ I.dim γ hγ := k.isLt
          simp [hk]
        · have hnot : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
          simp only [hnot, ↓reduceIte, mul_zero]
          apply Finset.sum_eq_zero; intro k _
          rw [MatlangExpr.evalEntry_ones _ hγ]; simp [hj]
    | true =>
      obtain ⟨hαeq, _⟩ := MatlangExpr.hasDiagFactor_type_eq hs₁ ht₁ hd
      have hsum_diag : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
          (∑ k : Fin (I.dim γ hγ), e₁.evalEntry I i (succPNat k.val)) = e₁.evalEntry I i i := by
        intro K _ I i
        by_cases hi : i ≤ I.dim γ hγ
        · have hi' : i.val - 1 < (I.dim γ hγ).val := by
            have hp := i.pos; have hle : i.val ≤ (I.dim γ hγ).val := hi; omega
          rw [Finset.sum_eq_single ⟨i.val - 1, hi'⟩]
          · rw [succPNat_pred]
          · intro b _ hbne
            have hneq : i ≠ succPNat b.val := by
              intro h; apply hbne; ext; dsimp
              have := congrArg PNat.val h; simp only [succPNat_val] at this
              have := i.pos; omega
            exact evalEntry_eq_zero_of_ne_of_hasDiagFactor hs₁ ht₁ hd I hneq
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · symm
            exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => hi (hαeq ▸ h.1)
          · intro b _
            exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => hi (hαeq ▸ h.1)
      constructor
      · refine ⟨.and φ₁d (.le x .one),
          ⟨⟨hfo₁d.1, trivial⟩, ⟨hfo₁d.2.1, trivial⟩,
            hcard_le _ (Finset.union_subset hall₁d (by simp))⟩,
          ⟨hov₁d, Voc.one_mem⟩, Finset.union_subset hall₁d (by simp),
          by simp [hfv₁d], fun K _ I i => ?_⟩
        rw [MatlangExpr.evalEntry_mul _ ht₁ (.ones hγ), FOFormula.eval_and, ← hev₁d K I i,
          ← hsum_diag K I i]
        simp only [FOFormula.eval_le,
          Voc.one_mem, ↓reduceDIte, Database.constVal_one]
        by_cases hi : i = 1
        · subst hi; simp only [le_refl, ↓reduceIte, mul_one]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [MatlangExpr.evalEntry_ones _ hγ]
          have hk : succPNat k.val ≤ I.dim γ hγ := k.isLt
          simp [hk]
        · have hnot : ¬ i ≤ (1 : ℕ+) := fun h => hi (le_antisymm h one_le)
          simp only [hnot, ↓reduceIte, mul_zero]
          apply Finset.sum_eq_zero; intro k _
          rw [MatlangExpr.evalEntry_ones _ hγ]; simp [hi]
      · intro _
        refine ⟨.and φ₁d (.le y .one),
          ⟨⟨hfo₁d.1, trivial⟩, ⟨hfo₁d.2.1, trivial⟩,
            hcard_le _ (Finset.union_subset hall₁d (by simp))⟩,
          ⟨hov₁d, Voc.one_mem⟩, Finset.union_subset hall₁d (by simp),
          by simp [hfv₁d], fun K _ I i j => ?_⟩
        rw [MatlangExpr.evalEntry_mul _ ht₁ (.ones hγ), FOFormula.eval_and]
        have h1eq : φ₁d.eval (enc.toDatabase I) (Function.update (fun _ => j) x i) =
            e₁.evalEntry I i i := by
          rw [hev₁d K I i]
          exact FOFormula.eval_congr _ fun w hw => by
            rw [hfv₁d, Finset.mem_singleton] at hw; subst hw; simp
        rw [h1eq, ← hsum_diag K I i]
        simp only [FOFormula.eval_le,
          Voc.one_mem, ↓reduceDIte, Database.constVal_one,
          Function.update_of_ne hxy.symm]
        by_cases hj : j = 1
        · subst hj; simp only [le_refl, ↓reduceIte, mul_one]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [MatlangExpr.evalEntry_ones _ hγ]
          have hk : succPNat k.val ≤ I.dim γ hγ := k.isLt
          simp [hk]
        · have hnot : ¬ j ≤ (1 : ℕ+) := fun h => hj (le_antisymm h one_le)
          simp only [hnot, ↓reduceIte, mul_zero]
          apply Finset.sum_eq_zero; intro k _
          rw [MatlangExpr.evalEntry_ones _ hγ]; simp [hj]
  | @mul_ones_trans e₁ γ hs₁ hγ ih =>
    cases ht with | mul ht₁ ht₂ =>
    cases ht₂ with | trans ht₂ =>
    cases ht₂
    have hnd₁ : e₁.hasDiagFactor = false := by
      cases h : e₁.hasDiagFactor
      · rfl
      · exfalso; have ⟨heq, hne⟩ := MatlangExpr.hasDiagFactor_type_eq hs₁ ht₁ h
        exact hne heq
    rcases (ih ht₁).2 hnd₁ with ⟨φ₁m, hfo₁m, hov₁m, hall₁m, hfv₁m, hev₁m⟩
    have hcard_le : ∀ (φ : FOFormula arity C), φ.allVars ⊆ {x, y} → φ.allVars.card ≤ 2 :=
      fun _ h => (Finset.card_le_card h).trans (Finset.card_pair hxy).le
    have hex_fv : (FOFormula.ex y φ₁m).freeVars = {x} := by
      rw [FOFormula.freeVars_ex, hfv₁m]; ext w
      by_cases hwx : w = x <;> simp [hwx, hxy]
    have hex_all : (FOFormula.ex y φ₁m).allVars ⊆ {x, y} :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), hall₁m⟩
    have hcγ : enc.constOf γ ∈ Voc.consts := enc.constOf_mem hγ
    have hex_eval : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+) (ν : Var → ℕ+),
        ν x = i →
        (FOFormula.ex y φ₁m).eval (enc.toDatabase I) ν = e₁.evalEntry I i 1 := by
      intro K _ I i ν hνx
      have hy_in : y ∈ φ₁m.freeVars :=
        hfv₁m ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      simp only [
        FOFormula.eval_ex, hy_in, ↓reduceIte]
      have hzero : ∀ d : ℕ+, (1 : ℕ+) < d →
          φ₁m.eval (enc.toDatabase I) (Function.update ν y d) = 0 := fun d hgt => by
        have hc : φ₁m.eval (enc.toDatabase I) (Function.update ν y d) =
            φ₁m.eval (enc.toDatabase I) (Function.update (fun _ => d) x i) :=
          FOFormula.eval_congr _ fun w hw => by
            rw [hfv₁m, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · simp [Function.update_of_ne hxy, hνx]
            · simp [Function.update_of_ne hxy.symm]
        rw [hc, ← hev₁m K I i d]
        refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁ fun h => ?_
        have hd1 : I.dim .one Sch.one_mem = 1 := I.sizeVal_one
        exact not_le_of_gt hgt (hd1 ▸ h.2)
      rw [finsum_pnat_eq_sum_fin 1
        (fun d => φ₁m.eval (enc.toDatabase I) (Function.update ν y d)) hzero]
      change (∑ k : Fin 1, φ₁m.eval (enc.toDatabase I) (Function.update ν y (succPNat k.val))) = _
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, succPNat_zero]
      rw [hev₁m K I i 1]
      exact FOFormula.eval_congr _ fun w hw => by
        rw [hfv₁m, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp [Function.update_of_ne hxy, hνx]
        · simp [Function.update_of_ne hxy.symm]
    constructor
    · refine ⟨.and (.ex y φ₁m) (.le x (enc.constOf γ)),
        ⟨⟨hfo₁m.1, trivial⟩, ⟨hfo₁m.2.1, trivial⟩,
          hcard_le _ (Finset.union_subset hex_all (by simp))⟩,
        ⟨hov₁m, hcγ⟩, Finset.union_subset hex_all (by simp),
        by simp [hex_fv], fun K _ I i => ?_⟩
      rw [evalEntry_mul_ones_trans_col ht₁ hγ, FOFormula.eval_and, hex_eval K I i (fun _ => i) rfl]
      simp only [FOFormula.eval_le,
        hcγ, ↓reduceDIte, SchemaEncoding.toDatabase_constVal]
      have hd : I.dim (enc.sizeOf (enc.constOf γ)) (enc.sizeOf_mem hcγ) = I.dim γ hγ := by
        congr 1; exact enc.sizeOf_constOf hγ
      have hle : i ≤ I.dim (enc.sizeOf (enc.constOf γ)) (enc.sizeOf_mem hcγ) ↔ i ≤ I.dim γ hγ := by
        rw [hd]
      by_cases hi : i ≤ I.dim γ hγ <;> simp [hle, hi]
    · intro _
      refine ⟨.and (.ex y φ₁m) (.le y (enc.constOf γ)),
        ⟨⟨hfo₁m.1, trivial⟩, ⟨hfo₁m.2.1, trivial⟩,
          hcard_le _ (Finset.union_subset hex_all (by simp))⟩,
        ⟨hov₁m, hcγ⟩, Finset.union_subset hex_all (by simp),
        by simp [hex_fv], fun K _ I i j => ?_⟩
      rw [evalEntry_mul_ones_trans_col ht₁ hγ, FOFormula.eval_and,
        hex_eval K I i (Function.update (fun _ => j) x i) (by simp)]
      simp only [FOFormula.eval_le,
        hcγ, ↓reduceDIte, SchemaEncoding.toDatabase_constVal,
        Function.update_of_ne hxy.symm]
      have hd : I.dim (enc.sizeOf (enc.constOf γ)) (enc.sizeOf_mem hcγ) = I.dim γ hγ := by
        congr 1; exact enc.sizeOf_constOf hγ
      have hle : j ≤ I.dim (enc.sizeOf (enc.constOf γ)) (enc.sizeOf_mem hcγ) ↔ j ≤ I.dim γ hγ := by
        rw [hd]
      by_cases hj : j ≤ I.dim γ hγ <;> simp [hle, hj]

/-- **Proposition (`prop:from-fcLang-exp-to-foTwo-formulas`)** (semiring-uniform form):
Every well-typed `fc-MATLANG` expression `e` over `Sch` admits an `FO^∧_2` formula `φ` over `Voc`
with `allVars ⊆ {x, y}` that either simulates `e[i, j]` (`free(φ) = {x, y}`) or simulates the
diagonal `e[i, i]` (`free(φ) = {x}`, with `e[i, j] = 0` for `i ≠ j`) over every `CommSemiring K`.
Moreover, over every nontrivial `CommSemiring K`, `φ` simulates `e` according to
`FormulaSimulatesExpr` (`def:formula-simulates-expression`). -/
public theorem prop_from_fcLang_exp_to_foTwo_formulas (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e : MatlangExpr M S} {t : MatType S}
    (hfc : e.IsFc Sch) (ht : e.HasType Sch t) :
    ∃ φ : FOFormula arity C,
      φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧
      (FormulaSimulatesExprNonDiag enc x y e φ ∨
        ((∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
            i ≠ j → e.evalEntry I i j = 0) ∧
          FormulaSimulatesExprDiag enc x e φ)) ∧
      (∀ (K : Type) [CommSemiring K] [Nontrivial K], FormulaSimulatesExpr K enc x y e φ) := by
  obtain ⟨e', hs', ht', heq⟩ := simplified_fcLang_equiv_fcLang_uniform hfc ht
  rcases simpFc_to_foTwo_both enc hxy hs' ht' with ⟨⟨φd, hfod, hovd, halld, hfvd, hevd⟩, hmat⟩
  cases hd : e'.hasDiagFactor with
  | false =>
    rcases hmat hd with ⟨φm, hfom, hovm, hallm, hfvm, hevm⟩
    refine ⟨φm, hfom, hovm, hallm, Or.inl ⟨hfvm, fun K _ I i j => by
      rw [← heq K I i j, hevm K I i j]⟩, fun K _ _ => ⟨fun hdiag => ?_, fun _ => ⟨hfvm,
      fun I i j => by rw [← heq K I i j, hevm K I i j]⟩⟩⟩
    exfalso
    have hdiag' : e'.IsDiagonal K Sch := by
      rcases hdiag with ⟨α, hne, hte, hz⟩
      exact ⟨α, hne, ht.unique hte ▸ ht', fun I i j hij => (heq K I i j).trans (hz I i j hij)⟩
    have := (MatlangExpr.isDiagonal_iff_hasDiagFactor hs' ht').mp hdiag'
    rw [hd] at this; exact Bool.false_ne_true this
  | true =>
    have hzero : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
        i ≠ j → e.evalEntry I i j = 0 := fun K _ I i j hij => by
      rw [← heq K I i j]
      exact evalEntry_eq_zero_of_ne_of_hasDiagFactor hs' ht' hd I hij
    refine ⟨φd, hfod, hovd, halld, Or.inr ⟨hzero, hfvd, fun K _ I i => by
      rw [← heq K I i i, hevd K I i]⟩, fun K _ _ => ⟨fun _ => ⟨hfvd, fun I i => by
      rw [← heq K I i i, hevd K I i]⟩, fun hnd => ?_⟩⟩
    exfalso; apply hnd
    have hdiag' : e'.IsDiagonal K Sch := (MatlangExpr.isDiagonal_iff_hasDiagFactor hs' ht').mpr hd
    rcases hdiag' with ⟨α, hne, ht'', hz⟩
    exact ⟨α, hne, ht'.unique ht'' ▸ ht, fun I i j hij => (heq K I i j).symm.trans (hz I i j hij)⟩

/-- Helper: build `FOQuery.SimulatesMat` from head-relation agreement. -/
public theorem foQuery_simulatesMat_of_head {K : Type*} [CommSemiring K]
    (Q : FOQuery arity C Voc) (mQ : MatlangQuery M S Sch)
    (enc : SchemaEncoding mQ.extSchema Q.extVoc)
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf Q.head = mQ.head)
    (hhead : ∀ (I : MatInstance K Sch) (d : Fin (arity Q.head) → ℕ+),
      let p := enc.tupleToCoords Q.head d
      mQ.body.evalEntry I p.1 p.2 = Q.evalHead (encBase.toDatabase I) d) :
    Q.SimulatesMat K mQ.toSumQuery enc encBase := by
  intro I
  let I' : MatInstance K mQ.extSchema := mQ.toSumQuery.eval I
  change enc.toDatabase I' = Q.eval (encBase.toDatabase I)
  have hconst : (enc.toDatabase I').constVal = (Q.eval (encBase.toDatabase I)).constVal := by
    funext c hc
    change I.dim (enc.sizeOf c) (enc.sizeOf_mem hc) =
      I.dim (encBase.sizeOf c) (encBase.sizeOf_mem hc)
    congr 1; exact (congrFun hres.2.2.2 c).symm
  have hrel : (enc.toDatabase I').relVal = (Q.eval (encBase.toDatabase I)).relVal := by
    funext r hr
    ext d
    rw [enc.toDatabase_relVal_apply]
    by_cases hrH : r = Q.head
    · subst hrH
      simp only [FOQuery.eval_eq, Database.extend_eq, ↓reduceDIte]
      have hmeq : I'.entry (enc.matOf Q.head) (enc.matOf_mem hr)
          (enc.tupleToCoords Q.head d).1 (enc.tupleToCoords Q.head d).2 =
          (mQ.toSumQuery.eval I).entry mQ.head (Finset.mem_insert_self _ _)
          (enc.tupleToCoords Q.head d).1 (enc.tupleToCoords Q.head d).2 := by
        congr 1
      rw [hmeq]
      exact (SumMatlangQuery.eval_entry_head mQ.toSumQuery I _ _).trans (hhead I d)
    · have hr' : r ∈ Voc.rels := Finset.mem_of_mem_insert_of_ne hr hrH
      simp only [FOQuery.eval_eq, Database.extend_eq, hrH, ↓reduceDIte,
        encBase.toDatabase_relVal_apply]
      have hA : encBase.matOf r ∈ Sch.mats := encBase.matOf_mem hr'
      have hAne : encBase.matOf r ≠ mQ.head := fun h => mQ.head_not_mem (h ▸ hA)
      have hmeq : enc.matOf r = encBase.matOf r := (congrFun hres.2.1 r).symm
      have htyEq : mQ.extSchema.typeOf (enc.matOf r) = Sch.typeOf (encBase.matOf r) := by
        rw [hmeq]; simp [MatlangQuery.extSchema_eq, MatlangQuery.toSumQuery_head,
          MatlangQuery.toSumQuery_outType,
          SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, hAne]
      have htc : enc.tupleToCoords r d = encBase.tupleToCoords r d := by
        simp only [SchemaEncoding.tupleToCoords_eq, htyEq]
      rw [htc]
      have h1 : I'.entry (enc.matOf r) (enc.matOf_mem hr)
          (encBase.tupleToCoords r d).1 (encBase.tupleToCoords r d).2 =
          (mQ.toSumQuery.eval I).entry (encBase.matOf r) (Finset.mem_insert_of_mem hA)
          (encBase.tupleToCoords r d).1 (encBase.tupleToCoords r d).2 := by
        congr 1
      rw [h1, SumMatlangQuery.eval_entry_ne mQ.toSumQuery I hA hAne]
  cases hdb1 : enc.toDatabase I' with
  | mk cv1 _ rv1 =>
  cases hdb2 : Q.eval (encBase.toDatabase I) with
  | mk cv2 _ rv2 =>
  rw [hdb1, hdb2] at hconst hrel
  dsimp only at hconst hrel
  subst hconst; subst hrel; rfl

/-- **Corollary (`cor:from-fcLang-to-foTwo-binary-encoding`)**: Every `fc-MATLANG` query
`mQ : H := e` over `Sch`, when `Rel(H)` has arity 2, is simulated w.r.t. `enc` by an `FO^∧_2` query
`Q : H(x, y) ← φ` (when non-diagonal) or `Q : H(x, x) ← φ` (when diagonal) over every
`CommSemiring K`. -/
public theorem cor_from_fcLang_to_foTwo_binary_encoding (mQ : MatlangQuery M S Sch)
    (hfc : mQ.IsFc) {H : R} (hH : H ∉ Voc.rels) (h2 : arity H = 2)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head)
    {x y : Var} (hxy : x ≠ y) :
    ∃ (Q : FOQuery arity C Voc) (hHq : Q.head = H),
      Q.body.IsFO2 ∧ Q.body.OverVoc Voc ∧
      ((Q.body.freeVars = {x, y} ∧
          Q.headVars = fun k => if k.val = 0 then x else y) ∨
       (Q.body.freeVars = {x} ∧ Q.headVars = fun _ => x)) ∧
      ∀ (K : Type) [CommSemiring K],
        Q.SimulatesMat K mQ.toSumQuery (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase := by
  rcases prop_from_fcLang_exp_to_foTwo_formulas encBase hxy hfc mQ.wellTyped with
    ⟨φ, hfo, hov, _, hnd_or_d, _⟩
  rcases hnd_or_d with ⟨hfv, hev⟩ | ⟨hzero, hfv, hev⟩
  · let hv : Fin (arity H) → Var := fun k => if k.val = 0 then x else y
    let Q : FOQuery arity C Voc :=
      { head := H, head_not_mem := hH, headVars := hv, body := φ,
        safe := FOFormula.isSafe_of_isConj hfo.1, overVoc := hov,
        headVars_eq_freeVars := by
          rw [hfv]; ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨k, rfl⟩; dsimp only [hv]; split_ifs <;> simp
          · rintro (rfl | rfl)
            · exact ⟨⟨0, by omega⟩, rfl⟩
            · exact ⟨⟨1, by omega⟩, rfl⟩ }
    refine ⟨Q, rfl, hfo, hov, Or.inl ⟨hfv, rfl⟩, fun K _ => ?_⟩
    refine foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_
    change mQ.body.evalEntry I (enc.tupleToCoords H d).1 (enc.tupleToCoords H d).2 =
      Q.evalHead (encBase.toDatabase I) d
    rw [enc.tupleToCoords_two h2, Q.evalHead_apply]
    dsimp only [Q] at d ⊢
    have hm : TupleMatchesVars d hv := fun a b hab => by
      have ha : a.val < 2 := h2 ▸ a.isLt
      have hb : b.val < 2 := h2 ▸ b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact congrArg d (Fin.ext (by omega))
      · exfalso; dsimp only [hv] at hab; simp only [ha0, hb0, ↓reduceIte] at hab; exact hxy hab
      · exfalso; dsimp only [hv] at hab; simp only [ha0, hb0, ↓reduceIte] at hab; exact hxy.symm hab
      · exact congrArg d (Fin.ext (by omega))
    split_ifs
    rw [hev K I (d ⟨0, by omega⟩) (d ⟨1, by omega⟩)]
    refine FOFormula.eval_congr _ fun w hw => ?_
    rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · have h0 := valuationOfTuple_apply hm ⟨0, by omega⟩
      simpa [hv] using h0.symm
    · have h1 := valuationOfTuple_apply hm ⟨1, by omega⟩
      simpa [hv, Function.update_of_ne hxy.symm] using h1.symm
  · let hv : Fin (arity H) → Var := fun _ => x
    let Q : FOQuery arity C Voc :=
      { head := H, head_not_mem := hH, headVars := hv, body := φ,
        safe := FOFormula.isSafe_of_isConj hfo.1, overVoc := hov,
        headVars_eq_freeVars := by
          rw [hfv]; ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩ }
    refine ⟨Q, rfl, hfo, hov, Or.inr ⟨hfv, rfl⟩, fun K _ => ?_⟩
    refine foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_
    change mQ.body.evalEntry I (enc.tupleToCoords H d).1 (enc.tupleToCoords H d).2 =
      Q.evalHead (encBase.toDatabase I) d
    rw [enc.tupleToCoords_two h2, Q.evalHead_apply]
    dsimp only [Q] at d ⊢
    by_cases hdeq : d ⟨0, by omega⟩ = d ⟨1, by omega⟩
    · have hm : TupleMatchesVars d hv := fun a b _ => by
        have ha : a.val < 2 := h2 ▸ a.isLt
        have hb : b.val < 2 := h2 ▸ b.isLt
        have ha' : d a = d ⟨0, by omega⟩ := by
          by_cases ha0 : a.val = 0
          · exact congrArg d (Fin.ext ha0)
          · have h1 : a = ⟨1, by omega⟩ := Fin.ext (by change a.val = 1; omega)
            rw [h1, hdeq]
        have hb' : d b = d ⟨0, by omega⟩ := by
          by_cases hb0 : b.val = 0
          · exact congrArg d (Fin.ext hb0)
          · have h1 : b = ⟨1, by omega⟩ := Fin.ext (by change b.val = 1; omega)
            rw [h1, hdeq]
        exact ha'.trans hb'.symm
      split_ifs
      rw [← hdeq, hev K I (d ⟨0, by omega⟩)]
      refine FOFormula.eval_congr _ fun w hw => ?_
      rw [hfv, Finset.mem_singleton] at hw; subst hw
      exact (valuationOfTuple_apply hm ⟨0, by omega⟩).symm
    · have hnm : ¬ TupleMatchesVars d hv := fun hm =>
        hdeq (hm ⟨0, by omega⟩ ⟨1, by omega⟩ rfl)
      split_ifs
      exact hzero K I _ _ hdeq

end FcLangToFO2

end

end Papers.arxiv_2310_04118
