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

public import Papers.arxiv_2310_04118.FcLangToFO2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Equivalence of `fc-MATLANG`, `FO^∧_2`, and Free-Connex Binary CQs

This module combines `FO2ToFcLang` and `FcLangToFO2` to prove `theo_fcLang_equiv_foTwo`
(`theo:fcLang-equiv-foTwo`) and `cor_fcLang_equiv_free_connex_cq`
(`cor:fcLang-equiv-free-connex-cq`) from Section 4.2 of arXiv:2310.04118.
-/

namespace Papers.arxiv_2310_04118

noncomputable section

section Equivalence

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Helper: construct `SumMatlangQuery.SimulatesFO` from head-matrix entrywise agreement on
in-bounds indices. -/
public theorem matlangQuery_simulatesFO_of_head {K : Type*} [CommSemiring K]
    (mQ : MatlangQuery M S Sch) (Q : FOQuery arity C Voc)
    {SchExt : MatSchema M S} (hsch : mQ.toSumQuery.extSchema = SchExt)
    (enc : SchemaEncoding SchExt Q.extVoc)
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf Q.head = mQ.head)
    (hhead : ∀ (db : Database K Voc), encBase.IsConsistent db →
      ∀ (i : Fin ((encBase.toMatInstance db).dim mQ.outType.1 mQ.wellTyped.sizes_mem.1))
        (j : Fin ((encBase.toMatInstance db).dim mQ.outType.2 mQ.wellTyped.sizes_mem.2)),
        Q.evalHead db (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) =
          mQ.body.evalEntry (encBase.toMatInstance db) (succPNat i.val) (succPNat j.val)) :
    mQ.toSumQuery.SimulatesFO K Q (hsch.symm ▸ enc) encBase := by
  cases hsch
  intro db hcons
  let I₁ : MatInstance K mQ.toSumQuery.extSchema := enc.toMatInstance (Q.eval db)
  let I₂ : MatInstance K mQ.toSumQuery.extSchema := mQ.toSumQuery.eval (encBase.toMatInstance db)
  change I₁ = I₂
  have hrelH : enc.relOf mQ.head = Q.head := by
    rw [← hHmat]; exact enc.relOf_matOf (Finset.mem_insert_self _ _)
  have hsize : I₁.sizeVal = I₂.sizeVal := by
    funext α hα
    change db.constVal (enc.constOf α) (enc.constOf_mem hα) =
      db.constVal (encBase.constOf α) (encBase.constOf_mem hα)
    congr 1; exact (congrFun hres.2.2.1 α).symm
  have hentry : ∀ (A : M) (hA : A ∈ mQ.toSumQuery.extSchema.mats) (i j : ℕ+),
      I₁.entry A hA i j = I₂.entry A hA i j := by
    intro A hA i j
    by_cases hAH : A = mQ.head
    · subst hAH
      have htyH : mQ.toSumQuery.extSchema.typeOf mQ.head = mQ.outType := by
        simp [MatlangQuery.toSumQuery_head, MatlangQuery.toSumQuery_outType,
          SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
      have hd1 : I₁.dim (mQ.toSumQuery.extSchema.typeOf mQ.head).1
            (mQ.toSumQuery.extSchema.type_mem _ hA).1 =
          (encBase.toMatInstance db).dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 := by
        change db.constVal (enc.constOf (mQ.toSumQuery.extSchema.typeOf mQ.head).1) _ =
          db.constVal (encBase.constOf mQ.outType.1) _
        congr 1; rw [hres.2.2.1, congrArg Prod.fst htyH]
      have hd2 : I₁.dim (mQ.toSumQuery.extSchema.typeOf mQ.head).2
            (mQ.toSumQuery.extSchema.type_mem _ hA).2 =
          (encBase.toMatInstance db).dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 := by
        change db.constVal (enc.constOf (mQ.toSumQuery.extSchema.typeOf mQ.head).2) _ =
          db.constVal (encBase.constOf mQ.outType.2) _
        congr 1; rw [hres.2.2.1, congrArg Prod.snd htyH]
      have h2eq : I₂.entry mQ.head hA i j =
          mQ.body.evalEntry (encBase.toMatInstance db) i j :=
        SumMatlangQuery.eval_entry_head mQ.toSumQuery (encBase.toMatInstance db) i j
      rw [h2eq]
      rw [MatInstance.entry_eq]
      split_ifs with hi hj
      · have hi' : i.val - 1 < ((encBase.toMatInstance db).dim mQ.outType.1
            mQ.wellTyped.sizes_mem.1 : ℕ) := by rw [← hd1]; exact hi
        have hj' : j.val - 1 < ((encBase.toMatInstance db).dim mQ.outType.2
            mQ.wellTyped.sizes_mem.2 : ℕ) := by rw [← hd2]; exact hj
        have hstep := hhead db hcons ⟨i.val - 1, hi'⟩ ⟨j.val - 1, hj'⟩
        simp only [succPNat_pred] at hstep
        rw [← hstep]
        rw [show I₁.matVal mQ.head hA ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩ =
            (Q.eval db).relVal (enc.relOf mQ.head) (enc.relOf_mem hA)
              (enc.coordsToTuple (enc.relOf mQ.head) i j) from
          (SchemaEncoding.toMatInstance_matVal enc (Q.eval db) mQ.head hA
            ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩).trans (by simp only [succPNat_pred])]
        generalize enc.relOf_mem hA = hrH_mem
        revert hrH_mem; rw [hrelH]; intro hrH_mem
        simp [FOQuery.eval_eq, Database.extend_eq]
      · symm
        refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds _ mQ.wellTyped fun h => ?_
        have hle : j.val ≤ ((encBase.toMatInstance db).dim mQ.outType.2
            mQ.wellTyped.sizes_mem.2).val := h.2
        have hje : (I₁.dim (mQ.toSumQuery.extSchema.typeOf mQ.head).2
            (mQ.toSumQuery.extSchema.type_mem _ hA).2).val =
            ((encBase.toMatInstance db).dim mQ.outType.2 mQ.wellTyped.sizes_mem.2).val :=
          congrArg PNat.val hd2
        have := j.pos; omega
      · symm
        refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds _ mQ.wellTyped fun h => ?_
        have hle : i.val ≤ ((encBase.toMatInstance db).dim mQ.outType.1
            mQ.wellTyped.sizes_mem.1).val := h.1
        have hie : (I₁.dim (mQ.toSumQuery.extSchema.typeOf mQ.head).1
            (mQ.toSumQuery.extSchema.type_mem _ hA).1).val =
            ((encBase.toMatInstance db).dim mQ.outType.1 mQ.wellTyped.sizes_mem.1).val :=
          congrArg PNat.val hd1
        have := i.pos; omega
    · have hA' : A ∈ Sch.mats := Finset.mem_of_mem_insert_of_ne hA hAH
      have hrne : enc.relOf A ≠ Q.head := fun h => hAH (by
        have := congrArg enc.matOf h; rw [enc.matOf_relOf hA, hHmat] at this; exact this)
      have h2eq : I₂.entry A hA i j = (encBase.toMatInstance db).entry A hA' i j :=
        SumMatlangQuery.eval_entry_ne mQ.toSumQuery (encBase.toMatInstance db) hA' hAH i j
      rw [h2eq]
      have htyA : mQ.toSumQuery.extSchema.typeOf A = Sch.typeOf A := by
        simp [MatlangQuery.toSumQuery_head, MatlangQuery.toSumQuery_outType,
          SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, hAH]
      have hd1 : I₁.dim (mQ.toSumQuery.extSchema.typeOf A).1
            (mQ.toSumQuery.extSchema.type_mem _ hA).1 =
          (encBase.toMatInstance db).dim (Sch.typeOf A).1 (Sch.type_mem A hA').1 := by
        change db.constVal (enc.constOf (mQ.toSumQuery.extSchema.typeOf A).1) _ =
          db.constVal (encBase.constOf (Sch.typeOf A).1) _
        congr 1; rw [hres.2.2.1, congrArg Prod.fst htyA]
      have hd2 : I₁.dim (mQ.toSumQuery.extSchema.typeOf A).2
            (mQ.toSumQuery.extSchema.type_mem _ hA).2 =
          (encBase.toMatInstance db).dim (Sch.typeOf A).2 (Sch.type_mem A hA').2 := by
        change db.constVal (enc.constOf (mQ.toSumQuery.extSchema.typeOf A).2) _ =
          db.constVal (encBase.constOf (Sch.typeOf A).2) _
        congr 1; rw [hres.2.2.1, congrArg Prod.snd htyA]
      have hd1v : (I₁.dim (mQ.toSumQuery.extSchema.typeOf A).1
            (mQ.toSumQuery.extSchema.type_mem _ hA).1).val =
          ((encBase.toMatInstance db).dim (Sch.typeOf A).1 (Sch.type_mem A hA').1).val :=
        congrArg PNat.val hd1
      have hd2v : (I₁.dim (mQ.toSumQuery.extSchema.typeOf A).2
            (mQ.toSumQuery.extSchema.type_mem _ hA).2).val =
          ((encBase.toMatInstance db).dim (Sch.typeOf A).2 (Sch.type_mem A hA').2).val :=
        congrArg PNat.val hd2
      rw [MatInstance.entry_eq I₁, MatInstance.entry_eq (encBase.toMatInstance db)]
      split_ifs with hi hj hi' hj'
      · rw [show I₁.matVal A hA ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩ =
            (Q.eval db).relVal (enc.relOf A) (enc.relOf_mem hA)
              (enc.coordsToTuple (enc.relOf A) i j) from
          (SchemaEncoding.toMatInstance_matVal enc (Q.eval db) A hA
            ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩).trans (by simp only [succPNat_pred])]
        rw [show (encBase.toMatInstance db).matVal A hA' ⟨i.val - 1, hi'⟩ ⟨j.val - 1, hj'⟩ =
            db.relVal (encBase.relOf A) (encBase.relOf_mem hA')
              (encBase.coordsToTuple (encBase.relOf A) i j) from
          (SchemaEncoding.toMatInstance_matVal encBase db A hA'
            ⟨i.val - 1, hi'⟩ ⟨j.val - 1, hj'⟩).trans (by simp only [succPNat_pred])]
        simp only [FOQuery.eval_eq, Database.extend_eq, hrne, ↓reduceDIte]
        have hrelEq : enc.relOf A = encBase.relOf A := (congrFun hres.1 A).symm
        have htyEq : mQ.toSumQuery.extSchema.typeOf (enc.matOf (enc.relOf A)) =
            Sch.typeOf (encBase.matOf (encBase.relOf A)) := by
          rw [enc.matOf_relOf hA, encBase.matOf_relOf hA']; exact htyA
        have hr_mem : enc.relOf A ∈ Voc.rels :=
          Finset.mem_of_mem_insert_of_ne (enc.relOf_mem hA) hrne
        have hct : ∀ (r₁ r₂ : R) (hr₁ : r₁ ∈ Voc.rels) (hr₂ : r₂ ∈ Voc.rels) (hrr : r₁ = r₂)
            (ht : mQ.toSumQuery.extSchema.typeOf (enc.matOf r₁) = Sch.typeOf (encBase.matOf r₂)),
            db.relVal r₁ hr₁ (enc.coordsToTuple r₁ i j) =
              db.relVal r₂ hr₂ (encBase.coordsToTuple r₂ i j) := by
          rintro r₁ _ hr₁ hr₂ rfl ht
          congr 1; funext k
          have ht2 : (mQ.toSumQuery.extSchema.typeOf (enc.matOf r₁)).2 =
              (Sch.typeOf (encBase.matOf r₁)).2 := congrArg Prod.snd ht
          simp only [SchemaEncoding.coordsToTuple_eq, ht2]
        exact hct _ _ hr_mem (encBase.relOf_mem hA') hrelEq htyEq
      · exfalso; exact hj' (by omega)
      · exfalso; exact hi' (by omega)
      · exfalso; exact hj (by omega)
      · rfl
      · rfl
      · exfalso; exact hi (by omega)
      · rfl
      · rfl
  cases hm1 : I₁ with
  | mk sv1 _ mv1 =>
  cases hm2 : I₂ with
  | mk sv2 _ mv2 =>
  rw [hm1, hm2] at hsize
  dsimp only at hsize
  subst hsize
  congr 1
  funext A hA
  ext i j
  have h := hentry A hA (succPNat i.val) (succPNat j.val)
  rw [hm1, hm2] at h
  simpa [MatInstance.entry_eq, MatInstance.dim_eq, succPNat_val] using h

/-- **Theorem (`theo:fcLang-equiv-foTwo`, Part 1 — `fc-MATLANG → FO^∧_2`)**:
Every `fc-MATLANG` query `mQ : H := e` over `Sch` is simulated w.r.t. any schema encoding `enc`
(with `arity (Rel(H)) ≤ 2`) by an `FO^∧_2` query `Q` over `Voc`, uniformly over every
`CommSemiring K`. -/
public theorem theo_fcLang_to_foTwo (mQ : MatlangQuery M S Sch) (hfc : mQ.IsFc)
    {H : R} (hH : H ∉ Voc.rels)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hHmat : enc.matOf H = mQ.head) :
    ∃ (Q : FOQuery arity C Voc) (hHq : Q.head = H),
      Q.body.IsFO2 ∧ Q.body.OverVoc Voc ∧
      ∀ (K : Type) [CommSemiring K],
        Q.SimulatesMat K mQ.toSumQuery (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase := by
  have hH_mem : H ∈ (Voc.extend H).rels := Finset.mem_insert_self H Voc.rels
  have har := enc.arity_le_two hH_mem
  have hHty : mQ.extSchema.typeOf (enc.matOf H) = mQ.outType := by
    rw [hHmat]; simp [MatlangQuery.extSchema_eq, MatlangQuery.toSumQuery_head,
      MatlangQuery.toSumQuery_outType,
      SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
  by_cases h2 : arity H = 2
  · rcases cor_from_fcLang_to_foTwo_binary_encoding mQ hfc hH h2 enc encBase hres hHmat
      (x := 0) (y := 1) (by decide) with ⟨Q, hHq, hfo, hov, _, hsim⟩
    exact ⟨Q, hHq, hfo, hov, hsim⟩
  · -- Arity 0 or 1: `mQ.outType` is a vector (or scalar), so `e'` has `hasDiagFactor = false`.
    obtain ⟨e', hs', ht', heq⟩ := simplified_fcLang_equiv_fcLang_uniform hfc mQ.wellTyped
    have hnd : e'.hasDiagFactor = false := by
      cases h : e'.hasDiagFactor
      · rfl
      · exfalso
        have ⟨heqt, hne⟩ := MatlangExpr.hasDiagFactor_type_eq hs' ht' h
        by_cases h0 : arity H = 0
        · have hsc := hHty ▸ enc.nullary_isScalar hH_mem h0
          exact hne (congrArg Prod.fst hsc)
        · have h1 : arity H = 1 := by omega
          have hvec := hHty ▸ enc.unary_isVector hH_mem h1
          rcases hvec with h1' | h2'
          · exact hne h1'
          · exact hne (heqt.trans h2')
    rcases (simpFc_to_foTwo_both encBase (x := 0) (y := 1) (by decide) hs' ht').2 hnd with
      ⟨φm, hfo, hov, hall, hfv, hevm⟩
    by_cases h0 : arity H = 0
    · have hsc : mQ.outType.IsScalar := hHty ▸ enc.nullary_isScalar hH_mem h0
      let ψ : FOFormula arity C := .ex 0 (.ex 1 φm)
      have hψ_fv : ψ.freeVars = ∅ := by
        ext w; simp only [ψ,
          FOFormula.freeVars_ex, hfv, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨h0', h1', rfl | rfl⟩ <;> contradiction
      have hψ_all : ψ.allVars ⊆ {0, 1} := by
        simp only [ψ,
          FOFormula.allVars_ex]
        exact Finset.insert_subset_iff.mpr ⟨by simp,
          Finset.insert_subset_iff.mpr ⟨by simp, hall⟩⟩
      let Q : FOQuery arity C Voc :=
        { head := H, head_not_mem := hH, headVars := fun k => absurd k.isLt (by omega),
          body := ψ, safe := FOFormula.isSafe_of_isConj hfo.1, overVoc := hov,
          headVars_eq_freeVars := by
            rw [hψ_fv]; ext w
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_exists]
            intro k; exact absurd k.isLt (by omega) }
      refine ⟨Q, rfl, ⟨hfo.1, hfo.2.1,
        (Finset.card_le_card hψ_all).trans (Finset.card_pair (by decide)).le⟩, hov, fun K _ => ?_⟩
      refine foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_
      change mQ.body.evalEntry I (enc.tupleToCoords H d).1 (enc.tupleToCoords H d).2 =
        Q.evalHead (encBase.toDatabase I) d
      rw [enc.tupleToCoords_zero h0, Q.evalHead_apply]
      dsimp only [Q] at d ⊢
      have hm : TupleMatchesVars d (fun k : Fin (arity H) => absurd k.isLt (by omega)) :=
        fun a _ _ => absurd a.isLt (by omega)
      split_ifs
      simp only [ψ]
      have h0in : (0 : Var) ∈ (FOFormula.ex 1 φm).freeVars := by
        simp [hfv]
      have h1in : (1 : Var) ∈ φm.freeVars := by simp [hfv]
      simp only [
        FOFormula.eval_ex, h0in, h1in, ↓reduceIte]
      have hinner : ∀ a : ℕ+,
          (∑ᶠ b : ℕ+, φm.eval (encBase.toDatabase I)
            (Function.update (Function.update
              (valuationOfTuple (fun k : Fin (arity H) => absurd k.isLt (by omega)) d) 0 a) 1 b)) =
          e'.evalEntry I a 1 := fun a => by
        have hz : ∀ b : ℕ+, (1 : ℕ+) < b →
            φm.eval (encBase.toDatabase I)
              (Function.update (Function.update
                (valuationOfTuple (fun k : Fin (arity H) => absurd k.isLt (by omega)) d) 0 a) 1 b) =
              0 := by
          intro b hgt
          have hc : φm.eval (encBase.toDatabase I)
              (Function.update (Function.update
                (valuationOfTuple (fun k : Fin (arity H) => absurd k.isLt (by omega)) d) 0 a) 1 b) =
              φm.eval (encBase.toDatabase I) (Function.update (fun _ => b) 0 a) :=
            FOFormula.eval_congr _ fun w hw => by
              rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> simp
          rw [hc, ← hevm K I a b]
          refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht' fun h => ?_
          have hd : I.dim mQ.outType.2 ht'.sizes_mem.2 = 1 := by
            have : I.dim mQ.outType.2 ht'.sizes_mem.2 = I.dim .one Sch.one_mem := by
              congr 1; exact congrArg Prod.snd hsc
            rw [this]; exact I.sizeVal_one
          exact not_le_of_gt hgt (hd ▸ h.2)
        rw [finsum_pnat_eq_sum_fin 1 (fun b => φm.eval (encBase.toDatabase I)
          (Function.update (Function.update
            (valuationOfTuple (fun k : Fin (arity H) => absurd k.isLt (by omega)) d) 0 a) 1 b)) hz]
        change (∑ k : Fin 1, _) = _
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, succPNat_zero]
        rw [hevm K I a 1]
        exact FOFormula.eval_congr _ fun w hw => by
          rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp
      simp_rw [hinner]
      have hz0 : ∀ a : ℕ+, (1 : ℕ+) < a → e'.evalEntry I a 1 = 0 := fun a hgt => by
        refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht' fun h => ?_
        have hd : I.dim mQ.outType.1 ht'.sizes_mem.1 = 1 := by
          have : I.dim mQ.outType.1 ht'.sizes_mem.1 = I.dim .one Sch.one_mem := by
            congr 1; exact congrArg Prod.fst hsc
          rw [this]; exact I.sizeVal_one
        exact not_le_of_gt hgt (hd ▸ h.1)
      rw [finsum_pnat_eq_sum_fin 1 (fun a => e'.evalEntry I a 1) hz0]
      change _ = ∑ k : Fin 1, e'.evalEntry I (succPNat k.val) 1
      rw [Fin.sum_univ_one]
      simp [heq K I 1 1]
    · have h1 : arity H = 1 := by omega
      have hvec : mQ.outType.IsVector := hHty ▸ enc.unary_isVector hH_mem h1
      by_cases hcol : mQ.outType.2 = .one
      · let ψ : FOFormula arity C := .ex 1 φm
        have hψ_fv : ψ.freeVars = {0} := by
          rw [FOFormula.freeVars_ex, hfv]; ext w
          by_cases hw : w = 0 <;> simp [hw]
        have hψ_all : ψ.allVars ⊆ {0, 1} :=
          Finset.insert_subset_iff.mpr ⟨by simp, hall⟩
        let Q : FOQuery arity C Voc :=
          { head := H, head_not_mem := hH, headVars := fun _ => 0, body := ψ,
            safe := FOFormula.isSafe_of_isConj hfo.1, overVoc := hov,
            headVars_eq_freeVars := by
              rw [hψ_fv]; ext w
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩ }
        refine ⟨Q, rfl, ⟨hfo.1, hfo.2.1,
          (Finset.card_le_card hψ_all).trans (Finset.card_pair (by decide)).le⟩, hov, fun K _ => ?_⟩
        refine foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_
        change mQ.body.evalEntry I (enc.tupleToCoords H d).1 (enc.tupleToCoords H d).2 =
          Q.evalHead (encBase.toDatabase I) d
        rw [enc.tupleToCoords_one h1, hHty, Q.evalHead_apply]
        dsimp only [Q] at d ⊢
        simp only [hcol, ↓reduceIte]
        have hm : TupleMatchesVars d (fun _ : Fin (arity H) => (0 : Var)) := fun a b _ => by
          have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
          have hb : b = ⟨0, by omega⟩ := Fin.ext (by have := b.isLt; omega)
          rw [ha, hb]
        split_ifs
        simp only [ψ]
        have h1in : (1 : Var) ∈ φm.freeVars := by simp [hfv]
        simp only [
          FOFormula.eval_ex, h1in, ↓reduceIte]
        have hv0 : valuationOfTuple (fun _ : Fin (arity H) => (0 : Var)) d 0 =
            d ⟨0, by omega⟩ := valuationOfTuple_apply hm ⟨0, by omega⟩
        have hz : ∀ b : ℕ+, (1 : ℕ+) < b →
            φm.eval (encBase.toDatabase I)
              (Function.update (valuationOfTuple (fun _ => 0) d) 1 b) = 0 := fun b hgt => by
          have hc : φm.eval (encBase.toDatabase I)
              (Function.update (valuationOfTuple (fun _ => 0) d) 1 b) =
              φm.eval (encBase.toDatabase I) (Function.update (fun _ => b) 0 (d ⟨0, by omega⟩)) :=
            FOFormula.eval_congr _ fun w hw => by
              rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> simp [hv0]
          rw [hc, ← hevm K I (d ⟨0, by omega⟩) b]
          refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht' fun h => ?_
          have hd : I.dim mQ.outType.2 ht'.sizes_mem.2 = 1 := by
            have : I.dim mQ.outType.2 ht'.sizes_mem.2 = I.dim .one Sch.one_mem := by
              congr 1
            rw [this]; exact I.sizeVal_one
          exact not_le_of_gt hgt (hd ▸ h.2)
        rw [finsum_pnat_eq_sum_fin 1 (fun b => φm.eval (encBase.toDatabase I)
          (Function.update (valuationOfTuple (fun _ => 0) d) 1 b)) hz]
        change _ = ∑ k : Fin 1, _
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, succPNat_zero]
        rw [← heq K I (d ⟨0, by omega⟩) 1, hevm K I (d ⟨0, by omega⟩) 1]
        exact FOFormula.eval_congr _ fun w hw => by
          rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [hv0]
      · have hrow : mQ.outType.1 = .one := hvec.resolve_right hcol
        let ψ : FOFormula arity C := .ex 0 φm
        have hψ_fv : ψ.freeVars = {1} := by
          rw [FOFormula.freeVars_ex, hfv]; ext w
          by_cases hw : w = 1 <;> simp [hw]
        have hψ_all : ψ.allVars ⊆ {0, 1} :=
          Finset.insert_subset_iff.mpr ⟨by simp, hall⟩
        let Q : FOQuery arity C Voc :=
          { head := H, head_not_mem := hH, headVars := fun _ => 1, body := ψ,
            safe := FOFormula.isSafe_of_isConj hfo.1, overVoc := hov,
            headVars_eq_freeVars := by
              rw [hψ_fv]; ext w
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩ }
        refine ⟨Q, rfl, ⟨hfo.1, hfo.2.1,
          (Finset.card_le_card hψ_all).trans (Finset.card_pair (by decide)).le⟩, hov, fun K _ => ?_⟩
        refine foQuery_simulatesMat_of_head Q mQ enc encBase hres hHmat fun I d => ?_
        change mQ.body.evalEntry I (enc.tupleToCoords H d).1 (enc.tupleToCoords H d).2 =
          Q.evalHead (encBase.toDatabase I) d
        rw [enc.tupleToCoords_one h1, hHty, Q.evalHead_apply]
        dsimp only [Q] at d ⊢
        simp only [hcol, ↓reduceIte]
        have hm : TupleMatchesVars d (fun _ : Fin (arity H) => (1 : Var)) := fun a b _ => by
          have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
          have hb : b = ⟨0, by omega⟩ := Fin.ext (by have := b.isLt; omega)
          rw [ha, hb]
        split_ifs
        simp only [ψ]
        have h0in : (0 : Var) ∈ φm.freeVars := by simp [hfv]
        simp only [
          FOFormula.eval_ex, h0in, ↓reduceIte]
        have hv1 : valuationOfTuple (fun _ : Fin (arity H) => (1 : Var)) d 1 =
            d ⟨0, by omega⟩ := valuationOfTuple_apply hm ⟨0, by omega⟩
        have hz : ∀ a : ℕ+, (1 : ℕ+) < a →
            φm.eval (encBase.toDatabase I)
              (Function.update (valuationOfTuple (fun _ => 1) d) 0 a) = 0 := fun a hgt => by
          have hc : φm.eval (encBase.toDatabase I)
              (Function.update (valuationOfTuple (fun _ => 1) d) 0 a) =
              φm.eval (encBase.toDatabase I) (Function.update (fun _ => d ⟨0, by omega⟩) 0 a) :=
            FOFormula.eval_congr _ fun w hw => by
              rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> simp [hv1]
          rw [hc, ← hevm K I a (d ⟨0, by omega⟩)]
          refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht' fun h => ?_
          have hd : I.dim mQ.outType.1 ht'.sizes_mem.1 = 1 := by
            have : I.dim mQ.outType.1 ht'.sizes_mem.1 = I.dim .one Sch.one_mem := by
              congr 1
            rw [this]; exact I.sizeVal_one
          exact not_le_of_gt hgt (hd ▸ h.1)
        rw [finsum_pnat_eq_sum_fin 1 (fun a => φm.eval (encBase.toDatabase I)
          (Function.update (valuationOfTuple (fun _ => 1) d) 0 a)) hz]
        change _ = ∑ k : Fin 1, _
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, succPNat_zero]
        rw [← heq K I 1 (d ⟨0, by omega⟩), hevm K I 1 (d ⟨0, by omega⟩)]
        exact FOFormula.eval_congr _ fun w hw => by
          rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [hv1]

/-- **Theorem (`theo:fcLang-equiv-foTwo`, Part 2 — `FO^∧_2 → fc-MATLANG`)**:
Every well-typed `FO^∧_2` query `Q : H(x̄) ← φ` over `Voc` is simulated w.r.t. `enc` by a
(simplified) `fc-MATLANG` query `mQ` over `Sch`, uniformly over every `CommSemiring K`. -/
public theorem theo_foTwo_to_fcLang (Q : FOQuery arity C Voc) (hfo : Q.body.IsFO2)
    {H : M} {t : MatType S} {ht₁ : t.1 ∈ Sch.sizes} {ht₂ : t.2 ∈ Sch.sizes}
    (hH : H ∉ Sch.mats)
    (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.extVoc)
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hmapH : enc.matOf Q.head = H)
    {τ : Var → SizeSym S} (hwt : WellTypedQuery enc encBase hres τ) :
    ∃ (mQ : MatlangQuery M S Sch) (heqH : mQ.head = H) (heqt : mQ.outType = t),
      mQ.IsFc ∧
      ∀ (K : Type) [CommSemiring K],
        mQ.toSumQuery.SimulatesFO K Q
          (by
            have hsch : mQ.toSumQuery.extSchema = Sch.extend H t ht₁ ht₂ := by
              unfold MatlangQuery.toSumQuery SumMatlangQuery.extSchema
              subst heqH; subst heqt; rfl
            exact hsch.symm ▸ enc)
          encBase := by
  rcases prop_fotwo_to_fc_lang encBase hfo hwt.body_wt with ⟨e, hs, hsim⟩
  have htExt : (Sch.extend H t ht₁ ht₂).typeOf (enc.matOf Q.head) = t := by
    simp [MatSchema.extend_eq, hmapH]
  have har := enc.arity_le_two (Finset.mem_insert_self Q.head Voc.rels)
  by_cases h0 : arity Q.head = 0
  · have ht11 : t = (.one, .one) := htExt ▸ hwt.head_wt.1 h0
    have hfv0 : Q.body.freeVars = ∅ := by
      rw [← Q.headVars_eq_freeVars]; ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      intro k; exact absurd k.isLt (by omega)
    rcases hsim.1 hfv0 with ⟨hte, heve⟩
    let mQ : MatlangQuery M S Sch :=
      { head := H, head_not_mem := hH, outType := t, body := e, wellTyped := ht11.symm ▸ hte }
    refine ⟨mQ, rfl, rfl, hs.toFc, fun K _ => ?_⟩
    refine matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
      enc encBase hres hmapH fun db hcons i j => ?_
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
      have hty := htExt ▸ hwt.head_wt.2.1 h1
      by_cases hcol : t.2 = .one
      · have htEq : t = (τ x, .one) := by
          rcases hty with hA | hA
          · exact hA
          · rw [hA] at hcol; simp only at hcol; rw [hA, hcol]
        let mQ : MatlangQuery M S Sch :=
          { head := H, head_not_mem := hH, outType := t, body := e, wellTyped := htEq.symm ▸ hte }
        refine ⟨mQ, rfl, rfl, hs.toFc, fun K _ => ?_⟩
        refine matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
          enc encBase hres hmapH fun db hcons i j => ?_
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
        refine ⟨mQ, rfl, rfl, hs.toFc.trans, fun K _ => ?_⟩
        refine matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
          enc encBase hres hmapH fun db hcons i j => ?_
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
      · -- Head `H(x₀, x₀)`: `I^{τ x₀} ⊙ (e · (1^{τ x₀})^T)`!
        have hfv1 : Q.body.freeVars = {x₀} := by rw [hfv2, ← hxeq]; simp
        rcases hsim.2.1 x₀ hfv1 with ⟨hte, heve⟩
        have hτx : τ x₀ ∈ Sch.sizes := hte.sizes_mem.1
        have htEq : t = (τ x₀, τ x₀) := by rw [hty, ← hx₀, ← hx₁, hxeq]
        let body : MatlangExpr M S := .hadamard (.iden (τ x₀)) (.mul e (.trans (.ones (τ x₀))))
        let mQ : MatlangQuery M S Sch :=
          { head := H, head_not_mem := hH, outType := t, body := body,
            wellTyped := htEq.symm ▸ .hadamard (.iden hτx) (.mul hte (.trans (.ones hτx))) }
        refine ⟨mQ, rfl, rfl,
          (MatlangExpr.IsSimpFc.hadamard (.iden hτx) (.mul_ones_trans hs hτx)).toFc, fun K _ => ?_⟩
        refine matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
          enc encBase hres hmapH fun db hcons i j => ?_
        rw [Q.evalHead_apply]
        have hi_le : succPNat i.val ≤ (encBase.toMatInstance db).dim (τ x₀) hτx := by
          have hi : i.val < ((encBase.toMatInstance db).dim t.1 ht₁).val := i.isLt
          have hd : ((encBase.toMatInstance db).dim t.1 ht₁).val =
              ((encBase.toMatInstance db).dim (τ x₀) hτx).val := by
            congr 2; exact congrArg Prod.fst htEq
          change i.val + 1 ≤ ((encBase.toMatInstance db).dim (τ x₀) hτx).val; omega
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
            simp only [SchemaEncoding.coordsToTuple_eq, h1, ↓reduceIte]
            split_ifs <;> simp [hij])
          simp only [hi_le, hj_le, hne, and_false, ↓reduceIte, zero_mul]
      · rcases lt_or_gt_of_ne hxeq with hlt | hgt
        · rcases hsim.2.2 x₀ x₁ hlt hfv2 with ⟨hte, heve⟩
          let mQ : MatlangQuery M S Sch :=
            { head := H, head_not_mem := hH, outType := t, body := e, wellTyped := hty.symm ▸ hte }
          refine ⟨mQ, rfl, rfl, hs.toFc, fun K _ => ?_⟩
          refine matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
            enc encBase hres hmapH fun db hcons i j => ?_
          rw [Q.evalHead_apply]
          have hm : TupleMatchesVars
              (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) Q.headVars := by
            intro a b hab
            have ha : a.val < 2 := h2 ▸ a.isLt
            have hb : b.val < 2 := h2 ▸ b.isLt
            by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
            · exact congrArg _ (Fin.ext (by omega))
            · exfalso; have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
              have hb' : b = ⟨1, by omega⟩ := Fin.ext (by change b.val = 1; omega)
              rw [ha', hb'] at hab; exact hxeq hab
            · exfalso; have ha' : a = ⟨1, by omega⟩ := Fin.ext (by change a.val = 1; omega)
              have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
              rw [ha', hb'] at hab; exact hxeq hab.symm
            · exact congrArg _ (Fin.ext (by omega))
          split_ifs
          dsimp only [mQ]
          rw [heve K db hcons (succPNat i.val) (succPNat j.val)]
          refine FOFormula.eval_congr _ fun w hw => ?_
          rw [hfv2, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · rw [hx₀, valuationOfTuple_apply hm ⟨0, by omega⟩]
            simp [SchemaEncoding.coordsToTuple_eq, h1]
          · rw [hx₁, valuationOfTuple_apply hm ⟨1, by omega⟩, ← hx₁]
            simp [SchemaEncoding.coordsToTuple_eq, h1, Function.update_of_ne (ne_of_gt hlt)]
        · have hfv2' : Q.body.freeVars = {x₁, x₀} := hfv2.trans (Finset.pair_comm x₀ x₁)
          rcases hsim.2.2 x₁ x₀ hgt hfv2' with ⟨hte, heve⟩
          let mQ : MatlangQuery M S Sch :=
            { head := H, head_not_mem := hH, outType := t, body := .trans e,
              wellTyped := hty.symm ▸ .trans hte }
          refine ⟨mQ, rfl, rfl, hs.toFc.trans, fun K _ => ?_⟩
          refine matlangQuery_simulatesFO_of_head mQ Q (SchExt := Sch.extend H t ht₁ ht₂) rfl
            enc encBase hres hmapH fun db hcons i j => ?_
          rw [Q.evalHead_apply]
          have hm : TupleMatchesVars
              (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) Q.headVars := by
            intro a b hab
            have ha : a.val < 2 := h2 ▸ a.isLt
            have hb : b.val < 2 := h2 ▸ b.isLt
            by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
            · exact congrArg _ (Fin.ext (by omega))
            · exfalso; have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
              have hb' : b = ⟨1, by omega⟩ := Fin.ext (by change b.val = 1; omega)
              rw [ha', hb'] at hab; exact hxeq hab
            · exfalso; have ha' : a = ⟨1, by omega⟩ := Fin.ext (by change a.val = 1; omega)
              have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
              rw [ha', hb'] at hab; exact hxeq hab.symm
            · exact congrArg _ (Fin.ext (by omega))
          split_ifs
          dsimp only [mQ]
          rw [MatlangExpr.evalEntry_trans, heve K db hcons (succPNat j.val) (succPNat i.val)]
          refine FOFormula.eval_congr _ fun w hw => ?_
          rw [hfv2, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · rw [hx₀, valuationOfTuple_apply hm ⟨0, by omega⟩, ← hx₀]
            simp [SchemaEncoding.coordsToTuple_eq, h1, Function.update_of_ne (ne_of_gt hgt)]
          · rw [hx₁, valuationOfTuple_apply hm ⟨1, by omega⟩]
            simp [SchemaEncoding.coordsToTuple_eq, h1]

/-- **Theorem (`theo:fcLang-equiv-foTwo`)**: Combined bidirectional equivalence between
`fc-MATLANG` queries and `FO^∧_2` queries over every `CommSemiring K`. -/
public theorem theo_fcLang_equiv_foTwo :
    (∀ (mQ : MatlangQuery M S Sch), mQ.IsFc →
      ∀ (H : R), H ∉ Voc.rels →
      ∀ (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
        (encBase : SchemaEncoding Sch Voc),
        (encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
          encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf) →
        enc.matOf H = mQ.head →
        ∃ (Q : FOQuery arity C Voc) (hHq : Q.head = H),
          Q.body.IsFO2 ∧ Q.body.OverVoc Voc ∧
          ∀ (K : Type) [CommSemiring K],
            Q.SimulatesMat K mQ.toSumQuery
              (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) ∧
    (∀ (Q : FOQuery arity C Voc), Q.body.IsFO2 →
      ∀ (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes),
        H ∉ Sch.mats →
        ∀ (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.extVoc)
          (encBase : SchemaEncoding Sch Voc)
          (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
                  encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf),
          enc.matOf Q.head = H →
          ∀ (τ : Var → SizeSym S), WellTypedQuery enc encBase hres τ →
            ∃ (mQ : MatlangQuery M S Sch) (heqH : mQ.head = H) (heqt : mQ.outType = t),
              mQ.IsFc ∧
              ∀ (K : Type) [CommSemiring K],
                mQ.toSumQuery.SimulatesFO K Q
                  (by
                    have hsch : mQ.toSumQuery.extSchema = Sch.extend H t ht₁ ht₂ := by
                      unfold MatlangQuery.toSumQuery SumMatlangQuery.extSchema
                      subst heqH; subst heqt; rfl
                    exact hsch.symm ▸ enc)
                  encBase) :=
  ⟨fun mQ hfc _ hH enc encBase hres hHmat =>
      theo_fcLang_to_foTwo mQ hfc hH enc encBase hres hHmat,
   fun Q hfo _ _ _ _ hH enc encBase hres hmapH _ hwt =>
      theo_foTwo_to_fcLang Q hfo hH enc encBase hres hmapH hwt⟩

/-- Helper: `WellTypedFormula` is preserved under bijective variable renaming. -/
public theorem WellTypedFormula.renameVar {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C}
    {τ : Var → SizeSym S} (hwt : WellTypedFormula enc φ τ) (π : Var ≃ Var) :
    WellTypedFormula enc (φ.renameVar π) (τ ∘ π.symm) := by
  induction hwt generalizing π with
  | rel0 hr h0 args τ hsc => exact .rel0 hr h0 _ _ hsc
  | rel1 hr h1 args α τ hty hτ =>
    refine .rel1 hr h1 _ α _ hty ?_
    simp [Function.comp_apply, hτ]
  | rel2 hr h2 args τ hτ0 hτ1 =>
    refine .rel2 hr h2 _ _ ?_ ?_ <;> simp [Function.comp_apply, hτ0, hτ1]
  | le hc τ hτ =>
    refine .le hc _ ?_
    simp [Function.comp_apply, hτ]
  | and _ _ ih₁ ih₂ => exact .and (ih₁ π) (ih₂ π)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ π) (ih₂ π)
  | @ex y φ τ τ' hφ heq ih =>
    refine .ex (ih π) fun w hw => ?_
    rw [FOFormula.renameVar_freeVars_of_inj π.injective] at hw
    rcases Finset.mem_erase.mp hw with ⟨hne, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact heq u (Finset.mem_erase.mpr ⟨fun h => hne (congrArg π h), hu⟩)

/-- Helper: `WellTypedFormula` depends only on `τ` on `φ.freeVars`. -/
public theorem WellTypedFormula.congr {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C}
    {τ₁ τ₂ : Var → SizeSym S} (hwt : WellTypedFormula enc φ τ₁)
    (heq : ∀ x ∈ φ.freeVars, τ₁ x = τ₂ x) :
    WellTypedFormula enc φ τ₂ := by
  induction hwt generalizing τ₂ with
  | rel0 hr h0 args _ hsc => exact .rel0 hr h0 args τ₂ hsc
  | rel1 hr h1 args α _ hty hτ =>
    refine .rel1 hr h1 args α τ₂ hty ?_
    rw [← heq _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), hτ]
  | rel2 hr h2 args _ hτ0 hτ1 =>
    refine .rel2 hr h2 args τ₂ ?_ ?_
    · rw [← heq _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), hτ0]
    · rw [← heq _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩), hτ1]
  | le hc _ hτ =>
    refine .le hc τ₂ ?_
    rw [← heq _ (Finset.mem_singleton_self _), hτ]
  | and _ _ ih₁ ih₂ =>
    exact .and (ih₁ fun x hx => heq x (Finset.mem_union_left _ hx))
      (ih₂ fun x hx => heq x (Finset.mem_union_right _ hx))
  | or _ _ ih₁ ih₂ =>
    exact .or (ih₁ fun x hx => heq x (Finset.mem_union_left _ hx))
      (ih₂ fun x hx => heq x (Finset.mem_union_right _ hx))
  | ex hφ heq' _ =>
    exact .ex hφ fun x hx => (heq x hx).symm.trans (heq' x hx)

/-- Helper: `WellTypedFormula` under `FOFormula.exList`. -/
public theorem WellTypedFormula.exList {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C}
    {τ τ' : Var → SizeSym S} (ys : List Var) (hwt : WellTypedFormula enc φ τ')
    (heq : ∀ x ∈ φ.freeVars \ ys.toFinset, τ x = τ' x) :
    WellTypedFormula enc (FOFormula.exList ys φ) τ := by
  induction ys generalizing τ with
  | nil =>
    exact hwt.congr fun x hx => (heq x (by simpa using hx)).symm
  | cons y rest ih =>
    refine .ex (ih (τ := Function.update τ y (τ' y)) fun x hx => ?_) fun x hx => ?_
    · by_cases hxy : x = y
      · subst hxy; simp
      · rw [Function.update_of_ne hxy]
        exact heq x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, by
          simp [hxy, (Finset.mem_sdiff.mp hx).2]⟩)
    · rcases Finset.mem_erase.mp hx with ⟨hxy, _⟩
      simp [Function.update_of_ne hxy]

/-- Helper: peeling `exList` from `WellTypedFormula` recovers a witness typing `τ'` for `φ`. -/
private theorem wellTyped_of_exList {enc : SchemaEncoding Sch Voc} {φ : FOFormula arity C}
    {τ : Var → SizeSym S} (ys : List Var)
    (hwt : WellTypedFormula enc (FOFormula.exList ys φ) τ) :
    ∃ τ' : Var → SizeSym S, WellTypedFormula enc φ τ' ∧
      ∀ x ∈ φ.freeVars \ ys.toFinset, τ x = τ' x := by
  induction ys generalizing τ with
  | nil => exact ⟨τ, hwt, fun _ _ => rfl⟩
  | cons y rest ih =>
    cases hwt with | ex hwt1 heq1 =>
    rcases ih hwt1 with ⟨τ', hwt', heq'⟩
    refine ⟨τ', hwt', fun x hx => ?_⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxφ, hxnot⟩
    have hxy : x ≠ y := fun h => hxnot (by simp [h])
    have hxrest : x ∉ rest.toFinset := fun h => hxnot (by simp [h])
    have hxmem : x ∈ (FOFormula.exList rest φ).freeVars.erase y := by
      rw [FOFormula.exList_freeVars]
      exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_sdiff.mpr ⟨hxφ, hxrest⟩⟩
    exact (heq1 x hxmem).trans (heq' x (Finset.mem_sdiff.mpr ⟨hxφ, hxrest⟩))

/-- Helper: peeling `WellTypedFormula` across `CQ.atomsFormula`. -/
private theorem wellTyped_atoms_of_atomsFormula {enc : SchemaEncoding Sch Voc}
    {as : List (CQAtom arity C)} (hne : as ≠ []) {τ : Var → SizeSym S}
    (hwt : WellTypedFormula enc (CQ.atomsFormula as) τ) :
    ∀ a ∈ as, WellTypedFormula enc a.toFormula τ := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro b hb; rw [List.mem_singleton] at hb; subst hb; exact hwt
    | cons b bs =>
      cases hwt with | and h1 h2 =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact h1
      · exact ih (List.cons_ne_nil b bs) h2 c hmem

/-- Helper: `refined_gjt_to_foTwo` preserving `WellTypedFormula enc φ τ`. -/
private theorem refined_gjt_to_foTwo_wellTyped (enc : SchemaEncoding Sch Voc)
    (τ : Var → SizeSym S) (t : GJTTree arity C)
    (hval : t.IsValid) (href : t.IsRefined) (hbin : t.IsBinary) (hov : t.OverVoc Voc)
    (hwt_atoms : ∀ a ∈ t.atoms, WellTypedFormula enc a.toFormula τ) :
    ∀ {x y : Var}, x ≠ y → t.rootVars ⊆ {x, y} →
      ∃ φ : FOFormula arity C,
        φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧ φ.freeVars = t.rootVars ∧
        WellTypedFormula enc φ τ ∧
        ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc t.rootFormula := by
  induction t with
  | leaf a =>
    intro x y hxy hsub
    refine ⟨a.toFormula, ?_, ?_, ?_, ?_, hwt_atoms a (List.mem_singleton_self a), fun K _ => by
      simp only [GJTTree.rootFormula_eq, GJTTree.allVars_leaf,
        GJTTree.rootVars_leaf,
        GJTTree.atoms_leaf,
        CQ.atomsFormula_singleton,
          Finset.sdiff_self, Finset.toList_empty, FOFormula.exList_nil]
      exact ⟨rfl, fun _ _ => rfl⟩⟩
    · refine ⟨?_, ?_, ?_⟩
      · cases a <;> trivial
      · have hba := hbin a (List.mem_singleton_self a)
        cases a with | rel r args => exact hba | le x c => trivial
      · have hall : a.toFormula.allVars = a.vars := by
          cases a <;> simp [CQAtom.toFormula_eq, CQAtom.vars_eq]
        calc a.toFormula.allVars.card = a.vars.card := congrArg Finset.card hall
          _ ≤ ({x, y} : Finset Var).card := Finset.card_le_card hsub
          _ = 2 := Finset.card_pair hxy
    · have hova := hov a (List.mem_singleton_self a)
      cases a <;> simpa [CQAtom.toFormula_eq, CQAtom.OverVoc_eq] using hova
    · cases a <;>
        simpa [CQAtom.toFormula_eq, CQAtom.vars_eq] using hsub
    · cases a <;> simp [CQAtom.toFormula_eq, CQAtom.vars_eq]
  | unary vs c ih =>
    intro x y hxy hsub
    have hval_c : c.IsValid := ⟨hval.1.2, hval.2.2⟩
    have hc_card : c.rootVars.card ≤ 2 := c.card_rootVars_le_two hval_c.1 hbin
    rcases exists_var_bijection_fixing hval.1.1 hc_card hsub hxy with ⟨π, hπ_fix, hπ_img⟩
    have hxy' : π.symm x ≠ π.symm y := fun h => hxy (π.symm.injective h)
    have hc_sub : c.rootVars ⊆ {π.symm x, π.symm y} := by
      intro w hw
      have hmem := hπ_img (Finset.mem_image_of_mem π hw)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · have hw' : w = π.symm x := by rw [← h1, Equiv.symm_apply_apply]
        exact hw' ▸ Finset.mem_insert_self ..
      · have h2' := Finset.mem_singleton.mp h2
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
          rw [← h2', Equiv.symm_apply_apply]))
    rcases ih hval_c href hbin hov hwt_atoms hxy' hc_sub with
      ⟨ψ, hψ_fo2, hψ_ov, hψ_all, hψ_fv, hψ_wt, hψ_eq⟩
    let ys := (c.rootVars \ vs).toList
    let φ := FOFormula.exList (ys.map π) (ψ.renameVar π)
    have hφ_all : φ.allVars ⊆ {x, y} := by
      rw [FOFormula.exList_allVars, FOFormula.renameVar_allVars]
      refine Finset.union_subset ?_ ?_
      · intro w hw
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨u, hu, rfl⟩
        exact hπ_img (Finset.mem_image_of_mem π (Finset.mem_sdiff.mp (Finset.mem_toList.mp hu)).1)
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        rcases Finset.mem_insert.mp (hψ_all hu) with rfl | hu'
        · simp
        · rw [Finset.mem_singleton.mp hu']; simp
    have hφ_fv : φ.freeVars = vs := by
      rw [FOFormula.exList_freeVars, FOFormula.renameVar_freeVars_of_inj π.injective, hψ_fv]
      ext w; simp only [Finset.mem_sdiff, Finset.mem_image, List.mem_toFinset, List.mem_map, ys,
        Finset.mem_toList]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        have huv : u ∈ vs := by by_contra hnu; exact hnot ⟨u, ⟨hu, hnu⟩, rfl⟩
        rwa [hπ_fix u huv]
      · intro hw
        refine ⟨⟨w, hval.1.1 hw, hπ_fix w hw⟩, ?_⟩
        rintro ⟨u, ⟨_, hnu⟩, heq⟩
        have huw : u = w := π.injective (heq.trans (hπ_fix w hw).symm)
        exact hnu (huw ▸ hw)
    have hφ_wt : WellTypedFormula enc φ τ := by
      refine (hψ_wt.renameVar π).exList (ys.map π) fun w hw => ?_
      have hwv : w ∈ vs := by
        rw [← hφ_fv, FOFormula.exList_freeVars]; exact hw
      simp only [Function.comp_apply]
      have hsym : π.symm w = w := by
        have := congrArg π.symm (hπ_fix w hwv)
        simpa using this.symm
      rw [hsym]
    refine ⟨φ, ⟨FOFormula.exList_isConj _ (FOFormula.renameVar_isConj π hψ_fo2.1),
      FOFormula.exList_isBinary _ (FOFormula.renameVar_isBinary π hψ_fo2.2.1),
      (Finset.card_le_card hφ_all).trans (Finset.card_pair hxy).le⟩,
      FOFormula.exList_overVoc _ (FOFormula.renameVar_overVoc π hψ_ov),
      hφ_all, hφ_fv, hφ_wt, fun K _ => ?_⟩
    have hproj := lemma_child_formula_projection (Voc := Voc) hval K
    have hex_eq := FOFormula.equiv_exList ys (hψ_eq K)
    refine ⟨by rw [hφ_fv, GJTTree.rootFormula_freeVars hval.1]; rfl, fun db ν => ?_⟩
    have h1 : φ.eval db ν = (FOFormula.exList ys ψ).eval db (ν ∘ π) := by
      dsimp only [φ]
      rw [← FOFormula.renameVar_exList, FOFormula.eval_renameVar_of_bijective db π.bijective]
    have h2 : (FOFormula.exList ys ψ).eval db (ν ∘ π) = (FOFormula.exList ys ψ).eval db ν := by
      refine FOFormula.eval_congr db fun w hw => ?_
      rw [FOFormula.exList_freeVars, hψ_fv] at hw
      have hwv : w ∈ vs := by
        have hmem := Finset.mem_sdiff.mp hw
        by_contra hnot
        exact hmem.2 (List.mem_toFinset.mpr (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hmem.1, hnot⟩)))
      simp [Function.comp_apply, hπ_fix w hwv]
    rw [h1, h2, hex_eq.2 db ν, ← hproj.2 db ν]
  | binary vs c₁ c₂ ih₁ ih₂ =>
    intro x y hxy hsub
    have hval₁ : c₁.IsValid := ⟨hval.1.2.1, hval.2.2.2.2.1⟩
    have hval₂ : c₂.IsValid := ⟨hval.1.2.2, hval.2.2.2.2.2⟩
    have hbin₁ : c₁.IsBinary := fun a ha => hbin a (List.mem_append_left _ ha)
    have hbin₂ : c₂.IsBinary := fun a ha => hbin a (List.mem_append_right _ ha)
    have hov₁ : c₁.OverVoc Voc := fun a ha => hov a (List.mem_append_left _ ha)
    have hov₂ : c₂.OverVoc Voc := fun a ha => hov a (List.mem_append_right _ ha)
    have hwt₁ : ∀ a ∈ c₁.atoms, WellTypedFormula enc a.toFormula τ :=
      fun a ha => hwt_atoms a (List.mem_append_left _ ha)
    have hwt₂ : ∀ a ∈ c₂.atoms, WellTypedFormula enc a.toFormula τ :=
      fun a ha => hwt_atoms a (List.mem_append_right _ ha)
    rcases ih₁ hval₁ href.2.2.1 hbin₁ hov₁ hwt₁ hxy (href.1.trans hsub) with
      ⟨ψ₁, hfo₁, hovf₁, hall₁, hfv₁, hwtφ₁, heq₁⟩
    rcases ih₂ hval₂ href.2.2.2 hbin₂ hov₂ hwt₂ hxy (href.2.1.trans hsub) with
      ⟨ψ₂, hfo₂, hovf₂, hall₂, hfv₂, hwtφ₂, heq₂⟩
    have hall : (FOFormula.and ψ₁ ψ₂).allVars ⊆ {x, y} := Finset.union_subset hall₁ hall₂
    have hfv : (FOFormula.and ψ₁ ψ₂).freeVars = vs := by
      rw [FOFormula.freeVars_and, hfv₁, hfv₂]
      refine Finset.Subset.antisymm (Finset.union_subset href.1 href.2.1) ?_
      rcases hval.1.1 with hl | hr
      · exact hl.trans Finset.subset_union_left
      · exact hr.trans Finset.subset_union_right
    refine ⟨.and ψ₁ ψ₂, ⟨⟨hfo₁.1, hfo₂.1⟩, ⟨hfo₁.2.1, hfo₂.2.1⟩,
        (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩,
      ⟨hovf₁, hovf₂⟩, hall, hfv, .and hwtφ₁ hwtφ₂, fun K _ => ?_⟩
    exact FOFormula.equiv_trans (FOFormula.equiv_and (heq₁ K) (heq₂ K))
      (FOFormula.equiv_symm
        (lemma_children_formulas_conjunction (Voc := Voc) hval href.1 href.2.1 K))

/-- Helper: every well-typed free-connex binary CQ `Q` has an equivalent well-typed `FO^∧_2`
formula `φ` with the same type map `τ`. -/
public theorem wellTyped_freeConnex_cq_to_foTwo (enc : SchemaEncoding Sch Voc)
    (Q : CQ arity C Voc) (hbin : Q.IsBinary) (hfc : Q.IsFreeConnex)
    {τ : Var → SizeSym S} (hwt : WellTypedFormula enc Q.bodyFormula τ) :
    ∃ φ : FOFormula arity C,
      φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.freeVars = Q.freeVars ∧ WellTypedFormula enc φ τ ∧
      ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc Q.bodyFormula := by
  rcases wellTyped_of_exList Q.boundVars hwt with ⟨τ', hwt_atomsF, hτ_eq⟩
  have hwt_atoms : ∀ a ∈ Q.atoms, WellTypedFormula enc a.toFormula τ' :=
    wellTyped_atoms_of_atomsFormula Q.atoms_nonempty hwt_atomsF
  rcases (prop_free_connex_iff_syntactic_qp Q hbin).mp hfc with ⟨ct, hval, hperm, hcon⟩
  have hbin_ct : ct.toGJT.IsBinary := fun a ha => hbin.2 a (hperm.subset ha)
  have hov_ct : ct.toGJT.OverVoc Voc := fun a ha => Q.atoms_overVoc a (hperm.subset ha)
  have hcard : ct.connexVars.card ≤ 2 := by
    rw [hcon, CQ.freeVars_eq]
    calc (Finset.univ.image Q.headVars).card ≤ (Finset.univ : Finset (Fin (arity Q.head))).card :=
          Finset.card_image_le
      _ = arity Q.head := by simp
      _ ≤ 2 := hbin.1
  rcases exists_pair_superset ct.connexVars hcard with ⟨x, y, hxy, hsub⟩
  have hfront_list : ∀ (ts : List (GJTTree arity C)), ts ≠ [] →
      (∀ t ∈ ts, t.IsValid ∧ t.IsBinary ∧ t.OverVoc Voc ∧ t.rootVars ⊆ {x, y} ∧
        ∀ a ∈ t.atoms, WellTypedFormula enc a.toFormula τ') →
      ∃ φ : FOFormula arity C,
        φ.IsFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧ WellTypedFormula enc φ τ' ∧
        ∀ (K : Type) [CommSemiring K],
          φ.Equiv K Voc (FOFormula.bigAnd (ts.map GJTTree.rootFormula)) := by
    intro ts hne hts
    induction ts with
    | nil => exact absurd rfl hne
    | cons t rest ih =>
      rcases hts t (List.mem_cons_self ..) with ⟨hvt, hbt, hovt, hst, hwtt⟩
      have hval_r : t.refine.IsValid := ⟨t.refine_isGuardValid hvt.1, t.refine_isConnected hvt.2⟩
      have hbin_r : t.refine.IsBinary := fun a ha => hbt a (t.refine_atoms ▸ ha)
      have hov_r : t.refine.OverVoc Voc := fun a ha => hovt a (t.refine_atoms ▸ ha)
      have hwt_r : ∀ a ∈ t.refine.atoms, WellTypedFormula enc a.toFormula τ' :=
        fun a ha => hwtt a (t.refine_atoms ▸ ha)
      rcases refined_gjt_to_foTwo_wellTyped enc τ' t.refine hval_r t.refine_isRefined hbin_r hov_r
        hwt_r hxy (t.refine_rootVars ▸ hst) with ⟨φ₁, hfo₁, hov₁, hall₁, _, hwt₁, heq₁⟩
      have heq₁' : ∀ (K : Type) [CommSemiring K], φ₁.Equiv K Voc t.rootFormula := fun K _ =>
        FOFormula.equiv_trans (heq₁ K) ⟨by
          rw [GJTTree.rootFormula_freeVars hval_r.1, GJTTree.rootFormula_freeVars hvt.1,
            t.refine_rootVars],
          fun db ν => by
            simp only [GJTTree.rootFormula_eq, t.refine_allVars, t.refine_rootVars, t.refine_atoms]⟩
      cases rest with
      | nil => exact ⟨φ₁, hfo₁, hov₁, hall₁, hwt₁, heq₁'⟩
      | cons t₂ rest' =>
        rcases ih (List.cons_ne_nil t₂ rest') (fun u hu => hts u (List.mem_cons_of_mem _ hu)) with
          ⟨φ₂, hfo₂, hov₂, hall₂, hwt₂, heq₂⟩
        have hall : (FOFormula.and φ₁ φ₂).allVars ⊆ {x, y} := Finset.union_subset hall₁ hall₂
        exact ⟨.and φ₁ φ₂, ⟨⟨hfo₁.1, hfo₂.1⟩, ⟨hfo₁.2.1, hfo₂.2.1⟩,
          (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩,
          ⟨hov₁, hov₂⟩, hall, .and hwt₁ hwt₂, fun K _ => FOFormula.equiv_and (heq₁' K) (heq₂ K)⟩
  have hfront_atoms : ∀ t ∈ ct.frontierTrees, ∀ a ∈ t.atoms, a ∈ ct.toGJT.atoms := by
    clear hval hperm hcon hbin_ct hov_ct hcard hsub
    induction ct with
    | frontier u =>
      intro t ht; rw [ConnexTree.frontierTrees_frontier, List.mem_singleton] at ht; subst ht
      exact fun _ h => h
    | unary _ c ih => exact ih
    | binary _ c₁ c₂ ih₁ ih₂ =>
      intro t ht a ha
      rcases List.mem_append.mp ht with ht₁ | ht₂
      · exact List.mem_append_left _ (ih₁ t ht₁ a ha)
      · exact List.mem_append_right _ (ih₂ t ht₂ a ha)
  rcases hfront_list ct.frontierTrees ct.frontierTrees_nonempty (fun t ht => by
      rcases ct.frontierTrees_props hval hbin_ct hov_ct t ht with ⟨hv, hb, ho, hs⟩
      exact ⟨hv, hb, ho, hs.trans hsub, fun a ha =>
        hwt_atoms a (hperm.subset (hfront_atoms t ht a ha))⟩) with
    ⟨φ, hfo, hovf, _, hwtφ', heq⟩
  have heq_ct : ∀ (K : Type) [CommSemiring K], φ.Equiv K Voc ct.formula := fun K _ =>
    FOFormula.equiv_trans (heq K)
      (FOFormula.equiv_symm
        (lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
          (Voc := Voc) ct hval K))
  have hfv_φ : φ.freeVars = Q.freeVars :=
    ((heq_ct ℕ).1.trans (ct.formula_freeVars hval.1)).trans hcon
  have hwtφ : WellTypedFormula enc φ τ := by
    refine hwtφ'.congr fun w hw => ?_
    have hwq : w ∈ Q.freeVars := hfv_φ ▸ hw
    have hw_sdiff : w ∈ (CQ.atomsFormula Q.atoms).freeVars \ Q.boundVars.toFinset := by
      rw [CQ.atomsFormula_freeVars Q.atoms_nonempty]
      exact Q.headVars_eq_free ▸ hwq
    exact (hτ_eq w hw_sdiff).symm
  exact ⟨φ, hfo, hovf, hfv_φ, hwtφ,
    fun K _ => FOFormula.equiv_trans (heq_ct K) (syntacticQP_eval_eq ⟨hval, hperm, hcon⟩ K)⟩

omit [DecidableEq M] [DecidableEq S] in
private theorem foQuery_eval_congr {K : Type*} [CommSemiring K] (db : Database K Voc)
    {head : R} {hn₁ hn₂ : head ∉ Voc.rels} {hv : Fin (arity head) → Var}
    {b₁ b₂ : FOFormula arity C} {s₁ : b₁.IsSafe} {s₂ : b₂.IsSafe}
    {ov₁ : b₁.OverVoc Voc} {ov₂ : b₂.OverVoc Voc}
    {e₁ : Finset.univ.image hv = b₁.freeVars} {e₂ : Finset.univ.image hv = b₂.freeVars}
    (hb : ∀ ν, b₁.eval db ν = b₂.eval db ν) :
    (FOQuery.mk head hn₁ hv b₁ s₁ ov₁ e₁).eval db =
      (FOQuery.mk head hn₂ hv b₂ s₂ ov₂ e₂).eval db := by
  simp only [FOQuery.eval_eq]
  congr 1; ext d
  rw [FOQuery.evalHead_apply, FOQuery.evalHead_apply]
  split_ifs with hm
  · exact hb _
  · rfl

/-- **Corollary (`cor:fcLang-equiv-free-connex-cq`)**: `fc-MATLANG` queries and binary free-connex
CQs have the same expressive power over every `CommSemiring K`:
1. Every `fc-MATLANG` query `mQ` over `Sch` is simulated w.r.t. `enc` by a binary free-connex CQ
   `Q` over `Voc`.
2. Every well-typed binary free-connex CQ `Q` over `Voc` is simulated w.r.t. `enc` by an
   `fc-MATLANG` query `mQ` over `Sch`. -/
public theorem cor_fcLang_equiv_free_connex_cq :
    (∀ (mQ : MatlangQuery M S Sch), mQ.IsFc →
      ∀ (H : R), H ∉ Voc.rels →
      ∀ (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
        (encBase : SchemaEncoding Sch Voc),
        (encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
          encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf) →
        enc.matOf H = mQ.head →
        ∃ (Q : CQ arity C Voc) (hHq : Q.head = H),
          Q.IsBinary ∧ Q.IsFreeConnex ∧
          ∀ (K : Type) [CommSemiring K],
            Q.toFOQuery.SimulatesMat K mQ.toSumQuery
              (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) ∧
    (∀ (Q : CQ arity C Voc), Q.IsBinary → Q.IsFreeConnex →
      ∀ (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes),
        H ∉ Sch.mats →
        ∀ (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.toFOQuery.extVoc)
          (encBase : SchemaEncoding Sch Voc)
          (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
                  encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf),
          enc.matOf Q.head = H →
          ∀ (τ : Var → SizeSym S), WellTypedQuery enc encBase hres τ →
            ∃ (mQ : MatlangQuery M S Sch) (heqH : mQ.head = H) (heqt : mQ.outType = t),
              mQ.IsFc ∧
              ∀ (K : Type) [CommSemiring K],
                mQ.toSumQuery.SimulatesFO K Q.toFOQuery
                  (by
                    have hsch : mQ.toSumQuery.extSchema = Sch.extend H t ht₁ ht₂ := by
                      unfold MatlangQuery.toSumQuery SumMatlangQuery.extSchema
                      subst heqH; subst heqt; rfl
                    exact hsch.symm ▸ enc)
                  encBase) := by
  constructor
  · intro mQ hfc H hH enc encBase hres hHmat
    rcases theo_fcLang_to_foTwo mQ hfc hH enc encBase hres hHmat with
      ⟨Qfo, hHq, hfo, hov, hsim⟩
    subst hHq
    have har : arity Qfo.head ≤ 2 := enc.arity_le_two (Finset.mem_insert_self _ _)
    rcases (theo_free_connex_binary_cq_equiv_foTwo (Voc := Voc)).2 Qfo.body hfo hov Qfo.head
        Qfo.head_not_mem har Qfo.headVars Qfo.headVars_eq_freeVars with
      ⟨Qcq, hhead, hhv, hbin, hfcq, heq⟩
    refine ⟨Qcq, hhead, hbin, hfcq, fun K _ => ?_⟩
    cases Qcq with
    | mk qh qh_not qhv qatoms qan qov qbv =>
    cases Qfo with
    | mk fh fh_not fhv fbody fsafe fov fhv_eq =>
    dsimp only at hhead hhv
    subst hhead
    cases hhv
    intro I
    have h1 := hsim K I
    refine h1.trans ?_
    exact foQuery_eval_congr (encBase.toDatabase I)
      (fun ν => ((heq K).2 (encBase.toDatabase I) ν).symm)
  · intro Q hbin hfc H t ht₁ ht₂ hH enc encBase hres hmapH τ hwt
    rcases wellTyped_freeConnex_cq_to_foTwo encBase Q hbin hfc hwt.body_wt with
      ⟨φ, hfo, hov, hfv, hwtφ, heq⟩
    let Qfo : FOQuery arity C Voc :=
      { head := Q.head, head_not_mem := Q.head_not_mem, headVars := Q.headVars, body := φ,
        safe := FOFormula.isSafe_of_isConj hfo.1, overVoc := hov,
        headVars_eq_freeVars := hfv.symm }
    have hwtQfo : WellTypedQuery (Q := Qfo) enc encBase hres τ := ⟨hwtφ, hwt.head_wt⟩
    rcases theo_foTwo_to_fcLang Qfo hfo hH enc encBase hres hmapH hwtQfo with
      ⟨mQ, heqH, heqt, hmfc, hsim⟩
    refine ⟨mQ, heqH, heqt, hmfc, fun K _ db hcons => ?_⟩
    have hqeq : Q.toFOQuery.eval db = Qfo.eval db :=
      foQuery_eval_congr db (fun ν => ((heq K).2 db ν).symm)
    rw [hqeq]
    exact hsim K db hcons

end Equivalence

end

end Papers.arxiv_2310_04118
