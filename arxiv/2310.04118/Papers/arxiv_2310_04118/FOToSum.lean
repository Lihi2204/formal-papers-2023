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

public import Papers.arxiv_2310_04118.Encodings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Translation from Well-Typed Binary `FO⁺` to `sum-MATLANG` (`prop:fo-to-langsum`)

This module formalizes the relational-to-matrix query translation (`prop:fo-to-langsum`) from
Section 3 of `arXiv:2310.04118`, preserving conjunctive queries (`conj-MATLANG`).
-/

namespace Papers.arxiv_2310_04118

public section

section Simulation

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- An `FO⁺` query `Q` over `Voc` simulates a `sum-MATLANG` query `mQ` over `Sch` w.r.t. an
extended encoding `enc : SchemaEncoding mQ.extSchema Q.extVoc` if `Rel(⟦mQ⟧(I)) = ⟦Q⟧(Rel(I))`
for every `K`-matrix instance `I` over `Sch` (`sections-fo-matlang.tex`). -/
@[expose] public def FOQuery.SimulatesMat (K : Type*) [CommSemiring K]
    (Q : FOQuery arity C Voc) (mQ : SumMatlangQuery M S Sch)
    (enc : SchemaEncoding mQ.extSchema Q.extVoc)
    (encBase : SchemaEncoding Sch Voc) : Prop :=
  ∀ I : MatInstance K Sch, enc.toDatabase (mQ.eval I) = Q.eval (encBase.toDatabase I)

/-- A `sum-MATLANG` query `mQ` over `Sch` simulates an `FO⁺` query `Q` over `Voc` w.r.t.
`enc : SchemaEncoding mQ.extSchema Q.extVoc` if `Mat(⟦Q⟧_db) = ⟦mQ⟧(Mat(db))` for every
`encBase`-consistent `K`-database `db` over `Voc` (`sections-fo-matlang.tex`). -/
@[expose] public def SumMatlangQuery.SimulatesFO (K : Type*) [CommSemiring K]
    (mQ : SumMatlangQuery M S Sch) (Q : FOQuery arity C Voc)
    (enc : SchemaEncoding mQ.extSchema Q.extVoc)
    (encBase : SchemaEncoding Sch Voc) : Prop :=
  ∀ db : Database K Voc, encBase.IsConsistent db →
    enc.toMatInstance (Q.eval db) = mQ.eval (encBase.toMatInstance db)

/-- Translate a well-typed `FO⁺` formula `φ` (under `τ : Var → SizeSym S`) into a scalar
`(1, 1)` `sum-MATLANG` expression `e_φ` whose free vector variables are `{⟨x, τ x⟩ | x ∈ free(φ)}`,
as in the proof of `prop:fo-to-langsum`. -/
@[expose] public noncomputable def foFormulaToSumMatlang (enc : SchemaEncoding Sch Voc)
    (τ : Var → SizeSym S) : FOFormula arity C → SumMatlangExpr M S
  | .rel r args =>
    let A := enc.matOf r
    if h0 : arity r = 0 then
      .mat A
    else if h1 : arity r = 1 then
      let v : VecVar S := ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩
      if (Sch.typeOf A).2 = .one then .mul (.trans (.vec v)) (.mat A)
      else .mul (.mat A) (.vec v)
    else if h2 : arity r = 2 then
      let v₁ : VecVar S := ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩
      let v₂ : VecVar S := ⟨args ⟨1, by omega⟩, τ (args ⟨1, by omega⟩)⟩
      .mul (.mul (.trans (.vec v₁)) (.mat A)) (.vec v₂)
    else .mat A
  | .le x _ =>
    let v : VecVar S := ⟨x, τ x⟩
    .mul (.trans (.vec v)) (.vec v)
  | .and φ₁ φ₂ =>
    .smul (foFormulaToSumMatlang enc τ φ₁) (foFormulaToSumMatlang enc τ φ₂)
  | .or φ₁ φ₂ =>
    .add (foFormulaToSumMatlang enc τ φ₁) (foFormulaToSumMatlang enc τ φ₂)
  | .ex y φ =>
    if y ∈ φ.freeVars then
      @dite _ (∃ τ', WellTypedFormula enc φ τ' ∧ ∀ x ∈ φ.freeVars.erase y, τ x = τ' x)
        (Classical.propDecidable _)
        (fun h => let τ' := h.choose; .sumIter ⟨y, τ' y⟩ (foFormulaToSumMatlang enc τ' φ))
        (fun _ => .vec ⟨0, .one⟩)
    else foFormulaToSumMatlang enc τ φ

/-- The canonical vector valuation induced by a variable valuation `ν` and type map `τ`:
assigns `b_{ν(x)}` to every vector variable `⟨x, α⟩`. -/
@[expose] public def vecValOfValuation {K : Type*} [Zero K] [One K] (ν : Var → ℕ+) :
    SumMatlangExpr.VecVal K S :=
  fun v => SumMatlangExpr.canonVec (ν v.id)

private theorem foFormulaToSumMatlang_congr (enc : SchemaEncoding Sch Voc)
    (φ : FOFormula arity C) {τ₁ τ₂ : Var → SizeSym S}
    (hτ : ∀ x ∈ φ.freeVars, τ₁ x = τ₂ x) :
    foFormulaToSumMatlang enc τ₁ φ = foFormulaToSumMatlang enc τ₂ φ := by
  induction φ generalizing τ₁ τ₂ with
  | rel r args =>
    simp only [foFormulaToSumMatlang]
    split_ifs with h0 h1 h2
    · rfl
    · have h0' : τ₁ (args ⟨0, by omega⟩) = τ₂ (args ⟨0, by omega⟩) :=
        hτ _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
      simp [h0']
    · have h0' : τ₁ (args ⟨0, by omega⟩) = τ₂ (args ⟨0, by omega⟩) :=
        hτ _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
      simp [h0']
    · have h0' : τ₁ (args ⟨0, by omega⟩) = τ₂ (args ⟨0, by omega⟩) :=
        hτ _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
      have h1' : τ₁ (args ⟨1, by omega⟩) = τ₂ (args ⟨1, by omega⟩) :=
        hτ _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩)
      simp [h0', h1']
    · rfl
  | le x c =>
    simp only [foFormulaToSumMatlang]
    rw [hτ x (Finset.mem_singleton_self x)]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [foFormulaToSumMatlang]
    rw [ih₁ (fun x hx => hτ x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => hτ x (Finset.mem_union_right _ hx))]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [foFormulaToSumMatlang]
    rw [ih₁ (fun x hx => hτ x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => hτ x (Finset.mem_union_right _ hx))]
  | ex z ψ ihψ =>
    simp only [foFormulaToSumMatlang]
    split_ifs with hz h₁ h₂ h₂
    · have hchoose : h₁.choose z = h₂.choose z :=
        h₁.choose_spec.1.unique h₂.choose_spec.1 hz
      rw [hchoose, ihψ (fun x hx => h₁.choose_spec.1.unique h₂.choose_spec.1 hx)]
    · exfalso; apply h₂
      refine ⟨h₁.choose, h₁.choose_spec.1, fun x hx => ?_⟩
      rw [← hτ x hx, h₁.choose_spec.2 x hx]
    · exfalso; apply h₁
      refine ⟨h₂.choose, h₂.choose_spec.1, fun x hx => ?_⟩
      rw [hτ x hx, h₂.choose_spec.2 x hx]
    · rfl
    · exact ihψ (fun x hx => by
        have hxz : x ≠ z := fun h => hz (h ▸ hx)
        exact hτ x (Finset.mem_erase.mpr ⟨hxz, hx⟩))

/-- Formula-level induction for **Proposition (`prop:fo-to-langsum`)**:
`e_φ` has type `(1, 1)`, free vector variables `{⟨x, τ x⟩ | x ∈ φ.freeVars}`, is conjunctive when
`φ` is conjunctive, and satisfies `⟦φ⟧_db(ν) = ⟦e_φ⟧(Mat(db), μ_ν)_{1, 1}` whenever `ν(x) ≤ τ(x)^db`
for all `x ∈ free(φ)`. -/
public theorem foFormulaToSumMatlang_spec {K : Type*} [CommSemiring K]
    (enc : SchemaEncoding Sch Voc) {φ : FOFormula arity C} {τ : Var → SizeSym S}
    (hwt : WellTypedFormula enc φ τ) (hsafe : φ.IsSafe) :
    (foFormulaToSumMatlang enc τ φ).HasType Sch (.one, .one) ∧
    (foFormulaToSumMatlang enc τ φ).freeVars = φ.freeVars.image (fun x => ⟨x, τ x⟩) ∧
    (φ.IsConj → (foFormulaToSumMatlang enc τ φ).IsConj) ∧
    (∀ (db : Database K Voc), enc.IsConsistent db →
      ∀ (ν : Var → ℕ+),
        (∀ x (hx : x ∈ φ.freeVars),
          ν x ≤ db.constVal (enc.constOf (τ x)) (enc.constOf_mem (hwt.type_mem hx))) →
        φ.eval db ν =
          (foFormulaToSumMatlang enc τ φ).evalEntry (enc.toMatInstance db)
            (vecValOfValuation ν) 1 1) := by
  induction hwt with
  | @rel0 r hr h0 args τ hsc =>
    have hA := enc.matOf_mem hr
    have hty : Sch.typeOf (enc.matOf r) = (.one, .one) := hsc
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [foFormulaToSumMatlang, h0, ↓reduceDIte]
      rw [← hty]; exact .mat hA
    · simp only [foFormulaToSumMatlang, h0, ↓reduceDIte, SumMatlangExpr.freeVars_mat,


        FOFormula.freeVars_rel]
      ext v
      simp only [Finset.notMem_empty, Finset.mem_image, Finset.mem_univ, true_and, false_iff,
        not_exists]
      intro x hx; rcases hx with ⟨⟨i, _⟩, _⟩; exact absurd i.isLt (by omega)
    · intro _; simp [foFormulaToSumMatlang, h0]
    · intro db _ ν _
      simp only [foFormulaToSumMatlang, h0, ↓reduceDIte, FOFormula.eval_rel,
        hr,
        SumMatlangExpr.evalEntry_mat,

          hA, MatInstance.entry_eq,
          SchemaEncoding.toMatInstance_sizeVal,
          SchemaEncoding.toMatInstance_matVal,
        MatInstance.dim_eq]
      have h1 : 0 < (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
          (enc.constOf_mem (Sch.type_mem _ hA).1) : ℕ) := PNat.pos _
      have h2 : 0 < (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
          (enc.constOf_mem (Sch.type_mem _ hA).2) : ℕ) := PNat.pos _
      simp only [PNat.val_ofNat, Nat.sub_self, h1, h2, ↓reduceDIte]
      have hrel : enc.relOf (enc.matOf r) = r := enc.relOf_matOf hr
      have htu : ∀ (r' : R) (hr' : r' ∈ Voc.rels), r' = r →
          db.relVal r' hr' (enc.coordsToTuple r' (succPNat 0) (succPNat 0)) =
          db.relVal r hr (ν ∘ args) := by
        intro r' hr' heq; subst heq; congr 1; funext k; exact absurd k.isLt (by omega)
      exact (htu _ _ hrel).symm
  | @rel1 r hr h1 args α τ hty hτ =>
    have hA := enc.matOf_mem hr
    have hα : α ∈ Sch.sizes := by
      have hm := Sch.type_mem _ hA
      rcases hty with hEq | hEq <;> rw [hEq] at hm
      · exact hm.1
      · exact hm.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [foFormulaToSumMatlang, h1, Nat.one_ne_zero, ↓reduceDIte]
      split_ifs with h2
      · have hEq : Sch.typeOf (enc.matOf r) = (α, .one) := by
          rcases hty with hA' | hA'
          · exact hA'
          · rw [hA'] at h2; simp only at h2; rw [hA', h2]
        have hv : SumMatlangExpr.HasType Sch
            (.vec ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩) (α, .one) := by
          rw [hτ]; exact .vec hα
        exact .mul (.trans hv) (by rw [← hEq]; exact .mat hA)
      · have hEq : Sch.typeOf (enc.matOf r) = (.one, α) := by
          rcases hty with hA' | hA'
          · exact absurd (congrArg Prod.snd hA') h2
          · exact hA'
        have hv : SumMatlangExpr.HasType Sch
            (.vec ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩) (α, .one) := by
          rw [hτ]; exact .vec hα
        exact .mul (by rw [← hEq]; exact .mat hA) hv
    · simp only [foFormulaToSumMatlang, h1, Nat.one_ne_zero, ↓reduceDIte]
      have hfv : (FOFormula.rel (C := C) r args).freeVars = {args ⟨0, by omega⟩} := by
        ext x; simp only [FOFormula.freeVars_rel,
          Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; congr 1; exact Fin.ext (by have := i.isLt; omega)
        · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
      rw [hfv, Finset.image_singleton]
      split_ifs <;> simp
    · intro _; simp only [foFormulaToSumMatlang, h1, Nat.one_ne_zero, ↓reduceDIte]
      split_ifs <;> exact ⟨trivial, trivial⟩
    · intro db _ ν hbd
      have hfv0 : args ⟨0, by omega⟩ ∈ (FOFormula.rel (C := C) r args).freeVars :=
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hle0 := hbd (args ⟨0, by omega⟩) hfv0
      simp only [FOFormula.eval_rel,
        hr, ↓reduceDIte, foFormulaToSumMatlang, h1, Nat.one_ne_zero]
      split_ifs with h2
      · have hEq : Sch.typeOf (enc.matOf r) = (α, .one) := by
          rcases hty with hA' | hA'
          · exact hA'
          · rw [hA'] at h2; simp only at h2; rw [hA', h2]
        have hv : SumMatlangExpr.HasType Sch
            (.trans (.vec ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩)) (.one, α) := by
          rw [hτ]; exact .trans (.vec hα)
        simp only [SumMatlangExpr.evalEntry_mat, SumMatlangExpr.evalEntry_vec,
          SumMatlangExpr.evalEntry_trans, SumMatlangExpr.evalEntry_mul,

          SumMatlangExpr.inferType_eq_some_iff.mpr hv, hA, ↓reduceDIte, and_true]
        have hdim : SumMatlangExpr.dimOf (enc.toMatInstance db) α =
            db.constVal (enc.constOf α) (enc.constOf_mem hα) := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hα]; rfl
        rw [sum_fin_congr (congrArg PNat.val hdim) (fun k =>
          (if succPNat k ≤ SumMatlangExpr.dimOf (enc.toMatInstance db) (τ (args ⟨0, by omega⟩)) then
            vecValOfValuation ν ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩ (succPNat k) else 0) *
          (enc.toMatInstance db).entry (enc.matOf r) hA (succPNat k) 1)]
        have hle_α : ν (args ⟨0, by omega⟩) ≤ db.constVal (enc.constOf α) (enc.constOf_mem hα) := by
          convert hle0 using 1; congr 1; exact congrArg enc.constOf hτ.symm
        have hlt : (ν (args ⟨0, by omega⟩)).val - 1 <
            (db.constVal (enc.constOf α) (enc.constOf_mem hα) : ℕ) := by
          have hp := (ν (args ⟨0, by omega⟩)).pos
          have hle' : (ν (args ⟨0, by omega⟩) : ℕ) ≤
              (db.constVal (enc.constOf α) (enc.constOf_mem hα) : ℕ) := hle_α
          omega
        rw [Finset.sum_eq_single ⟨(ν (args ⟨0, by omega⟩)).val - 1, hlt⟩]
        · rw [succPNat_pred, hτ, hdim]
          simp only [hle_α, ↓reduceIte, vecValOfValuation, SumMatlangExpr.canonVec_eq,
            one_mul, MatInstance.entry_eq, SchemaEncoding.toMatInstance_sizeVal,
              SchemaEncoding.toMatInstance_matVal,
              MatInstance.dim_eq]
          have hm1 : (ν (args ⟨0, by omega⟩)).val - 1 <
              (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
                (enc.constOf_mem (Sch.type_mem _ hA).1) : ℕ) := by
            convert hlt using 2; congr 1; exact congrArg enc.constOf (congrArg Prod.fst hEq)
          have hn1 : 0 < (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
              (enc.constOf_mem (Sch.type_mem _ hA).2) : ℕ) := PNat.pos _
          simp only [PNat.val_ofNat, Nat.sub_self, hm1, hn1, ↓reduceDIte, succPNat_pred]
          have hrel := enc.relOf_matOf hr
          have htu : ∀ (r' : R) (hr' : r' ∈ Voc.rels), r' = r →
              db.relVal r hr (ν ∘ args) =
              db.relVal r' hr' (enc.coordsToTuple r' (ν (args ⟨0, by omega⟩)) 1) := by
            intro r' hr' heq; subst heq; congr 1; funext k
            have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
            subst hk
            simp [SchemaEncoding.coordsToTuple_eq, h1, h2]
          exact htu _ _ hrel
        · intro b _ hbne
          simp only [vecValOfValuation, SumMatlangExpr.canonVec_eq]
          have hneq : succPNat b.val ≠ ν (args ⟨0, by omega⟩) := by
            intro heq; apply hbne; ext; dsimp
            have := congrArg PNat.val heq; simp only [succPNat_val] at this
            have := (ν (args ⟨0, by omega⟩)).pos; omega
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hEq : Sch.typeOf (enc.matOf r) = (.one, α) := by
          rcases hty with hA' | hA'
          · exact absurd (congrArg Prod.snd hA') h2
          · exact hA'
        have hm : SumMatlangExpr.HasType Sch (.mat (enc.matOf r)) (.one, α) := by
          rw [← hEq]; exact .mat hA
        simp only [SumMatlangExpr.evalEntry_mat, SumMatlangExpr.evalEntry_vec,
          SumMatlangExpr.evalEntry_mul,

          SumMatlangExpr.inferType_eq_some_iff.mpr hm, hA, ↓reduceDIte, and_true]
        have hdim : SumMatlangExpr.dimOf (enc.toMatInstance db) α =
            db.constVal (enc.constOf α) (enc.constOf_mem hα) := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hα]; rfl
        rw [sum_fin_congr (congrArg PNat.val hdim) (fun k =>
          (enc.toMatInstance db).entry (enc.matOf r) hA 1 (succPNat k) *
          (if succPNat k ≤ SumMatlangExpr.dimOf (enc.toMatInstance db) (τ (args ⟨0, by omega⟩)) then
            vecValOfValuation ν ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩ (succPNat k) else 0))]
        have hle_α : ν (args ⟨0, by omega⟩) ≤ db.constVal (enc.constOf α) (enc.constOf_mem hα) := by
          convert hle0 using 1; congr 1; exact congrArg enc.constOf hτ.symm
        have hlt : (ν (args ⟨0, by omega⟩)).val - 1 <
            (db.constVal (enc.constOf α) (enc.constOf_mem hα) : ℕ) := by
          have hp := (ν (args ⟨0, by omega⟩)).pos
          have hle' : (ν (args ⟨0, by omega⟩) : ℕ) ≤
              (db.constVal (enc.constOf α) (enc.constOf_mem hα) : ℕ) := hle_α
          omega
        rw [Finset.sum_eq_single ⟨(ν (args ⟨0, by omega⟩)).val - 1, hlt⟩]
        · rw [succPNat_pred, hτ, hdim]
          simp only [hle_α, ↓reduceIte, vecValOfValuation, SumMatlangExpr.canonVec_eq,
            mul_one, MatInstance.entry_eq, SchemaEncoding.toMatInstance_sizeVal,
              SchemaEncoding.toMatInstance_matVal,
              MatInstance.dim_eq]
          have hm1 : 0 < (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
              (enc.constOf_mem (Sch.type_mem _ hA).1) : ℕ) := PNat.pos _
          have hn1 : (ν (args ⟨0, by omega⟩)).val - 1 <
              (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
                (enc.constOf_mem (Sch.type_mem _ hA).2) : ℕ) := by
            convert hlt using 2; congr 1; exact congrArg enc.constOf (congrArg Prod.snd hEq)
          simp only [PNat.val_ofNat, Nat.sub_self, hm1, hn1, ↓reduceDIte, succPNat_pred]
          have hrel := enc.relOf_matOf hr
          have htu : ∀ (r' : R) (hr' : r' ∈ Voc.rels), r' = r →
              db.relVal r hr (ν ∘ args) =
              db.relVal r' hr' (enc.coordsToTuple r' 1 (ν (args ⟨0, by omega⟩))) := by
            intro r' hr' heq; subst heq; congr 1; funext k
            have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
            subst hk
            simp [SchemaEncoding.coordsToTuple_eq, h1, h2]
          exact htu _ _ hrel
        · intro b _ hbne
          simp only [vecValOfValuation, SumMatlangExpr.canonVec_eq]
          have hneq : succPNat b.val ≠ ν (args ⟨0, by omega⟩) := by
            intro heq; apply hbne; ext; dsimp
            have := congrArg PNat.val heq; simp only [succPNat_val] at this
            have := (ν (args ⟨0, by omega⟩)).pos; omega
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
  | @rel2 r hr h2 args τ hτ0 hτ1 =>
    have hA := enc.matOf_mem hr
    have hszA := Sch.type_mem _ hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [foFormulaToSumMatlang, h2, Nat.reduceEqDiff, ↓reduceDIte]
      have hv1 : SumMatlangExpr.HasType Sch
          (.vec ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩)
          ((Sch.typeOf (enc.matOf r)).1, .one) := by rw [hτ0]; exact .vec hszA.1
      have hv2 : SumMatlangExpr.HasType Sch
          (.vec ⟨args ⟨1, by omega⟩, τ (args ⟨1, by omega⟩)⟩)
          ((Sch.typeOf (enc.matOf r)).2, .one) := by rw [hτ1]; exact .vec hszA.2
      exact .mul (.mul (.trans hv1) (.mat hA)) hv2
    · simp only [foFormulaToSumMatlang, h2, Nat.reduceEqDiff, ↓reduceDIte,
      SumMatlangExpr.freeVars_mat, SumMatlangExpr.freeVars_vec, SumMatlangExpr.freeVars_trans,
      SumMatlangExpr.freeVars_mul]
      ext v
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, FOFormula.freeVars_rel,
        Finset.mem_univ, true_and, Finset.notMem_empty, or_false]
      constructor
      · intro hv
        rcases hv with rfl | rfl
        · exact ⟨args ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
        · exact ⟨args ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
        have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          have := i.isLt
          by_cases h : i.val = 0
          · exact Or.inl (Fin.ext h)
          · have h1v : i.val = 1 := by omega
            exact Or.inr (Fin.ext h1v)
        rcases hi with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · intro _; simp only [foFormulaToSumMatlang, h2, Nat.reduceEqDiff, ↓reduceDIte]
      exact ⟨⟨trivial, trivial⟩, trivial⟩
    · intro db _ ν hbd
      have hfv0 : args ⟨0, by omega⟩ ∈ (FOFormula.rel (C := C) r args).freeVars :=
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hfv1 : args ⟨1, by omega⟩ ∈ (FOFormula.rel (C := C) r args).freeVars :=
        Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hle0 := hbd (args ⟨0, by omega⟩) hfv0
      have hle1 := hbd (args ⟨1, by omega⟩) hfv1
      have hv1 : SumMatlangExpr.HasType Sch
          (.trans (.vec ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩))
          (.one, (Sch.typeOf (enc.matOf r)).1) := by rw [hτ0]; exact .trans (.vec hszA.1)
      have hmul1 : SumMatlangExpr.HasType Sch
          (.mul (.trans (.vec ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩)) (.mat (enc.matOf r)))
          (.one, (Sch.typeOf (enc.matOf r)).2) := .mul hv1 (.mat hA)
      simp only [FOFormula.eval_rel,
        hr, ↓reduceDIte, foFormulaToSumMatlang, h2, Nat.reduceEqDiff,
        SumMatlangExpr.evalEntry_mat, SumMatlangExpr.evalEntry_vec, SumMatlangExpr.evalEntry_trans,
          SumMatlangExpr.evalEntry_mul,
          SumMatlangExpr.inferType_eq_some_iff.mpr hmul1,
        SumMatlangExpr.inferType_eq_some_iff.mpr hv1, hA, and_true]
      have hdim1 : SumMatlangExpr.dimOf (enc.toMatInstance db) (Sch.typeOf (enc.matOf r)).1 =
          db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1) (enc.constOf_mem hszA.1) := by
        rw [SumMatlangExpr.dimOf_eq_dim _ hszA.1]; rfl
      have hdim2 : SumMatlangExpr.dimOf (enc.toMatInstance db) (Sch.typeOf (enc.matOf r)).2 =
          db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2) (enc.constOf_mem hszA.2) := by
        rw [SumMatlangExpr.dimOf_eq_dim _ hszA.2]; rfl
      rw [sum_fin_congr (congrArg PNat.val hdim2) (fun k₂ =>
        (∑ k₁ : Fin (SumMatlangExpr.dimOf (enc.toMatInstance db) (Sch.typeOf (enc.matOf r)).1),
          (if succPNat k₁.val ≤
              SumMatlangExpr.dimOf (enc.toMatInstance db) (τ (args ⟨0, by omega⟩)) then
            vecValOfValuation ν ⟨args ⟨0, by omega⟩, τ (args ⟨0, by omega⟩)⟩ (succPNat k₁.val)
           else 0) *
          (enc.toMatInstance db).entry (enc.matOf r) hA (succPNat k₁.val) (succPNat k₂)) *
        (if succPNat k₂ ≤
            SumMatlangExpr.dimOf (enc.toMatInstance db) (τ (args ⟨1, by omega⟩)) then
          vecValOfValuation ν ⟨args ⟨1, by omega⟩, τ (args ⟨1, by omega⟩)⟩ (succPNat k₂)
         else 0))]
      have hle1' : ν (args ⟨1, by omega⟩) ≤
          db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2) (enc.constOf_mem hszA.2) := by
        convert hle1 using 1; congr 1; exact congrArg enc.constOf hτ1.symm
      have hlt1 : (ν (args ⟨1, by omega⟩)).val - 1 <
          (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2)
            (enc.constOf_mem hszA.2) : ℕ) := by
        have hp := (ν (args ⟨1, by omega⟩)).pos
        have hle' : (ν (args ⟨1, by omega⟩) : ℕ) ≤
            (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).2) (enc.constOf_mem hszA.2) : ℕ) :=
          hle1'
        omega
      rw [Finset.sum_eq_single ⟨(ν (args ⟨1, by omega⟩)).val - 1, hlt1⟩]
      · rw [succPNat_pred, hτ1, hdim2]
        simp only [hle1', ↓reduceIte, vecValOfValuation, SumMatlangExpr.canonVec_eq, mul_one]
        rw [sum_fin_congr (congrArg PNat.val hdim1) (fun k₁ =>
          (if succPNat k₁ ≤
              SumMatlangExpr.dimOf (enc.toMatInstance db) (τ (args ⟨0, by omega⟩)) then
            if succPNat k₁ = ν (args ⟨0, by omega⟩) then (1 : K) else 0 else 0) *
          (enc.toMatInstance db).entry (enc.matOf r) hA (succPNat k₁) (ν (args ⟨1, by omega⟩)))]
        have hle0' : ν (args ⟨0, by omega⟩) ≤
            db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1) (enc.constOf_mem hszA.1) := by
          convert hle0 using 1; congr 1; exact congrArg enc.constOf hτ0.symm
        have hlt0 : (ν (args ⟨0, by omega⟩)).val - 1 <
            (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
              (enc.constOf_mem hszA.1) : ℕ) := by
          have hp := (ν (args ⟨0, by omega⟩)).pos
          have hle' : (ν (args ⟨0, by omega⟩) : ℕ) ≤
              (db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
                (enc.constOf_mem hszA.1) : ℕ) := hle0'
          omega
        rw [Finset.sum_eq_single ⟨(ν (args ⟨0, by omega⟩)).val - 1, hlt0⟩]
        · rw [succPNat_pred, hτ0, hdim1]
          simp only [hle0', ↓reduceIte, one_mul, MatInstance.entry_eq,
            SchemaEncoding.toMatInstance_sizeVal,
              SchemaEncoding.toMatInstance_matVal, MatInstance.dim_eq, hlt0, hlt1,
            succPNat_pred]
          have hrel := enc.relOf_matOf hr
          have htu : ∀ (r' : R) (hr' : r' ∈ Voc.rels), r' = r →
              db.relVal r hr (ν ∘ args) =
              db.relVal r' hr' (enc.coordsToTuple r'
                (ν (args ⟨0, by omega⟩)) (ν (args ⟨1, by omega⟩))) := by
            intro r' hr' heq; subst heq; congr 1; funext k
            have hk : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := by
              have := k.isLt
              by_cases h : k.val = 0
              · exact Or.inl (Fin.ext h)
              · have hk1 : k.val = 1 := by omega
                exact Or.inr (Fin.ext hk1)
            rcases hk with rfl | rfl <;> simp [SchemaEncoding.coordsToTuple_eq, h2]
          exact htu _ _ hrel
        · intro b _ hbne
          have hneq : succPNat b.val ≠ ν (args ⟨0, by omega⟩) := by
            intro heq; apply hbne; ext; dsimp
            have := congrArg PNat.val heq; simp only [succPNat_val] at this
            have := (ν (args ⟨0, by omega⟩)).pos; omega
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hbne
        simp only [vecValOfValuation, SumMatlangExpr.canonVec_eq]
        have hneq : succPNat b.val ≠ ν (args ⟨1, by omega⟩) := by
          intro heq; apply hbne; ext; dsimp
          have := congrArg PNat.val heq; simp only [succPNat_val] at this
          have := (ν (args ⟨1, by omega⟩)).pos; omega
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
  | @le x c hc τ hτ =>
    have hα : τ x ∈ Sch.sizes := hτ ▸ enc.sizeOf_mem hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [foFormulaToSumMatlang]
      exact .mul (.trans (.vec hα)) (.vec hα)
    · simp [foFormulaToSumMatlang]
    · intro _; exact ⟨trivial, trivial⟩
    · intro db _ ν hbd
      have hfv : x ∈ (FOFormula.le (arity := arity) x c).freeVars := Finset.mem_singleton_self x
      have hle := hbd x hfv
      have hv : SumMatlangExpr.HasType Sch (.trans (.vec ⟨x, τ x⟩)) (.one, τ x) := .trans (.vec hα)
      simp only [FOFormula.eval_le,
        hc, ↓reduceDIte, foFormulaToSumMatlang,
        SumMatlangExpr.evalEntry_vec, SumMatlangExpr.evalEntry_trans, SumMatlangExpr.evalEntry_mul,

        SumMatlangExpr.inferType_eq_some_iff.mpr hv, and_true]
      have hdim : SumMatlangExpr.dimOf (enc.toMatInstance db) (τ x) = db.constVal c hc := by
        rw [SumMatlangExpr.dimOf_eq_dim _ hα]
        simp only [SchemaEncoding.toMatInstance_sizeVal,
          MatInstance.dim_eq]
        congr 1; rw [hτ, enc.constOf_sizeOf hc]
      rw [sum_fin_congr (congrArg PNat.val hdim) (fun k =>
        (if succPNat k ≤ SumMatlangExpr.dimOf (enc.toMatInstance db) (τ x) then
          vecValOfValuation ν ⟨x, τ x⟩ (succPNat k) else 0) *
        (if succPNat k ≤ SumMatlangExpr.dimOf (enc.toMatInstance db) (τ x) then
          vecValOfValuation ν ⟨x, τ x⟩ (succPNat k) else 0))]
      have hlec : ν x ≤ db.constVal c hc := by
        convert hle using 1; congr 1; rw [hτ, enc.constOf_sizeOf hc]
      have hlt : (ν x).val - 1 < (db.constVal c hc : ℕ) := by
        have hp := (ν x).pos
        have hle' : (ν x : ℕ) ≤ (db.constVal c hc : ℕ) := hlec
        omega
      rw [Finset.sum_eq_single ⟨(ν x).val - 1, hlt⟩]
      · rw [succPNat_pred, hdim]
        simp [hlec, vecValOfValuation, SumMatlangExpr.canonVec_eq]
      · intro b _ hbne
        have hneq : succPNat b.val ≠ ν x := by
          intro heq; apply hbne; ext; dsimp
          have := congrArg PNat.val heq; simp only [succPNat_val] at this
          have := (ν x).pos; omega
        simp [vecValOfValuation, SumMatlangExpr.canonVec_eq, hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
  | and h₁ h₂ ih₁ ih₂ =>
    obtain ⟨ht₁, hfv₁, hc₁, hev₁⟩ := ih₁ hsafe.1
    obtain ⟨ht₂, hfv₂, hc₂, hev₂⟩ := ih₂ hsafe.2
    refine ⟨.smul ht₁ ht₂, ?_, ?_, ?_⟩
    · simp only [foFormulaToSumMatlang,
      SumMatlangExpr.freeVars_smul,
      FOFormula.freeVars_and,
        hfv₁, hfv₂, Finset.image_union]
    · intro hconj; exact ⟨hc₁ hconj.1, hc₂ hconj.2⟩
    · intro db hcons ν hbd
      simp only [FOFormula.eval_and,
        foFormulaToSumMatlang,
        SumMatlangExpr.evalEntry_smul]
      rw [hev₁ db hcons ν (fun x hx => hbd x (Finset.mem_union_left _ hx)),
          hev₂ db hcons ν (fun x hx => hbd x (Finset.mem_union_right _ hx))]
  | or h₁ h₂ ih₁ ih₂ =>
    obtain ⟨ht₁, hfv₁, _, hev₁⟩ := ih₁ hsafe.1
    obtain ⟨ht₂, hfv₂, _, hev₂⟩ := ih₂ hsafe.2.1
    refine ⟨.add ht₁ ht₂, ?_, ?_, ?_⟩
    · simp only [foFormulaToSumMatlang,
      SumMatlangExpr.freeVars_add,

      FOFormula.freeVars_or,
        hfv₁, hfv₂, Finset.image_union]
    · intro hconj; exact False.elim hconj
    · intro db hcons ν hbd
      simp only [FOFormula.eval_or,
        foFormulaToSumMatlang,
        SumMatlangExpr.evalEntry_add]
      rw [hev₁ db hcons ν (fun x hx => hbd x (Finset.mem_union_left _ hx)),
          hev₂ db hcons ν (fun x hx => hbd x (Finset.mem_union_right _ hx))]
  | @ex y φ τ τ' hφ heq ih =>
    have hsafe' : φ.IsSafe := hsafe
    obtain ⟨htφ, hfvφ, hcφ, hevφ⟩ := ih hsafe'
    by_cases hy : y ∈ φ.freeVars
    · have hex : ∃ τ'', WellTypedFormula enc φ τ'' ∧ ∀ x ∈ φ.freeVars.erase y, τ x = τ'' x :=
        ⟨τ', hφ, heq⟩
      set τ₀ := hex.choose
      have hφ₀ : WellTypedFormula enc φ τ₀ := hex.choose_spec.1
      have hτeq : ∀ x ∈ φ.freeVars, τ₀ x = τ' x := fun x hx => hφ₀.unique hφ hx
      have hcongr : foFormulaToSumMatlang enc τ₀ φ = foFormulaToSumMatlang enc τ' φ :=
        foFormulaToSumMatlang_congr enc φ hτeq
      have hτy : τ₀ y = τ' y := hτeq y hy
      have hy_sz : τ' y ∈ Sch.sizes := hφ.type_mem hy
      have htr : foFormulaToSumMatlang enc τ (.ex y φ) =
          SumMatlangExpr.sumIter ⟨y, τ' y⟩ (foFormulaToSumMatlang enc τ' φ) := by
        simp only [foFormulaToSumMatlang, hy, hex, ↓reduceDIte, ↓reduceIte]
        exact congrArg₂ SumMatlangExpr.sumIter (congrArg (VecVar.mk y) hτy) hcongr
      rw [htr]
      refine ⟨.sumIter hy_sz htφ, ?_, ?_, ?_⟩
      · simp only [

        SumMatlangExpr.freeVars_sumIter, hfvφ,
        FOFormula.freeVars_ex]
        ext v
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hvne, x, hx, rfl⟩
          have hxy : x ≠ y := fun h => hvne (by subst h; rfl)
          refine ⟨x, ⟨hxy, hx⟩, ?_⟩
          rw [heq x (Finset.mem_erase.mpr ⟨hxy, hx⟩)]
        · rintro ⟨x, ⟨hxy, hx⟩, rfl⟩
          refine ⟨fun h => hxy (congrArg VecVar.id h), x, hx, ?_⟩
          rw [heq x (Finset.mem_erase.mpr ⟨hxy, hx⟩)]
      · intro hconj; exact hcφ hconj
      · intro db hcons ν hbd
        rw [FOFormula.eval_ex_eq_sum db hsafe' hy ν]
        simp only [

          SumMatlangExpr.evalEntry_sumIter]
        have hdim : SumMatlangExpr.dimOf (enc.toMatInstance db) (τ' y) =
            db.constVal (enc.constOf (τ' y)) (enc.constOf_mem hy_sz) := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hy_sz]; rfl
        have hle_max : db.constVal (enc.constOf (τ' y)) (enc.constOf_mem hy_sz) ≤ db.maxVal :=
          db.constVal_le_maxVal _ (enc.constOf_mem hy_sz)
        have hle_nat : (db.constVal (enc.constOf (τ' y)) (enc.constOf_mem hy_sz) : ℕ) ≤
            (db.maxVal : ℕ) := hle_max
        rw [sum_fin_congr (congrArg PNat.val hdim) (fun k =>
          (foFormulaToSumMatlang enc τ' φ).evalEntry (enc.toMatInstance db)
            (Function.update (vecValOfValuation ν) ⟨y, τ' y⟩ (SumMatlangExpr.canonVec (succPNat k)))
            1 1)]
        symm
        refine Finset.sum_bij_ne_zero
          (fun k _ _ => ⟨k.val, lt_of_lt_of_le k.isLt hle_nat⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun _ _ _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          ?_ ?_
        · intro d _ hdnz
          have hd_le : succPNat d.val ≤
              db.constVal (enc.constOf (τ' y)) (enc.constOf_mem hy_sz) := by
            by_contra hgt; push Not at hgt
            apply hdnz
            exact hφ.eval_eq_zero_of_gt_type hsafe' hcons hy (by
              change _ < Function.update ν y (succPNat d.val) y
              rw [Function.update_self]; exact hgt)
          have hd_lt : d.val < (db.constVal (enc.constOf (τ' y)) (enc.constOf_mem hy_sz) : ℕ) := by
            have hle' : d.val + 1 ≤
                (db.constVal (enc.constOf (τ' y)) (enc.constOf_mem hy_sz) : ℕ) := hd_le
            omega
          refine ⟨⟨d.val, hd_lt⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
          intro hzero; apply hdnz
          rw [← hzero]
          have hveq := hevφ db hcons (Function.update ν y (succPNat d.val)) (fun x hx => by
            by_cases hxy : x = y
            · subst hxy; simpa using hd_le
            · simp only [Function.update_of_ne hxy]
              have hxe : x ∈ φ.freeVars.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
              convert hbd x hxe using 1; congr 1; exact congrArg enc.constOf (heq x hxe).symm)
          change φ.eval db (Function.update ν y (succPNat d.val)) = _
          rw [hveq]
          refine SumMatlangExpr.evalEntry_congr_vecVal _ (fun v hv i => ?_) 1 1
          rw [hfvφ] at hv
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          by_cases hxy : x = y
          · subst hxy; simp [vecValOfValuation]
          · have hvne : (⟨x, τ' x⟩ : VecVar S) ≠ ⟨y, τ' y⟩ := fun h => hxy (congrArg VecVar.id h)
            simp [Function.update_of_ne hvne, Function.update_of_ne hxy, vecValOfValuation]
        · intro k _ _
          have hk_le : succPNat k.val ≤ db.constVal (enc.constOf (τ' y)) (enc.constOf_mem hy_sz) :=
            k.isLt
          have hveq := hevφ db hcons (Function.update ν y (succPNat k.val)) (fun x hx => by
            by_cases hxy : x = y
            · subst hxy; simpa using hk_le
            · simp only [Function.update_of_ne hxy]
              have hxe : x ∈ φ.freeVars.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
              convert hbd x hxe using 1; congr 1; exact congrArg enc.constOf (heq x hxe).symm)
          change _ = φ.eval db (Function.update ν y (succPNat k.val))
          rw [hveq]
          refine SumMatlangExpr.evalEntry_congr_vecVal _ (fun v hv i => ?_) 1 1
          rw [hfvφ] at hv
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          by_cases hxy : x = y
          · subst hxy; simp [vecValOfValuation]
          · have hvne : (⟨x, τ' x⟩ : VecVar S) ≠ ⟨y, τ' y⟩ := fun h => hxy (congrArg VecVar.id h)
            simp [Function.update_of_ne hvne, Function.update_of_ne hxy, vecValOfValuation]
    · -- `y ∉ φ.freeVars`
      have heq_all : ∀ x ∈ φ.freeVars, τ x = τ' x := fun x hx =>
        heq x (Finset.mem_erase.mpr ⟨fun h => hy (h ▸ hx), hx⟩)
      have hcongr : foFormulaToSumMatlang enc τ φ = foFormulaToSumMatlang enc τ' φ :=
        foFormulaToSumMatlang_congr enc φ heq_all
      simp only [foFormulaToSumMatlang, hy, ↓reduceIte, hcongr]
      refine ⟨htφ, ?_, hcφ, ?_⟩
      · rw [hfvφ, FOFormula.freeVars_ex, Finset.erase_eq_of_notMem hy]
        refine Finset.image_congr fun x hx => ?_
        rw [heq_all x hx]
      · intro db hcons ν hbd
        simp only [
          FOFormula.eval_ex, hy, ↓reduceIte]
        exact hevφ db hcons ν (fun x hx => by
          have hxe : x ∈ φ.freeVars.erase y := Finset.mem_erase.mpr ⟨fun h => hy (h ▸ hx), hx⟩
          convert hbd x hxe using 1; congr 1; exact congrArg enc.constOf (heq x hxe).symm)

/-- **Proposition (`prop:fo-to-langsum`)**: Every binary `FO⁺` query `Q` over `Voc` that is
well-typed w.r.t. a relational-to-matrix schema encoding `enc` can be simulated by a `sum-MATLANG`
query `mQ` over `Sch`. Moreover, if `Q` is conjunctive (`Q.body.IsConj`), then `mQ` is a
`conj-MATLANG` query. -/
public theorem prop_fo_to_langsum {K : Type*} [CommSemiring K]
    (Q : FOQuery arity C Voc)
    {H : M} {t : MatType S} {ht₁ : t.1 ∈ Sch.sizes} {ht₂ : t.2 ∈ Sch.sizes}
    (hH : H ∉ Sch.mats)
    (enc : SchemaEncoding (Sch.extend H t ht₁ ht₂) Q.extVoc)
    (encBase : SchemaEncoding Sch Voc)
    (hres : encBase.relOf = enc.relOf ∧ encBase.matOf = enc.matOf ∧
            encBase.constOf = enc.constOf ∧ encBase.sizeOf = enc.sizeOf)
    (hmapH : enc.matOf Q.head = H)
    {τ : Var → SizeSym S} (hwt : WellTypedQuery enc encBase hres τ) :
    ∃ (mQ : SumMatlangQuery M S Sch) (_heqH : mQ.head = H) (_heqt : mQ.outType = t),
      (Q.body.IsConj → mQ.IsConj) ∧
      ∀ (db : Database K Voc), encBase.IsConsistent db →
        ∀ (i : Fin ((encBase.toMatInstance db).dim t.1 ht₁))
          (j : Fin ((encBase.toMatInstance db).dim t.2 ht₂)),
          (mQ.body.evalEntry (encBase.toMatInstance db) (SumMatlangExpr.emptyVecVal K S)
            (succPNat i.val) (succPNat j.val)) =
          Q.evalHead db (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) := by
  obtain ⟨htφ, hfvφ, hcφ, hevφ⟩ := foFormulaToSumMatlang_spec (K := K) encBase hwt.body_wt Q.safe
  set eφ := foFormulaToSumMatlang encBase τ Q.body
  have htExt : (Sch.extend H t ht₁ ht₂).typeOf (enc.matOf Q.head) = t := by
    simp [MatSchema.extend_eq, hmapH]
  have har := enc.arity_le_two (Finset.mem_insert_self Q.head Voc.rels)
  by_cases h0 : arity Q.head = 0
  · have ht11 : t = (.one, .one) := htExt ▸ hwt.head_wt.1 h0
    have hfv0 : Q.body.freeVars = ∅ := by
      rw [← Q.headVars_eq_freeVars]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      intro i; exact absurd i.isLt (by omega)
    let mQ : SumMatlangQuery M S Sch :=
      { head := H
        head_not_mem := hH
        outType := t
        body := eφ
        wellTyped := ht11.symm ▸ htφ
        closed := by rw [hfvφ, hfv0, Finset.image_empty] }
    refine ⟨mQ, rfl, rfl, hcφ, fun db hcons i j => ?_⟩
    have hi0 : i.val = 0 := by
      have hi := i.isLt
      have hdim : ((encBase.toMatInstance db).dim t.1 ht₁ : ℕ) = 1 := by
        have h1 : t.1 = .one := congrArg Prod.fst ht11
        simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
        have : db.constVal (encBase.constOf t.1) (encBase.constOf_mem ht₁) =
            db.constVal .one Voc.one_mem := by congr 1; rw [h1, encBase.constOf_one]
        rw [this, db.constVal_one]; rfl
      omega
    have hj0 : j.val = 0 := by
      have hj := j.isLt
      have hdim : ((encBase.toMatInstance db).dim t.2 ht₂ : ℕ) = 1 := by
        have h2 : t.2 = .one := congrArg Prod.snd ht11
        simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
        have : db.constVal (encBase.constOf t.2) (encBase.constOf_mem ht₂) =
            db.constVal .one Voc.one_mem := by congr 1; rw [h2, encBase.constOf_one]
        rw [this, db.constVal_one]; rfl
      omega
    rw [hi0, hj0, succPNat_zero, Q.evalHead_apply]
    have hm : TupleMatchesVars (enc.coordsToTuple Q.head 1 1) Q.headVars := fun a _ _ =>
      absurd a.isLt (by omega)
    rw [ite_eq_left_iff.mpr fun h => absurd hm h]
    have hev := hevφ db hcons (valuationOfTuple Q.headVars (enc.coordsToTuple Q.head 1 1))
      (fun x hx => absurd hx (by rw [hfv0]; exact Finset.notMem_empty x))
    rw [hev]
    exact SumMatlangExpr.evalEntry_congr_vecVal _ (fun v hv => by
      rw [hfvφ, hfv0, Finset.image_empty] at hv; exact absurd hv (Finset.notMem_empty v)) 1 1
  · by_cases h1 : arity Q.head = 1
    · set x := Q.headVars ⟨0, by omega⟩
      have hfv1 : Q.body.freeVars = {x} := by
        rw [← Q.headVars_eq_freeVars]
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩; congr 1; exact Fin.ext (by have := a.isLt; omega)
        · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
      have hx_mem : x ∈ Q.body.freeVars := by rw [hfv1]; exact Finset.mem_singleton_self x
      have hτx : τ x ∈ Sch.sizes := hwt.body_wt.type_mem hx_mem
      have hty := hwt.head_wt.2.1 h1
      rw [htExt] at hty
      by_cases ht2one : t.2 = .one
      · have htEq : t = (τ x, .one) := by
          rcases hty with hA | hA
          · exact hA
          · rw [hA] at ht2one; simp only at ht2one; rw [hA, ht2one]
        let vx : VecVar S := ⟨x, τ x⟩
        let body : SumMatlangExpr M S := .sumIter vx (.smul eφ (.vec vx))
        let mQ : SumMatlangQuery M S Sch :=
          { head := H
            head_not_mem := hH
            outType := t
            body := body
            wellTyped := htEq.symm ▸ .sumIter hτx (.smul htφ (.vec hτx))
            closed := by
              simp [body, hfvφ, hfv1, vx] }
        refine ⟨mQ, rfl, rfl, fun hc => ⟨hcφ hc, trivial⟩, fun db hcons i j => ?_⟩
        have hj0 : j.val = 0 := by
          have hj := j.isLt
          have hdim : ((encBase.toMatInstance db).dim t.2 ht₂ : ℕ) = 1 := by
            simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
            have : db.constVal (encBase.constOf t.2) (encBase.constOf_mem ht₂) =
                db.constVal .one Voc.one_mem := by congr 1; rw [ht2one, encBase.constOf_one]
            rw [this, db.constVal_one]; rfl
          omega
        rw [hj0, succPNat_zero, Q.evalHead_apply]
        have hm : TupleMatchesVars (enc.coordsToTuple Q.head (succPNat i.val) 1) Q.headVars :=
          fun a b _ => by
            have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
            have hb : b = ⟨0, by omega⟩ := Fin.ext (by have := b.isLt; omega)
            rw [ha, hb]
        rw [ite_eq_left_iff.mpr fun h => absurd hm h]
        simp only [mQ, body, SumMatlangExpr.evalEntry_vec,
          SumMatlangExpr.evalEntry_smul,
          SumMatlangExpr.evalEntry_sumIter, and_true]
        have hdim : SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x) =
            (encBase.toMatInstance db).dim t.1 ht₁ := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hτx]
          congr 1; exact (congrArg Prod.fst htEq).symm
        rw [sum_fin_congr (congrArg PNat.val hdim) (fun k =>
          eφ.evalEntry (encBase.toMatInstance db)
            (Function.update (SumMatlangExpr.emptyVecVal K S) vx
              (SumMatlangExpr.canonVec (succPNat k))) 1 1 *
          (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) vx.size then
            Function.update (SumMatlangExpr.emptyVecVal K S) vx
              (SumMatlangExpr.canonVec (succPNat k)) vx (succPNat i.val) else 0))]
        rw [Finset.sum_eq_single i]
        · have hi_le : succPNat i.val ≤ (encBase.toMatInstance db).dim t.1 ht₁ := i.isLt
          change eφ.evalEntry _ _ 1 1 *
            (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x) then _
              else 0) = _
          rw [hdim]
          simp only [hi_le, ↓reduceIte, Function.update_self, SumMatlangExpr.canonVec_eq,
            mul_one]
          have hvalx : valuationOfTuple Q.headVars
              (enc.coordsToTuple Q.head (succPNat i.val) 1) x = succPNat i.val := by
            rw [valuationOfTuple_apply hm ⟨0, by omega⟩]
            simp [SchemaEncoding.coordsToTuple_eq, h1, htExt, ht2one]
          have hev := hevφ db hcons (valuationOfTuple Q.headVars
              (enc.coordsToTuple Q.head (succPNat i.val) 1)) (fun v hv => by
            rw [hfv1, Finset.mem_singleton] at hv; subst hv; rw [hvalx]
            convert hi_le using 1
            simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
            congr 1; exact congrArg encBase.constOf (congrArg Prod.fst htEq).symm)
          rw [hev]
          refine SumMatlangExpr.evalEntry_congr_vecVal _ (fun v hv l => ?_) 1 1
          rw [hfvφ, hfv1, Finset.image_singleton, Finset.mem_singleton] at hv
          subst hv
          simp [vx, vecValOfValuation, hvalx]
        · intro b _ hbne
          have hneq : succPNat i.val ≠ succPNat b.val := by
            intro heq; apply hbne; apply Fin.ext
            have := congrArg PNat.val heq; simp only [succPNat_val] at this; omega
          simp [Function.update_self, SumMatlangExpr.canonVec_eq, hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have htEq : t = (.one, τ x) := by
          rcases hty with hA | hA
          · exact absurd (congrArg Prod.snd hA) ht2one
          · exact hA
        have ht1one : t.1 = .one := congrArg Prod.fst htEq
        let vx : VecVar S := ⟨x, τ x⟩
        let body : SumMatlangExpr M S := .sumIter vx (.smul eφ (.trans (.vec vx)))
        let mQ : SumMatlangQuery M S Sch :=
          { head := H
            head_not_mem := hH
            outType := t
            body := body
            wellTyped := htEq.symm ▸ .sumIter hτx (.smul htφ (.trans (.vec hτx)))
            closed := by
              simp [body, hfvφ, hfv1, vx] }
        refine ⟨mQ, rfl, rfl, fun hc => ⟨hcφ hc, trivial⟩, fun db hcons i j => ?_⟩
        have hi0 : i.val = 0 := by
          have hi := i.isLt
          have hdim : ((encBase.toMatInstance db).dim t.1 ht₁ : ℕ) = 1 := by
            simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
            have : db.constVal (encBase.constOf t.1) (encBase.constOf_mem ht₁) =
                db.constVal .one Voc.one_mem := by congr 1; rw [ht1one, encBase.constOf_one]
            rw [this, db.constVal_one]; rfl
          omega
        rw [hi0, succPNat_zero, Q.evalHead_apply]
        have hm : TupleMatchesVars (enc.coordsToTuple Q.head 1 (succPNat j.val)) Q.headVars :=
          fun a b _ => by
            have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
            have hb : b = ⟨0, by omega⟩ := Fin.ext (by have := b.isLt; omega)
            rw [ha, hb]
        rw [ite_eq_left_iff.mpr fun h => absurd hm h]
        simp only [mQ, body, SumMatlangExpr.evalEntry_vec,
          SumMatlangExpr.evalEntry_trans,
          SumMatlangExpr.evalEntry_smul,
          SumMatlangExpr.evalEntry_sumIter, and_true]
        have hdim : SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x) =
            (encBase.toMatInstance db).dim t.2 ht₂ := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hτx]
          congr 1; exact (congrArg Prod.snd htEq).symm
        rw [sum_fin_congr (congrArg PNat.val hdim) (fun k =>
          eφ.evalEntry (encBase.toMatInstance db)
            (Function.update (SumMatlangExpr.emptyVecVal K S) vx
              (SumMatlangExpr.canonVec (succPNat k))) 1 1 *
          (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) vx.size then
            Function.update (SumMatlangExpr.emptyVecVal K S) vx
              (SumMatlangExpr.canonVec (succPNat k)) vx (succPNat j.val) else 0))]
        rw [Finset.sum_eq_single j]
        · have hj_le : succPNat j.val ≤ (encBase.toMatInstance db).dim t.2 ht₂ := j.isLt
          change eφ.evalEntry _ _ 1 1 *
            (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x) then _
              else 0) = _
          rw [hdim]
          simp only [hj_le, ↓reduceIte, Function.update_self, SumMatlangExpr.canonVec_eq,
            mul_one]
          have hvalx : valuationOfTuple Q.headVars
              (enc.coordsToTuple Q.head 1 (succPNat j.val)) x = succPNat j.val := by
            rw [valuationOfTuple_apply hm ⟨0, by omega⟩]
            simp [SchemaEncoding.coordsToTuple_eq, h1, htExt, ht2one]
          have hev := hevφ db hcons (valuationOfTuple Q.headVars
              (enc.coordsToTuple Q.head 1 (succPNat j.val))) (fun v hv => by
            rw [hfv1, Finset.mem_singleton] at hv; subst hv; rw [hvalx]
            convert hj_le using 1
            simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
            congr 1; exact congrArg encBase.constOf (congrArg Prod.snd htEq).symm)
          rw [hev]
          refine SumMatlangExpr.evalEntry_congr_vecVal _ (fun v hv l => ?_) 1 1
          rw [hfvφ, hfv1, Finset.image_singleton, Finset.mem_singleton] at hv
          subst hv
          simp [vx, vecValOfValuation, hvalx]
        · intro b _ hbne
          have hneq : succPNat j.val ≠ succPNat b.val := by
            intro heq; apply hbne; apply Fin.ext
            have := congrArg PNat.val heq; simp only [succPNat_val] at this; omega
          simp [Function.update_self, SumMatlangExpr.canonVec_eq, hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
    · have h2 : arity Q.head = 2 := by omega
      set x₁ := Q.headVars ⟨0, by omega⟩
      set x₂ := Q.headVars ⟨1, by omega⟩
      have hty : t = (τ x₁, τ x₂) := htExt ▸ hwt.head_wt.2.2 h2
      have hfv2 : Q.body.freeVars = {x₁, x₂} := by
        rw [← Q.headVars_eq_freeVars]
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          have ha : a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ := by
            have := a.isLt
            by_cases h : a.val = 0
            · exact Or.inl (Fin.ext h)
            · have ha1 : a.val = 1 := by omega
              exact Or.inr (Fin.ext ha1)
          rcases ha with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
      have hτ1 : τ x₁ ∈ Sch.sizes := by
        have h : t.1 = τ x₁ := congrArg Prod.fst hty
        rw [← h]; exact ht₁
      have hτ2 : τ x₂ ∈ Sch.sizes := by
        have h : t.2 = τ x₂ := congrArg Prod.snd hty
        rw [← h]; exact ht₂
      let v₁ : VecVar S := ⟨x₁, τ x₁⟩
      let v₂ : VecVar S := ⟨x₂, τ x₂⟩
      by_cases hxx : x₁ = x₂
      · -- Diagonal head `H(x₁, x₁)`
        let body : SumMatlangExpr M S :=
          .sumIter v₁ (.smul eφ (.mul (.vec v₁) (.trans (.vec v₁))))
        let mQ : SumMatlangQuery M S Sch :=
          { head := H
            head_not_mem := hH
            outType := t
            body := body
            wellTyped := by
              rw [hty, ← hxx]
              exact .sumIter hτ1 (.smul htφ (.mul (.vec hτ1) (.trans (.vec hτ1))))
            closed := by
              simp [body, hfvφ, hfv2, hxx, v₁] }
        refine ⟨mQ, rfl, rfl, fun hc => ⟨hcφ hc, trivial, trivial⟩, fun db hcons i j => ?_⟩
        rw [Q.evalHead_apply]
        have hdim1 : SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) =
            (encBase.toMatInstance db).dim t.1 ht₁ := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hτ1]
          congr 1; exact (congrArg Prod.fst hty).symm
        have hdimOne : (SumMatlangExpr.dimOf (encBase.toMatInstance db) .one : ℕ) = 1 := by
          simp [SumMatlangExpr.dimOf_eq, Sch.one_mem, MatInstance.dim_eq,
            SchemaEncoding.toMatInstance_sizeVal,
            encBase.constOf_one, db.constVal_one]
        have hvec1 : SumMatlangExpr.HasType Sch (.vec v₁) (τ x₁, .one) := .vec hτ1
        simp only [mQ, body, SumMatlangExpr.evalEntry_vec,
          SumMatlangExpr.evalEntry_trans, SumMatlangExpr.evalEntry_mul,
          SumMatlangExpr.evalEntry_smul,
          SumMatlangExpr.evalEntry_sumIter,
          SumMatlangExpr.inferType_eq_some_iff.mpr hvec1]
        rw [sum_fin_congr (congrArg PNat.val hdim1) (fun k =>
          eφ.evalEntry (encBase.toMatInstance db)
            (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
              (SumMatlangExpr.canonVec (succPNat k))) 1 1 *
          ∑ x : Fin (SumMatlangExpr.dimOf (encBase.toMatInstance db) .one),
            (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                succPNat x.val = 1 then
              Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                (SumMatlangExpr.canonVec (succPNat k)) v₁ (succPNat i.val) else 0) *
            (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                succPNat x.val = 1 then
              Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                (SumMatlangExpr.canonVec (succPNat k)) v₁ (succPNat j.val) else 0))]
        have hinner : ∀ k : Fin ((encBase.toMatInstance db).dim t.1 ht₁),
            (∑ x : Fin (SumMatlangExpr.dimOf (encBase.toMatInstance db) .one),
              (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                  succPNat x.val = 1 then
                Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                  (SumMatlangExpr.canonVec (succPNat k.val)) v₁ (succPNat i.val) else 0) *
              (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                  succPNat x.val = 1 then
                Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                  (SumMatlangExpr.canonVec (succPNat k.val)) v₁ (succPNat j.val) else 0)) =
            (if succPNat i.val = succPNat k.val then (1 : K) else 0) *
            (if succPNat j.val = succPNat k.val then (1 : K) else 0) := by
          intro k
          rw [sum_fin_congr hdimOne (fun x =>
            (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                succPNat x = 1 then
              Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                (SumMatlangExpr.canonVec (succPNat k.val)) v₁ (succPNat i.val) else 0) *
            (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                succPNat x = 1 then
              Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                (SumMatlangExpr.canonVec (succPNat k.val)) v₁ (succPNat j.val) else 0)),
            Fin.sum_univ_one]
          have hi_le : succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) := by
            rw [hdim1]; exact i.isLt
          have hj_le : succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) := by
            have hj' : succPNat j.val ≤ (encBase.toMatInstance db).dim t.2 ht₂ := j.isLt
            rw [hdim1]; convert hj' using 1; congr 1
            rw [congrArg Prod.fst hty, congrArg Prod.snd hty, hxx]
          simp [hi_le, hj_le, Function.update_self, SumMatlangExpr.canonVec_eq]
        simp only [hinner]
        by_cases hij : i.val = j.val
        · have hm : TupleMatchesVars
              (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) Q.headVars := by
            intro a b _
            have ha : a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ := by
              have := a.isLt
              by_cases h : a.val = 0
              · exact Or.inl (Fin.ext h)
              · have ha1 : a.val = 1 := by omega
                exact Or.inr (Fin.ext ha1)
            have hb : b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩ := by
              have := b.isLt
              by_cases h : b.val = 0
              · exact Or.inl (Fin.ext h)
              · have hb1 : b.val = 1 := by omega
                exact Or.inr (Fin.ext hb1)
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              simp [SchemaEncoding.coordsToTuple_eq, h1, hij]
          rw [ite_eq_left_iff.mpr fun h => absurd hm h]
          rw [Finset.sum_eq_single i]
          · have hjeq : (if succPNat j.val = succPNat i.val then (1 : K) else 0) = 1 := by
              rw [hij]; simp
            rw [hjeq]
            simp only [↓reduceIte, mul_one]
            have hvalx : valuationOfTuple Q.headVars
                (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) x₁ =
                succPNat i.val := by
              rw [valuationOfTuple_apply hm ⟨0, by omega⟩]
              simp [SchemaEncoding.coordsToTuple_eq, h1]
            have hev := hevφ db hcons (valuationOfTuple Q.headVars
                (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val))) (fun v hv => by
              have hv' : v = x₁ := by
                rw [hfv2, ← hxx, Finset.pair_eq_singleton, Finset.mem_singleton] at hv
                exact hv
              subst hv'
              rw [hvalx]
              have hi_le : succPNat i.val ≤ (encBase.toMatInstance db).dim t.1 ht₁ := i.isLt
              convert hi_le using 1
              simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
              congr 1; exact congrArg encBase.constOf (congrArg Prod.fst hty).symm)
            rw [hev]
            refine SumMatlangExpr.evalEntry_congr_vecVal _ (fun v hv l => ?_) 1 1
            rw [hfvφ, hfv2, ← hxx, Finset.pair_eq_singleton, Finset.image_singleton,
              Finset.mem_singleton] at hv
            subst hv
            simp only [v₁, vecValOfValuation, Function.update_self, hvalx]
          · intro b _ hbne
            have hneq : succPNat i.val ≠ succPNat b.val := by
              intro heq; apply hbne; apply Fin.ext
              have := congrArg PNat.val heq; simp only [succPNat_val] at this; omega
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hnm : ¬ TupleMatchesVars
              (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) Q.headVars := by
            intro hm
            have := hm ⟨0, by omega⟩ ⟨1, by omega⟩ hxx
            simp only [SchemaEncoding.coordsToTuple_eq, h1, Nat.one_ne_zero, ↓reduceIte] at this
            have hv := congrArg PNat.val this
            simp only [succPNat_val] at hv
            exact hij (by omega)
          rw [ite_eq_right_iff.mpr fun h => absurd h hnm]
          apply Finset.sum_eq_zero
          intro k _
          by_cases hik : succPNat i.val = succPNat k.val
          · have hjk : succPNat j.val ≠ succPNat k.val := by
              intro heq; apply hij
              have h1' := congrArg PNat.val hik
              have h2' := congrArg PNat.val heq
              simp only [succPNat_val] at h1' h2'; omega
            simp [hjk]
          · simp [hik]
      · -- Distinct head variables `H(x₁, x₂)` with `x₁ ≠ x₂`
        have hvne : v₁ ≠ v₂ := fun h => hxx (congrArg VecVar.id h)
        let body : SumMatlangExpr M S :=
          .sumIter v₁ (.sumIter v₂ (.smul eφ (.mul (.vec v₁) (.trans (.vec v₂)))))
        let mQ : SumMatlangQuery M S Sch :=
          { head := H
            head_not_mem := hH
            outType := t
            body := body
            wellTyped := by
              rw [hty]
              exact .sumIter hτ1 (.sumIter hτ2 (.smul htφ (.mul (.vec hτ1) (.trans (.vec hτ2)))))
            closed := by
              simp only [body, SumMatlangExpr.freeVars_vec,
                SumMatlangExpr.freeVars_trans, SumMatlangExpr.freeVars_mul,
                SumMatlangExpr.freeVars_smul,
                SumMatlangExpr.freeVars_sumIter, hfvφ, hfv2,
                Finset.image_insert,
                Finset.image_singleton]
              ext v
              simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.notMem_empty, iff_false]
              intro h
              rcases h with ⟨hv1, hv2, (h | h) | (h | h)⟩ <;> [exact hv1 h; exact hv2 h;
                exact hv1 h; exact hv2 h] }
        refine ⟨mQ, rfl, rfl, fun hc => ⟨hcφ hc, trivial, trivial⟩, fun db hcons i j => ?_⟩
        rw [Q.evalHead_apply]
        have hm : TupleMatchesVars
            (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) Q.headVars := by
          intro a b hab
          have ha : a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ := by
            have := a.isLt
            by_cases h : a.val = 0
            · exact Or.inl (Fin.ext h)
            · have ha1 : a.val = 1 := by omega
              exact Or.inr (Fin.ext ha1)
          have hb : b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩ := by
            have := b.isLt
            by_cases h : b.val = 0
            · exact Or.inl (Fin.ext h)
            · have hb1 : b.val = 1 := by omega
              exact Or.inr (Fin.ext hb1)
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · rfl
          · exact absurd hab hxx
          · exact absurd hab.symm hxx
          · rfl
        rw [ite_eq_left_iff.mpr fun h => absurd hm h]
        have hdim1 : SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) =
            (encBase.toMatInstance db).dim t.1 ht₁ := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hτ1]
          congr 1; exact (congrArg Prod.fst hty).symm
        have hdim2 : SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₂) =
            (encBase.toMatInstance db).dim t.2 ht₂ := by
          rw [SumMatlangExpr.dimOf_eq_dim _ hτ2]
          congr 1; exact (congrArg Prod.snd hty).symm
        have hdimOne : (SumMatlangExpr.dimOf (encBase.toMatInstance db) .one : ℕ) = 1 := by
          simp [SumMatlangExpr.dimOf_eq, Sch.one_mem, MatInstance.dim_eq,
            SchemaEncoding.toMatInstance_sizeVal,
            encBase.constOf_one, db.constVal_one]
        have hvec1 : SumMatlangExpr.HasType Sch (.vec v₁) (τ x₁, .one) := .vec hτ1
        simp only [mQ, body, SumMatlangExpr.evalEntry_vec,
          SumMatlangExpr.evalEntry_trans, SumMatlangExpr.evalEntry_mul,
          SumMatlangExpr.evalEntry_smul,
          SumMatlangExpr.evalEntry_sumIter,
          SumMatlangExpr.inferType_eq_some_iff.mpr hvec1]
        rw [sum_fin_congr (congrArg PNat.val hdim1) (fun k₁ =>
          ∑ k₂ : Fin (SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₂)),
            eφ.evalEntry (encBase.toMatInstance db)
              (Function.update
                (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                  (SumMatlangExpr.canonVec (succPNat k₁)))
                v₂ (SumMatlangExpr.canonVec (succPNat k₂.val))) 1 1 *
            ∑ x : Fin (SumMatlangExpr.dimOf (encBase.toMatInstance db) .one),
              (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                  succPNat x.val = 1 then
                Function.update
                  (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                    (SumMatlangExpr.canonVec (succPNat k₁)))
                  v₂ (SumMatlangExpr.canonVec (succPNat k₂.val)) v₁ (succPNat i.val) else 0) *
              (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₂) ∧
                  succPNat x.val = 1 then
                Function.update
                  (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                    (SumMatlangExpr.canonVec (succPNat k₁)))
                  v₂ (SumMatlangExpr.canonVec (succPNat k₂.val)) v₂ (succPNat j.val) else 0))]
        have hinner : ∀ (k₁ : Fin ((encBase.toMatInstance db).dim t.1 ht₁))
            (k₂ : Fin (SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₂))),
            (∑ x : Fin (SumMatlangExpr.dimOf (encBase.toMatInstance db) .one),
              (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                  succPNat x.val = 1 then
                Function.update
                  (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                    (SumMatlangExpr.canonVec (succPNat k₁.val)))
                  v₂ (SumMatlangExpr.canonVec (succPNat k₂.val)) v₁ (succPNat i.val) else 0) *
              (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₂) ∧
                  succPNat x.val = 1 then
                Function.update
                  (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                    (SumMatlangExpr.canonVec (succPNat k₁.val)))
                  v₂ (SumMatlangExpr.canonVec (succPNat k₂.val)) v₂ (succPNat j.val) else 0)) =
            (if succPNat i.val = succPNat k₁.val then (1 : K) else 0) *
            (if succPNat j.val = succPNat k₂.val then (1 : K) else 0) := by
          intro k₁ k₂
          rw [sum_fin_congr hdimOne (fun x =>
            (if succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) ∧
                succPNat x = 1 then
              Function.update
                (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                  (SumMatlangExpr.canonVec (succPNat k₁.val)))
                v₂ (SumMatlangExpr.canonVec (succPNat k₂.val)) v₁ (succPNat i.val) else 0) *
            (if succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₂) ∧
                succPNat x = 1 then
              Function.update
                (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                  (SumMatlangExpr.canonVec (succPNat k₁.val)))
                v₂ (SumMatlangExpr.canonVec (succPNat k₂.val)) v₂ (succPNat j.val) else 0)),
            Fin.sum_univ_one]
          have hi_le : succPNat i.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₁) := by
            rw [hdim1]; exact i.isLt
          have hj_le : succPNat j.val ≤ SumMatlangExpr.dimOf (encBase.toMatInstance db) (τ x₂) := by
            rw [hdim2]; exact j.isLt
          simp [hi_le, hj_le, Function.update_of_ne hvne, Function.update_self,
            SumMatlangExpr.canonVec_eq]
        simp only [hinner]
        rw [Finset.sum_eq_single i]
        · rw [sum_fin_congr (congrArg PNat.val hdim2) (fun k₂ =>
            eφ.evalEntry (encBase.toMatInstance db)
              (Function.update
                (Function.update (SumMatlangExpr.emptyVecVal K S) v₁
                  (SumMatlangExpr.canonVec (succPNat i.val)))
                v₂ (SumMatlangExpr.canonVec (succPNat k₂))) 1 1 *
            ((if succPNat i.val = succPNat i.val then (1 : K) else 0) *
             (if succPNat j.val = succPNat k₂ then (1 : K) else 0)))]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_one]
            have hval1 : valuationOfTuple Q.headVars
                (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) x₁ =
                succPNat i.val := by
              rw [valuationOfTuple_apply hm ⟨0, by omega⟩]
              simp [SchemaEncoding.coordsToTuple_eq, h1]
            have hval2 : valuationOfTuple Q.headVars
                (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val)) x₂ =
                succPNat j.val := by
              rw [valuationOfTuple_apply hm ⟨1, by omega⟩]
              simp [SchemaEncoding.coordsToTuple_eq, h1]
            have hev := hevφ db hcons (valuationOfTuple Q.headVars
                (enc.coordsToTuple Q.head (succPNat i.val) (succPNat j.val))) (fun v hv => by
              rw [hfv2, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · rw [hval1]
                have hi_le : succPNat i.val ≤ (encBase.toMatInstance db).dim t.1 ht₁ := i.isLt
                convert hi_le using 1
                simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
                congr 1; exact congrArg encBase.constOf (congrArg Prod.fst hty).symm
              · rw [hval2]
                have hj_le : succPNat j.val ≤ (encBase.toMatInstance db).dim t.2 ht₂ := j.isLt
                convert hj_le using 1
                simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
                congr 1; exact congrArg encBase.constOf (congrArg Prod.snd hty).symm)
            rw [hev]
            refine SumMatlangExpr.evalEntry_congr_vecVal _ (fun v hv l => ?_) 1 1
            rw [hfvφ, hfv2, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
              Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · simp [v₁, v₂, Function.update_of_ne hvne, vecValOfValuation, hval1]
            · simp [v₂, vecValOfValuation, hval2]
          · intro b _ hbne
            have hneq : succPNat j.val ≠ succPNat b.val := by
              intro heq; apply hbne; apply Fin.ext
              have := congrArg PNat.val heq; simp only [succPNat_val] at this; omega
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hbne
          apply Finset.sum_eq_zero; intro k₂ _
          have hneq : succPNat i.val ≠ succPNat b.val := by
            intro heq; apply hbne; apply Fin.ext
            have := congrArg PNat.val heq; simp only [succPNat_val] at this; omega
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ _) h

end Simulation

end

end Papers.arxiv_2310_04118
