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

public import Papers.arxiv_2310_04118.SumToFO

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Query-Level `sum-MATLANG → FO⁺_=` Translation and Discrepancy Witness for Equality-Free `FO⁺`

This module formalizes:
- `SumMatlangQuery.eval_entry_head` and `SumMatlangQuery.eval_entry_ne`: entry-wise accessors for
  `mQ.eval I`.
- **Sharp query-level translation (`prop_langsum_to_foEq`)**: every `sum-MATLANG` query `mQ` is
  simulated by a safe, binary, well-typed `FO⁺_=` query `Q` preserving conjunctivity and
  matrix/relation occurrences.
- **Discrepancy witness (`foplus_no_eq_counterexample`)**: the `sum-MATLANG` query
  `H := I^α + A` (`A : (α, α)`, binary `Rel(H)`) cannot be simulated by any single equality-free
  `FO⁺` query over any nontrivial commutative semiring `K` (disproving literal `prop:fo-eq-equiv`,
  `prop:langsum-to-fo`, and `cor:well-typed-translation-sum-to-fo`).
-/

namespace Papers.arxiv_2310_04118

public section

namespace FOEqQuery

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Extended vocabulary `σ ∪ {H}` of an `FO⁺_=` query. -/
@[expose] public def extVoc (Q : FOEqQuery arity C Voc) : Vocab arity C :=
  Voc.extend Q.head

/-- A query in `FO⁺_=` is binary if its head and every body relation have arity at most 2. -/
@[expose] public def IsBinary (Q : FOEqQuery arity C Voc) : Prop :=
  arity Q.head ≤ 2 ∧ Q.body.IsBinary

/-- An `FO⁺_=` query `Q` simulates a `sum-MATLANG` query `mQ` w.r.t. `enc` if on every
`K`-instance `I`, the `H`-relation of `enc.toDatabase (mQ.eval I)` agrees at every tuple `d` with
the evaluation of `Q` on `encBase.toDatabase I`. -/
@[expose] public def SimulatesMat (K : Type*) [CommSemiring K]
    {M S : Type*} [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (Q : FOEqQuery arity C Voc) (mQ : SumMatlangQuery M S Sch)
    (enc : SchemaEncoding mQ.extSchema Q.extVoc)
    (encBase : SchemaEncoding Sch Voc) : Prop :=
  ∀ (I : MatInstance K Sch) (d : Fin (arity Q.head) → ℕ+),
    (enc.toDatabase (mQ.eval I)).relVal Q.head (Finset.mem_insert_self _ _) d =
      if TupleMatchesVars d Q.headVars then
        Q.body.eval (encBase.toDatabase I) (valuationOfTuple Q.headVars d)
      else 0

end FOEqQuery

section QueryEval

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

private theorem matrix_apply_of_heq {K : Type*} {m₁ m₂ n₁ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) K} {B : Matrix (Fin m₂) (Fin n₂) K}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hAB : HEq A B) (i : Fin m₂) (j : Fin n₂) :
    B i j = A ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hn ▸ j.isLt⟩ := by
  subst hm; subst hn; cases hAB; rfl

/-- Head entry accessor for `mQ.eval I`. -/
public theorem SumMatlangQuery.eval_entry_head {K : Type*} [CommSemiring K]
    (mQ : SumMatlangQuery M S Sch) (I : MatInstance K Sch) (i j : ℕ+) :
    (mQ.eval I).entry mQ.head (Finset.mem_insert_self _ _) i j =
      mQ.body.evalEntry I (SumMatlangExpr.emptyVecVal K S) i j := by
  have hty_ext : mQ.extSchema.typeOf mQ.head = mQ.outType := by
    simp [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
  have hm : (I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 : ℕ) =
      ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).1
        (mQ.extSchema.type_mem _ (Finset.mem_insert_self _ _)).1 : ℕ) := by
    simp only [MatInstance.dim_eq, SumMatlangQuery.eval_eq]
    exact congrArg (fun x : ℕ+ => (x : ℕ)) (by congr 1; exact (congrArg Prod.fst hty_ext).symm)
  have hn : (I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 : ℕ) =
      ((mQ.eval I).dim (mQ.extSchema.typeOf mQ.head).2
        (mQ.extSchema.type_mem _ (Finset.mem_insert_self _ _)).2 : ℕ) := by
    simp only [MatInstance.dim_eq, SumMatlangQuery.eval_eq]
    exact congrArg (fun x : ℕ+ => (x : ℕ)) (by congr 1; exact (congrArg Prod.snd hty_ext).symm)
  refine (MatInstance.entry_eq (mQ.eval I) mQ.head (Finset.mem_insert_self _ _) i j).trans ?_
  split_ifs with hi hj
  · have hheq : HEq (mQ.body.evalMat I (SumMatlangExpr.emptyVecVal K S) mQ.wellTyped)
        ((mQ.eval I).matVal mQ.head (Finset.mem_insert_self _ _)) :=
      (MatInstance.extend_matVal_self I mQ.head mQ.head_not_mem mQ.outType
        mQ.wellTyped.sizes_mem.1 mQ.wellTyped.sizes_mem.2
        (mQ.body.evalMat I (SumMatlangExpr.emptyVecVal K S) mQ.wellTyped)
        (Finset.mem_insert_self _ _)).symm ▸ (cast_heq _ _).symm
    exact (matrix_apply_of_heq hm hn hheq ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩).trans
      (by simp [SumMatlangExpr.evalMat_eq, succPNat_pred])
  · symm
    refine SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I _ mQ.wellTyped fun h => ?_
    apply hj
    have hjle : (j : ℕ) ≤ I.dim mQ.outType.2 mQ.wellTyped.sizes_mem.2 := h.2
    have hjp := j.pos
    omega
  · symm
    refine SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I _ mQ.wellTyped fun h => ?_
    apply hi
    have hile : (i : ℕ) ≤ I.dim mQ.outType.1 mQ.wellTyped.sizes_mem.1 := h.1
    have hip := i.pos
    omega

/-- Non-head entry accessor for `mQ.eval I`. -/
public theorem SumMatlangQuery.eval_entry_ne {K : Type*} [CommSemiring K]
    (mQ : SumMatlangQuery M S Sch) (I : MatInstance K Sch)
    {A : M} (hA : A ∈ Sch.mats) (hAne : A ≠ mQ.head) (i j : ℕ+) :
    (mQ.eval I).entry A (Finset.mem_insert_of_mem hA) i j = I.entry A hA i j := by
  have hty_ext : mQ.extSchema.typeOf A = Sch.typeOf A := by
    simp [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, hAne]
  have hm : (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 : ℕ) =
      ((mQ.eval I).dim (mQ.extSchema.typeOf A).1
        (mQ.extSchema.type_mem _ (Finset.mem_insert_of_mem hA)).1 : ℕ) := by
    simp only [MatInstance.dim_eq, SumMatlangQuery.eval_eq]
    exact congrArg (fun x : ℕ+ => (x : ℕ)) (by congr 1; exact (congrArg Prod.fst hty_ext).symm)
  have hn : (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 : ℕ) =
      ((mQ.eval I).dim (mQ.extSchema.typeOf A).2
        (mQ.extSchema.type_mem _ (Finset.mem_insert_of_mem hA)).2 : ℕ) := by
    simp only [MatInstance.dim_eq, SumMatlangQuery.eval_eq]
    exact congrArg (fun x : ℕ+ => (x : ℕ)) (by congr 1; exact (congrArg Prod.snd hty_ext).symm)
  refine (MatInstance.entry_eq (mQ.eval I) A (Finset.mem_insert_of_mem hA) i j).trans ?_
  rw [MatInstance.entry_eq I]
  split_ifs with hi hj hi' hj'
  · have hheq : HEq (I.matVal A hA)
        ((mQ.eval I).matVal A (Finset.mem_insert_of_mem hA)) :=
      (MatInstance.extend_matVal_ne I mQ.head mQ.head_not_mem mQ.outType
        mQ.wellTyped.sizes_mem.1 mQ.wellTyped.sizes_mem.2
        (mQ.body.evalMat I (SumMatlangExpr.emptyVecVal K S) mQ.wellTyped)
        (Finset.mem_insert_of_mem hA) hAne).symm ▸ (cast_heq _ _).symm
    exact matrix_apply_of_heq hm hn hheq ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · rfl
  · rfl

/-- Transport a `SchemaEncoding` along an equality of vocabularies (definitional on `rfl`). -/
@[expose] public def SchemaEncoding.castVoc {V₁ V₂ : Vocab arity C} (h : V₁ = V₂)
    (enc : SchemaEncoding Sch V₁) : SchemaEncoding Sch V₂ :=
  h ▸ enc

public theorem SchemaEncoding.castVoc_rfl {V : Vocab arity C} (enc : SchemaEncoding Sch V) :
    enc.castVoc rfl = enc := rfl
public theorem SchemaEncoding.castVoc_relOf {V₁ V₂ : Vocab arity C} (h : V₁ = V₂)
    (enc : SchemaEncoding Sch V₁) (A : M) : (enc.castVoc h).relOf A = enc.relOf A := by
  subst h; rfl
public theorem SchemaEncoding.castVoc_matOf {V₁ V₂ : Vocab arity C} (h : V₁ = V₂)
    (enc : SchemaEncoding Sch V₁) (r : R) : (enc.castVoc h).matOf r = enc.matOf r := by
  subst h; rfl
public theorem SchemaEncoding.castVoc_constOf {V₁ V₂ : Vocab arity C} (h : V₁ = V₂)
    (enc : SchemaEncoding Sch V₁) (α : SizeSym S) :
    (enc.castVoc h).constOf α = enc.constOf α := by
  subst h; rfl
public theorem SchemaEncoding.castVoc_sizeOf {V₁ V₂ : Vocab arity C} (h : V₁ = V₂)
    (enc : SchemaEncoding Sch V₁) (c : ConstSym C) :
    (enc.castVoc h).sizeOf c = enc.sizeOf c := by
  subst h; rfl
public theorem SchemaEncoding.castVoc_coordsToTuple {V₁ V₂ : Vocab arity C} (h : V₁ = V₂)
    (enc : SchemaEncoding Sch V₁) (r : R) (i j : ℕ+) :
    (enc.castVoc h).coordsToTuple r i j = enc.coordsToTuple r i j := by
  subst h; rfl

/-- **Sharp Query-Level `sum-MATLANG → FO⁺_=` Translation (`prop_langsum_to_foEq`)**:
Every `sum-MATLANG` query `mQ : H := e` over `Sch` is simulated w.r.t. `enc` by a safe, binary,
well-typed `FO⁺_=` query `Q` over `Voc`, preserving conjunctivity and matrix/relation
occurrences. -/
public theorem prop_langsum_to_foEq (mQ : SumMatlangQuery M S Sch)
    {H : R} (hH : H ∉ Voc.rels)
    (enc : SchemaEncoding mQ.extSchema (Voc.extend H))
    (encBase : SchemaEncoding Sch Voc)
    (hHmat : enc.matOf H = mQ.head) :
    ∃ (Q : FOEqQuery arity C Voc) (hHq : Q.head = H) (τ : Var → SizeSym S),
      Q.body.OverVoc Voc ∧ Q.IsBinary ∧ Q.body.IsWellGrounded ∧
      WellTypedEqFormula encBase Q.body τ ∧
      (mQ.IsConj → Q.body.IsConj) ∧
      Q.body.relOccs = mQ.body.matOccs.map encBase.relOf ∧
      (mQ.IsConj → mQ.HasGuardedDims →
        ∀ i : Fin (arity Q.head), Q.body.HasRelOrLeOne (Q.headVars i)) ∧
      ((∀ _h0 : arity Q.head = 0, (mQ.extSchema.typeOf (enc.matOf H)).IsScalar) ∧
       (∀ h1 : arity Q.head = 1,
         mQ.extSchema.typeOf (enc.matOf H) = (τ (Q.headVars ⟨0, by omega⟩), .one) ∨
         mQ.extSchema.typeOf (enc.matOf H) = (.one, τ (Q.headVars ⟨0, by omega⟩))) ∧
       (∀ h2 : arity Q.head = 2,
         mQ.extSchema.typeOf (enc.matOf H) =
           (τ (Q.headVars ⟨0, by omega⟩), τ (Q.headVars ⟨1, by omega⟩)))) ∧
      (∀ (K : Type) [CommSemiring K],
        Q.SimulatesMat K mQ (enc.castVoc (congrArg Voc.extend hHq.symm)) encBase) := by
  classical
  obtain ⟨w⟩ := prop_foplusEq_simulates_expression encBase mQ.wellTyped
    (x := 0) (y := 1) (by decide) (fun _ => 2)
    (by intro u hu; simp [mQ.closed] at hu)
    (by intro v hv; simp [mQ.closed] at hv)
  have hfv01 : w.φ.freeVars = {0, 1} := by simp [w.fv, mQ.closed]
  have hH_mem : H ∈ (Voc.extend H).rels := Finset.mem_insert_self H Voc.rels
  have har : arity H ≤ 2 := enc.arity_le_two hH_mem
  have hHty : mQ.extSchema.typeOf (enc.matOf H) = mQ.outType := by
    rw [hHmat]; simp [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq]
  have hone : ((1 : ℕ+) : ℕ) = 1 := rfl
  have hfin0 : ((0 : Fin 1) : ℕ) = 0 := rfl
  have hs0 : succPNat 0 = 1 := rfl
  by_cases h0 : arity H = 0
  · have hsc : mQ.outType.IsScalar := by rw [← hHty]; exact enc.nullary_isScalar hH_mem h0
    let Q : FOEqQuery arity C Voc :=
      { head := H, head_not_mem := hH
        headVars := fun i => absurd i.isLt (by omega)
        body := .ex 0 (.ex 1 w.φ), safe := w.safe
        headVars_eq_freeVars := by
          ext u
          simp only [
            FOEqFormula.freeVars_ex, hfv01,
            Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, _⟩; exact absurd i.isLt (by omega)
          · rintro ⟨h0', h1', rfl | rfl⟩
            · exact absurd rfl h0'
            · exact absurd rfl h1' }
    refine ⟨Q, rfl, w.τ, w.overVoc, ⟨har, w.binary⟩, .ex 0 (.ex 1 w.wg),
      .ex (.ex w.wt fun _ _ => rfl) fun _ _ => rfl, w.conj, w.occs,
      fun _ _ i => absurd i.isLt (by change ¬ i.val < arity H; omega),
      ⟨fun _ => hHty ▸ hsc, fun h1 => absurd h0 (by change arity H = 1 at h1; omega),
        fun h2 => absurd h0 (by change arity H = 2 at h2; omega)⟩,
      fun K _ I d => ?_⟩
    dsimp only [SchemaEncoding.castVoc, Q, FOEqQuery.extVoc] at d ⊢
    rw [SchemaEncoding.toDatabase_relVal_apply enc (mQ.eval I) hH_mem d,
      enc.tupleToCoords_zero h0]
    simp only [hHmat, mQ.eval_entry_head I 1 1]
    have htm : TupleMatchesVars d (fun i : Fin (arity H) => absurd i.isLt (by omega)) :=
      fun i _ _ => absurd i.isLt (by omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true htm)]
    have h1in : (1 : Var) ∈ w.φ.freeVars := by simp [hfv01]
    have h0in : (0 : Var) ∈ (FOEqFormula.ex 1 w.φ).freeVars := by
      simp [hfv01]
    rw [FOEqFormula.eval_ex_eq_sum_of_bound (encBase.toDatabase I) h0in _ 1 (fun d0 hgt0 => by
      simp only [
        FOEqFormula.eval_ex, h1in, ↓reduceIte]
      exact finsum_eq_zero_of_forall_eq_zero fun d1 => w.bounded K I _ ⟨0, by simp [hfv01], by
        rw [Function.update_of_ne (by decide), Function.update_self, w.τx,
          congrArg Prod.fst hsc, dimOf_one_eq_one]
        exact hgt0⟩),
      sum_fin_congr hone (fun k =>
        (FOEqFormula.ex 1 w.φ).eval (encBase.toDatabase I)
          (Function.update
            (valuationOfTuple (fun i : Fin (arity H) => absurd i.isLt (by omega)) d)
            0 (succPNat k))),
      Fin.sum_univ_one, hfin0,
      FOEqFormula.eval_ex_eq_sum_of_bound (encBase.toDatabase I) h1in _ 1 (fun d1 hgt1 =>
        w.bounded K I _ ⟨1, by simp [hfv01], by
          rw [Function.update_self, w.τy, congrArg Prod.snd hsc, dimOf_one_eq_one]
          exact hgt1⟩),
      sum_fin_congr hone (fun k =>
        w.φ.eval (encBase.toDatabase I)
          (Function.update
            (Function.update
              (valuationOfTuple (fun i : Fin (arity H) => absurd i.isLt (by omega)) d)
              0 (succPNat 0))
            1 (succPNat k))),
      Fin.sum_univ_one, hfin0, hs0,
      w.eval_eq K I _ (by intro v hv; simp [mQ.closed] at hv)]
    simp only [Function.update_of_ne (show (0 : Var) ≠ 1 by decide), Function.update_self]
    exact SumMatlangExpr.evalEntry_congr_vecVal I (by intro v hv; simp [mQ.closed] at hv) 1 1
  · by_cases h1 : arity H = 1
    · have hvec : mQ.outType.IsVector := by rw [← hHty]; exact enc.unary_isVector hH_mem h1
      by_cases h2one : mQ.outType.2 = .one
      · let Q : FOEqQuery arity C Voc :=
          { head := H, head_not_mem := hH, headVars := fun _ => 0
            body := .ex 1 w.φ, safe := w.safe
            headVars_eq_freeVars := by
              ext u
              simp only [
                FOEqFormula.freeVars_ex, hfv01, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨_, rfl⟩; exact ⟨by decide, Or.inl rfl⟩
              · rintro ⟨h1', rfl | rfl⟩
                · exact ⟨⟨0, by omega⟩, rfl⟩
                · exact absurd rfl h1' }
        refine ⟨Q, rfl, w.τ, w.overVoc, ⟨har, w.binary⟩, .ex 1 w.wg, .ex w.wt fun _ _ => rfl,
          w.conj, w.occs,
          fun hc hg _ => ⟨show (0 : Var) ≠ 1 by decide, w.fix1 hc (congrArg Prod.fst hg)⟩,
          ⟨fun h => absurd h h0, fun _ => Or.inl (by rw [hHty, w.τx]; exact Prod.ext rfl h2one),
           fun h2 => absurd h1 (by change arity H = 2 at h2; omega)⟩, fun K _ I d => ?_⟩
        dsimp only [SchemaEncoding.castVoc, Q, FOEqQuery.extVoc] at d ⊢
        rw [SchemaEncoding.toDatabase_relVal_apply enc (mQ.eval I) hH_mem d,
          enc.tupleToCoords_one h1]
        have h2one' : (mQ.extSchema.typeOf (enc.matOf H)).2 = .one := by rw [hHty]; exact h2one
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2one')]
        simp only [hHmat, mQ.eval_entry_head I (d ⟨0, by omega⟩) 1]
        have htm : TupleMatchesVars d (fun _ : Fin (arity H) => (0 : Var)) := fun i j _ =>
          congrArg d (Fin.ext (by have := i.isLt; have := j.isLt; omega))
        rw [ite_eq_left_of_eq_true _ _ (eq_true htm)]
        have h1in : (1 : Var) ∈ w.φ.freeVars := by simp [hfv01]
        rw [FOEqFormula.eval_ex_eq_sum_of_bound (encBase.toDatabase I) h1in _ 1 (fun d1 hgt1 =>
          w.bounded K I _ ⟨1, by simp [hfv01], by
            rw [Function.update_self, w.τy, h2one, dimOf_one_eq_one]; exact hgt1⟩),
          sum_fin_congr hone (fun k =>
            w.φ.eval (encBase.toDatabase I)
              (Function.update (valuationOfTuple (fun _ => 0) d) 1 (succPNat k))),
          Fin.sum_univ_one, hfin0, hs0,
          w.eval_eq K I _ (by intro v hv; simp [mQ.closed] at hv)]
        have hval0 : valuationOfTuple (fun _ : Fin (arity H) => (0 : Var)) d 0 =
            d ⟨0, by omega⟩ := valuationOfTuple_apply htm ⟨0, by omega⟩
        simp only [Function.update_of_ne (show (0 : Var) ≠ 1 by decide), Function.update_self,
          hval0]
        exact SumMatlangExpr.evalEntry_congr_vecVal I (by intro v hv; simp [mQ.closed] at hv) _ 1
      · have h1one : mQ.outType.1 = .one := by
          rcases hvec with h | h
          · exact h
          · exact absurd h h2one
        let Q : FOEqQuery arity C Voc :=
          { head := H, head_not_mem := hH, headVars := fun _ => 1
            body := .ex 0 w.φ, safe := w.safe
            headVars_eq_freeVars := by
              ext u
              simp only [
                FOEqFormula.freeVars_ex, hfv01, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨_, rfl⟩; exact ⟨by decide, Or.inr rfl⟩
              · rintro ⟨h0', rfl | rfl⟩
                · exact absurd rfl h0'
                · exact ⟨⟨0, by omega⟩, rfl⟩ }
        refine ⟨Q, rfl, w.τ, w.overVoc, ⟨har, w.binary⟩, .ex 0 w.wg, .ex w.wt fun _ _ => rfl,
          w.conj, w.occs,
          fun hc hg _ => ⟨show (1 : Var) ≠ 0 by decide, w.fix2 hc (congrArg Prod.snd hg)⟩,
          ⟨fun h => absurd h h0, fun _ => Or.inr (by rw [hHty, w.τy]; exact Prod.ext h1one rfl),
           fun h2 => absurd h1 (by change arity H = 2 at h2; omega)⟩, fun K _ I d => ?_⟩
        dsimp only [SchemaEncoding.castVoc, Q, FOEqQuery.extVoc] at d ⊢
        rw [SchemaEncoding.toDatabase_relVal_apply enc (mQ.eval I) hH_mem d,
          enc.tupleToCoords_one h1]
        have h2ne' : (mQ.extSchema.typeOf (enc.matOf H)).2 ≠ .one := by rw [hHty]; exact h2one
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2ne')]
        simp only [hHmat, mQ.eval_entry_head I 1 (d ⟨0, by omega⟩)]
        have htm : TupleMatchesVars d (fun _ : Fin (arity H) => (1 : Var)) := fun i j _ =>
          congrArg d (Fin.ext (by have := i.isLt; have := j.isLt; omega))
        rw [ite_eq_left_of_eq_true _ _ (eq_true htm)]
        have h0in : (0 : Var) ∈ w.φ.freeVars := by simp [hfv01]
        rw [FOEqFormula.eval_ex_eq_sum_of_bound (encBase.toDatabase I) h0in _ 1 (fun d0 hgt0 =>
          w.bounded K I _ ⟨0, by simp [hfv01], by
            rw [Function.update_self, w.τx, h1one, dimOf_one_eq_one]; exact hgt0⟩),
          sum_fin_congr hone (fun k =>
            w.φ.eval (encBase.toDatabase I)
              (Function.update (valuationOfTuple (fun _ => 1) d) 0 (succPNat k))),
          Fin.sum_univ_one, hfin0, hs0,
          w.eval_eq K I _ (by intro v hv; simp [mQ.closed] at hv)]
        have hval1 : valuationOfTuple (fun _ : Fin (arity H) => (1 : Var)) d 1 =
            d ⟨0, by omega⟩ := valuationOfTuple_apply htm ⟨0, by omega⟩
        simp only [Function.update_of_ne (show (1 : Var) ≠ 0 by decide), Function.update_self,
          hval1]
        exact SumMatlangExpr.evalEntry_congr_vecVal I (by intro v hv; simp [mQ.closed] at hv) 1 _
    · have h2 : arity H = 2 := by omega
      let Q : FOEqQuery arity C Voc :=
        { head := H, head_not_mem := hH
          headVars := fun i => if i.val = 0 then 0 else 1
          body := w.φ, safe := w.safe
          headVars_eq_freeVars := by
            ext u
            simp only [hfv01, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨i, rfl⟩; split_ifs <;> simp
            · rintro (rfl | rfl)
              · exact ⟨⟨0, by omega⟩, by simp⟩
              · exact ⟨⟨1, by omega⟩, by simp⟩ }
      refine ⟨Q, rfl, w.τ, w.overVoc, ⟨har, w.binary⟩, w.wg, w.wt, w.conj, w.occs,
        fun hc hg i => by
          dsimp only [Q]; split_ifs
          · exact w.fix1 hc (congrArg Prod.fst hg)
          · exact w.fix2 hc (congrArg Prod.snd hg),
        ⟨fun h => absurd h h0, fun h => absurd h h1, fun _ => by
          rw [hHty]; simp [Q, w.τx, w.τy]⟩, fun K _ I d => ?_⟩
      dsimp only [SchemaEncoding.castVoc, Q, FOEqQuery.extVoc] at d ⊢
      rw [SchemaEncoding.toDatabase_relVal_apply enc (mQ.eval I) hH_mem d,
        enc.tupleToCoords_two h2]
      simp only [hHmat, mQ.eval_entry_head I _ _]
      have htm : TupleMatchesVars d (fun i : Fin (arity H) => if i.val = 0 then (0 : Var) else 1) :=
        fun i j hij => by
          have hi := i.isLt; have hj := j.isLt
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact congrArg d (Fin.ext (by omega))
          · simp [hi0, hj0] at hij
          · simp [hi0, hj0] at hij
          · exact congrArg d (Fin.ext (by omega))
      rw [ite_eq_left_of_eq_true _ _ (eq_true htm)]
      rw [w.eval_eq K I _ (by intro v hv; simp [mQ.closed] at hv)]
      have hval0 : valuationOfTuple (fun i : Fin (arity H) => if i.val = 0 then (0 : Var) else 1) d
          0 = d ⟨0, by omega⟩ := by
        simpa using valuationOfTuple_apply htm ⟨0, by omega⟩
      have hval1 : valuationOfTuple (fun i : Fin (arity H) => if i.val = 0 then (0 : Var) else 1) d
          1 = d ⟨1, by omega⟩ := by
        simpa using valuationOfTuple_apply htm ⟨1, by omega⟩
      rw [hval0, hval1]
      exact SumMatlangExpr.evalEntry_congr_vecVal I (by intro v hv; simp [mQ.closed] at hv) _ _

end QueryEval

/-!
## Discrepancy Witness for Literal `prop:fo-eq-equiv` / `prop:langsum-to-fo`
-/
section Counterexample

private def eqOn23 (a b : ℕ+) : Prop :=
  (a = 1 ↔ b = 1) ∧ (a ≤ 3 ↔ b ≤ 3)

private theorem fo_eval_eq_of_zero_rels_const13 {K R C : Type*} [CommSemiring K]
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database K Voc)
    (hrel0 : ∀ (r : R) (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+), db.relVal r hr t = 0)
    (hconst13 : ∀ (c : ConstSym C) (hc : c ∈ Voc.consts),
      db.constVal c hc = 1 ∨ db.constVal c hc = 3)
    (φ : FOFormula arity C) {ν₁ ν₂ : Var → ℕ+} (heq : ∀ v, eqOn23 (ν₁ v) (ν₂ v)) :
    φ.eval db ν₁ = φ.eval db ν₂ := by
  induction φ generalizing ν₁ ν₂ with
  | rel r args =>
    by_cases hr : r ∈ Voc.rels
    · simp only [FOFormula.eval_rel,
      hr, ↓reduceDIte, hrel0 r hr]
    · simp [hr]
  | le x c =>
    by_cases hc : c ∈ Voc.consts
    · simp only [FOFormula.eval_le,
      hc, ↓reduceDIte]
      rcases hconst13 c hc with h1 | h3
      · rw [h1]
        have hiff : ν₁ x ≤ 1 ↔ ν₂ x ≤ 1 := by
          have h1' := (heq x).1
          exact ⟨fun h => (h1'.mp (le_antisymm h one_le)) ▸ le_rfl,
                 fun h => (h1'.mpr (le_antisymm h one_le)) ▸ le_rfl⟩
        simp [hiff]
      · rw [h3]
        simp [(heq x).2]
    · simp [hc]
  | and φ₁ φ₂ ih₁ ih₂ => simp only [FOFormula.eval_and,
    ih₁ heq, ih₂ heq]
  | or φ₁ φ₂ ih₁ ih₂ => simp only [
    FOFormula.eval_or, ih₁ heq, ih₂ heq]
  | ex y φ ih =>
    simp only [
      FOFormula.eval_ex]
    split_ifs with hy
    · refine finsum_congr fun d => ih fun v => ?_
      by_cases hvy : v = y
      · subst hvy; simp [eqOn23]
      · simp only [Function.update_of_ne hvy]; exact heq v
    · exact ih heq

/-- Binary arity map for the `I^α + A` counterexample. -/
@[expose] public def ceMatArity : Bool → ℕ := fun _ => 2

/-- Matrix schema with a single square matrix `A : (α, α)` for the `I^α + A` counterexample. -/
@[expose] public def ceSch : MatSchema Bool Unit where
  mats := {false}
  sizes := {.one, .sym ()}
  one_mem := by simp
  typeOf _ := (.sym (), .sym ())
  type_mem _ _ := by simp

/-- Relational vocabulary corresponding to `ceSch`. -/
@[expose] public def ceVoc : Vocab ceMatArity Unit where
  rels := {false}
  consts := {.one, .sym ()}
  one_mem := by simp

/-- Body expression `I^α + A = (Σ v. v · v^T) + A` of the counterexample query. -/
@[expose] public def ceBody : SumMatlangExpr Bool Unit :=
  .add (.sumIter ⟨0, .sym ()⟩ (.mul (.vec ⟨0, .sym ()⟩) (.trans (.vec ⟨0, .sym ()⟩))))
    (.mat false)

/-- Counterexample `sum-MATLANG` query `H := I^α + A`. -/
@[expose] public def ceMatQuery : SumMatlangQuery Bool Unit ceSch where
  head := true
  head_not_mem := by simp [ceSch]
  outType := (.sym (), .sym ())
  body := ceBody
  wellTyped := by
    refine .add ?_ (.mat (by simp [ceSch]))
    exact .sumIter (by simp [ceSch])
      (.mul (.vec (by simp [ceSch])) (.trans (.vec (by simp [ceSch]))))
  closed := by simp [ceBody]

/-- Base schema encoding between `ceSch` and `ceVoc`. -/
@[expose] public def ceEncBase : SchemaEncoding ceSch ceVoc where
  relOf := id
  matOf := id
  constOf := fun s => match s with | .one => .one | .sym u => .sym u
  sizeOf := fun c => match c with | .one => .one | .sym u => .sym u
  relOf_mem := by intro A hA; simpa [ceSch, ceVoc] using hA
  matOf_mem := by intro r hr; simpa [ceSch, ceVoc] using hr
  matOf_relOf := by intro A _; rfl
  relOf_matOf := by intro r _; rfl
  constOf_mem := by intro s _; cases s <;> simp [ceVoc]
  sizeOf_mem := by intro c _; cases c <;> simp [ceSch]
  sizeOf_constOf := by intro s _; cases s <;> rfl
  constOf_sizeOf := by intro c _; cases c <;> rfl
  constOf_one := rfl
  sizeOf_one := rfl
  arity_le_two := by intro _ _; simp [ceMatArity]
  nullary_isScalar := by intro _ _ h; simp [ceMatArity] at h
  unary_isVector := by intro _ _ h; simp [ceMatArity] at h

/-- Extended schema encoding mapping output matrix `H` (`true`) to binary relation `H`. -/
@[expose] public def ceEncExt : SchemaEncoding ceMatQuery.extSchema (ceVoc.extend true) where
  relOf := id
  matOf := id
  constOf := fun s => match s with | .one => .one | .sym u => .sym u
  sizeOf := fun c => match c with | .one => .one | .sym u => .sym u
  relOf_mem := by
    intro A hA
    simp only [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, ceMatQuery, ceSch,
      Vocab.extend_eq,
      ceVoc, Finset.mem_insert, Finset.mem_singleton] at hA ⊢
    exact hA
  matOf_mem := by
    intro r hr
    simp only [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, ceMatQuery, ceSch,
      Vocab.extend_eq,
      ceVoc, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    exact hr
  matOf_relOf := by intro A _; rfl
  relOf_matOf := by intro r _; rfl
  constOf_mem := by intro s _; cases s <;> simp [Vocab.extend_eq, ceVoc]
  sizeOf_mem := by
    intro c _; cases c <;> simp [SumMatlangQuery.extSchema_eq, MatSchema.extend_eq, ceMatQuery,
      ceSch]
  sizeOf_constOf := by intro s _; cases s <;> rfl
  constOf_sizeOf := by intro c _; cases c <;> rfl
  constOf_one := rfl
  sizeOf_one := rfl
  arity_le_two := by intro _ _; simp [ceMatArity]
  nullary_isScalar := by intro _ _ h; simp [ceMatArity] at h
  unary_isVector := by intro _ _ h; simp [ceMatArity] at h

/-- **Compiling Counterexample to Literal `prop:fo-eq-equiv` / `prop:langsum-to-fo` /
`cor:well-typed-translation-sum-to-fo`**:
Over EVERY nontrivial commutative semiring `K`, the `sum-MATLANG` query `H := I^α + A`
(`A : (α, α)`, binary `Rel(H)`) is NOT simulated by ANY single equality-free `FO⁺` query `Q`. -/
public theorem foplus_no_eq_counterexample (K : Type*) [CommSemiring K] [Nontrivial K] :
    ∃ (mQ : SumMatlangQuery Bool Unit ceSch)
      (enc : SchemaEncoding mQ.extSchema (ceVoc.extend true)),
      ∀ (Q : FOQuery ceMatArity Unit ceVoc) (hH : Q.head = true),
        ¬ Q.SimulatesMat K mQ (enc.castVoc (congrArg ceVoc.extend hH.symm)) ceEncBase := by
  classical
  refine ⟨ceMatQuery, ceEncExt, fun Q hH hsim => ?_⟩
  let I₀ : MatInstance K ceSch :=
    { sizeVal := fun s _ => match s with | .one => 1 | .sym () => 3
      sizeVal_one := rfl
      matVal := fun _ _ => 0 }
  let I₁ : MatInstance K ceSch :=
    { sizeVal := fun s _ => match s with | .one => 1 | .sym () => 3
      sizeVal_one := rfl
      matVal := fun _ _ => Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0 }
  have hI_entry : ∀ (I : MatInstance K ceSch),
      I.dim (.sym ()) (by simp [ceSch]) = 3 →
      ∀ (i j : ℕ+), i ≤ 3 → j ≤ 3 →
        (SumMatlangExpr.sumIter ⟨0, .sym ()⟩
          (.mul (.vec ⟨0, .sym ()⟩) (.trans (.vec ⟨0, .sym ()⟩)))).evalEntry I
            (SumMatlangExpr.emptyVecVal K Unit) i j =
          if i = j then 1 else 0 := by
    intro I hdim3 i j hi3 hj3
    have hvec : SumMatlangExpr.HasType ceSch (.vec ⟨0, .sym ()⟩) (.sym (), .one) :=
      .vec (by simp [ceSch])
    simp only [SumMatlangExpr.evalEntry_vec,
      SumMatlangExpr.evalEntry_trans, SumMatlangExpr.evalEntry_mul,
      SumMatlangExpr.evalEntry_sumIter, SumMatlangExpr.inferType_eq_some_iff.mpr hvec]
    have hdimα : SumMatlangExpr.dimOf I (.sym ()) = 3 := by
      rw [SumMatlangExpr.dimOf_eq_dim I (by simp [ceSch]), hdim3]
    have hdim1 : (SumMatlangExpr.dimOf I .one : ℕ) = 1 := by
      rw [dimOf_one_eq_one]; rfl
    have hinner : ∀ k : Fin (SumMatlangExpr.dimOf I (.sym ())),
        (∑ x : Fin (SumMatlangExpr.dimOf I .one),
          (if i ≤ SumMatlangExpr.dimOf I (.sym ()) ∧ succPNat x.val = 1 then
            Function.update (SumMatlangExpr.emptyVecVal K Unit) ⟨0, .sym ()⟩
              (SumMatlangExpr.canonVec (succPNat k.val)) ⟨0, .sym ()⟩ i else 0) *
          (if j ≤ SumMatlangExpr.dimOf I (.sym ()) ∧ succPNat x.val = 1 then
            Function.update (SumMatlangExpr.emptyVecVal K Unit) ⟨0, .sym ()⟩
              (SumMatlangExpr.canonVec (succPNat k.val)) ⟨0, .sym ()⟩ j else 0)) =
        (if i = succPNat k.val then (1 : K) else 0) * (if j = succPNat k.val then 1 else 0) := by
      intro k
      rw [sum_fin_congr hdim1 (fun x =>
        (if i ≤ SumMatlangExpr.dimOf I (.sym ()) ∧ succPNat x = 1 then
          Function.update (SumMatlangExpr.emptyVecVal K Unit) ⟨0, .sym ()⟩
            (SumMatlangExpr.canonVec (succPNat k.val)) ⟨0, .sym ()⟩ i else 0) *
        (if j ≤ SumMatlangExpr.dimOf I (.sym ()) ∧ succPNat x = 1 then
          Function.update (SumMatlangExpr.emptyVecVal K Unit) ⟨0, .sym ()⟩
            (SumMatlangExpr.canonVec (succPNat k.val)) ⟨0, .sym ()⟩ j else 0)),
        Fin.sum_univ_one]
      have hs0 : succPNat 0 = 1 := rfl
      simp [hdimα, hi3, hj3, hs0, SumMatlangExpr.canonVec_eq]
    simp only [hinner]
    have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
    have hi_lt : i.val - 1 < (SumMatlangExpr.dimOf I (.sym ()) : ℕ) := by
      rw [hdimα, h3]; have hp := i.pos; have hle : (i : ℕ) ≤ 3 := hi3; omega
    rw [Finset.sum_eq_single ⟨i.val - 1, hi_lt⟩]
    · rw [succPNat_pred]
      by_cases hij : i = j
      · simp [hij]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · intro b _ hbne
      have hneq : i ≠ succPNat b.val := by
        intro heq; apply hbne; apply Fin.ext
        have hv := congrArg PNat.val heq
        simp only [succPNat_val] at hv
        have hp := i.pos
        change b.val = i.val - 1
        omega
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  cases Q with
  | mk head head_not_mem headVars body safe overVoc headVars_eq_freeVars =>
  dsimp only at hH
  subst hH
  have hrel_eq : ∀ (I : MatInstance K ceSch) (d : Fin (ceMatArity true) → ℕ+),
      (ceEncExt.toDatabase (ceMatQuery.eval I)).relVal true
        (Finset.mem_insert_self _ _) d =
      ({ head := true, head_not_mem := head_not_mem, headVars := headVars, body := body,
         safe := safe, overVoc := overVoc,
         headVars_eq_freeVars := headVars_eq_freeVars : FOQuery ceMatArity Unit ceVoc }).evalHead
        (ceEncBase.toDatabase I) d := by
    intro I d
    have hdb := hsim I
    have hfun := congrArg (fun db => db.relVal true (Finset.mem_insert_self _ _) d) hdb
    simpa [FOQuery.eval_eq, Database.extend_eq, SchemaEncoding.castVoc,
      FOQuery.extVoc_eq] using hfun
  let mkTup : ℕ+ → ℕ+ → Fin (ceMatArity true) → ℕ+ := fun a b i => if i.val = 0 then a else b
  have hQeval : ∀ (I : MatInstance K ceSch) (a b : ℕ+), a ≤ 3 → b ≤ 3 →
      I.dim (.sym ()) (by simp [ceSch]) = 3 →
      ((if a = b then (1 : K) else 0) + I.entry false (by simp [ceSch]) a b) =
        if TupleMatchesVars (mkTup a b) headVars then
          body.eval (ceEncBase.toDatabase I) (valuationOfTuple headVars (mkTup a b))
        else 0 := by
    intro I a b ha3 hb3 hdim3
    have h := hrel_eq I (mkTup a b)
    rw [FOQuery.evalHead_apply] at h
    rw [← h, SchemaEncoding.toDatabase_relVal_apply ceEncExt (ceMatQuery.eval I)
      (Finset.mem_insert_self _ _) (mkTup a b), ceEncExt.tupleToCoords_two rfl]
    simp only [ceEncExt, id_eq, mkTup, ↓reduceIte, Nat.one_ne_zero]
    have heh := ceMatQuery.eval_entry_head I a b
    rw [show (ceMatQuery.eval I).entry true (Finset.mem_insert_self _ _) a b =
      ceMatQuery.body.evalEntry I (SumMatlangExpr.emptyVecVal K Unit) a b from heh]
    change _ =
      (SumMatlangExpr.sumIter ⟨0, .sym ()⟩
        (.mul (.vec ⟨0, .sym ()⟩) (.trans (.vec ⟨0, .sym ()⟩)))).evalEntry I
        (SumMatlangExpr.emptyVecVal K Unit) a b +
      (SumMatlangExpr.mat false : SumMatlangExpr Bool Unit).evalEntry I
        (SumMatlangExpr.emptyVecVal K Unit) a b
    rw [hI_entry I hdim3 a b ha3 hb3]
    congr 1
  let i0 : Fin (ceMatArity true) := ⟨0, by decide⟩
  let i1 : Fin (ceMatArity true) := ⟨1, by decide⟩
  by_cases hhv : headVars i0 = headVars i1
  · have h12 := hQeval I₁ 1 2 (by decide) (by decide) rfl
    have hnot_tm : ¬ TupleMatchesVars (mkTup 1 2) headVars := by
      intro htm
      have := htm i0 i1 hhv
      simp [mkTup, i0, i1] at this
    have hent12 : I₁.entry false (by simp [ceSch]) 1 2 = 1 := by
      refine (MatInstance.entry_eq I₁ false (by simp [ceSch]) 1 2).trans ?_
      have hdim1 : (I₁.dim (ceSch.typeOf false).1 (by simp [ceSch]) : ℕ) = 3 := rfl
      have hdim2 : (I₁.dim (ceSch.typeOf false).2 (by simp [ceSch]) : ℕ) = 3 := rfl
      simp only [hdim1, hdim2]
      simp [I₁]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_tm)] at h12
    simp only [hent12, show (1 : ℕ+) ≠ 2 by decide, ↓reduceIte, zero_add] at h12
    exact one_ne_zero h12
  · have h22 := hQeval I₀ 2 2 (by decide) (by decide) rfl
    have h23 := hQeval I₀ 2 3 (by decide) (by decide) rfl
    have htm22 : TupleMatchesVars (mkTup 2 2) headVars := by
      intro i j _; simp [mkTup]
    have htm23 : TupleMatchesVars (mkTup 2 3) headVars := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hhv
      · exact absurd hij.symm hhv
      · rfl
    have hent0 : ∀ a b : ℕ+, I₀.entry false (by simp [ceSch]) a b = 0 := by
      intro a b
      refine (MatInstance.entry_eq I₀ false (by simp [ceSch]) a b).trans ?_
      simp [I₀]
    rw [ite_eq_left_of_eq_true _ _ (eq_true htm22)] at h22
    rw [ite_eq_left_of_eq_true _ _ (eq_true htm23)] at h23
    simp only [hent0, add_zero, ↓reduceIte, show (2 : ℕ+) ≠ 3 by decide] at h22 h23
    have hbody_eq : body.eval (ceEncBase.toDatabase I₀) (valuationOfTuple headVars (mkTup 2 2)) =
        body.eval (ceEncBase.toDatabase I₀) (valuationOfTuple headVars (mkTup 2 3)) := by
      refine fo_eval_eq_of_zero_rels_const13 (ceEncBase.toDatabase I₀) ?_ ?_ body ?_
      · intro r hr t
        rw [SchemaEncoding.toDatabase_relVal_apply ceEncBase I₀ hr t]
        have hr' : r = false := by simpa [ceVoc] using hr
        subst hr'; exact hent0 _ _
      · intro c hc
        cases c with
        | one => left; exact (ceEncBase.toDatabase I₀).constVal_one
        | sym u => right; cases u; rfl
      · intro v
        by_cases hv0 : v = headVars i0
        · subst hv0
          rw [valuationOfTuple_apply htm22 i0, valuationOfTuple_apply htm23 i0]
          simp [mkTup, i0, eqOn23]
        · by_cases hv1 : v = headVars i1
          · subst hv1
            rw [valuationOfTuple_apply htm22 i1, valuationOfTuple_apply htm23 i1]
            simp only [mkTup, i1, Nat.one_ne_zero, ↓reduceIte, eqOn23]
            decide
          · have hnot : ¬ ∃ i : Fin (ceMatArity true), headVars i = v := by
              rintro ⟨i, rfl⟩
              fin_cases i
              · exact hv0 rfl
              · exact hv1 rfl
            simp only [valuationOfTuple_eq, hnot, ↓reduceDIte, eqOn23]
            trivial
    exact one_ne_zero (h22.trans (hbody_eq.trans h23.symm))

end Counterexample

end

end Papers.arxiv_2310_04118
