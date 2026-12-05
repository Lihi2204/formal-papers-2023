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

public import Papers.arxiv_2310_04118.FreeConnexFO2
public import Papers.arxiv_2310_04118.MatlangFragments
public import Papers.arxiv_2310_04118.FOToSum
public import Papers.arxiv_2310_04118.SumToFOQuery

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Equivalence of `fc-MATLANG`, `FO^∧_2`, and Free-Connex Binary CQs

This module formalizes Section 4.2 and Appendix A.3
(`appendix-free-connex-matlang-fo2-equals-fcLang.tex`) of arXiv:2310.04118:

- `MatlangQuery`: closed `MATLANG` query `H := e` over `Sch` and its embedding into
  `SumMatlangQuery`.
- `ExprSimulatesFormula` (`def:expression-simulates-formula`) and
  `prop_fotwo_to_fc_lang` (`prop:fotwo-to-fc-lang`).
- `FormulaSimulatesExpr` (`def:formula-simulates-expression`),
  `prop_from_fcLang_exp_to_foTwo_formulas` (`prop:from-fcLang-exp-to-foTwo-formulas`), and
  `cor_from_fcLang_to_foTwo_binary_encoding` (`cor:from-fcLang-to-foTwo-binary-encoding`).
- `theo_fcLang_equiv_foTwo` (`theo:fcLang-equiv-foTwo`): `fc-MATLANG` and `FO^∧_2` queries have
  the same expressive power over every `CommSemiring K`.
- `cor_fcLang_equiv_free_connex_cq` (`cor:fcLang-equiv-free-connex-cq`): `fc-MATLANG` queries and
  binary free-connex CQs have the same expressive power over every `CommSemiring K`.
-/

namespace Papers.arxiv_2310_04118

noncomputable section

/-- A `MATLANG` query `H := e` over a matrix schema `Sch`. -/
public structure MatlangQuery (M S : Type*) [DecidableEq M] [DecidableEq S]
    (Sch : MatSchema M S) where
  /-- Fresh output matrix symbol `H`. -/
  head : M
  /-- Output symbol does not belong to `Sch`. -/
  head_not_mem : head ∉ Sch.mats
  /-- Output matrix type `(α, β)`. -/
  outType : MatType S
  /-- Body expression `e` in `MATLANG`. -/
  body : MatlangExpr M S
  /-- Well-typedness of `body` at `outType`. -/
  wellTyped : body.HasType Sch outType

section MatlangQueryDefs

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]

namespace MatlangQuery

variable {Sch : MatSchema M S}

/-- Embed a `MatlangQuery` into `SumMatlangQuery`. -/
@[expose] public def toSumQuery (Q : MatlangQuery M S Sch) : SumMatlangQuery M S Sch where
  head := Q.head
  head_not_mem := Q.head_not_mem
  outType := Q.outType
  body := Q.body.toSumMatlang
  wellTyped := MatlangExpr.toSumMatlang_hasType Q.wellTyped
  closed := Q.body.toSumMatlang_closed

/-- Extended matrix schema `Sch ∪ {H}`. -/
@[expose] public def extSchema (Q : MatlangQuery M S Sch) : MatSchema M S :=
  Q.toSumQuery.extSchema

public theorem toSumQuery_head (Q : MatlangQuery M S Sch) : Q.toSumQuery.head = Q.head := rfl
public theorem toSumQuery_outType (Q : MatlangQuery M S Sch) :
    Q.toSumQuery.outType = Q.outType := rfl
public theorem toSumQuery_body (Q : MatlangQuery M S Sch) :
    Q.toSumQuery.body = Q.body.toSumMatlang := rfl
public theorem extSchema_eq (Q : MatlangQuery M S Sch) :
    Q.extSchema = Q.toSumQuery.extSchema := rfl

/-- Evaluate a `MatlangQuery` on a matrix instance `I`. -/
@[expose] public def eval {K : Type*} [CommSemiring K] (Q : MatlangQuery M S Sch)
    (I : MatInstance K Sch) : MatInstance K Q.extSchema :=
  Q.toSumQuery.eval I

/-- A `MatlangQuery` belongs to `fc-MATLANG`. -/
@[expose] public def IsFc (Q : MatlangQuery M S Sch) : Prop :=
  Q.body.IsFc Sch

/-- A `MatlangQuery` belongs to `simple-MATLANG`. -/
@[expose] public def IsSimple (Q : MatlangQuery M S Sch) : Prop :=
  Q.body.IsSimple Sch

/-- A `MatlangQuery` belongs to `qh-MATLANG`. -/
@[expose] public def IsQh (Q : MatlangQuery M S Sch) : Prop :=
  Q.body.IsQh Sch

end MatlangQuery

/-- Semiring-uniform helper for `simplified_fcLang_equiv_fcLang_uniform`: multiplying a simplified
`fc-MATLANG` expression on the right by a vector-typed simplified `fc-MATLANG` expression yields a
single simplified `fc-MATLANG` expression equivalent over every `CommSemiring K`. -/
private theorem simpFc_mul_right_vec_uniform {Sch : MatSchema M S}
    {e₁ v₂ : MatlangExpr M S} {α β γ : SizeSym S}
    (hs₁ : e₁.IsSimpFc Sch) (hs₂ : v₂.IsSimpFc Sch)
    (ht₁ : e₁.HasType Sch (α, β)) (ht₂ : v₂.HasType Sch (β, γ))
    (hv₂ : MatType.IsVector (β, γ)) :
    ∃ e' : MatlangExpr M S, e'.IsSimpFc Sch ∧ e'.HasType Sch (α, γ) ∧
      ∀ (K : Type) [CommSemiring K], MatlangExpr.Equiv K Sch e' (.mul e₁ v₂) := by
  have hα := ht₁.sizes_mem.1
  have hβ := ht₁.sizes_mem.2
  have hγ := ht₂.sizes_mem.2
  rcases hv₂ with rfl | rfl
  · let e' : MatlangExpr M S :=
      .hadamard (.mul e₁ (.trans (.ones γ))) (.trans (.mul (.trans v₂) (.trans (.ones α))))
    refine ⟨e', .hadamard (.mul_ones_trans hs₁ hγ) (.trans (.mul_ones_trans (.trans hs₂) hα)),
      .hadamard (.mul ht₁ (.trans (.ones hγ)))
        (.trans (.mul (.trans ht₂) (.trans (.ones hα)))), fun K _ I i j => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_trans,
      MatlangExpr.evalEntry_mul I ht₁ (.trans (.ones hγ)),
      MatlangExpr.evalEntry_mul I (.trans ht₂) (.trans (.ones hα)),
      MatlangExpr.evalEntry_mul I ht₁ ht₂]
    have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by simp [MatInstance.dim_eq, I.sizeVal_one]
    rw [sum_fin_congr h1 (fun k => MatlangExpr.evalEntry I e₁ i (succPNat k) *
          MatlangExpr.evalEntry I (.trans (.ones γ)) (succPNat k) j),
        sum_fin_congr h1 (fun k => MatlangExpr.evalEntry I (.trans v₂) j (succPNat k) *
          MatlangExpr.evalEntry I (.trans (.ones α)) (succPNat k) i),
        sum_fin_congr h1 (fun k => MatlangExpr.evalEntry I e₁ i (succPNat k) *
          MatlangExpr.evalEntry I v₂ (succPNat k) j)]
    simp only [Fin.sum_univ_one, Fin.val_zero, succPNat_zero, MatlangExpr.evalEntry_trans,
      MatlangExpr.evalEntry_ones I hγ, MatlangExpr.evalEntry_ones I hα]
    by_cases hi : i ≤ I.dim α hα
    · by_cases hj : j ≤ I.dim γ hγ
      · simp [hi, hj]
      · have h20 := MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₂
          (i := 1) (j := j) (fun h => hj h.2)
        simp [hj, h20]
    · have h10 := MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁
        (i := i) (j := 1) (fun h => hi h.1)
      simp [hi, h10]
  · let e' : MatlangExpr M S :=
      .mul (.hadamard e₁ (.trans (.mul v₂ (.trans (.ones α))))) (.ones β)
    refine ⟨e', .mul_ones (.hadamard hs₁ (.trans (.mul_ones_trans hs₂ hα))) hβ,
      .mul (.hadamard ht₁ (.trans (.mul ht₂ (.trans (.ones hα))))) (.ones hβ),
      fun K _ I i j => ?_⟩
    have hhad : MatlangExpr.HasType Sch
        (.hadamard e₁ (.trans (.mul v₂ (.trans (.ones α))))) (α, β) :=
      .hadamard ht₁ (.trans (.mul ht₂ (.trans (.ones hα))))
    rw [MatlangExpr.evalEntry_mul I hhad (.ones hβ), MatlangExpr.evalEntry_mul I ht₁ ht₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_trans,
      MatlangExpr.evalEntry_mul I ht₂ (.trans (.ones hα)), MatlangExpr.evalEntry_ones I hβ]
    have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by simp [MatInstance.dim_eq, I.sizeVal_one]
    rw [sum_fin_congr h1 (fun x => MatlangExpr.evalEntry I v₂ (succPNat k.val) (succPNat x) *
          MatlangExpr.evalEntry I (.trans (.ones α)) (succPNat x) i)]
    simp only [Fin.sum_univ_one, Fin.val_zero, succPNat_zero, MatlangExpr.evalEntry_trans,
      MatlangExpr.evalEntry_ones I hα]
    have hk : succPNat k.val ≤ I.dim β hβ := k.isLt
    by_cases hj : j = 1
    · subst hj
      by_cases hi : i ≤ I.dim α hα
      · simp [hk, hi]
      · have h10 := MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₁
          (i := i) (j := succPNat k.val) (fun h => hi h.1)
        simp [hi, h10]
    · have h20 := MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht₂
        (i := succPNat k.val) (j := j)
        (fun h => hj (le_antisymm (by simpa [MatInstance.dim_eq, I.sizeVal_one] using h.2) one_le))
      simp [hj, h20]

/-- Semiring-uniform version of **Proposition (`prop:simplified-fcLang-equals-fcLang`)**: every
well-typed `fc-MATLANG` expression `e` has a single simplified `fc-MATLANG` expression `e'` of the
same type that is equivalent to `e` over every `CommSemiring K`. -/
public theorem simplified_fcLang_equiv_fcLang_uniform {Sch : MatSchema M S}
    {e : MatlangExpr M S} {t : MatType S} (hfc : e.IsFc Sch) (ht : e.HasType Sch t) :
    ∃ e' : MatlangExpr M S, e'.IsSimpFc Sch ∧ e'.HasType Sch t ∧
      ∀ (K : Type) [CommSemiring K], MatlangExpr.Equiv K Sch e' e := by
  induction hfc generalizing t with
  | mat hA => exact ⟨_, .mat hA, ht, fun _ _ _ _ _ => rfl⟩
  | ones hα => exact ⟨_, .ones hα, ht, fun _ _ _ _ _ => rfl⟩
  | iden hα => exact ⟨_, .iden hα, ht, fun _ _ _ _ _ => rfl⟩
  | trans _ ih =>
    cases ht with | trans ht =>
    obtain ⟨e', hs', ht', heq⟩ := ih ht
    exact ⟨.trans e', .trans hs', .trans ht', fun K _ I i j => heq K I j i⟩
  | smul _ _ ih₁ ih₂ =>
    cases ht with | smul ht₁ ht₂ =>
    obtain ⟨e₁', hs₁', ht₁', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂', heq₂⟩ := ih₂ ht₂
    exact ⟨.smul e₁' e₂', .smul hs₁' hs₂', .smul ht₁' ht₂', fun K _ I i j => by
      rw [MatlangExpr.evalEntry_smul, MatlangExpr.evalEntry_smul, heq₁ K I 1 1, heq₂ K I i j]⟩
  | hadamard _ _ ih₁ ih₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    obtain ⟨e₁', hs₁', ht₁', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂', heq₂⟩ := ih₂ ht₂
    exact ⟨.hadamard e₁' e₂', .hadamard hs₁' hs₂', .hadamard ht₁' ht₂', fun K _ I i j => by
      rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_hadamard,
        heq₁ K I i j, heq₂ K I i j]⟩
  | mul_right_vec _ _ ht₂ hv₂ ih₁ ih₂ =>
    cases ht with | mul ht₁ ht₂' =>
    have hteq := ht₂.unique ht₂'
    subst hteq
    obtain ⟨e₁', hs₁', ht₁', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂'', heq₂⟩ := ih₂ ht₂
    obtain ⟨e', hs', ht', heq'⟩ := simpFc_mul_right_vec_uniform hs₁' hs₂' ht₁' ht₂'' hv₂
    refine ⟨e', hs', ht', fun K _ I i j => ?_⟩
    rw [heq' K I i j, MatlangExpr.evalEntry_mul I ht₁' ht₂'',
      MatlangExpr.evalEntry_mul I ht₁ ht₂]
    exact Finset.sum_congr rfl fun k _ => by rw [heq₁ K, heq₂ K]
  | mul_left_vec _ _ ht₁ hv₁ ih₁ ih₂ =>
    cases ht with | mul ht₁' ht₂ =>
    have hteq := ht₁.unique ht₁'
    subst hteq
    obtain ⟨e₁', hs₁', ht₁'', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂', heq₂⟩ := ih₂ ht₂
    obtain ⟨e', hs', ht', heq'⟩ :=
      simpFc_mul_right_vec_uniform (.trans hs₂') (.trans hs₁')
        (.trans ht₂') (.trans ht₁'') hv₁.symm
    refine ⟨.trans e', .trans hs', .trans ht', fun K _ I i j => ?_⟩
    rw [MatlangExpr.evalEntry_trans, heq' K I j i,
      MatlangExpr.evalEntry_mul I (.trans ht₂') (.trans ht₁''),
      MatlangExpr.evalEntry_mul I ht₁ ht₂]
    exact Finset.sum_congr rfl fun k _ => by
      rw [MatlangExpr.evalEntry_trans, MatlangExpr.evalEntry_trans, heq₁ K, heq₂ K, mul_comm]

/-- Any well-typed simplified `fc-MATLANG` expression with `hasDiagFactor = true` vanishes off the
diagonal over every `CommSemiring K` (not even requiring `[Nontrivial K]`). -/
public theorem evalEntry_eq_zero_of_ne_of_hasDiagFactor {K : Type*} [CommSemiring K]
    {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (hs : e.IsSimpFc Sch) (ht : e.HasType Sch t) (hd : e.hasDiagFactor = true)
    (I : MatInstance K Sch) {i j : ℕ+} (hne : i ≠ j) :
    e.evalEntry I i j = 0 := by
  induction hs generalizing t i j with
  | mat _ => simp [MatlangExpr.hasDiagFactor_mat] at hd
  | ones _ => simp [MatlangExpr.hasDiagFactor_ones] at hd
  | iden hα =>
    cases ht
    rw [MatlangExpr.evalEntry_iden I hα]
    simp [hne]
  | trans _ ih =>
    cases ht with | trans ht =>
    rw [MatlangExpr.evalEntry_trans]
    exact ih ht hd hne.symm
  | smul _ _ _ ih₂ =>
    cases ht with | smul _ ht₂ =>
    rw [MatlangExpr.evalEntry_smul, ih₂ ht₂ hd hne, mul_zero]
  | hadamard _ _ ih₁ ih₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    simp only [


      MatlangExpr.hasDiagFactor_hadamard, Bool.or_eq_true] at hd
    rw [MatlangExpr.evalEntry_hadamard]
    rcases hd with h₁ | h₂
    · rw [ih₁ ht₁ h₁ hne, zero_mul]
    · rw [ih₂ ht₂ h₂ hne, mul_zero]
  | mul_ones _ _ => simp [MatlangExpr.hasDiagFactor_mul] at hd
  | mul_ones_trans _ _ => simp [MatlangExpr.hasDiagFactor_mul] at hd

/-- Helper: collapsing a `finsum` over `ℕ+` when `f d = 0` for all `d > m`. -/
public theorem finsum_pnat_eq_sum_fin {K : Type*} [AddCommMonoid K]
    (m : ℕ+) (f : ℕ+ → K) (hzero : ∀ d : ℕ+, m < d → f d = 0) :
    (∑ᶠ d : ℕ+, f d) = ∑ k : Fin m, f (succPNat k.val) := by
  let S : Finset ℕ+ := Finset.univ.image (fun k : Fin m => succPNat k.val)
  have hsupp : Function.support f ⊆ (S : Set ℕ+) := by
    intro d hd
    have hle : d ≤ m := by
      by_contra hgt; push Not at hgt; exact hd (hzero d hgt)
    have hlt : d.val - 1 < (m : ℕ) := by
      have hp := d.pos; have hle' : (d : ℕ) ≤ (m : ℕ) := hle; omega
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨d.val - 1, hlt⟩, Finset.mem_univ _,
      succPNat_pred⟩)
  rw [finsum_eq_sum_of_support_subset f hsupp]
  refine Finset.sum_image fun a _ b _ hab => Fin.ext ?_
  have := congrArg PNat.val hab
  simp only [succPNat_val] at this
  omega

/-- Helper: `FOFormula.eval` of `∃ y. φ` on a consistent `db` when `φ` is well-typed with `τ`. -/
public theorem eval_ex_eq_sum_fin_of_wellTyped {K : Type*} [CommSemiring K]
    {Sch : MatSchema M S} {Voc : Vocab arity C} {enc : SchemaEncoding Sch Voc}
    {φ : FOFormula arity C} {τ : Var → SizeSym S} (hwt : WellTypedFormula enc φ τ)
    (hsafe : φ.IsSafe) {db : Database K Voc} (hcons : enc.IsConsistent db)
    {y : Var} (hy : y ∈ φ.freeVars) (ν : Var → ℕ+) :
    (FOFormula.ex y φ).eval db ν =
      ∑ k : Fin ((enc.toMatInstance db).dim (τ y) (hwt.type_mem hy)),
        φ.eval db (Function.update ν y (succPNat k.val)) := by
  simp only [
    FOFormula.eval_ex, hy, ↓reduceIte]
  refine finsum_pnat_eq_sum_fin _ _ fun d hgt => ?_
  refine hwt.eval_eq_zero_of_gt_type hsafe hcons hy ?_
  simpa [Function.update_self, MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal,
    SchemaEncoding.toMatInstance_dim, SchemaEncoding.toMatInstance_matVal] using hgt

/-- Helper: `MatInstance.entry` of `enc.toMatInstance db` equals `db.relVal` on consistent `db`. -/
public theorem toMatInstance_entry_eq_relVal {K : Type*} [Zero K]
    {Sch : MatSchema M S} {Voc : Vocab arity C} (enc : SchemaEncoding Sch Voc)
    {db : Database K Voc} (hcons : enc.IsConsistent db)
    {r : R} (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) :
    let p := enc.tupleToCoords r t
    (enc.toMatInstance db).entry (enc.matOf r) (enc.matOf_mem hr) p.1 p.2 = db.relVal r hr t := by
  dsimp only
  have h1 : (enc.toDatabase (enc.toMatInstance db)).relVal r hr t = db.relVal r hr t := by
    rw [enc.toDatabase_toMatInstance hcons]
  rw [← h1, enc.toDatabase_relVal_apply]

/-- Helper: `MatInstance.entry` at `(i, j)` for `enc.toMatInstance db` when `r = enc.relOf A`. -/
public theorem toMatInstance_entry_relOf {K : Type*} [Zero K]
    {Sch : MatSchema M S} {Voc : Vocab arity C} (enc : SchemaEncoding Sch Voc)
    {db : Database K Voc} (hcons : enc.IsConsistent db)
    {r : R} (hr : r ∈ Voc.rels) (i j : ℕ+) :
    (enc.toMatInstance db).entry (enc.matOf r) (enc.matOf_mem hr) i j =
      if (Sch.typeOf (enc.matOf r)).1 = .one ∧ i ≠ 1 then 0
      else if (Sch.typeOf (enc.matOf r)).2 = .one ∧ j ≠ 1 then 0
      else db.relVal r hr (enc.coordsToTuple r i j) := by
  have hA : enc.matOf r ∈ Sch.mats := enc.matOf_mem hr
  have hm1 : (Sch.typeOf (enc.matOf r)).1 = .one →
      (enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).1 (Sch.type_mem _ hA).1 = 1 :=
    fun h => by
      have : (enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).1 (Sch.type_mem _ hA).1 =
          (enc.toMatInstance db).dim .one Sch.one_mem := by congr 1
      rw [this]; exact (enc.toMatInstance db).sizeVal_one
  have hn1 : (Sch.typeOf (enc.matOf r)).2 = .one →
      (enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).2 (Sch.type_mem _ hA).2 = 1 :=
    fun h => by
      have : (enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).2 (Sch.type_mem _ hA).2 =
          (enc.toMatInstance db).dim .one Sch.one_mem := by congr 1
      rw [this]; exact (enc.toMatInstance db).sizeVal_one
  by_cases hc1 : (Sch.typeOf (enc.matOf r)).1 = .one ∧ i ≠ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)]
    have hi_gt : ¬ i.val - 1 <
        ((enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).1 (Sch.type_mem _ hA).1 : ℕ) := by
      rw [hm1 hc1.1]
      have : i.val ≠ 1 := fun h => hc1.2 (PNat.eq h)
      have := i.pos; change ¬ i.val - 1 < 1; omega
    rw [MatInstance.entry_eq]; split_ifs with hi _
    · exact absurd hi hi_gt
    · rfl
    · rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1)]
    by_cases hc2 : (Sch.typeOf (enc.matOf r)).2 = .one ∧ j ≠ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
      have hj_gt : ¬ j.val - 1 <
          ((enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).2 (Sch.type_mem _ hA).2 : ℕ) := by
        rw [hn1 hc2.1]
        have : j.val ≠ 1 := fun h => hc2.2 (PNat.eq h)
        have := j.pos; change ¬ j.val - 1 < 1; omega
      rw [MatInstance.entry_eq]
      split_ifs <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
      rw [MatInstance.entry_eq]
      split_ifs with hi hj
      · simp only [SchemaEncoding.toMatInstance_sizeVal,
        SchemaEncoding.toMatInstance_matVal, succPNat_pred]
        have hrm : enc.relOf (enc.matOf r) = r := enc.relOf_matOf hr
        generalize hmem : enc.relOf_mem hA = hr'
        clear hmem
        revert hr'; rw [hrm]; intro _; rfl
      · symm
        by_contra hne
        have hbd := hcons r hr (enc.coordsToTuple r i j) hne
        have htc : (enc.tupleToCoords r (enc.coordsToTuple r i j)).2 = j := by
          have har := enc.arity_le_two hr
          by_cases h0 : arity r = 0
          · have hsc := enc.nullary_isScalar hr h0
            have hj1 : j = 1 := by by_contra hjne; exact hc2 ⟨congrArg Prod.snd hsc, hjne⟩
            simp [SchemaEncoding.tupleToCoords_eq, h0, hj1]
          · by_cases h1 : arity r = 1
            · have hvec := enc.unary_isVector hr h1
              simp only [SchemaEncoding.tupleToCoords_eq, SchemaEncoding.coordsToTuple_eq, h1]
              by_cases hs2 : (Sch.typeOf (enc.matOf r)).2 = .one
              · have hj1 : j = 1 := by by_contra hjne; exact hc2 ⟨hs2, hjne⟩
                simp [hs2, hj1]
              · simp [hs2]
            · have h2 : arity r = 2 := by omega
              simp [SchemaEncoding.tupleToCoords_eq, SchemaEncoding.coordsToTuple_eq, h2]
        rw [htc] at hbd
        have hjle : j.val ≤
            ((enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).2 (Sch.type_mem _ hA).2).val :=
          hbd.2
        have := j.pos; omega
      · symm
        by_contra hne
        have hbd := hcons r hr (enc.coordsToTuple r i j) hne
        have htc : (enc.tupleToCoords r (enc.coordsToTuple r i j)).1 = i := by
          have har := enc.arity_le_two hr
          by_cases h0 : arity r = 0
          · have hsc := enc.nullary_isScalar hr h0
            have hi1 : i = 1 := by by_contra hine; exact hc1 ⟨congrArg Prod.fst hsc, hine⟩
            simp [SchemaEncoding.tupleToCoords_eq, h0, hi1]
          · by_cases h1 : arity r = 1
            · have hvec := enc.unary_isVector hr h1
              simp only [SchemaEncoding.tupleToCoords_eq, SchemaEncoding.coordsToTuple_eq, h1]
              by_cases hs2 : (Sch.typeOf (enc.matOf r)).2 = .one
              · simp [hs2]
              · have hs1 : (Sch.typeOf (enc.matOf r)).1 = .one := hvec.resolve_right hs2
                have hi1 : i = 1 := by by_contra hine; exact hc1 ⟨hs1, hine⟩
                simp [hs2, hi1]
            · have h2 : arity r = 2 := by omega
              simp [SchemaEncoding.tupleToCoords_eq, SchemaEncoding.coordsToTuple_eq, h2]
        rw [htc] at hbd
        have hile : i.val ≤
            ((enc.toMatInstance db).dim (Sch.typeOf (enc.matOf r)).1 (Sch.type_mem _ hA).1).val :=
          hbd.1
        have := i.pos; omega

omit [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C] in
/-- Helper: `FOFormula.IsSafe` holds automatically for every conjunctive formula. -/
public theorem FOFormula.isSafe_of_isConj {φ : FOFormula arity C} (h : φ.IsConj) : φ.IsSafe := by
  induction φ with
  | rel _ _ => trivial
  | le _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ => exact False.elim h
  | ex _ _ ih => exact ih h

end MatlangQueryDefs

section FO2ToFcLang

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- **Definition (`def:expression-simulates-formula`)**: A `MATLANG` expression `e` simulates a
well-typed `FO^∧_2` formula `φ` (under `τ : Var → SizeSym S`) w.r.t. `enc` using canonical
variable ordering `<` on `Var = ℕ` if `e` has the canonical output type `(1, 1)`, `(τ x, 1)`, or
`(τ x, τ y)` (`x < y`) matching `φ.freeVars`, and on every `enc`-consistent database `db` over any
`CommSemiring K`, `e` evaluates on `enc.toMatInstance db` entrywise to `⟦φ⟧_db`. -/
@[expose] public def ExprSimulatesFormula (enc : SchemaEncoding Sch Voc)
    (φ : FOFormula arity C) (τ : Var → SizeSym S) (e : MatlangExpr M S) : Prop :=
  (φ.freeVars = ∅ →
    e.HasType Sch (.one, .one) ∧
    ∀ (K : Type) [CommSemiring K] (db : Database K Voc), enc.IsConsistent db →
      ∀ (ν : Var → ℕ+) (i j : ℕ+),
        e.evalEntry (enc.toMatInstance db) i j =
          if i = 1 ∧ j = 1 then φ.eval db ν else 0) ∧
  (∀ x : Var, φ.freeVars = {x} →
    e.HasType Sch (τ x, .one) ∧
    ∀ (K : Type) [CommSemiring K] (db : Database K Voc), enc.IsConsistent db →
      ∀ (i j : ℕ+),
        e.evalEntry (enc.toMatInstance db) i j =
          if j = 1 then φ.eval db (fun _ => i) else 0) ∧
  (∀ x y : Var, x < y → φ.freeVars = {x, y} →
    e.HasType Sch (τ x, τ y) ∧
    ∀ (K : Type) [CommSemiring K] (db : Database K Voc), enc.IsConsistent db →
      ∀ (i j : ℕ+),
        e.evalEntry (enc.toMatInstance db) i j =
          φ.eval db (Function.update (fun _ => j) x i))

/-- Helper: two ordered pairs `{a, b} = {x, y}` with `a < b` and `x < y` are equal componentwise. -/
private theorem pair_eq_ordered {a b x y : Var} (hab : a < b) (hxy : x < y)
    (h : ({a, b} : Finset Var) = {x, y}) : x = a ∧ y = b := by
  have hx_mem : x ∈ ({a, b} : Finset Var) := h ▸ Finset.mem_insert_self x {y}
  have hy_mem : y ∈ ({a, b} : Finset Var) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  rcases Finset.mem_insert.mp hx_mem with rfl | hxb
  · rcases Finset.mem_insert.mp hy_mem with h1 | h2
    · exact absurd h1 (ne_of_gt hxy)
    · exact ⟨rfl, Finset.mem_singleton.mp h2⟩
  · have hxb' := Finset.mem_singleton.mp hxb; subst hxb'
    rcases Finset.mem_insert.mp hy_mem with hy | h2
    · exact absurd (lt_trans hab (hy ▸ hxy)) (lt_irrefl a)
    · exact absurd (Finset.mem_singleton.mp h2) (ne_of_gt hxy)

/-- Helper: any set `s : Finset Var` with `s.card ≤ 2` is empty, a singleton `{x}`, or a canonical
pair `{x, y}` with `x < y`. -/
private theorem finset_card_le_two_cases (s : Finset Var) (hs : s.card ≤ 2) :
    s = ∅ ∨ (∃ x : Var, s = {x}) ∨ (∃ x y : Var, x < y ∧ s = {x, y}) := by
  rcases Nat.le_iff_lt_or_eq.mp hs with hlt | h2
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0))
    · rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
      exact Or.inr (Or.inl ⟨x, hx⟩)
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, h⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Or.inr (Or.inr ⟨a, b, hlt, h⟩)
    · exact Or.inr (Or.inr ⟨b, a, hgt, h.trans (Finset.pair_comm a b)⟩)

/-- Helper: `e₂ · (1^α)^T` expands a column vector `e₂ : (β, 1)` across columns `α`. -/
public theorem evalEntry_mul_ones_trans_col {K : Type*} [CommSemiring K]
    {e₂ : MatlangExpr M S} {α β : SizeSym S} (ht₂ : e₂.HasType Sch (β, .one))
    (hα : α ∈ Sch.sizes) (I : MatInstance K Sch) (i j : ℕ+) :
    MatlangExpr.evalEntry I (.mul e₂ (.trans (.ones α))) i j =
      if j ≤ I.dim α hα then e₂.evalEntry I i 1 else 0 := by
  rw [MatlangExpr.evalEntry_mul I ht₂ (.trans (.ones hα))]
  have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by simp [MatInstance.dim_eq, I.sizeVal_one]
  rw [sum_fin_congr h1 (fun k => e₂.evalEntry I i (succPNat k) *
      MatlangExpr.evalEntry I (.trans (.ones α)) (succPNat k) j), Fin.sum_univ_one]
  simp only [Fin.val_zero, succPNat_zero, MatlangExpr.evalEntry_trans,
    MatlangExpr.evalEntry_ones I hα, and_true]
  split_ifs <;> simp

/-- Helper: `(e₂ · (1^α)^T)^T` expands a column vector `e₂ : (β, 1)` across rows `α`. -/
public theorem evalEntry_trans_mul_ones_trans_col {K : Type*} [CommSemiring K]
    {e₂ : MatlangExpr M S} {α β : SizeSym S} (ht₂ : e₂.HasType Sch (β, .one))
    (hα : α ∈ Sch.sizes) (I : MatInstance K Sch) (i j : ℕ+) :
    MatlangExpr.evalEntry I (.trans (.mul e₂ (.trans (.ones α)))) i j =
      if i ≤ I.dim α hα then e₂.evalEntry I j 1 else 0 := by
  rw [MatlangExpr.evalEntry_trans, evalEntry_mul_ones_trans_col ht₂ hα]

/-- Helper: if `ExprSimulatesFormula enc φ τ e`, and `τ'` agrees with `τ` on `φ.freeVars`, then
`ExprSimulatesFormula enc φ τ' e`. -/
private theorem exprSimulatesFormula_congr_type {enc : SchemaEncoding Sch Voc}
    {φ : FOFormula arity C} {τ τ' : Var → SizeSym S} {e : MatlangExpr M S}
    (h : ExprSimulatesFormula enc φ τ e) (hτ : ∀ x ∈ φ.freeVars, τ x = τ' x) :
    ExprSimulatesFormula enc φ τ' e := by
  refine ⟨h.1, fun x hx => ?_, fun x y hxy hxyf => ?_⟩
  · have htx : τ x = τ' x := hτ x (hx ▸ Finset.mem_singleton_self x)
    rw [← htx]; exact h.2.1 x hx
  · have htx : τ x = τ' x := hτ x (hxyf ▸ Finset.mem_insert_self x {y})
    have hty : τ y = τ' y := hτ y (hxyf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [← htx, ← hty]; exact h.2.2 x y hxy hxyf

/-- Helper: conjunction case of `prop_fotwo_to_fc_lang` given simulating simplified `fc-MATLANG`
expressions `e₁, e₂` for `φ₁, φ₂` with `|(φ₁ ∧ φ₂).freeVars| ≤ 2`. -/
private theorem prop_fotwo_to_fc_lang_and {enc : SchemaEncoding Sch Voc}
    {φ₁ φ₂ : FOFormula arity C} {τ : Var → SizeSym S} {e₁ e₂ : MatlangExpr M S}
    (hwt₁ : WellTypedFormula enc φ₁ τ) (hwt₂ : WellTypedFormula enc φ₂ τ)
    (hsafe₁ : φ₁.IsSafe) (hsafe₂ : φ₂.IsSafe)
    (hs₁ : e₁.IsSimpFc Sch) (hs₂ : e₂.IsSimpFc Sch)
    (hsim₁ : ExprSimulatesFormula enc φ₁ τ e₁) (hsim₂ : ExprSimulatesFormula enc φ₂ τ e₂)
    (hcard : (φ₁.freeVars ∪ φ₂.freeVars).card ≤ 2) :
    ∃ e : MatlangExpr M S, e.IsSimpFc Sch ∧ ExprSimulatesFormula enc (.and φ₁ φ₂) τ e := by
  have hc₁ : φ₁.freeVars.card ≤ 2 := (Finset.card_le_card Finset.subset_union_left).trans hcard
  have hc₂ : φ₂.freeVars.card ≤ 2 := (Finset.card_le_card Finset.subset_union_right).trans hcard
  -- Case 1: equal free variable sets → Hadamard product!
  by_cases hsame : φ₁.freeVars = φ₂.freeVars
  · refine ⟨.hadamard e₁ e₂, .hadamard hs₁ hs₂, ?_, ?_, ?_⟩
    · intro h0
      have h1 : φ₁.freeVars = ∅ := by
        rw [FOFormula.freeVars_and, ← hsame, Finset.union_idempotent] at h0; exact h0
      have h2 : φ₂.freeVars = ∅ := hsame.symm.trans h1
      rcases hsim₁.1 h1 with ⟨ht₁, hev₁⟩
      rcases hsim₂.1 h2 with ⟨ht₂, hev₂⟩
      refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons ν i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons ν i j, hev₂ K db hcons ν i j,
        FOFormula.eval_and]
      split_ifs <;> simp
    · intro x hx
      have h1 : φ₁.freeVars = {x} := by
        rw [FOFormula.freeVars_and, ← hsame, Finset.union_idempotent] at hx; exact hx
      have h2 : φ₂.freeVars = {x} := hsame.symm.trans h1
      rcases hsim₁.2.1 x h1 with ⟨ht₁, hev₁⟩
      rcases hsim₂.2.1 x h2 with ⟨ht₂, hev₂⟩
      refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons i j, hev₂ K db hcons i j,
        FOFormula.eval_and]
      split_ifs <;> simp
    · intro x y hxy hxyf
      have h1 : φ₁.freeVars = {x, y} := by
        rw [FOFormula.freeVars_and, ← hsame, Finset.union_idempotent] at hxyf; exact hxyf
      have h2 : φ₂.freeVars = {x, y} := hsame.symm.trans h1
      rcases hsim₁.2.2 x y hxy h1 with ⟨ht₁, hev₁⟩
      rcases hsim₂.2.2 x y hxy h2 with ⟨ht₂, hev₂⟩
      refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons i j, hev₂ K db hcons i j,
        FOFormula.eval_and]
  -- Case 2: φ₁ has no free variables → scalar multiply `e₁ × e₂`.
  rcases finset_card_le_two_cases φ₁.freeVars hc₁ with h1e | ⟨a, h1a⟩ | ⟨a, b, hab, h1ab⟩
  · rcases hsim₁.1 h1e with ⟨ht₁, hev₁⟩
    refine ⟨.smul e₁ e₂, .smul hs₁ hs₂, ?_, ?_, ?_⟩
    · intro h0
      have h2 : φ₂.freeVars = ∅ := by simpa [h1e] using h0
      rcases hsim₂.1 h2 with ⟨ht₂, hev₂⟩
      refine ⟨.smul ht₁ ht₂, fun K _ db hcons ν i j => ?_⟩
      rw [MatlangExpr.evalEntry_smul, hev₁ K db hcons ν 1 1, hev₂ K db hcons ν i j,
        FOFormula.eval_and]
      simp only [and_self, ↓reduceIte]; split_ifs <;> simp
    · intro x hx
      have h2 : φ₂.freeVars = {x} := by simpa [h1e] using hx
      rcases hsim₂.2.1 x h2 with ⟨ht₂, hev₂⟩
      refine ⟨.smul ht₁ ht₂, fun K _ db hcons i j => ?_⟩
      rw [MatlangExpr.evalEntry_smul, hev₁ K db hcons (fun _ => i) 1 1, hev₂ K db hcons i j,
        FOFormula.eval_and]
      simp only [and_self, ↓reduceIte]; split_ifs <;> simp
    · intro x y hxy hxyf
      have h2 : φ₂.freeVars = {x, y} := by simpa [h1e] using hxyf
      rcases hsim₂.2.2 x y hxy h2 with ⟨ht₂, hev₂⟩
      refine ⟨.smul ht₁ ht₂, fun K _ db hcons i j => ?_⟩
      rw [MatlangExpr.evalEntry_smul, hev₁ K db hcons (Function.update (fun _ => j) x i) 1 1,
        hev₂ K db hcons i j, FOFormula.eval_and]
      simp
  -- φ₁.freeVars = {a}
  · rcases finset_card_le_two_cases φ₂.freeVars hc₂ with h2e | ⟨c, h2c⟩ | ⟨c, d, hcd, h2cd⟩
    · -- φ₂.freeVars = ∅ → `e₂ × e₁`
      rcases hsim₁.2.1 a h1a with ⟨ht₁, hev₁⟩
      rcases hsim₂.1 h2e with ⟨ht₂, hev₂⟩
      refine ⟨.smul e₂ e₁, .smul hs₂ hs₁, ?_, ?_, ?_⟩
      · intro h0; exfalso
        change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
        have : a ∈ (∅ : Finset Var) :=
          h0 ▸ Finset.mem_union_left _ (h1a ▸ Finset.mem_singleton_self a)
        exact Finset.notMem_empty a this
      · intro x hx
        have hxa : x = a := by
          have : ({a} : Finset Var) = {x} := by simpa [h1a, h2e] using hx
          exact (Finset.singleton_injective this).symm
        subst hxa
        refine ⟨.smul ht₂ ht₁, fun K _ db hcons i j => ?_⟩
        rw [MatlangExpr.evalEntry_smul, hev₂ K db hcons (fun _ => i) 1 1, hev₁ K db hcons i j,
          FOFormula.eval_and]
        simp only [and_self, ↓reduceIte]; split_ifs <;> simp [mul_comm]
      · intro x y hxy hxyf; exfalso
        have : ({a} : Finset Var).card = ({x, y} : Finset Var).card := by
          rw [← hxyf, FOFormula.freeVars_and, h1a, h2e, Finset.union_empty]
        rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hxy)] at this; omega
    · -- φ₁ = {a}, φ₂ = {c} with a ≠ c (since hsame is false)
      have hac : a ≠ c := fun h => hsame (by rw [h1a, h2c, h])
      rcases hsim₁.2.1 a h1a with ⟨ht₁, hev₁⟩
      rcases hsim₂.2.1 c h2c with ⟨ht₂, hev₂⟩
      have hτa : τ a ∈ Sch.sizes := hwt₁.type_mem (h1a ▸ Finset.mem_singleton_self a)
      have hτc : τ c ∈ Sch.sizes := hwt₂.type_mem (h2c ▸ Finset.mem_singleton_self c)
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · -- a < c: `(e₁ · (1^{τ c})^T) ⊙ (e₂ · (1^{τ a})^T)^T`
        let e : MatlangExpr M S :=
          .hadamard (.mul e₁ (.trans (.ones (τ c)))) (.trans (.mul e₂ (.trans (.ones (τ a)))))
        refine ⟨e, .hadamard (.mul_ones_trans hs₁ hτc) (.trans (.mul_ones_trans hs₂ hτa)),
          ?_, ?_, ?_⟩
        · intro h0; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
          have : a ∈ (∅ : Finset Var) :=
            h0 ▸ Finset.mem_union_left _ (h1a ▸ Finset.mem_singleton_self a)
          exact Finset.notMem_empty a this
        · intro x hx; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = {x} at hx
          have : ({a, c} : Finset Var).card = ({x} : Finset Var).card := by
            have hu : ({a} : Finset Var) ∪ {c} = {a, c} := by ext w; simp
            rw [← hu, ← h1a, ← h2c, hx]
          rw [Finset.card_pair hac, Finset.card_singleton] at this; omega
        · intro x y hxy hxyf
          change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hxyf
          have hpair : ({a, c} : Finset Var) = {x, y} := by
            have hu : ({a} : Finset Var) ∪ {c} = {a, c} := by ext w; simp
            rw [← hu, ← h1a, ← h2c, hxyf]
          rcases pair_eq_ordered hlt hxy hpair with ⟨rfl, rfl⟩
          refine ⟨.hadamard (.mul ht₁ (.trans (.ones hτc)))
            (.trans (.mul ht₂ (.trans (.ones hτa)))), fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_hadamard,
            evalEntry_mul_ones_trans_col ht₁ hτc, evalEntry_trans_mul_ones_trans_col ht₂ hτa,
            hev₁ K db hcons i 1, hev₂ K db hcons j 1, FOFormula.eval_and]
          simp only [↓reduceIte]
          have h1eq : φ₁.eval db (fun _ => i) = φ₁.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h1a, Finset.mem_singleton] at hw; subst hw; simp
          have h2eq : φ₂.eval db (fun _ => j) = φ₂.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h2c, Finset.mem_singleton] at hw; subst hw
              simp [Function.update_of_ne (ne_of_gt hlt)]
          rw [h1eq, h2eq]
          by_cases hi : i ≤ (enc.toMatInstance db).dim (τ x) hτa
          · by_cases hj : j ≤ (enc.toMatInstance db).dim (τ y) hτc
            · simp [hi, hj]
            · push Not at hj
              have hz := hwt₂.eval_eq_zero_of_gt_type hsafe₂ hcons
                (h2c ▸ Finset.mem_singleton_self y) (ν := Function.update (fun _ => j) x i)
                (by simpa [Function.update_of_ne (ne_of_gt hlt), MatInstance.dim_eq,
                  SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                    SchemaEncoding.toMatInstance_matVal] using hj)
              simp [not_le_of_gt hj, hz]
          · push Not at hi
            have hz := hwt₁.eval_eq_zero_of_gt_type hsafe₁ hcons
              (h1a ▸ Finset.mem_singleton_self x) (ν := Function.update (fun _ => j) x i)
              (by simpa [Function.update_self, MatInstance.dim_eq,
                SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                  SchemaEncoding.toMatInstance_matVal] using hi)
            simp [not_le_of_gt hi, hz]
      · -- c < a: `(e₂ · (1^{τ a})^T) ⊙ (e₁ · (1^{τ c})^T)^T`
        let e : MatlangExpr M S :=
          .hadamard (.mul e₂ (.trans (.ones (τ a)))) (.trans (.mul e₁ (.trans (.ones (τ c)))))
        refine ⟨e, .hadamard (.mul_ones_trans hs₂ hτa) (.trans (.mul_ones_trans hs₁ hτc)),
          ?_, ?_, ?_⟩
        · intro h0; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
          have : a ∈ (∅ : Finset Var) :=
            h0 ▸ Finset.mem_union_left _ (h1a ▸ Finset.mem_singleton_self a)
          exact Finset.notMem_empty a this
        · intro x hx; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = {x} at hx
          have : ({c, a} : Finset Var).card = ({x} : Finset Var).card := by
            have hu : ({a} : Finset Var) ∪ {c} = {c, a} := by ext w; simp [or_comm]
            rw [← hu, ← h1a, ← h2c, hx]
          rw [Finset.card_pair hac.symm, Finset.card_singleton] at this; omega
        · intro x y hxy hxyf
          change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hxyf
          have hpair : ({c, a} : Finset Var) = {x, y} := by
            have hu : ({a} : Finset Var) ∪ {c} = {c, a} := by ext w; simp [or_comm]
            rw [← hu, ← h1a, ← h2c, hxyf]
          rcases pair_eq_ordered hgt hxy hpair with ⟨rfl, rfl⟩
          refine ⟨.hadamard (.mul ht₂ (.trans (.ones hτa)))
            (.trans (.mul ht₁ (.trans (.ones hτc)))), fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_hadamard,
            evalEntry_mul_ones_trans_col ht₂ hτa, evalEntry_trans_mul_ones_trans_col ht₁ hτc,
            hev₂ K db hcons i 1, hev₁ K db hcons j 1, FOFormula.eval_and]
          simp only [↓reduceIte]
          have h1eq : φ₁.eval db (fun _ => j) = φ₁.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h1a, Finset.mem_singleton] at hw; subst hw
              simp [Function.update_of_ne (ne_of_gt hgt)]
          have h2eq : φ₂.eval db (fun _ => i) = φ₂.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h2c, Finset.mem_singleton] at hw; subst hw; simp
          rw [h1eq, h2eq]
          by_cases hi : i ≤ (enc.toMatInstance db).dim (τ x) hτc
          · by_cases hj : j ≤ (enc.toMatInstance db).dim (τ y) hτa
            · simp [hi, hj, mul_comm]
            · push Not at hj
              have hz := hwt₁.eval_eq_zero_of_gt_type hsafe₁ hcons
                (h1a ▸ Finset.mem_singleton_self y) (ν := Function.update (fun _ => j) x i)
                (by simpa [Function.update_of_ne (ne_of_gt hgt), MatInstance.dim_eq,
                  SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                    SchemaEncoding.toMatInstance_matVal] using hj)
              simp [not_le_of_gt hj, hz]
          · push Not at hi
            have hz := hwt₂.eval_eq_zero_of_gt_type hsafe₂ hcons
              (h2c ▸ Finset.mem_singleton_self x) (ν := Function.update (fun _ => j) x i)
              (by simpa [Function.update_self, MatInstance.dim_eq,
                SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                  SchemaEncoding.toMatInstance_matVal] using hi)
            simp [not_le_of_gt hi, hz]
    · -- φ₁ = {a}, φ₂ = {c, d} with c < d; since |union| ≤ 2, a ∈ {c, d}.
      have ha_mem : a ∈ ({c, d} : Finset Var) := by
        have hsub : ({c, d} : Finset Var) ⊆ φ₁.freeVars ∪ φ₂.freeVars :=
          h2cd ▸ Finset.subset_union_right
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair (ne_of_lt hcd)]; exact hcard)
        exact heq ▸ Finset.mem_union_left _ (h1a ▸ Finset.mem_singleton_self a)
      rcases hsim₁.2.1 a h1a with ⟨ht₁, hev₁⟩
      rcases hsim₂.2.2 c d hcd h2cd with ⟨ht₂, hev₂⟩
      have hτc : τ c ∈ Sch.sizes := hwt₂.type_mem (h2cd ▸ Finset.mem_insert_self c {d})
      have hτd : τ d ∈ Sch.sizes :=
        hwt₂.type_mem (h2cd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
      have hunion : φ₁.freeVars ∪ φ₂.freeVars = {c, d} := by
        rw [h1a, h2cd]; exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr ha_mem)
      rcases Finset.mem_insert.mp ha_mem with rfl | had
      · -- a = c: `(e₁ · (1^{τ d})^T) ⊙ e₂`
        refine ⟨.hadamard (.mul e₁ (.trans (.ones (τ d)))) e₂,
          .hadamard (.mul_ones_trans hs₁ hτd) hs₂, ?_, ?_, ?_⟩
        · intro h0; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
          have : a ∈ (∅ : Finset Var) := h0 ▸ hunion.symm ▸ Finset.mem_insert_self a {d}
          exact Finset.notMem_empty a this
        · intro x hx; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = {x} at hx
          have : ({a, d} : Finset Var).card = ({x} : Finset Var).card := by rw [← hunion, hx]
          rw [Finset.card_pair (ne_of_lt hcd), Finset.card_singleton] at this; omega
        · intro x y hxy hxyf
          change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hxyf
          have hpair : ({a, d} : Finset Var) = {x, y} := by rw [← hunion, hxyf]
          rcases pair_eq_ordered hcd hxy hpair with ⟨rfl, rfl⟩
          refine ⟨.hadamard (.mul ht₁ (.trans (.ones hτd))) ht₂, fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col ht₁ hτd,
            hev₁ K db hcons i 1, hev₂ K db hcons i j, FOFormula.eval_and]
          simp only [↓reduceIte]
          have h1eq : φ₁.eval db (fun _ => i) = φ₁.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h1a, Finset.mem_singleton] at hw; subst hw; simp
          rw [h1eq]
          by_cases hj : j ≤ (enc.toMatInstance db).dim (τ y) hτd
          · simp [hj]
          · push Not at hj
            have hz := hwt₂.eval_eq_zero_of_gt_type hsafe₂ hcons
              (h2cd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
              (ν := Function.update (fun _ => j) x i)
              (by simpa [Function.update_of_ne (ne_of_gt hcd), MatInstance.dim_eq,
                SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                  SchemaEncoding.toMatInstance_matVal] using hj)
            simp [not_le_of_gt hj, hz]
      · have had' := Finset.mem_singleton.mp had; subst had'
        -- a = d: `(e₁ · (1^{τ c})^T)^T ⊙ e₂`
        refine ⟨.hadamard (.trans (.mul e₁ (.trans (.ones (τ c))))) e₂,
          .hadamard (.trans (.mul_ones_trans hs₁ hτc)) hs₂, ?_, ?_, ?_⟩
        · intro h0; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
          have : c ∈ (∅ : Finset Var) := h0 ▸ hunion.symm ▸ Finset.mem_insert_self c {a}
          exact Finset.notMem_empty c this
        · intro x hx; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = {x} at hx
          have : ({c, a} : Finset Var).card = ({x} : Finset Var).card := by rw [← hunion, hx]
          rw [Finset.card_pair (ne_of_lt hcd), Finset.card_singleton] at this; omega
        · intro x y hxy hxyf
          change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hxyf
          have hpair : ({c, a} : Finset Var) = {x, y} := by rw [← hunion, hxyf]
          rcases pair_eq_ordered hcd hxy hpair with ⟨rfl, rfl⟩
          refine ⟨.hadamard (.trans (.mul ht₁ (.trans (.ones hτc)))) ht₂,
            fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_hadamard, evalEntry_trans_mul_ones_trans_col ht₁ hτc,
            hev₁ K db hcons j 1, hev₂ K db hcons i j, FOFormula.eval_and]
          simp only [↓reduceIte]
          have h1eq : φ₁.eval db (fun _ => j) = φ₁.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h1a, Finset.mem_singleton] at hw; subst hw
              simp [Function.update_of_ne (ne_of_gt hcd)]
          rw [h1eq]
          by_cases hi : i ≤ (enc.toMatInstance db).dim (τ x) hτc
          · simp [hi]
          · push Not at hi
            have hz := hwt₂.eval_eq_zero_of_gt_type hsafe₂ hcons
              (h2cd ▸ Finset.mem_insert_self x {y})
              (ν := Function.update (fun _ => j) x i)
              (by simpa [Function.update_self, MatInstance.dim_eq,
                SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                  SchemaEncoding.toMatInstance_matVal] using hi)
            simp [not_le_of_gt hi, hz]
  -- φ₁.freeVars = {a, b} with a < b
  · rcases hsim₁.2.2 a b hab h1ab with ⟨ht₁, hev₁⟩
    have hτa : τ a ∈ Sch.sizes := hwt₁.type_mem (h1ab ▸ Finset.mem_insert_self a {b})
    have hτb : τ b ∈ Sch.sizes :=
      hwt₁.type_mem (h1ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hunion : φ₁.freeVars ∪ φ₂.freeVars = {a, b} := by
      have hsub : ({a, b} : Finset Var) ⊆ φ₁.freeVars ∪ φ₂.freeVars :=
        h1ab ▸ Finset.subset_union_left
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (ne_of_lt hab)]; exact hcard)).symm
    rcases finset_card_le_two_cases φ₂.freeVars hc₂ with h2e | ⟨c, h2c⟩ | ⟨c, d, hcd, h2cd⟩
    · -- φ₂ = ∅ → `e₂ × e₁`
      rcases hsim₂.1 h2e with ⟨ht₂, hev₂⟩
      refine ⟨.smul e₂ e₁, .smul hs₂ hs₁, ?_, ?_, ?_⟩
      · intro h0; exfalso
        change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
        have : a ∈ (∅ : Finset Var) := h0 ▸ hunion.symm ▸ Finset.mem_insert_self a {b}
        exact Finset.notMem_empty a this
      · intro x hx; exfalso
        change φ₁.freeVars ∪ φ₂.freeVars = {x} at hx
        have : ({a, b} : Finset Var).card = ({x} : Finset Var).card := by rw [← hunion, hx]
        rw [Finset.card_pair (ne_of_lt hab), Finset.card_singleton] at this; omega
      · intro x y hxy hxyf
        change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hxyf
        have hpair : ({a, b} : Finset Var) = {x, y} := by rw [← hunion, hxyf]
        rcases pair_eq_ordered hab hxy hpair with ⟨rfl, rfl⟩
        refine ⟨.smul ht₂ ht₁, fun K _ db hcons i j => ?_⟩
        rw [MatlangExpr.evalEntry_smul, hev₂ K db hcons (Function.update (fun _ => j) x i) 1 1,
          hev₁ K db hcons i j, FOFormula.eval_and]
        simp [mul_comm]
    · -- φ₂ = {c} with c ∈ {a, b}
      have hc_mem : c ∈ ({a, b} : Finset Var) :=
        hunion ▸ Finset.mem_union_right _ (h2c ▸ Finset.mem_singleton_self c)
      rcases hsim₂.2.1 c h2c with ⟨ht₂, hev₂⟩
      rcases Finset.mem_insert.mp hc_mem with rfl | hcb
      · -- c = a: `e₁ ⊙ (e₂ · (1^{τ b})^T)`
        refine ⟨.hadamard e₁ (.mul e₂ (.trans (.ones (τ b)))),
          .hadamard hs₁ (.mul_ones_trans hs₂ hτb), ?_, ?_, ?_⟩
        · intro h0; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
          have : c ∈ (∅ : Finset Var) := h0 ▸ hunion.symm ▸ Finset.mem_insert_self c {b}
          exact Finset.notMem_empty c this
        · intro x hx; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = {x} at hx
          have : ({c, b} : Finset Var).card = ({x} : Finset Var).card := by rw [← hunion, hx]
          rw [Finset.card_pair (ne_of_lt hab), Finset.card_singleton] at this; omega
        · intro x y hxy hxyf
          change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hxyf
          have hpair : ({c, b} : Finset Var) = {x, y} := by rw [← hunion, hxyf]
          rcases pair_eq_ordered hab hxy hpair with ⟨rfl, rfl⟩
          refine ⟨.hadamard ht₁ (.mul ht₂ (.trans (.ones hτb))), fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col ht₂ hτb,
            hev₁ K db hcons i j, hev₂ K db hcons i 1, FOFormula.eval_and]
          simp only [↓reduceIte]
          have h2eq : φ₂.eval db (fun _ => i) = φ₂.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h2c, Finset.mem_singleton] at hw; subst hw; simp
          rw [h2eq]
          by_cases hj : j ≤ (enc.toMatInstance db).dim (τ y) hτb
          · simp [hj]
          · push Not at hj
            have hz := hwt₁.eval_eq_zero_of_gt_type hsafe₁ hcons
              (h1ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
              (ν := Function.update (fun _ => j) x i)
              (by simpa [Function.update_of_ne (ne_of_gt hab), MatInstance.dim_eq,
                SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                  SchemaEncoding.toMatInstance_matVal] using hj)
            simp [not_le_of_gt hj, hz]
      · have hcb' := Finset.mem_singleton.mp hcb; subst hcb'
        -- c = b: `e₁ ⊙ (e₂ · (1^{τ a})^T)^T`
        refine ⟨.hadamard e₁ (.trans (.mul e₂ (.trans (.ones (τ a))))),
          .hadamard hs₁ (.trans (.mul_ones_trans hs₂ hτa)), ?_, ?_, ?_⟩
        · intro h0; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = ∅ at h0
          have : a ∈ (∅ : Finset Var) := h0 ▸ hunion.symm ▸ Finset.mem_insert_self a {c}
          exact Finset.notMem_empty a this
        · intro x hx; exfalso
          change φ₁.freeVars ∪ φ₂.freeVars = {x} at hx
          have : ({a, c} : Finset Var).card = ({x} : Finset Var).card := by rw [← hunion, hx]
          rw [Finset.card_pair (ne_of_lt hab), Finset.card_singleton] at this; omega
        · intro x y hxy hxyf
          change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hxyf
          have hpair : ({a, c} : Finset Var) = {x, y} := by rw [← hunion, hxyf]
          rcases pair_eq_ordered hab hxy hpair with ⟨rfl, rfl⟩
          refine ⟨.hadamard ht₁ (.trans (.mul ht₂ (.trans (.ones hτa)))),
            fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_hadamard, evalEntry_trans_mul_ones_trans_col ht₂ hτa,
            hev₁ K db hcons i j, hev₂ K db hcons j 1, FOFormula.eval_and]
          simp only [↓reduceIte]
          have h2eq : φ₂.eval db (fun _ => j) = φ₂.eval db (Function.update (fun _ => j) x i) :=
            FOFormula.eval_congr db fun w hw => by
              rw [h2c, Finset.mem_singleton] at hw; subst hw
              simp [Function.update_of_ne (ne_of_gt hab)]
          rw [h2eq]
          by_cases hi : i ≤ (enc.toMatInstance db).dim (τ x) hτa
          · simp [hi]
          · push Not at hi
            have hz := hwt₁.eval_eq_zero_of_gt_type hsafe₁ hcons
              (h1ab ▸ Finset.mem_insert_self x {y})
              (ν := Function.update (fun _ => j) x i)
              (by simpa [Function.update_self, MatInstance.dim_eq,
                SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                  SchemaEncoding.toMatInstance_matVal] using hi)
            simp [not_le_of_gt hi, hz]
    · -- φ₂ = {c, d} with c < d, so `{c, d} = {a, b}`, contradicting `hsame`!
      exfalso; apply hsame
      have hsub : ({c, d} : Finset Var) ⊆ φ₁.freeVars ∪ φ₂.freeVars :=
        h2cd ▸ Finset.subset_union_right
      have hcd_eq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (ne_of_lt hcd)]; exact hcard)
      rw [h1ab, h2cd, hcd_eq, hunion]

/-- **Proposition (`prop:fotwo-to-fc-lang`)**: Every well-typed `FO^∧_2` formula `φ` over `Voc`
is simulated w.r.t. `enc` by a (simplified) `fc-MATLANG` expression `e` over every
`CommSemiring K`. -/
public theorem prop_fotwo_to_fc_lang (enc : SchemaEncoding Sch Voc)
    {φ : FOFormula arity C} {τ : Var → SizeSym S}
    (hfo : φ.IsFO2) (hwt : WellTypedFormula enc φ τ) :
    ∃ e : MatlangExpr M S, e.IsSimpFc Sch ∧ ExprSimulatesFormula enc φ τ e := by
  induction φ generalizing τ with
  | rel r args =>
    cases hwt with
    | rel0 hr h0 _ _ hsc =>
      have hA : enc.matOf r ∈ Sch.mats := enc.matOf_mem hr
      have hfv : (FOFormula.rel (C := C) r args).freeVars = ∅ := by
        ext w; simp only [FOFormula.freeVars_rel,
          Finset.mem_image, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_exists]
        intro k; exact absurd k.isLt (by omega)
      refine ⟨.mat (enc.matOf r), .mat hA, ?_, ?_, ?_⟩
      · intro _
        refine ⟨hsc ▸ .mat hA, fun K _ db hcons ν i j => ?_⟩
        rw [MatlangExpr.evalEntry_mat _ hA, toMatInstance_entry_relOf enc hcons hr i j]
        have h1 : (Sch.typeOf (enc.matOf r)).1 = .one := congrArg Prod.fst hsc
        have h2 : (Sch.typeOf (enc.matOf r)).2 = .one := congrArg Prod.snd hsc
        simp only [FOFormula.eval_rel,
          hr, ↓reduceDIte, h1, h2, true_and]
        by_cases hi : i = 1 <;> by_cases hj : j = 1
        · simp only [hi, hj, ne_eq, not_true_eq_false, ↓reduceIte, and_self]
          congr 1; ext k; exact absurd k.isLt (by omega)
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      · intro x hx; exfalso; rw [hfv] at hx; exact Finset.singleton_ne_empty x hx.symm
      · intro x y _ hxy; exfalso; rw [hfv] at hxy
        exact Finset.insert_ne_empty x {y} hxy.symm
    | rel1 hr h1 _ α _ hty hτ =>
      have hA : enc.matOf r ∈ Sch.mats := enc.matOf_mem hr
      let x := args ⟨0, by omega⟩
      have hfv : (FOFormula.rel (C := C) r args).freeVars = {x} := by
        ext w; simp only [FOFormula.freeVars_rel,
          Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩
          have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
          rw [hk]
        · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
      by_cases hcol : (Sch.typeOf (enc.matOf r)).2 = .one
      · have htyEq : Sch.typeOf (enc.matOf r) = (τ x, .one) := by
          rw [hτ]
          rcases hty with hA' | hA'
          · exact hA'
          · rw [hA'] at hcol; simp only at hcol; rw [hA', hcol]
        refine ⟨.mat (enc.matOf r), .mat hA, ?_, ?_, ?_⟩
        · intro h0; exfalso; rw [hfv] at h0; exact Finset.singleton_ne_empty x h0
        · intro z hz
          have hzx : z = x := Finset.singleton_injective (hz.symm.trans hfv)
          subst hzx
          refine ⟨htyEq ▸ .mat hA, fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_mat _ hA, toMatInstance_entry_relOf enc hcons hr i j]
          simp only [FOFormula.eval_rel,
            hr, ↓reduceDIte]
          by_cases hj : j = 1
          · subst hj
            have hnot2 : ¬ ((Sch.typeOf (enc.matOf r)).2 = .one ∧ (1 : ℕ+) ≠ 1) := by simp
            by_cases hc1 : (Sch.typeOf (enc.matOf r)).1 = .one ∧ i ≠ 1
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
                ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              symm; by_contra hne
              have hbd := hcons r hr (fun _ => i) hne
              rw [enc.tupleToCoords_one h1] at hbd
              simp only [hcol, ↓reduceIte] at hbd
              have hle : i ≤ 1 := by
                have hcEq : db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
                    (enc.constOf_mem (Sch.type_mem _ hA).1) = 1 := by
                  have : db.constVal (enc.constOf (Sch.typeOf (enc.matOf r)).1)
                      (enc.constOf_mem (Sch.type_mem _ hA).1) = db.constVal .one Voc.one_mem := by
                    congr 1; rw [hc1.1, enc.constOf_one]
                  rw [this, db.constVal_one]
                exact hcEq ▸ hbd.1
              exact hc1.2 (le_antisymm hle one_le)
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
                ite_eq_right_of_eq_false _ _ (eq_false hnot2),
                ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              congr 1; ext k
              simp [SchemaEncoding.coordsToTuple_eq, h1, hcol]
          · simp [hcol, hj]
        · intro z w hzw hzwf; exfalso
          have : ({x} : Finset Var).card = ({z, w} : Finset Var).card := by rw [← hfv, hzwf]
          rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hzw)] at this; omega
      · have htyEq : Sch.typeOf (enc.matOf r) = (.one, τ x) := by
          rw [hτ]
          rcases hty with hA' | hA'
          · exact absurd (congrArg Prod.snd hA') hcol
          · exact hA'
        refine ⟨.trans (.mat (enc.matOf r)), .trans (.mat hA), ?_, ?_, ?_⟩
        · intro h0; exfalso; rw [hfv] at h0; exact Finset.singleton_ne_empty x h0
        · intro z hz
          have hzx : z = x := Finset.singleton_injective (hz.symm.trans hfv)
          subst hzx
          refine ⟨.trans (htyEq ▸ .mat hA), fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_trans, MatlangExpr.evalEntry_mat _ hA,
            toMatInstance_entry_relOf enc hcons hr j i]
          simp only [FOFormula.eval_rel,
            hr, ↓reduceDIte]
          have hrow : (Sch.typeOf (enc.matOf r)).1 = .one := congrArg Prod.fst htyEq
          by_cases hj : j = 1
          · subst hj
            simp only [hrow, hcol, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte]
            congr 1; ext k
            simp [SchemaEncoding.coordsToTuple_eq, h1, hcol]
          · simp [hrow, hj]
        · intro z w hzw hzwf; exfalso
          have : ({x} : Finset Var).card = ({z, w} : Finset Var).card := by rw [← hfv, hzwf]
          rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hzw)] at this; omega
    | rel2 hr h2 _ _ hτ0 hτ1 =>
      have hA : enc.matOf r ∈ Sch.mats := enc.matOf_mem hr
      set x₀ := args ⟨0, by omega⟩ with hx₀
      set x₁ := args ⟨1, by omega⟩ with hx₁
      have hfv_eq : (FOFormula.rel (C := C) r args).freeVars = {x₀, x₁} := by
        ext w; simp only [FOFormula.freeVars_rel,
          Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩
          have hk : k.val < 2 := h2 ▸ k.isLt
          by_cases hk0 : k.val = 0
          · left; exact congrArg args (Fin.ext hk0)
          · right; exact congrArg args (Fin.ext (by change k.val = 1; omega))
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
      by_cases hxeq : x₀ = x₁
      · -- Diagonal atom `R(x₀, x₀)`: `(I^{τ x₀} ⊙ A) · 1^{τ x₀}`
        have hfv : (FOFormula.rel (C := C) r args).freeVars = {x₀} := by rw [hfv_eq, ← hxeq]; simp
        have htyA : Sch.typeOf (enc.matOf r) = (τ x₀, τ x₀) := by
          ext
          · exact hτ0.symm
          · change (Sch.typeOf (enc.matOf r)).2 = τ x₀; rw [hxeq]; exact hτ1.symm
        have hτx : τ x₀ ∈ Sch.sizes := by
          have := (Sch.type_mem _ hA).1; rwa [htyA] at this
        let e : MatlangExpr M S :=
          .mul (.hadamard (.iden (τ x₀)) (.mat (enc.matOf r))) (.ones (τ x₀))
        refine ⟨e, .mul_ones (.hadamard (.iden hτx) (.mat hA)) hτx, ?_, ?_, ?_⟩
        · intro h0; exfalso; rw [hfv] at h0; exact Finset.singleton_ne_empty x₀ h0
        · intro z hz
          have hzx : z = x₀ := Finset.singleton_injective (hz.symm.trans hfv)
          subst hzx
          have hhad : MatlangExpr.HasType Sch (.hadamard (.iden (τ x₀)) (.mat (enc.matOf r)))
              (τ x₀, τ x₀) := .hadamard (.iden hτx) (htyA ▸ .mat hA)
          refine ⟨.mul hhad (.ones hτx), fun K _ db hcons i j => ?_⟩
          rw [MatlangExpr.evalEntry_mul _ hhad (.ones hτx)]
          simp only [FOFormula.eval_rel,
            hr, ↓reduceDIte]
          by_cases hj : j = 1
          · subst hj
            by_cases hi : i ≤ (enc.toMatInstance db).dim (τ x₀) hτx
            · have hi' : i.val - 1 < ((enc.toMatInstance db).dim (τ x₀) hτx).val := by
                have hp := i.pos
                have hle : i.val ≤ ((enc.toMatInstance db).dim (τ x₀) hτx).val := hi
                omega
              rw [Finset.sum_eq_single ⟨i.val - 1, hi'⟩]
              · rw [succPNat_pred, MatlangExpr.evalEntry_hadamard,
                  MatlangExpr.evalEntry_iden _ hτx, MatlangExpr.evalEntry_mat _ hA,
                  MatlangExpr.evalEntry_ones _ hτx]
                simp only [hi, and_self, ↓reduceIte, one_mul, mul_one]
                have h2eq := toMatInstance_entry_eq_relVal enc hcons hr (fun _ => i)
                have htc : enc.tupleToCoords r (fun _ => i) = (i, i) := enc.tupleToCoords_two h2 _
                rw [htc] at h2eq
                exact h2eq
              · intro k _ hkne
                rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_iden _ hτx]
                have hneq : i ≠ succPNat k.val := by
                  intro h; apply hkne; ext; dsimp
                  have := congrArg PNat.val h; simp only [succPNat_val] at this
                  have := i.pos; omega
                simp [hneq]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero]
              · symm; by_contra hne
                have hbd := hcons r hr (fun _ => i) hne
                rw [enc.tupleToCoords_two h2] at hbd
                apply hi
                convert hbd.1 using 1
                simp only [MatInstance.dim_eq, SchemaEncoding.toMatInstance_sizeVal]
                congr 1; exact congrArg enc.constOf hτ0
              · intro k _
                rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_iden _ hτx]
                have hneq : i ≠ succPNat k.val := fun h => hi (h ▸ k.isLt)
                simp [hneq]
          · rw [Finset.sum_eq_zero]
            · simp [hj]
            · intro k _; rw [MatlangExpr.evalEntry_ones _ hτx]; simp [hj]
        · intro z w hzw hzwf; exfalso
          have : ({x₀} : Finset Var).card = ({z, w} : Finset Var).card := by rw [← hfv, hzwf]
          rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hzw)] at this; omega
      · -- Distinct variables `x₀ ≠ x₁`: either `x₀ < x₁` (`mat A`) or `x₁ < x₀` (`trans (mat A)`).
        rcases lt_or_gt_of_ne hxeq with hlt | hgt
        · refine ⟨.mat (enc.matOf r), .mat hA, ?_, ?_, ?_⟩
          · intro h0; exfalso; rw [hfv_eq] at h0; exact Finset.insert_ne_empty x₀ {x₁} h0
          · intro z hz; exfalso
            have : ({x₀, x₁} : Finset Var).card = ({z} : Finset Var).card := by rw [← hfv_eq, hz]
            rw [Finset.card_pair hxeq, Finset.card_singleton] at this; omega
          · intro z w hzw hzwf
            have hpair : ({x₀, x₁} : Finset Var) = {z, w} := hfv_eq.symm.trans hzwf
            rcases pair_eq_ordered hlt hzw hpair with ⟨rfl, rfl⟩
            have htyA : Sch.typeOf (enc.matOf r) = (τ x₀, τ x₁) := Prod.ext hτ0.symm hτ1.symm
            refine ⟨htyA ▸ .mat hA, fun K _ db hcons i j => ?_⟩
            rw [MatlangExpr.evalEntry_mat _ hA]
            simp only [FOFormula.eval_rel,
              hr, ↓reduceDIte]
            have h2eq := toMatInstance_entry_eq_relVal enc hcons hr
              (Function.update (fun _ => j) x₀ i ∘ args)
            have htc : enc.tupleToCoords r (Function.update (fun _ => j) x₀ i ∘ args) = (i, j) := by
              rw [enc.tupleToCoords_two h2]
              simp only [Function.comp_apply, Prod.mk.injEq, ← hx₀, ← hx₁]
              exact ⟨by simp, by simp [Function.update_of_ne (ne_of_gt hlt)]⟩
            rw [htc] at h2eq
            exact h2eq
        · refine ⟨.trans (.mat (enc.matOf r)), .trans (.mat hA), ?_, ?_, ?_⟩
          · intro h0; exfalso; rw [hfv_eq] at h0; exact Finset.insert_ne_empty x₀ {x₁} h0
          · intro z hz; exfalso
            have : ({x₀, x₁} : Finset Var).card = ({z} : Finset Var).card := by rw [← hfv_eq, hz]
            rw [Finset.card_pair hxeq, Finset.card_singleton] at this; omega
          · intro z w hzw hzwf
            have hpair : ({x₁, x₀} : Finset Var) = {z, w} := by
              rw [Finset.pair_comm, ← hfv_eq, hzwf]
            rcases pair_eq_ordered hgt hzw hpair with ⟨rfl, rfl⟩
            have htyA : Sch.typeOf (enc.matOf r) = (τ x₀, τ x₁) := Prod.ext hτ0.symm hτ1.symm
            refine ⟨.trans (htyA ▸ .mat hA), fun K _ db hcons i j => ?_⟩
            rw [MatlangExpr.evalEntry_trans, MatlangExpr.evalEntry_mat _ hA]
            simp only [FOFormula.eval_rel,
              hr, ↓reduceDIte]
            have h2eq := toMatInstance_entry_eq_relVal enc hcons hr
              (Function.update (fun _ => j) x₁ i ∘ args)
            have htc : enc.tupleToCoords r (Function.update (fun _ => j) x₁ i ∘ args) = (j, i) := by
              rw [enc.tupleToCoords_two h2]
              simp only [Function.comp_apply, Prod.mk.injEq, ← hx₀, ← hx₁]
              exact ⟨by simp [Function.update_of_ne (ne_of_gt hgt)], by simp⟩
            rw [htc] at h2eq
            exact h2eq
  | le x c =>
    cases hwt with | le hc _ hτ =>
    have hα : enc.sizeOf c ∈ Sch.sizes := enc.sizeOf_mem hc
    refine ⟨.ones (enc.sizeOf c), .ones hα, ?_, ?_, ?_⟩
    · intro h0; exfalso; exact Finset.singleton_ne_empty x h0
    · intro z hz
      have hzx : z = x := Finset.singleton_injective hz.symm
      subst hzx
      refine ⟨hτ.symm ▸ .ones hα, fun K _ db _ i j => ?_⟩
      rw [MatlangExpr.evalEntry_ones _ hα]
      simp only [FOFormula.eval_le,
        hc, ↓reduceDIte, MatInstance.dim_eq,
        SchemaEncoding.toMatInstance_sizeVal]
      have hceq : db.constVal (enc.constOf (enc.sizeOf c)) (enc.constOf_mem hα) =
          db.constVal c hc := by congr 1; exact enc.constOf_sizeOf hc
      have hle_iff : i ≤ db.constVal (enc.constOf (enc.sizeOf c)) (enc.constOf_mem hα) ↔
          i ≤ db.constVal c hc := by rw [hceq]
      by_cases hj : j = 1 <;> by_cases hi : i ≤ db.constVal c hc <;> simp [hle_iff, hj, hi]
    · intro z w hzw hzwf; exfalso
      have : ({x} : Finset Var).card = ({z, w} : Finset Var).card := hzwf ▸ rfl
      rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hzw)] at this; omega
  | or _ _ => exact False.elim hfo.1
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    cases hwt with | and hwt₁ hwt₂ =>
    have hfo₁ : ψ₁.IsFO2 := ⟨hfo.1.1, hfo.2.1.1,
      (Finset.card_le_card Finset.subset_union_left).trans hfo.2.2⟩
    have hfo₂ : ψ₂.IsFO2 := ⟨hfo.1.2, hfo.2.1.2,
      (Finset.card_le_card Finset.subset_union_right).trans hfo.2.2⟩
    rcases ih₁ hfo₁ hwt₁ with ⟨e₁, hs₁, hsim₁⟩
    rcases ih₂ hfo₂ hwt₂ with ⟨e₂, hs₂, hsim₂⟩
    have hcard : (ψ₁.freeVars ∪ ψ₂.freeVars).card ≤ 2 :=
      (Finset.card_le_card (FOFormula.freeVars_subset_allVars (.and ψ₁ ψ₂))).trans hfo.2.2
    exact prop_fotwo_to_fc_lang_and hwt₁ hwt₂ (FOFormula.isSafe_of_isConj hfo₁.1)
      (FOFormula.isSafe_of_isConj hfo₂.1) hs₁ hs₂ hsim₁ hsim₂ hcard
  | ex y ψ ih =>
    cases hwt with | @ex _ _ _ τ' hwt' hτeq =>
    have hfo' : ψ.IsFO2 := ⟨hfo.1, hfo.2.1,
      (Finset.card_le_card (Finset.subset_insert y _)).trans hfo.2.2⟩
    rcases ih hfo' hwt' with ⟨e₁, hs₁, hsim₁⟩
    by_cases hy : y ∈ ψ.freeVars
    · have hcψ : ψ.freeVars.card ≤ 2 :=
        (Finset.card_le_card (FOFormula.freeVars_subset_allVars ψ)).trans hfo'.2.2
      have hτy : τ' y ∈ Sch.sizes := hwt'.type_mem hy
      rcases finset_card_le_two_cases ψ.freeVars hcψ with h0 | ⟨a, ha⟩ | ⟨a, b, hab, habf⟩
      · exact absurd (h0 ▸ hy) (Finset.notMem_empty y)
      · have hya : y = a := Finset.mem_singleton.mp (ha ▸ hy)
        subst hya
        -- `ψ.freeVars = {y}`, `e₁ : (τ' y, 1)` → `e₁^T · 1^{τ' y} : (1, 1)`
        rcases hsim₁.2.1 y ha with ⟨ht₁, hev₁⟩
        have hfv0 : (FOFormula.ex y ψ).freeVars = ∅ := by simp [ha]
        refine ⟨.mul (.trans e₁) (.ones (τ' y)), .mul_ones (.trans hs₁) hτy, ?_, ?_, ?_⟩
        · intro _
          refine ⟨.mul (.trans ht₁) (.ones hτy), fun K _ db hcons ν i j => ?_⟩
          rw [MatlangExpr.evalEntry_mul _ (.trans ht₁) (.ones hτy),
            eval_ex_eq_sum_fin_of_wellTyped hwt' (FOFormula.isSafe_of_isConj hfo'.1) hcons hy ν]
          by_cases h11 : i = 1 ∧ j = 1
          · rcases h11 with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [MatlangExpr.evalEntry_trans, hev₁ K db hcons (succPNat k.val) 1,
              MatlangExpr.evalEntry_ones _ hτy]
            have hk : succPNat k.val ≤ (enc.toMatInstance db).dim (τ' y) hτy := k.isLt
            simp only [hk, and_self, ↓reduceIte, mul_one]
            exact FOFormula.eval_congr db fun w hw => by
              rw [ha, Finset.mem_singleton] at hw; subst hw; simp
          · simp only [h11, ↓reduceIte]
            apply Finset.sum_eq_zero; intro k _
            rw [MatlangExpr.evalEntry_trans, hev₁ K db hcons (succPNat k.val) i,
              MatlangExpr.evalEntry_ones _ hτy]
            by_cases hi : i = 1
            · have hj : j ≠ 1 := fun hj => h11 ⟨hi, hj⟩
              simp [hi, hj]
            · simp [hi]
        · intro z hz; exfalso; rw [hfv0] at hz; exact Finset.singleton_ne_empty z hz.symm
        · intro z w _ hzw; exfalso; rw [hfv0] at hzw
          exact Finset.insert_ne_empty z {w} hzw.symm
      · -- `ψ.freeVars = {a, b}` with `a < b` and `y ∈ {a, b}`.
        rcases hsim₁.2.2 a b hab habf with ⟨ht₁, hev₁⟩
        rcases Finset.mem_insert.mp (habf ▸ hy) with rfl | hyb
        · -- `y = a < b`: `(ex a ψ).freeVars = {b}`, `e := e₁^T · 1^{τ' a}`
          have hfv : (FOFormula.ex y ψ).freeVars = {b} := by
            rw [FOFormula.freeVars_ex, habf]; ext w
            by_cases hwb : w = b <;> simp [hwb, ne_of_gt hab]
          have hτb : τ b = τ' b :=
            hτeq b (by rw [← FOFormula.freeVars_ex, hfv]; exact Finset.mem_singleton_self b)
          refine ⟨.mul (.trans e₁) (.ones (τ' y)), .mul_ones (.trans hs₁) hτy, ?_, ?_, ?_⟩
          · intro h0; exfalso; rw [hfv] at h0; exact Finset.singleton_ne_empty b h0
          · intro z hz
            have hzb : z = b := Finset.singleton_injective (hz.symm.trans hfv)
            subst hzb
            refine ⟨hτb.symm ▸ .mul (.trans ht₁) (.ones hτy), fun K _ db hcons i j => ?_⟩
            rw [MatlangExpr.evalEntry_mul _ (.trans ht₁) (.ones hτy),
              eval_ex_eq_sum_fin_of_wellTyped hwt' (FOFormula.isSafe_of_isConj hfo'.1) hcons hy]
            by_cases hj : j = 1
            · subst hj
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [MatlangExpr.evalEntry_trans, hev₁ K db hcons (succPNat k.val) i,
                MatlangExpr.evalEntry_ones _ hτy]
              have hk : succPNat k.val ≤ (enc.toMatInstance db).dim (τ' y) hτy := k.isLt
              simp only [hk, and_self, ↓reduceIte, mul_one]
            · simp only [hj, ↓reduceIte]
              apply Finset.sum_eq_zero; intro k _
              rw [MatlangExpr.evalEntry_ones _ hτy]; simp [hj]
          · intro z w hzw hzwf; exfalso
            have : ({b} : Finset Var).card = ({z, w} : Finset Var).card := by rw [← hfv, hzwf]
            rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hzw)] at this; omega
        · have hyb' := Finset.mem_singleton.mp hyb; subst hyb'
          -- `a < y = b`: `(ex y ψ).freeVars = {a}`, `e := e₁ · 1^{τ' y}`
          have hfv : (FOFormula.ex y ψ).freeVars = {a} := by
            rw [FOFormula.freeVars_ex, habf]; ext w
            by_cases hwa : w = a <;> simp [hwa, ne_of_lt hab]
          have hτa : τ a = τ' a :=
            hτeq a (by rw [← FOFormula.freeVars_ex, hfv]; exact Finset.mem_singleton_self a)
          refine ⟨.mul e₁ (.ones (τ' y)), .mul_ones hs₁ hτy, ?_, ?_, ?_⟩
          · intro h0; exfalso; rw [hfv] at h0; exact Finset.singleton_ne_empty a h0
          · intro z hz
            have hza : z = a := Finset.singleton_injective (hz.symm.trans hfv)
            subst hza
            refine ⟨hτa.symm ▸ .mul ht₁ (.ones hτy), fun K _ db hcons i j => ?_⟩
            rw [MatlangExpr.evalEntry_mul _ ht₁ (.ones hτy),
              eval_ex_eq_sum_fin_of_wellTyped hwt' (FOFormula.isSafe_of_isConj hfo'.1) hcons hy]
            by_cases hj : j = 1
            · subst hj
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hev₁ K db hcons i (succPNat k.val), MatlangExpr.evalEntry_ones _ hτy]
              have hk : succPNat k.val ≤ (enc.toMatInstance db).dim (τ' y) hτy := k.isLt
              simp only [hk, and_self, ↓reduceIte, mul_one]
              exact FOFormula.eval_congr db fun w hw => by
                rw [habf, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · simp [Function.update_of_ne (ne_of_lt hab)]
                · simp [Function.update_of_ne (ne_of_gt hab)]
            · simp only [hj, ↓reduceIte]
              apply Finset.sum_eq_zero; intro k _
              rw [MatlangExpr.evalEntry_ones _ hτy]; simp [hj]
          · intro z w hzw hzwf; exfalso
            have : ({a} : Finset Var).card = ({z, w} : Finset Var).card := by rw [← hfv, hzwf]
            rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hzw)] at this; omega
    · -- `y ∉ ψ.freeVars`: `(ex y ψ)` has the exact same freeVars and eval as `ψ`.
      have hfv : (FOFormula.ex y ψ).freeVars = ψ.freeVars := Finset.erase_eq_of_notMem hy
      have hsim' := exprSimulatesFormula_congr_type hsim₁ (fun w hw =>
        (hτeq w (Finset.mem_erase.mpr ⟨fun h => hy (h ▸ hw), hw⟩)).symm)
      refine ⟨e₁, hs₁, ?_, ?_, ?_⟩
      · intro h0
        rcases hsim'.1 (hfv ▸ h0) with ⟨ht, hev⟩
        exact ⟨ht, fun K _ db hcons ν i j => by
          simp only [
            FOFormula.eval_ex, hy, ↓reduceIte]; exact hev K db hcons ν i j⟩
      · intro z hz
        rcases hsim'.2.1 z (hfv ▸ hz) with ⟨ht, hev⟩
        exact ⟨ht, fun K _ db hcons i j => by
          simp only [
            FOFormula.eval_ex, hy, ↓reduceIte]; exact hev K db hcons i j⟩
      · intro z w hzw hzwf
        rcases hsim'.2.2 z w hzw (hfv ▸ hzwf) with ⟨ht, hev⟩
        exact ⟨ht, fun K _ db hcons i j => by
          simp only [
            FOFormula.eval_ex, hy, ↓reduceIte]; exact hev K db hcons i j⟩

end FO2ToFcLang

end

end Papers.arxiv_2310_04118
