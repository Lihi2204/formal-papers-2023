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

public import Papers.arxiv_2310_04118.QHierarchicalFO2
public import Papers.arxiv_2310_04118.FO2ToFcLang

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Translations from `simple-FO^∧_2` and `h-FO^∧_2` to `simple-MATLANG` and `qh-MATLANG`

This module formalizes the forward formula-to-expression translations of Section 5.2 and
Appendix A.4 of `arXiv:2310.04118`:
- `prop_from_foSimp_to_simpleLang` (`prop:from-foSimp-to-simpleLang`): every well-typed
  `simple-FO^∧_2` formula is simulated by a `simple-MATLANG` (in fact scalar-free `simple-MATLANG`)
  expression over every `CommSemiring K`.
- `prop_from_foTwoH_to_qhLang` (`prop:from-foTwoH-to-qhLang`): every well-typed `h-FO^∧_2` formula
  is simulated by a `qh-MATLANG` expression (and by a `simple-MATLANG` expression whenever
  `|free(ψ)| ≤ 1`) over every `CommSemiring K`, using `(1^{τ x} · e_y^T)` for row expansions
  (repairing the missing transpose on `e_{φ_y}` in the Appendix A.4 proof).
- `MatlangExpr.IsQh.transpose`: closure of `qh-MATLANG` under semantic transposition.
-/

namespace Papers.arxiv_2310_04118

public section

section FO2HToQhLang

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Helper: two ordered pairs `{a, b} = {x, y}` with `a < b` and `x < y` agree componentwise. -/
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

/-- Helper: any set `s : Finset Var` with `s.card ≤ 2` is empty, a singleton, or a canonical
ordered pair `{x, y}` (`x < y`). -/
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

/-- Helper: `ExprSimulatesFormula` depends on `τ` only on `φ.freeVars`. -/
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

/-- Helper: `1^α · e^T` expands a column vector `e : (β, 1)` across rows `α`. -/
public theorem evalEntry_ones_mul_trans_col {K : Type*} [CommSemiring K]
    {e : MatlangExpr M S} {α β : SizeSym S} (ht : e.HasType Sch (β, .one))
    (hα : α ∈ Sch.sizes) (I : MatInstance K Sch) (i j : ℕ+) :
    MatlangExpr.evalEntry I (.mul (.ones α) (.trans e)) i j =
      if i ≤ I.dim α hα then e.evalEntry I j 1 else 0 := by
  rw [MatlangExpr.evalEntry_mul I (.ones hα) (.trans ht)]
  have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by simp [MatInstance.dim_eq, I.sizeVal_one]
  rw [sum_fin_congr h1 (fun k => MatlangExpr.evalEntry I (.ones α) i (succPNat k) *
      MatlangExpr.evalEntry I (.trans e) (succPNat k) j), Fin.sum_univ_one]
  simp only [Fin.val_zero, succPNat_zero, MatlangExpr.evalEntry_ones I hα,
    MatlangExpr.evalEntry_trans, and_true]
  split_ifs <;> simp

/-- Helper: `1^α · e` expands a row vector `e : (1, β)` across rows `α`. -/
public theorem evalEntry_ones_mul_row {K : Type*} [CommSemiring K]
    {e : MatlangExpr M S} {α β : SizeSym S} (ht : e.HasType Sch (.one, β))
    (hα : α ∈ Sch.sizes) (I : MatInstance K Sch) (i j : ℕ+) :
    MatlangExpr.evalEntry I (.mul (.ones α) e) i j =
      if i ≤ I.dim α hα then e.evalEntry I 1 j else 0 := by
  rw [MatlangExpr.evalEntry_mul I (.ones hα) ht]
  have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by simp [MatInstance.dim_eq, I.sizeVal_one]
  rw [sum_fin_congr h1 (fun k => MatlangExpr.evalEntry I (.ones α) i (succPNat k) *
      MatlangExpr.evalEntry I e (succPNat k) j), Fin.sum_univ_one]
  simp only [Fin.val_zero, succPNat_zero, MatlangExpr.evalEntry_ones I hα, and_true]
  split_ifs <;> simp

/-- Closure of `qh-MATLANG` under semantic transposition: for every well-typed `qh-MATLANG`
expression `e : (α, β)`, there is a `qh-MATLANG` expression `e' : (β, α)` with
`e'[i, j] = e[j, i]` over every `CommSemiring K`. -/
public theorem MatlangExpr.IsQh.transpose {e : MatlangExpr M S} {α β : SizeSym S}
    (hqh : e.IsQh Sch) (ht : e.HasType Sch (α, β)) :
    ∃ e' : MatlangExpr M S, e'.IsQh Sch ∧ e'.HasType Sch (β, α) ∧
      ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
        e'.evalEntry I i j = e.evalEntry I j i := by
  cases hqh with
  | simple hs =>
    exact ⟨.trans e, .simple (.trans hs), .trans ht, fun _ _ _ _ _ => rfl⟩
  | colExpand h₁ h₂ hγ =>
    cases ht with | hadamard ht₁ htm =>
    cases htm with | mul ht₂ hto =>
    cases hto with | trans hto' =>
    cases hto'
    -- `e = e₁ ⊙ (e₂ · (1^β)^T)` with `e₁ : (α, β)`, `e₂ : (α, 1)`.
    -- Transpose: `(1^β · e₂^T) ⊙ e₁^T` (`IsQh.rowExpand`).
    refine ⟨.hadamard (.mul (.ones β) (.trans _)) (.trans _),
      .rowExpand (.trans h₂) (.trans h₁) hγ,
      .hadamard (.mul (.ones hγ) (.trans ht₂)) (.trans ht₁),
      fun K _ I i j => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_hadamard,
      evalEntry_ones_mul_trans_col ht₂ hγ, evalEntry_mul_ones_trans_col ht₂ hγ,
      MatlangExpr.evalEntry_trans, mul_comm]
  | rowExpand h₁ h₂ hγ =>
    cases ht with | hadamard htm ht₂ =>
    cases htm with | mul hto ht₁ =>
    cases hto
    -- `e = (1^α · e₁) ⊙ e₂` with `e₁ : (1, β)`, `e₂ : (α, β)`.
    -- Transpose: `e₂^T ⊙ (e₁^T · (1^α)^T)` (`IsQh.colExpand`).
    refine ⟨.hadamard (.trans _) (.mul (.trans _) (.trans (.ones α))),
      .colExpand (.trans h₂) (.trans h₁) hγ,
      .hadamard (.trans ht₂) (.mul (.trans ht₁) (.trans (.ones hγ))),
      fun K _ I i j => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_hadamard,
      evalEntry_mul_ones_trans_col (.trans ht₁) hγ, evalEntry_ones_mul_row ht₁ hγ,
      MatlangExpr.evalEntry_trans, MatlangExpr.evalEntry_trans, mul_comm]
  | bothExpand h₁ h₂ hα hβ =>
    cases ht with | hadamard htm₁ htm₂ =>
    cases htm₁ with | mul hto₁ ht₁ =>
    cases hto₁
    cases htm₂ with | mul ht₂ hto₂ =>
    cases hto₂ with | trans hto₂' =>
    cases hto₂'
    -- `e = (1^α · e₁) ⊙ (e₂ · (1^β)^T)` with `e₁ : (1, β)`, `e₂ : (α, 1)`.
    -- Transpose: `(1^β · e₂^T) ⊙ (e₁^T · (1^α)^T)` (`IsQh.bothExpand`).
    refine ⟨.hadamard (.mul (.ones β) (.trans _)) (.mul (.trans _) (.trans (.ones α))),
      .bothExpand (.trans h₂) (.trans h₁) hβ hα,
      .hadamard (.mul (.ones hβ) (.trans ht₂)) (.mul (.trans ht₁) (.trans (.ones hα))),
      fun K _ I i j => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, MatlangExpr.evalEntry_hadamard,
      evalEntry_ones_mul_trans_col ht₂ hβ, evalEntry_mul_ones_trans_col (.trans ht₁) hα,
      evalEntry_ones_mul_row ht₁ hα, evalEntry_mul_ones_trans_col ht₂ hβ,
      MatlangExpr.evalEntry_trans, mul_comm]

/-- **Proposition (`prop:from-foSimp-to-simpleLang`)**: Every well-typed `simple-FO^∧_2` formula
`φ` over `Voc` is simulated w.r.t. `enc` by a (scalar-free) `simple-MATLANG` expression `e` over
every `CommSemiring K`. -/
public theorem prop_from_foSimp_to_simpleLang (enc : SchemaEncoding Sch Voc)
    {φ : FOFormula arity C} {τ : Var → SizeSym S}
    (hsimp : φ.IsSimpleFO2) (hwt : WellTypedFormula enc φ τ) :
    ∃ e : MatlangExpr M S, e.IsScalarFreeSimple Sch ∧ ExprSimulatesFormula enc φ τ e := by
  rcases hsimp with ⟨hcore, hcard⟩
  induction hcore generalizing τ with
  | @rel r args hb =>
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
      · have hfv : (FOFormula.rel (C := C) r args).freeVars = {x₀} := by rw [hfv_eq, ← hxeq]; simp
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
      · rcases lt_or_gt_of_ne hxeq with hlt | hgt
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
  | @and φ₁ φ₂ h₁ h₂ heq ih₁ ih₂ =>
    cases hwt with | and hwt₁ hwt₂ =>
    have hc₁ : φ₁.allVars.card ≤ 2 :=
      (Finset.card_le_card Finset.subset_union_left).trans hcard
    have hc₂ : φ₂.allVars.card ≤ 2 :=
      (Finset.card_le_card Finset.subset_union_right).trans hcard
    rcases ih₁ hwt₁ hc₁ with ⟨e₁, hs₁, hsim₁⟩
    rcases ih₂ hwt₂ hc₂ with ⟨e₂, hs₂, hsim₂⟩
    refine ⟨.hadamard e₁ e₂, .hadamard hs₁ hs₂, ?_, ?_, ?_⟩
    · intro h0
      have h1 : φ₁.freeVars = ∅ := by
        rw [FOFormula.freeVars_and, ← heq, Finset.union_idempotent] at h0; exact h0
      have h2 : φ₂.freeVars = ∅ := heq.symm.trans h1
      rcases hsim₁.1 h1 with ⟨ht₁, hev₁⟩
      rcases hsim₂.1 h2 with ⟨ht₂, hev₂⟩
      refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons ν i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons ν i j, hev₂ K db hcons ν i j,
        FOFormula.eval_and]
      split_ifs <;> simp
    · intro x hx
      have h1 : φ₁.freeVars = {x} := by
        rw [FOFormula.freeVars_and, ← heq, Finset.union_idempotent] at hx; exact hx
      have h2 : φ₂.freeVars = {x} := heq.symm.trans h1
      rcases hsim₁.2.1 x h1 with ⟨ht₁, hev₁⟩
      rcases hsim₂.2.1 x h2 with ⟨ht₂, hev₂⟩
      refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons i j, hev₂ K db hcons i j,
        FOFormula.eval_and]
      split_ifs <;> simp
    · intro x y hxy hxyf
      have h1 : φ₁.freeVars = {x, y} := by
        rw [FOFormula.freeVars_and, ← heq, Finset.union_idempotent] at hxyf; exact hxyf
      have h2 : φ₂.freeVars = {x, y} := heq.symm.trans h1
      rcases hsim₁.2.2 x y hxy h1 with ⟨ht₁, hev₁⟩
      rcases hsim₂.2.2 x y hxy h2 with ⟨ht₂, hev₂⟩
      refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons i j, hev₂ K db hcons i j,
        FOFormula.eval_and]
  | @ex y ψ hψ ih =>
    cases hwt with | @ex _ _ _ τ' hwt' hτeq =>
    have hc' : ψ.allVars.card ≤ 2 :=
      (Finset.card_le_card (Finset.subset_insert y _)).trans hcard
    rcases ih hwt' hc' with ⟨e₁, hs₁, hsim₁⟩
    by_cases hy : y ∈ ψ.freeVars
    · have hcψ : ψ.freeVars.card ≤ 2 :=
        (Finset.card_le_card (FOFormula.freeVars_subset_allVars ψ)).trans hc'
      have hτy : τ' y ∈ Sch.sizes := hwt'.type_mem hy
      have hsafe' : ψ.IsSafe := FOFormula.isSafe_of_isConj hψ.isConj
      rcases finset_card_le_two_cases ψ.freeVars hcψ with h0 | ⟨a, ha⟩ | ⟨a, b, hab, habf⟩
      · exact absurd (h0 ▸ hy) (Finset.notMem_empty y)
      · have hya : y = a := Finset.mem_singleton.mp (ha ▸ hy)
        subst hya
        rcases hsim₁.2.1 y ha with ⟨ht₁, hev₁⟩
        have hfv0 : (FOFormula.ex y ψ).freeVars = ∅ := by simp [ha]
        refine ⟨.mul (.trans e₁) (.ones (τ' y)), .mul_ones (.trans hs₁) hτy, ?_, ?_, ?_⟩
        · intro _
          refine ⟨.mul (.trans ht₁) (.ones hτy), fun K _ db hcons ν i j => ?_⟩
          rw [MatlangExpr.evalEntry_mul _ (.trans ht₁) (.ones hτy),
            eval_ex_eq_sum_fin_of_wellTyped hwt' hsafe' hcons hy ν]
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
      · rcases hsim₁.2.2 a b hab habf with ⟨ht₁, hev₁⟩
        rcases Finset.mem_insert.mp (habf ▸ hy) with rfl | hyb
        · have hfv : (FOFormula.ex y ψ).freeVars = {b} := by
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
              eval_ex_eq_sum_fin_of_wellTyped hwt' hsafe' hcons hy]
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
              eval_ex_eq_sum_fin_of_wellTyped hwt' hsafe' hcons hy]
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
    · have hfv : (FOFormula.ex y ψ).freeVars = ψ.freeVars := Finset.erase_eq_of_notMem hy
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

/-- Helper: `WellTypedFormula` distributes over `FOFormula.bigAnd`. -/
private theorem wellTyped_of_mem_bigAnd {enc : SchemaEncoding Sch Voc}
    {fs : List (FOFormula arity C)} (hne : fs ≠ []) {τ : Var → SizeSym S}
    (hwt : WellTypedFormula enc (FOFormula.bigAnd fs) τ) :
    ∀ f ∈ fs, WellTypedFormula enc f τ := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil =>
      intro g hg
      have hgf : g = f := by simpa using hg
      exact hgf ▸ hwt
    | cons g rest' =>
      cases hwt with | and hwt₁ hwt₂ =>
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hh'
      · exact hwt₁
      · exact ih (List.cons_ne_nil g rest') hwt₂ h hh'

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: if every formula in a nonempty list `fs` has `freeVars = s`, then
`(FOFormula.bigAnd fs).freeVars = s`. -/
private theorem bigAnd_freeVars_eq_of_all {fs : List (FOFormula arity C)} (hne : fs ≠ [])
    {s : Finset Var} (hfv : ∀ f ∈ fs, f.freeVars = s) :
    (FOFormula.bigAnd fs).freeVars = s := by
  ext w; rw [FOFormula.mem_bigAnd_freeVars hne]
  constructor
  · rintro ⟨f, hf, hw⟩; rwa [hfv f hf] at hw
  · intro hw
    rcases List.exists_mem_of_ne_nil fs hne with ⟨f, hf⟩
    exact ⟨f, hf, (hfv f hf).symm ▸ hw⟩

/-- Helper: `WellTypedFormula` lifts from list members to `FOFormula.bigAnd`. -/
private theorem bigAnd_wellTyped {enc : SchemaEncoding Sch Voc}
    {fs : List (FOFormula arity C)} (hne : fs ≠ []) {τ : Var → SizeSym S}
    (hwt : ∀ f ∈ fs, WellTypedFormula enc f τ) :
    WellTypedFormula enc (FOFormula.bigAnd fs) τ := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil => exact hwt f (List.mem_cons_self ..)
    | cons g rest' =>
      exact .and (hwt f (List.mem_cons_self ..))
        (ih (List.cons_ne_nil g rest') fun h hh => hwt h (List.mem_cons_of_mem f hh))

/-- Helper: fold a nonempty list of `simple-FO^∧_2` formulas sharing the exact same `freeVars` set
into a single `simple-MATLANG` expression simulating `FOFormula.bigAnd fs`. -/
private theorem fold_same_freeVars_to_simpleLang (enc : SchemaEncoding Sch Voc)
    {fs : List (FOFormula arity C)} (hne : fs ≠ []) {τ : Var → SizeSym S} {s : Finset Var}
    (hsimp : ∀ f ∈ fs, f.IsSimpleFO2)
    (hwt : ∀ f ∈ fs, WellTypedFormula enc f τ)
    (hfv : ∀ f ∈ fs, f.freeVars = s) :
    ∃ e : MatlangExpr M S, e.IsSimple Sch ∧
      ExprSimulatesFormula enc (FOFormula.bigAnd fs) τ e := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil =>
      rcases prop_from_foSimp_to_simpleLang enc (hsimp f (List.mem_cons_self ..))
        (hwt f (List.mem_cons_self ..)) with ⟨e, hs, hsim⟩
      exact ⟨e, hs.toSimple, hsim⟩
    | cons g rest' =>
      rcases prop_from_foSimp_to_simpleLang enc (hsimp f (List.mem_cons_self ..))
        (hwt f (List.mem_cons_self ..)) with ⟨e₁, hs₁, hsim₁⟩
      rcases ih (List.cons_ne_nil g rest')
        (fun h hh => hsimp h (List.mem_cons_of_mem f hh))
        (fun h hh => hwt h (List.mem_cons_of_mem f hh))
        (fun h hh => hfv h (List.mem_cons_of_mem f hh)) with ⟨e₂, hs₂, hsim₂⟩
      have hfv₁ : f.freeVars = s := hfv f (List.mem_cons_self ..)
      have hfv₂ : (FOFormula.bigAnd (g :: rest')).freeVars = s :=
        bigAnd_freeVars_eq_of_all (List.cons_ne_nil g rest')
          fun h hh => hfv h (List.mem_cons_of_mem f hh)
      have hsame : f.freeVars = (FOFormula.bigAnd (g :: rest')).freeVars := hfv₁.trans hfv₂.symm
      refine ⟨.hadamard e₁ e₂, .hadamard hs₁.toSimple hs₂, ?_, ?_, ?_⟩
      · intro h0
        have h1 : f.freeVars = ∅ := by
          change f.freeVars ∪ (FOFormula.bigAnd (g :: rest')).freeVars = ∅ at h0
          rw [← hsame, Finset.union_idempotent] at h0; exact h0
        have h2 : (FOFormula.bigAnd (g :: rest')).freeVars = ∅ := hsame.symm.trans h1
        rcases hsim₁.1 h1 with ⟨ht₁, hev₁⟩
        rcases hsim₂.1 h2 with ⟨ht₂, hev₂⟩
        refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons ν i j => ?_⟩
        rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons ν i j, hev₂ K db hcons ν i j,
          FOFormula.bigAnd_cons_cons, FOFormula.eval_and]
        split_ifs <;> simp
      · intro x hx
        have h1 : f.freeVars = {x} := by
          change f.freeVars ∪ (FOFormula.bigAnd (g :: rest')).freeVars = {x} at hx
          rw [← hsame, Finset.union_idempotent] at hx; exact hx
        have h2 : (FOFormula.bigAnd (g :: rest')).freeVars = {x} := hsame.symm.trans h1
        rcases hsim₁.2.1 x h1 with ⟨ht₁, hev₁⟩
        rcases hsim₂.2.1 x h2 with ⟨ht₂, hev₂⟩
        refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons i j => ?_⟩
        rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons i j, hev₂ K db hcons i j,
          FOFormula.bigAnd_cons_cons, FOFormula.eval_and]
        split_ifs <;> simp
      · intro x y hxy hxyf
        have h1 : f.freeVars = {x, y} := by
          change f.freeVars ∪ (FOFormula.bigAnd (g :: rest')).freeVars = {x, y} at hxyf
          rw [← hsame, Finset.union_idempotent] at hxyf; exact hxyf
        have h2 : (FOFormula.bigAnd (g :: rest')).freeVars = {x, y} := hsame.symm.trans h1
        rcases hsim₁.2.2 x y hxy h1 with ⟨ht₁, hev₁⟩
        rcases hsim₂.2.2 x y hxy h2 with ⟨ht₂, hev₂⟩
        refine ⟨.hadamard ht₁ ht₂, fun K _ db hcons i j => ?_⟩
        rw [MatlangExpr.evalEntry_hadamard, hev₁ K db hcons i j, hev₂ K db hcons i j,
          FOFormula.bigAnd_cons_cons, FOFormula.eval_and]

/-- Helper: product of evaluations of a list `fs` equals the product over `fs.filter p` and
`fs.filter (¬ p ·)`. -/
private theorem list_prod_eval_partition {K : Type*} [CommSemiring K]
    (db : Database K Voc) (ν : Var → ℕ+) (fs : List (FOFormula arity C))
    (p : FOFormula arity C → Bool) :
    (fs.map (fun f => f.eval db ν)).prod =
      ((fs.filter p).map (fun f => f.eval db ν)).prod *
      ((fs.filter (fun f => !p f)).map (fun f => f.eval db ν)).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    cases hp : p f <;> simp [List.filter, hp, ih] <;> ac_rfl

/-- Helper: wrap a scalar factor from `fs₀` onto a `simple-MATLANG` expression `e` via `.smul`
when `fs₀` is nonempty. -/
private theorem absorb_closed_list (enc : SchemaEncoding Sch Voc)
    {fs₀ : List (FOFormula arity C)} {τ : Var → SizeSym S}
    (hsimp₀ : ∀ f ∈ fs₀, f.IsSimpleFO2)
    (hwt₀ : ∀ f ∈ fs₀, WellTypedFormula enc f τ)
    (hfv₀ : ∀ f ∈ fs₀, f.freeVars = ∅)
    {e : MatlangExpr M S} {t : MatType S}
    (hs : e.IsSimple Sch) (ht : e.HasType Sch t) :
    ∃ e' : MatlangExpr M S, e'.IsSimple Sch ∧ e'.HasType Sch t ∧
      ∀ (K : Type) [CommSemiring K] (db : Database K Voc), enc.IsConsistent db →
        ∀ (ν : Var → ℕ+) (i j : ℕ+),
          e'.evalEntry (enc.toMatInstance db) i j =
            (fs₀.map (fun f => f.eval db ν)).prod * e.evalEntry (enc.toMatInstance db) i j := by
  by_cases hne : fs₀ = []
  · subst hne; exact ⟨e, hs, ht, fun _ _ _ _ _ _ _ => by simp⟩
  · rcases fold_same_freeVars_to_simpleLang enc hne hsimp₀ hwt₀ hfv₀ with ⟨e₀, hs₀, hsim₀⟩
    have hfv_big : (FOFormula.bigAnd fs₀).freeVars = ∅ := bigAnd_freeVars_eq_of_all hne hfv₀
    rcases hsim₀.1 hfv_big with ⟨ht₀, hev₀⟩
    refine ⟨.smul e₀ e, .smul hs₀ hs, .smul ht₀ ht, fun K _ db hcons ν i j => ?_⟩
    rw [MatlangExpr.evalEntry_smul, hev₀ K db hcons ν 1 1]
    simp only [and_self, ↓reduceIte, FOFormula.bigAnd_eval db hne ν]

/-- Helper: build `ExprSimulatesFormula` when `ψ.freeVars = {x, y}` (`x < y`). -/
private theorem exprSimulatesFormula_of_pair {enc : SchemaEncoding Sch Voc}
    {ψ : FOFormula arity C} {τ : Var → SizeSym S} {e : MatlangExpr M S}
    {x y : Var} (hxy : x < y) (hψfv : ψ.freeVars = {x, y})
    (ht : e.HasType Sch (τ x, τ y))
    (hev : ∀ (K : Type) [CommSemiring K] (db : Database K Voc), enc.IsConsistent db →
      ∀ (i j : ℕ+), e.evalEntry (enc.toMatInstance db) i j =
        ψ.eval db (Function.update (fun _ => j) x i)) :
    ExprSimulatesFormula enc ψ τ e := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0; exfalso; rw [hψfv] at h0; exact Finset.insert_ne_empty x {y} h0
  · intro z hz; exfalso
    have : ({x, y} : Finset Var).card = ({z} : Finset Var).card := by rw [← hψfv, hz]
    rw [Finset.card_pair (ne_of_lt hxy), Finset.card_singleton] at this; omega
  · intro a b hab habf
    rcases pair_eq_ordered hxy hab (hψfv.symm.trans habf) with ⟨rfl, rfl⟩
    exact ⟨ht, hev⟩

/-- **Proposition (`prop:from-foTwoH-to-qhLang`)**: Every well-typed `h-FO^∧_2` formula `ψ` over
`Voc` is simulated w.r.t. `enc` by a `qh-MATLANG` expression `e` over every `CommSemiring K`.
Moreover, whenever `ψ.freeVars.card ≤ 1`, `e` belongs to `simple-MATLANG`. -/
public theorem prop_from_foTwoH_to_qhLang (enc : SchemaEncoding Sch Voc)
    {ψ : FOFormula arity C} {τ : Var → SizeSym S}
    (hhier : ψ.IsHierFO2) (hwt : WellTypedFormula enc ψ τ) :
    ∃ e : MatlangExpr M S, e.IsQh Sch ∧ (ψ.freeVars.card ≤ 1 → e.IsSimple Sch) ∧
      ExprSimulatesFormula enc ψ τ e := by
  rcases hhier with ⟨fs, hne, rfl, hsimp, hcard, hcond⟩
  have hwt_mem : ∀ f ∈ fs, WellTypedFormula enc f τ := wellTyped_of_mem_bigAnd hne hwt
  have hfv_card : (FOFormula.bigAnd fs).freeVars.card ≤ 2 :=
    (Finset.card_le_card (FOFormula.freeVars_subset_allVars _)).trans hcard
  have hsub : ∀ f ∈ fs, f.freeVars ⊆ (FOFormula.bigAnd fs).freeVars := fun f hf w hw =>
    (FOFormula.mem_bigAnd_freeVars hne).mpr ⟨f, hf, hw⟩
  rcases finset_card_le_two_cases (FOFormula.bigAnd fs).freeVars hfv_card with
    h0 | ⟨x, hx⟩ | ⟨x, y, hxy, hxyf⟩
  · -- Case 1: `freeVars = ∅`. Every `f ∈ fs` has `freeVars = ∅`.
    have hfv0 : ∀ f ∈ fs, f.freeVars = ∅ := fun f hf =>
      Finset.subset_empty.mp (h0 ▸ hsub f hf)
    rcases fold_same_freeVars_to_simpleLang enc hne hsimp hwt_mem hfv0 with ⟨e, hs, hsim⟩
    exact ⟨e, .simple hs, fun _ => hs, hsim⟩
  · -- Case 2: `freeVars = {x}`. Partition `fs` into `fs₀` (`∅`) and `fs_x` (`{x}`).
    let fs₀ := fs.filter (fun f => decide (f.freeVars = ∅))
    let fsx := fs.filter (fun f => !decide (f.freeVars = ∅))
    have hmem₀ : ∀ f ∈ fs₀, f ∈ fs ∧ f.freeVars = ∅ := fun f hf => by
      have := List.mem_filter.mp hf; exact ⟨this.1, of_decide_eq_true this.2⟩
    have hmemx : ∀ f ∈ fsx, f ∈ fs ∧ f.freeVars = {x} := fun f hf => by
      have h1 := List.mem_filter.mp hf
      have hne0 : f.freeVars ≠ ∅ := by simpa using h1.2
      have hsubx : f.freeVars ⊆ {x} := hx ▸ hsub f h1.1
      refine ⟨h1.1, Finset.Subset.antisymm hsubx ?_⟩
      rcases Finset.nonempty_iff_ne_empty.mpr hne0 with ⟨w, hw⟩
      have hwx : w = x := Finset.mem_singleton.mp (hsubx hw)
      exact Finset.singleton_subset_iff.mpr (hwx ▸ hw)
    have hnex : fsx ≠ [] := by
      intro hemp
      have hxmem : x ∈ (FOFormula.bigAnd fs).freeVars := hx ▸ Finset.mem_singleton_self x
      rcases (FOFormula.mem_bigAnd_freeVars hne).mp hxmem with ⟨f, hf, hxf⟩
      have hne0 : f.freeVars ≠ ∅ := Finset.ne_empty_of_mem hxf
      have hfx : f ∈ fsx := List.mem_filter.mpr ⟨hf, by simp [hne0]⟩
      rw [hemp] at hfx; exact List.not_mem_nil hfx
    rcases fold_same_freeVars_to_simpleLang enc hnex
      (fun f hf => hsimp f (hmemx f hf).1)
      (fun f hf => hwt_mem f (hmemx f hf).1)
      (fun f hf => (hmemx f hf).2) with ⟨ex, hsx, hsimx⟩
    have hfv_x : (FOFormula.bigAnd fsx).freeVars = {x} :=
      bigAnd_freeVars_eq_of_all hnex fun f hf => (hmemx f hf).2
    rcases hsimx.2.1 x hfv_x with ⟨htx, hevx⟩
    rcases absorb_closed_list enc
      (fun f hf => hsimp f (hmem₀ f hf).1)
      (fun f hf => hwt_mem f (hmem₀ f hf).1)
      (fun f hf => (hmem₀ f hf).2) hsx htx with ⟨e', hs', ht', hev'⟩
    refine ⟨e', .simple hs', fun _ => hs', ?_, ?_, ?_⟩
    · intro h0; exfalso; rw [hx] at h0; exact Finset.singleton_ne_empty x h0
    · intro z hz
      have hzx : z = x := Finset.singleton_injective (hz.symm.trans hx)
      subst hzx
      refine ⟨ht', fun K _ db hcons i j => ?_⟩
      rw [hev' K db hcons (fun _ => i) i j, hevx K db hcons i j,
        FOFormula.bigAnd_eval db hne, FOFormula.bigAnd_eval db hnex,
        list_prod_eval_partition db (fun _ => i) fs (fun f => decide (f.freeVars = ∅))]
      split_ifs
      · rfl
      · simp
    · intro a b hab habf; exfalso
      have : ({x} : Finset Var).card = ({a, b} : Finset Var).card := by rw [← hx, habf]
      rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hab)] at this; omega
  · -- Case 3: `freeVars = {x, y}` (`x < y`). Partition into `fs₀`, `fsx`, `fsy`, `fsxy`.
    have hcard_not_le1 : ¬ (FOFormula.bigAnd fs).freeVars.card ≤ 1 := by
      rw [hxyf, Finset.card_pair (ne_of_lt hxy)]; omega
    have hτx : τ x ∈ Sch.sizes := hwt.type_mem (hxyf ▸ Finset.mem_insert_self x {y})
    have hτy : τ y ∈ Sch.sizes :=
      hwt.type_mem (hxyf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    let fs₀ := fs.filter (fun f => decide (f.freeVars = ∅))
    let fsx := fs.filter (fun f => decide (f.freeVars = {x}))
    let fsy := fs.filter (fun f => decide (f.freeVars = {y}))
    let fsxy := fs.filter (fun f => decide (f.freeVars = {x, y}))
    have hmem₀ : ∀ f ∈ fs₀, f ∈ fs ∧ f.freeVars = ∅ := fun f hf => by
      have := List.mem_filter.mp hf; exact ⟨this.1, of_decide_eq_true this.2⟩
    have hmemx : ∀ f ∈ fsx, f ∈ fs ∧ f.freeVars = {x} := fun f hf => by
      have := List.mem_filter.mp hf; exact ⟨this.1, of_decide_eq_true this.2⟩
    have hmemy : ∀ f ∈ fsy, f ∈ fs ∧ f.freeVars = {y} := fun f hf => by
      have := List.mem_filter.mp hf; exact ⟨this.1, of_decide_eq_true this.2⟩
    have hmemxy : ∀ f ∈ fsxy, f ∈ fs ∧ f.freeVars = {x, y} := fun f hf => by
      have := List.mem_filter.mp hf; exact ⟨this.1, of_decide_eq_true this.2⟩
    have hfour_prod : ∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
        (fs.map (fun f => f.eval db ν)).prod =
          (fs₀.map (fun f => f.eval db ν)).prod *
          (fsx.map (fun f => f.eval db ν)).prod *
          (fsy.map (fun f => f.eval db ν)).prod *
          (fsxy.map (fun f => f.eval db ν)).prod := by
      intro K _ db ν
      have hsub_all : ∀ f ∈ fs,
          f.freeVars = ∅ ∨ f.freeVars = {x} ∨ f.freeVars = {y} ∨ f.freeVars = {x, y} := by
        intro f hf
        have hs' : f.freeVars ⊆ {x, y} := hxyf ▸ hsub f hf
        by_cases hx' : x ∈ f.freeVars <;> by_cases hy' : y ∈ f.freeVars
        · right; right; right
          ext w; constructor
          · intro hw; exact hs' hw
          · intro hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hx'
            · exact (Finset.mem_singleton.mp hw') ▸ hy'
        · right; left
          ext w; constructor
          · intro hw
            rcases Finset.mem_insert.mp (hs' hw) with rfl | hw'
            · exact Finset.mem_singleton_self _
            · exact absurd ((Finset.mem_singleton.mp hw') ▸ hw) hy'
          · intro hw; exact (Finset.mem_singleton.mp hw) ▸ hx'
        · right; right; left
          ext w; constructor
          · intro hw
            rcases Finset.mem_insert.mp (hs' hw) with rfl | hw'
            · exact absurd hw hx'
            · exact hw'
          · intro hw; exact (Finset.mem_singleton.mp hw) ▸ hy'
        · left
          ext w; simp only [Finset.notMem_empty, iff_false]
          intro hw
          rcases Finset.mem_insert.mp (hs' hw) with rfl | hw'
          · exact hx' hw
          · exact hy' ((Finset.mem_singleton.mp hw') ▸ hw)
      have haux : ∀ l : List (FOFormula arity C),
          (∀ f ∈ l, f.freeVars = ∅ ∨ f.freeVars = {x} ∨ f.freeVars = {y} ∨
            f.freeVars = {x, y}) →
          (l.map (fun f => f.eval db ν)).prod =
            ((l.filter (fun f => decide (f.freeVars = ∅))).map (fun f => f.eval db ν)).prod *
            ((l.filter (fun f => decide (f.freeVars = {x}))).map (fun f => f.eval db ν)).prod *
            ((l.filter (fun f => decide (f.freeVars = {y}))).map (fun f => f.eval db ν)).prod *
            ((l.filter (fun f => decide (f.freeVars = {x, y}))).map
              (fun f => f.eval db ν)).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons f rest ih =>
          have hrest := ih (fun g hg => hl g (List.mem_cons_of_mem f hg))
          have hxy_ne : x ≠ y := ne_of_lt hxy
          have hne_0_x : (∅ : Finset Var) ≠ {x} := (Finset.singleton_ne_empty x).symm
          have hne_0_y : (∅ : Finset Var) ≠ {y} := (Finset.singleton_ne_empty y).symm
          have hne_0_xy : (∅ : Finset Var) ≠ {x, y} := (Finset.insert_ne_empty x {y}).symm
          have hne_x_y : ({x} : Finset Var) ≠ {y} := fun h => hxy_ne (Finset.singleton_injective h)
          have hne_x_xy : ({x} : Finset Var) ≠ {x, y} := fun h => by
            have := congrArg Finset.card h
            rw [Finset.card_singleton, Finset.card_pair hxy_ne] at this; omega
          have hne_y_xy : ({y} : Finset Var) ≠ {x, y} := fun h => by
            have := congrArg Finset.card h
            rw [Finset.card_singleton, Finset.card_pair hxy_ne] at this; omega
          rcases hl f (List.mem_cons_self ..) with h | h | h | h
          · simp only [List.filter_cons, h, decide_true, hne_0_x, hne_0_y, hne_0_xy,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons, hrest]
            ac_rfl
          · simp only [List.filter_cons, h, decide_true, hne_0_x.symm, hne_x_y, hne_x_xy,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons, hrest]
            ac_rfl
          · simp only [List.filter_cons, h, decide_true, hne_0_y.symm, hne_x_y.symm, hne_y_xy,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons, hrest]
            ac_rfl
          · simp only [List.filter_cons, h, decide_true, hne_0_xy.symm, hne_x_xy.symm,
              hne_y_xy.symm, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.prod_cons, hrest]
            ac_rfl
      exact haux fs hsub_all
    have hhier_xy := hcond x y (hxyf ▸ Finset.mem_insert_self x {y})
      (hxyf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases hhier_xy with hno_x | hno_y | hno_xy
    · -- Subcase 3a: `x ∈ f → y ∈ f`, so `fsx = []` and `fsxy ≠ []`.
      have hfsx_nil : fsx = [] := by
        refine List.filter_eq_nil_iff.mpr fun f hf => ?_
        simp only [decide_eq_true_eq]
        intro hfx
        have hyin : y ∈ f.freeVars := hno_x f hf (hfx ▸ Finset.mem_singleton_self x)
        exact (ne_of_lt hxy).symm (Finset.mem_singleton.mp (hfx ▸ hyin))
      have hnexy : fsxy ≠ [] := by
        intro hemp
        rcases (FOFormula.mem_bigAnd_freeVars hne).mp
          (hxyf ▸ Finset.mem_insert_self x {y}) with ⟨f, hf, hxf⟩
        have hyf : y ∈ f.freeVars := hno_x f hf hxf
        have hfeq : f.freeVars = {x, y} := Finset.Subset.antisymm (hxyf ▸ hsub f hf) (by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hxf
          · exact (Finset.mem_singleton.mp hw') ▸ hyf)
        have hmem : f ∈ fsxy := List.mem_filter.mpr ⟨hf, decide_eq_true hfeq⟩
        rw [hemp] at hmem; exact List.not_mem_nil hmem
      rcases fold_same_freeVars_to_simpleLang enc hnexy
        (fun f hf => hsimp f (hmemxy f hf).1)
        (fun f hf => hwt_mem f (hmemxy f hf).1)
        (fun f hf => (hmemxy f hf).2) with ⟨exy, hsxy, hsimxy⟩
      have hfv_xy : (FOFormula.bigAnd fsxy).freeVars = {x, y} :=
        bigAnd_freeVars_eq_of_all hnexy fun f hf => (hmemxy f hf).2
      rcases hsimxy.2.2 x y hxy hfv_xy with ⟨htxy, hevxy⟩
      rcases absorb_closed_list enc
        (fun f hf => hsimp f (hmem₀ f hf).1)
        (fun f hf => hwt_mem f (hmem₀ f hf).1)
        (fun f hf => (hmem₀ f hf).2) hsxy htxy with ⟨e1, hs1, ht1, hev1⟩
      by_cases hfsy_nil : fsy = []
      · refine ⟨e1, .simple hs1, fun h => absurd h hcard_not_le1,
          exprSimulatesFormula_of_pair hxy hxyf ht1 fun K _ db hcons i j => ?_⟩
        rw [hev1 K db hcons (Function.update (fun _ => j) x i) i j, hevxy K db hcons i j,
          FOFormula.bigAnd_eval db hne, FOFormula.bigAnd_eval db hnexy,
          hfour_prod K db (Function.update (fun _ => j) x i), hfsx_nil, hfsy_nil]
        simp
      · rcases fold_same_freeVars_to_simpleLang enc hfsy_nil
          (fun f hf => hsimp f (hmemy f hf).1)
          (fun f hf => hwt_mem f (hmemy f hf).1)
          (fun f hf => (hmemy f hf).2) with ⟨ey, hsy, hsimy⟩
        have hfv_y : (FOFormula.bigAnd fsy).freeVars = {y} :=
          bigAnd_freeVars_eq_of_all hfsy_nil fun f hf => (hmemy f hf).2
        rcases hsimy.2.1 y hfv_y with ⟨hty, hevy⟩
        refine ⟨.hadamard (.mul (.ones (τ x)) (.trans ey)) e1,
          .rowExpand (.trans hsy) hs1 hτx, fun h => absurd h hcard_not_le1,
          exprSimulatesFormula_of_pair hxy hxyf
            (.hadamard (.mul (.ones hτx) (.trans hty)) ht1) fun K _ db hcons i j => ?_⟩
        rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_trans_col hty hτx,
          hevy K db hcons j 1, hev1 K db hcons (Function.update (fun _ => j) x i) i j,
          hevxy K db hcons i j, FOFormula.bigAnd_eval db hne,
          hfour_prod K db (Function.update (fun _ => j) x i), hfsx_nil]
        simp only [↓reduceIte, List.map_nil, List.prod_nil, mul_one,
          FOFormula.bigAnd_eval db hfsy_nil, FOFormula.bigAnd_eval db hnexy]
        have hy_congr : (fsy.map (fun f => f.eval db (fun _ => j))).prod =
            (fsy.map (fun f => f.eval db (Function.update (fun _ => j) x i))).prod := by
          rw [← FOFormula.bigAnd_eval db hfsy_nil, ← FOFormula.bigAnd_eval db hfsy_nil]
          exact FOFormula.eval_congr db fun w hw => by
            rw [hfv_y, Finset.mem_singleton] at hw; subst hw
            simp [Function.update_of_ne (ne_of_gt hxy)]
        rw [hy_congr]
        by_cases hi : i ≤ (enc.toMatInstance db).dim (τ x) hτx
        · simp only [hi, ↓reduceIte]; ac_rfl
        · simp only [hi, ↓reduceIte, zero_mul]
          have hwt_xy : WellTypedFormula enc (FOFormula.bigAnd fsxy) τ :=
            bigAnd_wellTyped hnexy fun f hf => hwt_mem f (hmemxy f hf).1
          have hconj_xy : (FOFormula.bigAnd fsxy).IsConj :=
            FOFormula.bigAnd_isConj hnexy fun f hf => (hsimp f (hmemxy f hf).1).1.isConj
          push Not at hi
          have hz_xy := hwt_xy.eval_eq_zero_of_gt_type (FOFormula.isSafe_of_isConj hconj_xy) hcons
            (hfv_xy ▸ Finset.mem_insert_self x {y}) (ν := Function.update (fun _ => j) x i)
            (by simpa [Function.update_self, MatInstance.dim_eq,
              SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                SchemaEncoding.toMatInstance_matVal] using hi)
          rw [FOFormula.bigAnd_eval db hnexy] at hz_xy
          rw [hz_xy, mul_zero]
    · -- Subcase 3b: `y ∈ f → x ∈ f`, so `fsy = []` and `fsxy ≠ []`.
      have hfsy_nil : fsy = [] := by
        refine List.filter_eq_nil_iff.mpr fun f hf => ?_
        simp only [decide_eq_true_eq]
        intro hfy
        have hxin : x ∈ f.freeVars := hno_y f hf (hfy ▸ Finset.mem_singleton_self y)
        exact ne_of_lt hxy (Finset.mem_singleton.mp (hfy ▸ hxin))
      have hnexy : fsxy ≠ [] := by
        intro hemp
        rcases (FOFormula.mem_bigAnd_freeVars hne).mp
          (hxyf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) with ⟨f, hf, hyf⟩
        have hxf : x ∈ f.freeVars := hno_y f hf hyf
        have hfeq : f.freeVars = {x, y} := Finset.Subset.antisymm (hxyf ▸ hsub f hf) (by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hxf
          · exact (Finset.mem_singleton.mp hw') ▸ hyf)
        have hmem : f ∈ fsxy := List.mem_filter.mpr ⟨hf, decide_eq_true hfeq⟩
        rw [hemp] at hmem; exact List.not_mem_nil hmem
      rcases fold_same_freeVars_to_simpleLang enc hnexy
        (fun f hf => hsimp f (hmemxy f hf).1)
        (fun f hf => hwt_mem f (hmemxy f hf).1)
        (fun f hf => (hmemxy f hf).2) with ⟨exy, hsxy, hsimxy⟩
      have hfv_xy : (FOFormula.bigAnd fsxy).freeVars = {x, y} :=
        bigAnd_freeVars_eq_of_all hnexy fun f hf => (hmemxy f hf).2
      rcases hsimxy.2.2 x y hxy hfv_xy with ⟨htxy, hevxy⟩
      rcases absorb_closed_list enc
        (fun f hf => hsimp f (hmem₀ f hf).1)
        (fun f hf => hwt_mem f (hmem₀ f hf).1)
        (fun f hf => (hmem₀ f hf).2) hsxy htxy with ⟨e1, hs1, ht1, hev1⟩
      by_cases hfsx_nil : fsx = []
      · refine ⟨e1, .simple hs1, fun h => absurd h hcard_not_le1,
          exprSimulatesFormula_of_pair hxy hxyf ht1 fun K _ db hcons i j => ?_⟩
        rw [hev1 K db hcons (Function.update (fun _ => j) x i) i j, hevxy K db hcons i j,
          FOFormula.bigAnd_eval db hne, FOFormula.bigAnd_eval db hnexy,
          hfour_prod K db (Function.update (fun _ => j) x i), hfsx_nil, hfsy_nil]
        simp
      · rcases fold_same_freeVars_to_simpleLang enc hfsx_nil
          (fun f hf => hsimp f (hmemx f hf).1)
          (fun f hf => hwt_mem f (hmemx f hf).1)
          (fun f hf => (hmemx f hf).2) with ⟨ex, hsx, hsimx⟩
        have hfv_x : (FOFormula.bigAnd fsx).freeVars = {x} :=
          bigAnd_freeVars_eq_of_all hfsx_nil fun f hf => (hmemx f hf).2
        rcases hsimx.2.1 x hfv_x with ⟨htx, hevx⟩
        refine ⟨.hadamard e1 (.mul ex (.trans (.ones (τ y)))),
          .colExpand hs1 hsx hτy, fun h => absurd h hcard_not_le1,
          exprSimulatesFormula_of_pair hxy hxyf
            (.hadamard ht1 (.mul htx (.trans (.ones hτy)))) fun K _ db hcons i j => ?_⟩
        rw [MatlangExpr.evalEntry_hadamard, evalEntry_mul_ones_trans_col htx hτy,
          hevx K db hcons i 1, hev1 K db hcons (Function.update (fun _ => j) x i) i j,
          hevxy K db hcons i j, FOFormula.bigAnd_eval db hne,
          hfour_prod K db (Function.update (fun _ => j) x i), hfsy_nil]
        simp only [↓reduceIte, List.map_nil, List.prod_nil, mul_one,
          FOFormula.bigAnd_eval db hfsx_nil, FOFormula.bigAnd_eval db hnexy]
        have hx_congr : (fsx.map (fun f => f.eval db (fun _ => i))).prod =
            (fsx.map (fun f => f.eval db (Function.update (fun _ => j) x i))).prod := by
          rw [← FOFormula.bigAnd_eval db hfsx_nil, ← FOFormula.bigAnd_eval db hfsx_nil]
          exact FOFormula.eval_congr db fun w hw => by
            rw [hfv_x, Finset.mem_singleton] at hw; subst hw; simp
        rw [hx_congr]
        by_cases hj : j ≤ (enc.toMatInstance db).dim (τ y) hτy
        · simp only [hj, ↓reduceIte]; ac_rfl
        · simp only [hj, ↓reduceIte, mul_zero]
          have hwt_xy : WellTypedFormula enc (FOFormula.bigAnd fsxy) τ :=
            bigAnd_wellTyped hnexy fun f hf => hwt_mem f (hmemxy f hf).1
          have hconj_xy : (FOFormula.bigAnd fsxy).IsConj :=
            FOFormula.bigAnd_isConj hnexy fun f hf => (hsimp f (hmemxy f hf).1).1.isConj
          push Not at hj
          have hz_xy := hwt_xy.eval_eq_zero_of_gt_type (FOFormula.isSafe_of_isConj hconj_xy) hcons
            (hfv_xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            (ν := Function.update (fun _ => j) x i)
            (by simpa [Function.update_of_ne (ne_of_gt hxy), MatInstance.dim_eq,
              SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                SchemaEncoding.toMatInstance_matVal] using hj)
          rw [FOFormula.bigAnd_eval db hnexy] at hz_xy
          rw [hz_xy, mul_zero]
    · -- Subcase 3c: no `f ∈ fs` has both `x` and `y`, so `fsxy = []`, `fsx ≠ []`, `fsy ≠ []`.
      have hfsxy_nil : fsxy = [] := by
        refine List.filter_eq_nil_iff.mpr fun f hf => ?_
        simp only [decide_eq_true_eq]
        intro hfxy
        exact hno_xy f hf ⟨hfxy ▸ Finset.mem_insert_self x {y},
          hfxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
      have hnex : fsx ≠ [] := by
        intro hemp
        rcases (FOFormula.mem_bigAnd_freeVars hne).mp
          (hxyf ▸ Finset.mem_insert_self x {y}) with ⟨f, hf, hxf⟩
        have hny : y ∉ f.freeVars := fun hyf => hno_xy f hf ⟨hxf, hyf⟩
        have hfeq : f.freeVars = {x} := by
          ext w; constructor
          · intro hw
            rcases Finset.mem_insert.mp (hxyf ▸ hsub f hf hw) with rfl | hw'
            · exact Finset.mem_singleton_self _
            · exact absurd ((Finset.mem_singleton.mp hw') ▸ hw) hny
          · intro hw; exact (Finset.mem_singleton.mp hw) ▸ hxf
        have hmem : f ∈ fsx := List.mem_filter.mpr ⟨hf, decide_eq_true hfeq⟩
        rw [hemp] at hmem; exact List.not_mem_nil hmem
      have hney : fsy ≠ [] := by
        intro hemp
        rcases (FOFormula.mem_bigAnd_freeVars hne).mp
          (hxyf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) with ⟨f, hf, hyf⟩
        have hnx : x ∉ f.freeVars := fun hxf => hno_xy f hf ⟨hxf, hyf⟩
        have hfeq : f.freeVars = {y} := by
          ext w; constructor
          · intro hw
            rcases Finset.mem_insert.mp (hxyf ▸ hsub f hf hw) with rfl | hw'
            · exact absurd hw hnx
            · exact hw'
          · intro hw; exact (Finset.mem_singleton.mp hw) ▸ hyf
        have hmem : f ∈ fsy := List.mem_filter.mpr ⟨hf, decide_eq_true hfeq⟩
        rw [hemp] at hmem; exact List.not_mem_nil hmem
      rcases fold_same_freeVars_to_simpleLang enc hnex
        (fun f hf => hsimp f (hmemx f hf).1)
        (fun f hf => hwt_mem f (hmemx f hf).1)
        (fun f hf => (hmemx f hf).2) with ⟨ex, hsx, hsimx⟩
      rcases fold_same_freeVars_to_simpleLang enc hney
        (fun f hf => hsimp f (hmemy f hf).1)
        (fun f hf => hwt_mem f (hmemy f hf).1)
        (fun f hf => (hmemy f hf).2) with ⟨ey, hsy, hsimy⟩
      have hfv_x : (FOFormula.bigAnd fsx).freeVars = {x} :=
        bigAnd_freeVars_eq_of_all hnex fun f hf => (hmemx f hf).2
      have hfv_y : (FOFormula.bigAnd fsy).freeVars = {y} :=
        bigAnd_freeVars_eq_of_all hney fun f hf => (hmemy f hf).2
      rcases hsimx.2.1 x hfv_x with ⟨htx, hevx⟩
      rcases hsimy.2.1 y hfv_y with ⟨hty, hevy⟩
      rcases absorb_closed_list enc
        (fun f hf => hsimp f (hmem₀ f hf).1)
        (fun f hf => hwt_mem f (hmem₀ f hf).1)
        (fun f hf => (hmem₀ f hf).2) hsx htx with ⟨ex', hsx', htx', hevx'⟩
      refine ⟨.hadamard (.mul (.ones (τ x)) (.trans ey)) (.mul ex' (.trans (.ones (τ y)))),
        .bothExpand (.trans hsy) hsx' hτx hτy, fun h => absurd h hcard_not_le1,
        exprSimulatesFormula_of_pair hxy hxyf
          (.hadamard (.mul (.ones hτx) (.trans hty)) (.mul htx' (.trans (.ones hτy))))
          fun K _ db hcons i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, evalEntry_ones_mul_trans_col hty hτx,
        evalEntry_mul_ones_trans_col htx' hτy, hevy K db hcons j 1,
        hevx' K db hcons (Function.update (fun _ => j) x i) i 1, hevx K db hcons i 1,
        FOFormula.bigAnd_eval db hne, hfour_prod K db (Function.update (fun _ => j) x i),
        hfsxy_nil]
      simp only [↓reduceIte, List.map_nil, List.prod_nil, mul_one,
        FOFormula.bigAnd_eval db hnex, FOFormula.bigAnd_eval db hney]
      have hx_congr : (fsx.map (fun f => f.eval db (fun _ => i))).prod =
          (fsx.map (fun f => f.eval db (Function.update (fun _ => j) x i))).prod := by
        rw [← FOFormula.bigAnd_eval db hnex, ← FOFormula.bigAnd_eval db hnex]
        exact FOFormula.eval_congr db fun w hw => by
          rw [hfv_x, Finset.mem_singleton] at hw; subst hw; simp
      have hy_congr : (fsy.map (fun f => f.eval db (fun _ => j))).prod =
          (fsy.map (fun f => f.eval db (Function.update (fun _ => j) x i))).prod := by
        rw [← FOFormula.bigAnd_eval db hney, ← FOFormula.bigAnd_eval db hney]
        exact FOFormula.eval_congr db fun w hw => by
          rw [hfv_y, Finset.mem_singleton] at hw; subst hw
          simp [Function.update_of_ne (ne_of_gt hxy)]
      rw [hx_congr, hy_congr]
      by_cases hi : i ≤ (enc.toMatInstance db).dim (τ x) hτx
      · by_cases hj : j ≤ (enc.toMatInstance db).dim (τ y) hτy
        · simp only [hi, hj, ↓reduceIte]; ac_rfl
        · simp only [hi, hj, ↓reduceIte, mul_zero]
          have hwt_y : WellTypedFormula enc (FOFormula.bigAnd fsy) τ :=
            bigAnd_wellTyped hney fun f hf => hwt_mem f (hmemy f hf).1
          have hconj_y : (FOFormula.bigAnd fsy).IsConj :=
            FOFormula.bigAnd_isConj hney fun f hf => (hsimp f (hmemy f hf).1).1.isConj
          push Not at hj
          have hz_y := hwt_y.eval_eq_zero_of_gt_type (FOFormula.isSafe_of_isConj hconj_y) hcons
            (hfv_y ▸ Finset.mem_singleton_self y) (ν := Function.update (fun _ => j) x i)
            (by simpa [Function.update_of_ne (ne_of_gt hxy), MatInstance.dim_eq,
              SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
                SchemaEncoding.toMatInstance_matVal] using hj)
          rw [FOFormula.bigAnd_eval db hney] at hz_y
          rw [hz_y, mul_zero]
      · simp only [hi, ↓reduceIte, zero_mul]
        have hwt_x : WellTypedFormula enc (FOFormula.bigAnd fsx) τ :=
          bigAnd_wellTyped hnex fun f hf => hwt_mem f (hmemx f hf).1
        have hconj_x : (FOFormula.bigAnd fsx).IsConj :=
          FOFormula.bigAnd_isConj hnex fun f hf => (hsimp f (hmemx f hf).1).1.isConj
        push Not at hi
        have hz_x := hwt_x.eval_eq_zero_of_gt_type (FOFormula.isSafe_of_isConj hconj_x) hcons
          (hfv_x ▸ Finset.mem_singleton_self x) (ν := Function.update (fun _ => j) x i)
          (by simpa [Function.update_self, MatInstance.dim_eq,
            SchemaEncoding.toMatInstance_sizeVal, SchemaEncoding.toMatInstance_dim,
            SchemaEncoding.toMatInstance_matVal] using hi)
        rw [FOFormula.bigAnd_eval db hnex] at hz_x
        rw [hz_x, mul_zero, zero_mul]

end FO2HToQhLang

end

end Papers.arxiv_2310_04118
