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

public import Papers.arxiv_2310_04118.FO2HToQhLang
public import Papers.arxiv_2310_04118.FcLangToFO2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith

/-!
# Translation from `simple-MATLANG` to `simple-FO^∧_2`

This module formalizes the `simple-MATLANG` to `simple-FO^∧_2` translation of Section 5.2 and
Appendix A.4 of `arXiv:2310.04118`:
- `simpleLang_smul_not_simpleFO2_counterexample`: compiling counterexample showing that when
  scalar multiplication `×` is present in `simple-MATLANG`, `S × A` (`S : (1, 1)`, `A : (α, β)`)
  cannot be simulated by any single `simple-FO^∧_2` formula with `free(φ) = {x, y}`.
- `simpleLang_to_foSimp_with_closed`: every well-typed `simple-MATLANG` expression `e` decomposes
  into a list `fs₀` of closed `simple-FO^∧_2` formulas (empty whenever `e` is scalar-free) plus a
  main `simple-FO^∧_2` formula `φ`.
- `prop_from_simpleLang_to_foSimp`: sharp form of `prop:from-simpleLang-to-foSimp` for
  scalar-free `simple-MATLANG` expressions.
-/

namespace Papers.arxiv_2310_04118

public section

section SimpleLangToFO2

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Helper: every `IsSimpleFO2Core` formula `φ` with `freeVars = {x, y}` (`x ≠ y`) and
`allVars ⊆ {x, y}` is quantifier-free; substituting `y ↦ x` produces a `simple-FO^∧_2` formula
with `freeVars = {x}` and `allVars ⊆ {x, y}` computing `φ` on the diagonal `(x ↦ i, y ↦ i)`. -/
private theorem isSimpleFO2Core_subst_diag {φ : FOFormula arity C} {x y : Var} (hxy : x ≠ y)
    (hcore : φ.IsSimpleFO2Core) (hfv : φ.freeVars = {x, y}) (hall : φ.allVars ⊆ {x, y}) :
    let φ' := φ.renameVar (Function.update id y x)
    φ'.IsSimpleFO2Core ∧ φ'.freeVars = {x} ∧ φ'.allVars ⊆ {x, y} ∧
      ∀ (Voc : Vocab arity C) (K : Type) [CommSemiring K] (db : Database K Voc) (i : ℕ+),
        φ'.eval db (fun _ => i) = φ.eval db (Function.update (fun _ => i) x i) := by
  induction hcore with
  | @rel r args hb =>
    set f : Var → Var := Function.update id y x
    have hfv' : (FOFormula.rel (C := C) r (f ∘ args)).freeVars = {x} := by
      ext w; simp only [FOFormula.freeVars_rel,
        Finset.mem_image, Finset.mem_univ, true_and,
        Function.comp_apply, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have hk : args k ∈ ({x, y} : Finset Var) := by
          rw [← hfv]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
        rcases Finset.mem_insert.mp hk with hkx | hky
        · rw [hkx]; simp [f, Function.update_of_ne hxy]
        · rw [Finset.mem_singleton.mp hky]; simp [f]
      · intro hwx; rw [hwx]
        have hx : x ∈ (FOFormula.rel (C := C) r args).freeVars :=
          hfv ▸ Finset.mem_insert_self x {y}
        rcases Finset.mem_image.mp hx with ⟨k, _, hkx⟩
        exact ⟨k, by rw [hkx]; simp [f, Function.update_of_ne hxy]⟩
    refine ⟨.rel hb, hfv', ?_, fun _ _ _ db i => ?_⟩
    · change (FOFormula.rel (C := C) r (f ∘ args)).freeVars ⊆ {x, y}
      rw [hfv']; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y})
    · simp only [FOFormula.renameVar_rel,
      FOFormula.eval_rel,
      Function.update_eq_self]
      split_ifs with hr
      · congr 1
      · rfl
  | le v c =>
    exfalso
    have hc := congrArg Finset.card hfv
    rw [FOFormula.freeVars_le, Finset.card_singleton, Finset.card_pair hxy] at hc; omega
  | @ex z ψ _ _ =>
    exfalso
    have hz_all : z ∈ ({x, y} : Finset Var) := hall (Finset.mem_insert_self z _)
    have hz_not_fv : z ∉ (FOFormula.ex z ψ).freeVars := by simp
    exact hz_not_fv (hfv ▸ hz_all)
  | @and φ₁ φ₂ _ _ heq ih₁ ih₂ =>
    have hfv₁ : φ₁.freeVars = {x, y} := by
      change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hfv
      rw [← heq, Finset.union_idempotent] at hfv; exact hfv
    have hfv₂ : φ₂.freeVars = {x, y} := heq.symm.trans hfv₁
    have hall₁ : φ₁.allVars ⊆ {x, y} := Finset.subset_union_left.trans hall
    have hall₂ : φ₂.allVars ⊆ {x, y} := Finset.subset_union_right.trans hall
    rcases ih₁ hfv₁ hall₁ with ⟨hc₁, hf₁, ha₁, hev₁⟩
    rcases ih₂ hfv₂ hall₂ with ⟨hc₂, hf₂, ha₂, hev₂⟩
    refine ⟨.and hc₁ hc₂ (hf₁.trans hf₂.symm),
      by simp [hf₁, hf₂],
      by simp [ha₁, ha₂],
      fun Voc K _ db i => ?_⟩
    simp only [FOFormula.renameVar_and,
      FOFormula.eval_and]
    rw [hev₁ Voc K db i, hev₂ Voc K db i]

/-- Helper: every `IsSimpleFO2Core` formula `φ` with `freeVars = {x, y}` (`x ≠ y`) and
`allVars ⊆ {x, y}` has the same value on any two databases agreeing on all relations of
arity `≥ 1` (in particular, it cannot depend on any nullary relation). -/
private theorem isSimpleFO2Core_indep_nullary_of_pair {K : Type*} [CommSemiring K]
    (db₁ db₂ : Database K Voc)
    (hrel : ∀ (r : R) (hr : r ∈ Voc.rels), arity r ≠ 0 → db₁.relVal r hr = db₂.relVal r hr)
    {φ : FOFormula arity C} {x y : Var} (hxy : x ≠ y)
    (hcore : φ.IsSimpleFO2Core) (hfv : φ.freeVars = {x, y}) (hall : φ.allVars ⊆ {x, y})
    (ν : Var → ℕ+) :
    φ.eval db₁ ν = φ.eval db₂ ν := by
  induction hcore with
  | @rel r args hb =>
    simp only [FOFormula.eval_rel]
    split_ifs with hr
    · have har0 : arity r ≠ 0 := by
        intro h0
        have hfv0 : (FOFormula.rel (C := C) r args).freeVars = ∅ := by
          ext w; simp only [FOFormula.freeVars_rel,
            Finset.mem_image, Finset.mem_univ,
            true_and,
            Finset.notMem_empty, iff_false, not_exists]
          intro k; exact absurd k.isLt (by omega)
        rw [hfv0] at hfv; exact Finset.insert_ne_empty x {y} hfv.symm
      rw [hrel r hr har0]
    · rfl
  | le v c =>
    exfalso
    have hc := congrArg Finset.card hfv
    rw [FOFormula.freeVars_le, Finset.card_singleton, Finset.card_pair hxy] at hc; omega
  | @ex z ψ _ _ =>
    exfalso
    have hz_all : z ∈ ({x, y} : Finset Var) := hall (Finset.mem_insert_self z _)
    have hz_not_fv : z ∉ (FOFormula.ex z ψ).freeVars := by simp
    exact hz_not_fv (hfv ▸ hz_all)
  | @and φ₁ φ₂ _ _ heq ih₁ ih₂ =>
    have hfv₁ : φ₁.freeVars = {x, y} := by
      change φ₁.freeVars ∪ φ₂.freeVars = {x, y} at hfv
      rw [← heq, Finset.union_idempotent] at hfv; exact hfv
    have hfv₂ : φ₂.freeVars = {x, y} := heq.symm.trans hfv₁
    simp only [FOFormula.eval_and]
    rw [ih₁ hfv₁ (Finset.subset_union_left.trans hall),
      ih₂ hfv₂ (Finset.subset_union_right.trans hall)]

/-- **Counterexample to literal `prop:from-simpleLang-to-foSimp` with scalar multiplication `×`**:
Over every nontrivial commutative semiring `K`, for the schema with a scalar matrix `S : (1, 1)`
(encoded as a nullary relation) and a binary matrix `A : (α, α)` (`α ≠ 1`), the `simple-MATLANG`
expression `e = S × A` is non-diagonal of type `(α, α)` (`α ≠ 1`), yet NO `simple-FO^∧_2` formula
`φ` with `freeVars = {x, y}` (`x ≠ y`) can simulate `e` on all instances over `K`. -/
public theorem simpleLang_smul_not_simpleFO2_counterexample
    (K : Type*) [CommSemiring K] [Nontrivial K] {x y : Var} (hxy : x ≠ y) :
    ∃ (Sch : MatSchema Bool Unit)
      (arity : Bool → ℕ) (Voc : Vocab arity Unit) (enc : SchemaEncoding Sch Voc)
      (e : MatlangExpr Bool Unit),
      e.IsSimple Sch ∧ e.HasType Sch (.sym (), .sym ()) ∧ ¬ e.IsDiagonal K Sch ∧
      ¬ ∃ φ : FOFormula arity Unit, φ.IsSimpleFO2 ∧ φ.freeVars = {x, y} ∧
          ∀ (I : MatInstance K Sch) (i j : ℕ+),
            e.evalEntry I i j = φ.eval (enc.toDatabase I) (Function.update (fun _ => j) x i) := by
  let Sch : MatSchema Bool Unit :=
    { mats := {false, true}
      sizes := {.one, .sym ()}
      one_mem := by simp
      typeOf := fun b => if b then (.sym (), .sym ()) else (.one, .one)
      type_mem := fun b _ => by cases b <;> simp }
  let arity : Bool → ℕ := fun b => if b then 2 else 0
  let Voc : Vocab arity Unit :=
    { rels := {false, true}
      consts := {.one, .sym ()}
      one_mem := by simp }
  let toC : SizeSym Unit → ConstSym Unit
    | .one => .one
    | .sym u => .sym u
  let toS : ConstSym Unit → SizeSym Unit
    | .one => .one
    | .sym u => .sym u
  let enc : SchemaEncoding Sch Voc :=
    { relOf := id
      matOf := id
      constOf := toC
      sizeOf := toS
      relOf_mem := fun h => h
      matOf_mem := fun h => h
      constOf_mem := fun {α} h => by cases α <;> simp [Sch, Voc, toC] at h ⊢
      sizeOf_mem := fun {c} h => by cases c <;> simp [Sch, Voc, toS] at h ⊢
      relOf_matOf := fun _ => rfl
      matOf_relOf := fun _ => rfl
      constOf_sizeOf := fun {c} _ => by cases c <;> rfl
      sizeOf_constOf := fun {α} _ => by cases α <;> rfl
      constOf_one := rfl
      sizeOf_one := rfl
      arity_le_two := fun {r} _ => by cases r <;> decide
      nullary_isScalar := fun {r} _ h0 => by cases r <;> simp [Sch, arity,
        MatType.IsScalar_eq] at h0 ⊢
      unary_isVector := fun {r} _ h1 => by cases r <;> simp [arity] at h1 }
  let e : MatlangExpr Bool Unit := .smul (.mat false) (.mat true)
  have hs : e.IsSimple Sch := .smul (.mat (by simp [Sch])) (.mat (by simp [Sch]))
  have ht : e.HasType Sch (.sym (), .sym ()) :=
    .smul
      (by
        change MatlangExpr.HasType Sch (.mat false) (Sch.typeOf false)
        exact .mat (by simp [Sch]))
      (by
        change MatlangExpr.HasType Sch (.mat true) (Sch.typeOf true)
        exact .mat (by simp [Sch]))
  have hnd : ¬ e.IsDiagonal K Sch := by
    rw [MatlangExpr.isDiagonal_iff_hasDiagFactor hs.toSimpFc ht]
    simp [e, MatlangExpr.hasDiagFactor_mat,

      MatlangExpr.hasDiagFactor_smul]
  refine ⟨Sch, arity, Voc, enc, e, hs, ht, hnd, ?_⟩
  rintro ⟨φ, ⟨hcore, hcard⟩, hfv, hsim⟩
  have hall : φ.allVars ⊆ {x, y} := by
    have hsub : ({x, y} : Finset Var) ⊆ φ.allVars := hfv ▸ FOFormula.freeVars_subset_allVars φ
    have heq : ({x, y} : Finset Var) = φ.allVars :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy]; exact hcard)
    exact heq ▸ Finset.Subset.refl _
  let I₀ : MatInstance K Sch :=
    { sizeVal := fun _ _ => 1
      sizeVal_one := rfl
      matVal := fun b _ => Matrix.of fun _ _ => if b then (1 : K) else 0 }
  let I₁ : MatInstance K Sch :=
    { sizeVal := fun _ _ => 1
      sizeVal_one := rfl
      matVal := fun _ _ => Matrix.of fun _ _ => (1 : K) }
  have hrel : ∀ (r : Bool) (hr : r ∈ Voc.rels), arity r ≠ 0 →
      (enc.toDatabase I₀).relVal r hr = (enc.toDatabase I₁).relVal r hr := by
    intro r hr har0
    cases r
    · exact absurd rfl har0
    · ext tup
      simp only [SchemaEncoding.toDatabase_relVal_apply, I₀,
        I₁, MatInstance.entry_eq, enc]
      split_ifs <;> rfl
  have heq_eval := isSimpleFO2Core_indep_nullary_of_pair (enc.toDatabase I₀) (enc.toDatabase I₁)
    hrel hxy hcore hfv hall (Function.update (fun _ => (1 : ℕ+)) x 1)
  have h0 := hsim I₀ 1 1
  have h1 := hsim I₁ 1 1
  have hmemF : false ∈ Sch.mats := by simp [Sch]
  have hmemT : true ∈ Sch.mats := by simp [Sch]
  have hv0 : e.evalEntry I₀ 1 1 = 0 := by
    rw [show e = .smul (.mat false) (.mat true) from rfl, MatlangExpr.evalEntry_smul,
      MatlangExpr.evalEntry_mat I₀ hmemF, MatlangExpr.evalEntry_mat I₀ hmemT]
    simp only [I₀, MatInstance.entry_eq, MatInstance.dim_eq, Bool.false_eq_true, ↓reduceIte]
    exact zero_mul 1
  have hv1 : e.evalEntry I₁ 1 1 = 1 := by
    rw [show e = .smul (.mat false) (.mat true) from rfl, MatlangExpr.evalEntry_smul,
      MatlangExpr.evalEntry_mat I₁ hmemF, MatlangExpr.evalEntry_mat I₁ hmemT]
    simp only [I₁, MatInstance.entry_eq, MatInstance.dim_eq]
    exact one_mul 1
  rw [hv0] at h0; rw [hv1] at h1
  exact zero_ne_one (h0.trans (heq_eval.trans h1.symm))

/-- Inductive simulation invariant for `simpleLang_to_foSimp_with_closed`:
a list `fs₀` of closed `simple-FO^∧_2` formulas plus a main `simple-FO^∧_2` formula `φ` (all using
variables in `{x, y}` and vocabulary `Voc`) compute `e : t` entrywise on its non-trivial indices,
uniformly over every `CommSemiring K`, with `φ` itself vanishing out of bounds. -/
@[expose] public def SimpleSimulatesExpr (enc : SchemaEncoding Sch Voc) (x y : Var)
    (e : MatlangExpr M S) (t : MatType S) (ht : e.HasType Sch t)
    (fs₀ : List (FOFormula arity C)) (φ : FOFormula arity C) : Prop :=
  (∀ f ∈ fs₀, f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧ f.freeVars = ∅) ∧
  φ.IsSimpleFO2 ∧ φ.OverVoc Voc ∧ φ.allVars ⊆ {x, y} ∧
  (t.1 = .one ∧ t.2 = .one →
    φ.freeVars = ∅ ∧
    ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch),
      e.evalEntry I 1 1 =
        (fs₀.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
          φ.eval (enc.toDatabase I) (fun _ => 1)) ∧
  (t.1 ≠ .one ∧ t.2 = .one →
    φ.freeVars = {x} ∧
    (∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
      I.dim t.1 ht.sizes_mem.1 < i → φ.eval (enc.toDatabase I) (fun _ => i) = 0) ∧
    ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
      e.evalEntry I i 1 =
        (fs₀.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
          φ.eval (enc.toDatabase I) (fun _ => i)) ∧
  (t.1 = .one ∧ t.2 ≠ .one →
    φ.freeVars = {y} ∧
    (∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (j : ℕ+),
      I.dim t.2 ht.sizes_mem.2 < j → φ.eval (enc.toDatabase I) (fun _ => j) = 0) ∧
    ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (j : ℕ+),
      e.evalEntry I 1 j =
        (fs₀.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
          φ.eval (enc.toDatabase I) (fun _ => j)) ∧
  (t.1 ≠ .one ∧ t.2 ≠ .one ∧ e.hasDiagFactor = true →
    φ.freeVars = {x} ∧
    (∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
      I.dim t.1 ht.sizes_mem.1 < i → φ.eval (enc.toDatabase I) (fun _ => i) = 0) ∧
    ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
      e.evalEntry I i i =
        (fs₀.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
          φ.eval (enc.toDatabase I) (fun _ => i)) ∧
  (t.1 ≠ .one ∧ t.2 ≠ .one ∧ e.hasDiagFactor = false →
    φ.freeVars = {x, y} ∧
    (∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
      (I.dim t.1 ht.sizes_mem.1 < i ∨ I.dim t.2 ht.sizes_mem.2 < j) →
        φ.eval (enc.toDatabase I) (Function.update (fun _ => j) x i) = 0) ∧
    ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
      e.evalEntry I i j =
        (fs₀.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
          φ.eval (enc.toDatabase I) (Function.update (fun _ => j) x i))

/-- Helper: `evalEntry` of a typed expression with first dimension `.one` vanishes for `i ≠ 1`. -/
public theorem evalEntry_eq_zero_of_fst_one {K : Type*} [CommSemiring K]
    {e : MatlangExpr M S} {t : MatType S} (I : MatInstance K Sch)
    (ht : e.HasType Sch t) (h1 : t.1 = .one) {i j : ℕ+} (hi : i ≠ 1) :
    e.evalEntry I i j = 0 := by
  refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht fun h => hi ?_
  have hd : I.dim t.1 ht.sizes_mem.1 = 1 := by
    have : I.dim t.1 ht.sizes_mem.1 = I.dim .one Sch.one_mem := by congr 1
    rw [this]; exact I.sizeVal_one
  exact le_antisymm (hd ▸ h.1) one_le

/-- Helper: `evalEntry` of a typed expression with second dimension `.one` vanishes for `j ≠ 1`. -/
public theorem evalEntry_eq_zero_of_snd_one {K : Type*} [CommSemiring K]
    {e : MatlangExpr M S} {t : MatType S} (I : MatInstance K Sch)
    (ht : e.HasType Sch t) (h2 : t.2 = .one) {i j : ℕ+} (hj : j ≠ 1) :
    e.evalEntry I i j = 0 := by
  refine MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I ht fun h => hj ?_
  have hd : I.dim t.2 ht.sizes_mem.2 = 1 := by
    have : I.dim t.2 ht.sizes_mem.2 = I.dim .one Sch.one_mem := by congr 1
    rw [this]; exact I.sizeVal_one
  exact le_antisymm (hd ▸ h.2) one_le

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: `IsSimpleFO2` from `IsSimpleFO2Core` and `allVars ⊆ {x, y}`. -/
public theorem isSimpleFO2_of_subset_pair {φ : FOFormula arity C} {x y : Var} (hxy : x ≠ y)
    (hc : φ.IsSimpleFO2Core) (hall : φ.allVars ⊆ {x, y}) : φ.IsSimpleFO2 :=
  ⟨hc, (Finset.card_le_card hall).trans (Finset.card_pair hxy).le⟩

/-- Helper: swap variables `x` and `y` in an `IsSimpleFO2` formula with `allVars ⊆ {x, y}`. -/
public theorem simpleFO2_swap {φ : FOFormula arity C} {x y : Var} (hxy : x ≠ y)
    (hs : φ.IsSimpleFO2) (hov : φ.OverVoc Voc) (hall : φ.allVars ⊆ {x, y}) :
    let π := Equiv.swap x y
    let φ' := φ.renameVar π
    φ'.IsSimpleFO2 ∧ φ'.OverVoc Voc ∧ φ'.allVars ⊆ {x, y} ∧
      φ'.freeVars = φ.freeVars.image π ∧
      ∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
        φ'.eval db ν = φ.eval db (ν ∘ π) := by
  set π := Equiv.swap x y
  have hall' : (φ.renameVar π).allVars ⊆ {x, y} := by
    rw [FOFormula.renameVar_allVars]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rcases Finset.mem_insert.mp (hall hu) with rfl | hu'
    · simp [π]
    · rw [Finset.mem_singleton.mp hu']; simp [π]
  exact ⟨isSimpleFO2_of_subset_pair hxy (hs.1.renameVar_of_inj π.injective) hall',
    FOFormula.renameVar_overVoc π hov, hall',
    FOFormula.renameVar_freeVars_of_inj π.injective φ,
    fun K _ db ν => FOFormula.eval_renameVar_of_bijective db π.bijective φ ν⟩

/-- Helper: evaluate `∃ x. (x ≤ 1)` to `1` on any database `db`. -/
private theorem eval_ex_le_one {K : Type*} [CommSemiring K] (db : Database K Voc)
    (x : Var) (ν : Var → ℕ+) :
    (FOFormula.ex (arity := arity) x (.le x .one)).eval db ν = 1 := by
  have hx : x ∈ (FOFormula.le (arity := arity) x (.one : ConstSym C)).freeVars := by
    simp
  simp only [FOFormula.eval_le,
    FOFormula.eval_ex, hx, ↓reduceIte, Voc.one_mem, ↓reduceDIte, Database.constVal_one]
  rw [finsum_pnat_eq_sum_fin 1 _ fun d hd => by
    have : ¬ d ≤ (1 : ℕ+) := not_le.mpr hd
    simp [this]]
  rw [sum_fin_congr (PNat.val_ofNat 1)
      (fun k => if Function.update ν x (succPNat k) x ≤ 1 then (1 : K) else 0),
    Fin.sum_univ_one]
  simp

/-- Helper: `.mat A` case of `simpleLang_to_foSimp_with_closed`. -/
private theorem simple_to_foSimp_mat (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {A : M} (hA : A ∈ Sch.mats) :
    ∃ φ : FOFormula arity C,
      SimpleSimulatesExpr enc x y (.mat A) (Sch.typeOf A) (.mat hA) [] φ := by
  let r := enc.relOf A
  have hr : r ∈ Voc.rels := enc.relOf_mem hA
  have hmr : enc.matOf r = A := enc.matOf_relOf hA
  have har : arity r ≤ 2 := enc.arity_le_two hr
  have hdiag : (MatlangExpr.mat (S := S) A).hasDiagFactor = false := rfl
  by_cases h0 : arity r = 0
  · have hsc : (Sch.typeOf A).IsScalar := hmr ▸ enc.nullary_isScalar hr h0
    have h1 : (Sch.typeOf A).1 = .one := congrArg Prod.fst hsc
    have h2 : (Sch.typeOf A).2 = .one := congrArg Prod.snd hsc
    let atom : FOFormula arity C := .rel r (fun k => absurd k.isLt (by omega))
    have hfv : atom.freeVars = ∅ := by
      ext w; simp only [atom, FOFormula.freeVars_rel,
        Finset.mem_image,
        Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists]
      intro k; exact absurd k.isLt (by omega)
    have hall : atom.allVars ⊆ {x, y} := by
      change atom.freeVars ⊆ {x, y}; rw [hfv]; exact Finset.empty_subset _
    refine ⟨atom, fun _ h => absurd h (List.not_mem_nil),
      isSimpleFO2_of_subset_pair hxy (.rel har) hall, hr, hall, ?_,
      fun h => absurd h1 h.1, fun h => absurd h2 h.2,
      fun h => absurd h1 h.1, fun h => absurd h1 h.1⟩
    intro _
    refine ⟨hfv, fun K _ I => ?_⟩
    simp only [List.map_nil, List.prod_nil, one_mul, MatlangExpr.evalEntry_mat I hA,
      atom, FOFormula.eval_rel,
        hr, ↓reduceDIte, enc.toDatabase_relVal_apply,
      enc.tupleToCoords_zero h0]
    congr 1; exact hmr.symm
  · by_cases h1a : arity r = 1
    · have hvec : (Sch.typeOf A).IsVector := hmr ▸ enc.unary_isVector hr h1a
      have hfv_v : ∀ v : Var,
          (FOFormula.rel (C := C) r (fun _ : Fin (arity r) => v)).freeVars = {v} := fun v => by
        ext w; simp only [FOFormula.freeVars_rel,
          Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
      by_cases h1 : (Sch.typeOf A).1 = .one
      · by_cases h2 : (Sch.typeOf A).2 = .one
        · let φ : FOFormula arity C := .ex x (.rel r (fun _ => x))
          have hfv : φ.freeVars = ∅ := by
            rw [show φ.freeVars = (FOFormula.rel (C := C) r (fun _ => x)).freeVars.erase x from rfl,
              hfv_v]
            simp
          have hall : φ.allVars ⊆ {x, y} := by
            intro w hw
            change w ∈ insert x (FOFormula.rel (C := C) r (fun _ => x)).freeVars at hw
            rw [hfv_v] at hw
            rcases Finset.mem_insert.mp hw with hwx | hw'
            · rw [hwx]; exact Finset.mem_insert_self x {y}
            · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_insert_self x {y}
          refine ⟨φ, fun _ h => absurd h (List.not_mem_nil),
            isSimpleFO2_of_subset_pair hxy (.ex (.rel har)) hall, hr, hall,
            ?_, fun h => absurd h1 h.1, fun h => absurd h2 h.2,
            fun h => absurd h1 h.1, fun h => absurd h1 h.1⟩
          intro _
          refine ⟨hfv, fun K _ I => ?_⟩
          have hxin : x ∈ (FOFormula.rel (arity := arity) (C := C) r (fun _ => x)).freeVars := by
            rw [hfv_v]; exact Finset.mem_singleton_self x
          simp only [List.map_nil, List.prod_nil, one_mul, φ, FOFormula.eval_rel,
            FOFormula.eval_ex, hxin,
            ↓reduceIte,
            hr, ↓reduceDIte, enc.toDatabase_relVal_apply, enc.tupleToCoords_one h1a, hmr, h2,
            MatlangExpr.evalEntry_mat I hA]
          rw [finsum_pnat_eq_sum_fin 1 _ fun d hd => by
            simp only [Function.comp_apply, Function.update_self]
            rw [← MatlangExpr.evalEntry_mat I hA]
            exact evalEntry_eq_zero_of_fst_one I (.mat hA) h1 (ne_of_gt hd)]
          simp only [Function.comp_apply, Function.update_self]
          rw [sum_fin_congr (PNat.val_ofNat 1) (fun k => I.entry A hA (succPNat k) 1),
            Fin.sum_univ_one]
          simp
        · let φ : FOFormula arity C := .rel r (fun _ => y)
          have hfv : φ.freeVars = {y} := hfv_v y
          have hall : φ.allVars ⊆ {x, y} := by
            change φ.freeVars ⊆ {x, y}; rw [hfv]; simp
          have hev_y : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (j : ℕ+),
              (MatlangExpr.mat A).evalEntry I 1 j = φ.eval (enc.toDatabase I) (fun _ => j) :=
            fun K _ I j => by
              simp only [φ, FOFormula.eval_rel,
                hr, ↓reduceDIte, enc.toDatabase_relVal_apply,
                enc.tupleToCoords_one h1a, hmr, h2, ↓reduceIte,
                MatlangExpr.evalEntry_mat I hA, Function.comp_apply]
          refine ⟨φ, fun _ h => absurd h (List.not_mem_nil),
            isSimpleFO2_of_subset_pair hxy (.rel har) hall, hr, hall,
            fun h => absurd h.2 h2, fun h => absurd h1 h.1, ?_,
            fun h => absurd h1 h.1, fun h => absurd h1 h.1⟩
          intro _
          refine ⟨hfv, fun K _ I j hj => ?_, fun K _ I j => by simp [hev_y K I j]⟩
          rw [← hev_y K I j]
          exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h =>
            not_le.mpr hj h.2
      · have h2 : (Sch.typeOf A).2 = .one := hvec.resolve_left h1
        let φ : FOFormula arity C := .rel r (fun _ => x)
        have hfv : φ.freeVars = {x} := hfv_v x
        have hall : φ.allVars ⊆ {x, y} := by
          change φ.freeVars ⊆ {x, y}; rw [hfv]; simp
        have hev_x : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
            (MatlangExpr.mat A).evalEntry I i 1 = φ.eval (enc.toDatabase I) (fun _ => i) :=
          fun K _ I i => by
            simp only [φ, FOFormula.eval_rel,
              hr, ↓reduceDIte, enc.toDatabase_relVal_apply,
              enc.tupleToCoords_one h1a, hmr, h2, ↓reduceIte,
              MatlangExpr.evalEntry_mat I hA, Function.comp_apply]
        refine ⟨φ, fun _ h => absurd h (List.not_mem_nil),
          isSimpleFO2_of_subset_pair hxy (.rel har) hall, hr, hall,
          fun h => absurd h.1 h1, ?_, fun h => absurd h.1 h1,
          fun h => absurd h2 h.2.1, fun h => absurd h2 h.2.1⟩
        intro _
        refine ⟨hfv, fun K _ I i hi => ?_, fun K _ I i => by simp [hev_x K I i]⟩
        rw [← hev_x K I i]
        exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h =>
          not_le.mpr hi h.1
    · have h2a : arity r = 2 := by omega
      let args : Fin (arity r) → Var := fun k => if k.val = 0 then x else y
      let atom : FOFormula arity C := .rel r args
      have hat_fv : atom.freeVars = {x, y} := by
        ext w; simp only [atom, args, FOFormula.freeVars_rel,
          Finset.mem_image,
          Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; split_ifs <;> simp
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by omega⟩, by simp⟩
          · exact ⟨⟨1, by omega⟩, by simp⟩
      have hat_all : atom.allVars ⊆ {x, y} := by
        change atom.freeVars ⊆ {x, y}; rw [hat_fv]
      have hat_eval : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
          atom.eval (enc.toDatabase I) ν = I.entry A hA (ν x) (ν y) := fun K _ I ν => by
        simp only [atom, FOFormula.eval_rel,
          hr, ↓reduceDIte, enc.toDatabase_relVal_apply,
          enc.tupleToCoords_two h2a, hmr, Function.comp_apply, args]
        rfl
      by_cases h1 : (Sch.typeOf A).1 = .one
      · by_cases h2 : (Sch.typeOf A).2 = .one
        · let φ : FOFormula arity C := .ex x (.ex y atom)
          have hy_in : y ∈ atom.freeVars :=
            hat_fv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          have hx_in : x ∈ (FOFormula.ex y atom).freeVars := by
            rw [FOFormula.freeVars_ex, hat_fv]
            exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_insert_self x {y}⟩
          have hfv : φ.freeVars = ∅ := by
            rw [show φ.freeVars = (atom.freeVars.erase y).erase x from rfl, hat_fv]
            ext w; simp [Finset.mem_erase]; tauto
          have hall : φ.allVars ⊆ {x, y} := by
            intro w hw
            simp only [φ,
              FOFormula.allVars_ex, Finset.mem_insert] at hw
            rcases hw with hwx | hwy | hw
            · rw [hwx]; exact Finset.mem_insert_self x {y}
            · rw [hwy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
            · exact hat_all hw
          refine ⟨φ, fun _ h => absurd h (List.not_mem_nil),
            isSimpleFO2_of_subset_pair hxy (.ex (.ex (.rel har))) hall, hr, hall,
            ?_, fun h => absurd h1 h.1, fun h => absurd h2 h.2,
            fun h => absurd h1 h.1, fun h => absurd h1 h.1⟩
          intro _
          refine ⟨hfv, fun K _ I => ?_⟩
          simp only [List.map_nil, List.prod_nil, one_mul, φ,
            FOFormula.eval_ex, hx_in,
            hy_in,
            ↓reduceIte, MatlangExpr.evalEntry_mat I hA]
          rw [finsum_pnat_eq_sum_fin 1 _ fun di hdi => by
            refine finsum_eq_zero_of_forall_eq_zero fun dj => ?_
            rw [hat_eval K I]
            simp only [Function.update_of_ne hxy, Function.update_self]
            rw [← MatlangExpr.evalEntry_mat I hA]
            exact evalEntry_eq_zero_of_fst_one I (.mat hA) h1 (ne_of_gt hdi)]
          rw [sum_fin_congr (PNat.val_ofNat 1) (fun k =>
              ∑ᶠ d : ℕ+, atom.eval (enc.toDatabase I)
                (Function.update (Function.update (fun _ => (1 : ℕ+)) x (succPNat k)) y d)),
            Fin.sum_univ_one]
          simp only [Fin.val_zero, succPNat_zero]
          rw [finsum_pnat_eq_sum_fin 1 _ fun dj hdj => by
            rw [hat_eval K I]; simp only [Function.update_self]
            rw [← MatlangExpr.evalEntry_mat I hA]
            exact evalEntry_eq_zero_of_snd_one I (.mat hA) h2 (ne_of_gt hdj)]
          rw [sum_fin_congr (PNat.val_ofNat 1) (fun k =>
              atom.eval (enc.toDatabase I)
                (Function.update (Function.update (fun _ => (1 : ℕ+)) x 1) y (succPNat k))),
            Fin.sum_univ_one]
          simp only [Fin.val_zero, succPNat_zero, hat_eval K I,
            Function.update_of_ne hxy, Function.update_self]
        · let φ : FOFormula arity C := .ex x atom
          have hx_in : x ∈ atom.freeVars := hat_fv ▸ Finset.mem_insert_self x {y}
          have hfv : φ.freeVars = {y} := by
            rw [FOFormula.freeVars_ex, hat_fv]
            ext w; by_cases hwy : w = y <;> simp [hwy, hxy.symm]
          have hall : φ.allVars ⊆ {x, y} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with hwx | hw'
            · rw [hwx]; exact Finset.mem_insert_self x {y}
            · exact hat_all hw'
          have hev_y : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (j : ℕ+),
              (MatlangExpr.mat A).evalEntry I 1 j = φ.eval (enc.toDatabase I) (fun _ => j) :=
            fun K _ I j => by
              simp only [φ,
                FOFormula.eval_ex, hx_in, ↓reduceIte,
                MatlangExpr.evalEntry_mat I hA]
              rw [finsum_pnat_eq_sum_fin 1 _ fun di hdi => by
                rw [hat_eval K I]; simp only [Function.update_self]
                rw [← MatlangExpr.evalEntry_mat I hA]
                exact evalEntry_eq_zero_of_fst_one I (.mat hA) h1 (ne_of_gt hdi)]
              rw [sum_fin_congr (PNat.val_ofNat 1) (fun k =>
                  atom.eval (enc.toDatabase I) (Function.update (fun _ => j) x (succPNat k))),
                Fin.sum_univ_one]
              simp only [Fin.val_zero, succPNat_zero, hat_eval K I, Function.update_self,
                Function.update_of_ne hxy.symm]
          refine ⟨φ, fun _ h => absurd h (List.not_mem_nil),
            isSimpleFO2_of_subset_pair hxy (.ex (.rel har)) hall, hr, hall,
            fun h => absurd h.2 h2, fun h => absurd h1 h.1, ?_,
            fun h => absurd h1 h.1, fun h => absurd h1 h.1⟩
          intro _
          refine ⟨hfv, fun K _ I j hj => ?_, fun K _ I j => by simp [hev_y K I j]⟩
          rw [← hev_y K I j]
          exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h =>
            not_le.mpr hj h.2
      · by_cases h2 : (Sch.typeOf A).2 = .one
        · let φ : FOFormula arity C := .ex y atom
          have hy_in : y ∈ atom.freeVars :=
            hat_fv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          have hfv : φ.freeVars = {x} := by
            rw [FOFormula.freeVars_ex, hat_fv]
            ext w; by_cases hwx : w = x <;> simp [hwx, hxy]
          have hall : φ.allVars ⊆ {x, y} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with hwy | hw'
            · rw [hwy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
            · exact hat_all hw'
          have hev_x : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
              (MatlangExpr.mat A).evalEntry I i 1 = φ.eval (enc.toDatabase I) (fun _ => i) :=
            fun K _ I i => by
              simp only [φ,
                FOFormula.eval_ex, hy_in, ↓reduceIte,
                MatlangExpr.evalEntry_mat I hA]
              rw [finsum_pnat_eq_sum_fin 1 _ fun dj hdj => by
                rw [hat_eval K I]; simp only [Function.update_self]
                rw [← MatlangExpr.evalEntry_mat I hA]
                exact evalEntry_eq_zero_of_snd_one I (.mat hA) h2 (ne_of_gt hdj)]
              rw [sum_fin_congr (PNat.val_ofNat 1) (fun k =>
                  atom.eval (enc.toDatabase I) (Function.update (fun _ => i) y (succPNat k))),
                Fin.sum_univ_one]
              simp only [Fin.val_zero, succPNat_zero, hat_eval K I, Function.update_of_ne hxy,
                Function.update_self]
          refine ⟨φ, fun _ h => absurd h (List.not_mem_nil),
            isSimpleFO2_of_subset_pair hxy (.ex (.rel har)) hall, hr, hall,
            fun h => absurd h.1 h1, ?_, fun h => absurd h.1 h1,
            fun h => absurd h2 h.2.1, fun h => absurd h2 h.2.1⟩
          intro _
          refine ⟨hfv, fun K _ I i hi => ?_, fun K _ I i => by simp [hev_x K I i]⟩
          rw [← hev_x K I i]
          exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h =>
            not_le.mpr hi h.1
        · refine ⟨atom, fun _ h => absurd h (List.not_mem_nil),
            isSimpleFO2_of_subset_pair hxy (.rel har) hat_all, hr, hat_all,
            fun h => absurd h.1 h1, fun h => absurd h.2 h2, fun h => absurd h.1 h1,
            fun h => absurd h.2.2 (by simp [hdiag]), ?_⟩
          intro _
          refine ⟨hat_fv, fun K _ I i j hij => ?_, fun K _ I i j => ?_⟩
          · rw [hat_eval K I, Function.update_self, Function.update_of_ne hxy.symm,
              ← MatlangExpr.evalEntry_mat I hA]
            exact MatlangExpr.evalEntry_eq_zero_of_out_of_bounds I (.mat hA) fun h =>
              hij.elim (fun hi => not_le.mpr hi h.1) (fun hj => not_le.mpr hj h.2)
          · simp only [List.map_nil, List.prod_nil, one_mul, MatlangExpr.evalEntry_mat I hA,
              hat_eval K I, Function.update_self, Function.update_of_ne hxy.symm]

/-- Helper: `.trans e₁` step of `simpleLang_to_foSimp_with_closed`. -/
private theorem simple_to_foSimp_trans (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e₁ : MatlangExpr M S} {α β : SizeSym S}
    (hs₁ : e₁.IsSimple Sch) (ht₁ : e₁.HasType Sch (α, β))
    {fs₀ : List (FOFormula arity C)} {φ₁ : FOFormula arity C}
    (hsim : SimpleSimulatesExpr enc x y e₁ (α, β) ht₁ fs₀ φ₁) :
    ∃ φ : FOFormula arity C,
      SimpleSimulatesExpr enc x y (.trans e₁) (β, α) (.trans ht₁) fs₀ φ := by
  rcases hsim with ⟨hfs₀, hφs, hφov, hφall, h11, h1x, h1y, h1d, h1m⟩
  by_cases hα : α = .one <;> by_cases hβ : β = .one
  · refine ⟨φ₁, hfs₀, hφs, hφov, hφall, ?_,
      fun h => absurd hβ h.1, fun h => absurd hα h.2,
      fun h => absurd hβ h.1, fun h => absurd hβ h.1⟩
    intro _; exact h11 ⟨hα, hβ⟩
  · rcases h1y ⟨hα, hβ⟩ with ⟨hfv₁, hbd₁, hev₁⟩
    rcases simpleFO2_swap hxy hφs hφov hφall with ⟨hs', hov', hall', hfv', hev'⟩
    refine ⟨φ₁.renameVar (Equiv.swap x y), hfs₀, hs', hov', hall',
      fun h => absurd h.1 hβ, ?_, fun h => absurd h.1 hβ,
      fun h => absurd hα h.2.1, fun h => absurd hα h.2.1⟩
    intro _
    refine ⟨by rw [hfv', hfv₁]; simp, fun K _ I i hi => ?_, fun K _ I i => ?_⟩
    · rw [hev' K (enc.toDatabase I)]; exact hbd₁ K I i hi
    · rw [MatlangExpr.evalEntry_trans, hev₁ K I i, hev' K (enc.toDatabase I)]; rfl
  · rcases h1x ⟨hα, hβ⟩ with ⟨hfv₁, hbd₁, hev₁⟩
    rcases simpleFO2_swap hxy hφs hφov hφall with ⟨hs', hov', hall', hfv', hev'⟩
    refine ⟨φ₁.renameVar (Equiv.swap x y), hfs₀, hs', hov', hall',
      fun h => absurd h.2 hα, fun h => absurd hβ h.1, ?_,
      fun h => absurd hβ h.1, fun h => absurd hβ h.1⟩
    intro _
    refine ⟨by rw [hfv', hfv₁]; simp, fun K _ I j hj => ?_, fun K _ I j => ?_⟩
    · rw [hev' K (enc.toDatabase I)]; exact hbd₁ K I j hj
    · rw [MatlangExpr.evalEntry_trans, hev₁ K I j, hev' K (enc.toDatabase I)]; rfl
  · cases hd : e₁.hasDiagFactor
    · rcases h1m ⟨hα, hβ, hd⟩ with ⟨hfv₁, hbd₁, hev₁⟩
      rcases simpleFO2_swap hxy hφs hφov hφall with ⟨hs', hov', hall', hfv', hev'⟩
      have hcongr_swap : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i j : ℕ+),
          (φ₁.renameVar (Equiv.swap x y)).eval (enc.toDatabase I)
              (Function.update (fun _ => j) x i) =
            φ₁.eval (enc.toDatabase I) (Function.update (fun _ => i) x j) := fun K _ I i j => by
        rw [hev' K (enc.toDatabase I)]
        refine FOFormula.eval_congr (enc.toDatabase I) fun w hw => ?_
        rw [hfv₁] at hw
        rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]; simp [Function.comp_apply, Function.update_of_ne hxy.symm]
        · rw [Finset.mem_singleton.mp hw']
          simp [Function.comp_apply, Function.update_of_ne hxy.symm]
      refine ⟨φ₁.renameVar (Equiv.swap x y), hfs₀, hs', hov', hall',
        fun h => absurd h.1 hβ, fun h => absurd h.2 hα, fun h => absurd h.1 hβ,
        fun h => absurd h.2.2 (by simp [

          MatlangExpr.hasDiagFactor_trans,

          hd]), ?_⟩
      intro _
      have hfv_eq : (φ₁.renameVar (Equiv.swap x y)).freeVars = {x, y} := by
        rw [hfv', hfv₁]; ext w
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨v, hv | hv, rfl⟩
          · rw [hv]; exact Or.inr (Equiv.swap_apply_left x y)
          · rw [hv]; exact Or.inl (Equiv.swap_apply_right x y)
        · rintro (hw | hw)
          · rw [hw]; exact ⟨y, Or.inr rfl, Equiv.swap_apply_right x y⟩
          · rw [hw]; exact ⟨x, Or.inl rfl, Equiv.swap_apply_left x y⟩
      refine ⟨hfv_eq, fun K _ I i j hij => ?_, fun K _ I i j => ?_⟩
      · rw [hcongr_swap K I i j]; exact hbd₁ K I j i hij.symm
      · rw [MatlangExpr.evalEntry_trans, hev₁ K I j i, hcongr_swap K I i j]
    · rcases h1d ⟨hα, hβ, hd⟩ with ⟨hfv₁, hbd₁, hev₁⟩
      have hαβ : α = β := (MatlangExpr.hasDiagFactor_type_eq hs₁.toSimpFc ht₁ hd).1
      refine ⟨φ₁, hfs₀, hφs, hφov, hφall,
        fun h => absurd h.1 hβ, fun h => absurd h.2 hα, fun h => absurd h.1 hβ,
        ?_, fun h => absurd h.2.2 (by simp [

          MatlangExpr.hasDiagFactor_trans,

          hd])⟩
      intro _
      refine ⟨hfv₁, fun K _ I i hi => hbd₁ K I i (by subst hαβ; exact hi),
        fun K _ I i => by rw [MatlangExpr.evalEntry_trans]; exact hev₁ K I i⟩

/-- Helper: `.hadamard e₁ e₂` step of `simpleLang_to_foSimp_with_closed`. -/
private theorem simple_to_foSimp_hadamard (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e₁ e₂ : MatlangExpr M S} {α β : SizeSym S}
    (ht₁ : e₁.HasType Sch (α, β)) (ht₂ : e₂.HasType Sch (α, β))
    {fs₁ fs₂ : List (FOFormula arity C)} {φ₁ φ₂ : FOFormula arity C}
    (hsim₁ : SimpleSimulatesExpr enc x y e₁ (α, β) ht₁ fs₁ φ₁)
    (hsim₂ : SimpleSimulatesExpr enc x y e₂ (α, β) ht₂ fs₂ φ₂) :
    ∃ φ : FOFormula arity C,
      SimpleSimulatesExpr enc x y (.hadamard e₁ e₂) (α, β) (.hadamard ht₁ ht₂) (fs₁ ++ fs₂) φ := by
  rcases hsim₁ with ⟨hfs₁, hφ₁s, hφ₁ov, hφ₁all, h111, h1x, h1y, h1d, h1m⟩
  rcases hsim₂ with ⟨hfs₂, hφ₂s, hφ₂ov, hφ₂all, h211, h2x, h2y, h2d, h2m⟩
  have hfs_app : ∀ f ∈ fs₁ ++ fs₂,
      f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧ f.freeVars = ∅ := fun f hf =>
    (List.mem_append.mp hf).elim (hfs₁ f) (hfs₂ f)
  have hprod_app : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch),
      ((fs₁ ++ fs₂).map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod =
        (fs₁.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod *
        (fs₂.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod := fun _ _ _ => by
    simp [List.map_append, List.prod_append]
  by_cases hα : α = .one <;> by_cases hβ : β = .one
  · rcases h111 ⟨hα, hβ⟩ with ⟨hfv₁, hev₁⟩
    rcases h211 ⟨hα, hβ⟩ with ⟨hfv₂, hev₂⟩
    have hall : (FOFormula.and φ₁ φ₂).allVars ⊆ {x, y} := Finset.union_subset hφ₁all hφ₂all
    refine ⟨.and φ₁ φ₂, hfs_app,
      isSimpleFO2_of_subset_pair hxy (.and hφ₁s.1 hφ₂s.1 (hfv₁.trans hfv₂.symm)) hall,
      ⟨hφ₁ov, hφ₂ov⟩, hall, ?_, fun h => absurd hα h.1, fun h => absurd hβ h.2,
      fun h => absurd hα h.1, fun h => absurd hα h.1⟩
    intro _
    refine ⟨by simp [hfv₁, hfv₂], fun K _ I => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, hev₁ K I, hev₂ K I, hprod_app K I,
      FOFormula.eval_and]; ac_rfl
  · rcases h1y ⟨hα, hβ⟩ with ⟨hfv₁, hbd₁, hev₁⟩
    rcases h2y ⟨hα, hβ⟩ with ⟨hfv₂, _, hev₂⟩
    have hall : (FOFormula.and φ₁ φ₂).allVars ⊆ {x, y} := Finset.union_subset hφ₁all hφ₂all
    refine ⟨.and φ₁ φ₂, hfs_app,
      isSimpleFO2_of_subset_pair hxy (.and hφ₁s.1 hφ₂s.1 (hfv₁.trans hfv₂.symm)) hall,
      ⟨hφ₁ov, hφ₂ov⟩, hall, fun h => absurd h.2 hβ, fun h => absurd hα h.1, ?_,
      fun h => absurd hα h.1, fun h => absurd hα h.1⟩
    intro _
    refine ⟨by simp [hfv₁, hfv₂],
      fun K _ I j hj => by rw [FOFormula.eval_and, hbd₁ K I j hj, zero_mul], fun K _ I j => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, hev₁ K I j, hev₂ K I j, hprod_app K I, FOFormula.eval_and]
    ac_rfl
  · rcases h1x ⟨hα, hβ⟩ with ⟨hfv₁, hbd₁, hev₁⟩
    rcases h2x ⟨hα, hβ⟩ with ⟨hfv₂, _, hev₂⟩
    have hall : (FOFormula.and φ₁ φ₂).allVars ⊆ {x, y} := Finset.union_subset hφ₁all hφ₂all
    refine ⟨.and φ₁ φ₂, hfs_app,
      isSimpleFO2_of_subset_pair hxy (.and hφ₁s.1 hφ₂s.1 (hfv₁.trans hfv₂.symm)) hall,
      ⟨hφ₁ov, hφ₂ov⟩, hall, fun h => absurd h.1 hα, ?_, fun h => absurd h.1 hα,
      fun h => absurd hβ h.2.1, fun h => absurd hβ h.2.1⟩
    intro _
    refine ⟨by simp [hfv₁, hfv₂],
      fun K _ I i hi => by rw [FOFormula.eval_and, hbd₁ K I i hi, zero_mul], fun K _ I i => ?_⟩
    rw [MatlangExpr.evalEntry_hadamard, hev₁ K I i, hev₂ K I i, hprod_app K I, FOFormula.eval_and]
    ac_rfl
  · cases hd₁ : e₁.hasDiagFactor <;> cases hd₂ : e₂.hasDiagFactor
    · rcases h1m ⟨hα, hβ, hd₁⟩ with ⟨hfv₁, hbd₁, hev₁⟩
      rcases h2m ⟨hα, hβ, hd₂⟩ with ⟨hfv₂, _, hev₂⟩
      have hall : (FOFormula.and φ₁ φ₂).allVars ⊆ {x, y} := Finset.union_subset hφ₁all hφ₂all
      refine ⟨.and φ₁ φ₂, hfs_app,
        isSimpleFO2_of_subset_pair hxy (.and hφ₁s.1 hφ₂s.1 (hfv₁.trans hfv₂.symm)) hall,
        ⟨hφ₁ov, hφ₂ov⟩, hall, fun h => absurd h.1 hα, fun h => absurd h.2 hβ,
        fun h => absurd h.1 hα,
        fun h => absurd h.2.2 (by simp [



          MatlangExpr.hasDiagFactor_hadamard, hd₁, hd₂]), ?_⟩
      intro _
      refine ⟨by simp [hfv₁, hfv₂],
        fun K _ I i j hij => by rw [FOFormula.eval_and, hbd₁ K I i j hij, zero_mul],
        fun K _ I i j => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K I i j, hev₂ K I i j, hprod_app K I,
        FOFormula.eval_and]
      ac_rfl
    · rcases h1m ⟨hα, hβ, hd₁⟩ with ⟨hfv₁, _, hev₁⟩
      rcases h2d ⟨hα, hβ, hd₂⟩ with ⟨hfv₂, hbd₂, hev₂⟩
      rcases isSimpleFO2Core_subst_diag hxy hφ₁s.1 hfv₁ hφ₁all with ⟨hc₁', hfv₁', hall₁', hev₁'⟩
      set φ₁' := φ₁.renameVar (Function.update id y x)
      have hov₁' : φ₁'.OverVoc Voc := FOFormula.renameVar_overVoc _ hφ₁ov
      have hall : (FOFormula.and φ₁' φ₂).allVars ⊆ {x, y} := Finset.union_subset hall₁' hφ₂all
      refine ⟨.and φ₁' φ₂, hfs_app,
        isSimpleFO2_of_subset_pair hxy (.and hc₁' hφ₂s.1 (hfv₁'.trans hfv₂.symm)) hall,
        ⟨hov₁', hφ₂ov⟩, hall, fun h => absurd h.1 hα, fun h => absurd h.2 hβ,
        fun h => absurd h.1 hα, ?_,
        fun h => absurd h.2.2 (by simp [



          MatlangExpr.hasDiagFactor_hadamard, hd₁, hd₂])⟩
      intro _
      refine ⟨by simp [hfv₁', hfv₂],
        fun K _ I i hi => by rw [FOFormula.eval_and, hbd₂ K I i hi, mul_zero], fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K I i i, hev₂ K I i, hprod_app K I,
        FOFormula.eval_and, hev₁' Voc K (enc.toDatabase I) i]; ac_rfl
    · rcases h1d ⟨hα, hβ, hd₁⟩ with ⟨hfv₁, hbd₁, hev₁⟩
      rcases h2m ⟨hα, hβ, hd₂⟩ with ⟨hfv₂, _, hev₂⟩
      rcases isSimpleFO2Core_subst_diag hxy hφ₂s.1 hfv₂ hφ₂all with ⟨hc₂', hfv₂', hall₂', hev₂'⟩
      set φ₂' := φ₂.renameVar (Function.update id y x)
      have hov₂' : φ₂'.OverVoc Voc := FOFormula.renameVar_overVoc _ hφ₂ov
      have hall : (FOFormula.and φ₁ φ₂').allVars ⊆ {x, y} := Finset.union_subset hφ₁all hall₂'
      refine ⟨.and φ₁ φ₂', hfs_app,
        isSimpleFO2_of_subset_pair hxy (.and hφ₁s.1 hc₂' (hfv₁.trans hfv₂'.symm)) hall,
        ⟨hφ₁ov, hov₂'⟩, hall, fun h => absurd h.1 hα, fun h => absurd h.2 hβ,
        fun h => absurd h.1 hα, ?_,
        fun h => absurd h.2.2 (by simp [



          MatlangExpr.hasDiagFactor_hadamard, hd₁, hd₂])⟩
      intro _
      refine ⟨by simp [hfv₁, hfv₂'],
        fun K _ I i hi => by rw [FOFormula.eval_and, hbd₁ K I i hi, zero_mul], fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K I i, hev₂ K I i i, hprod_app K I,
        FOFormula.eval_and, hev₂' Voc K (enc.toDatabase I) i]; ac_rfl
    · rcases h1d ⟨hα, hβ, hd₁⟩ with ⟨hfv₁, hbd₁, hev₁⟩
      rcases h2d ⟨hα, hβ, hd₂⟩ with ⟨hfv₂, _, hev₂⟩
      have hall : (FOFormula.and φ₁ φ₂).allVars ⊆ {x, y} := Finset.union_subset hφ₁all hφ₂all
      refine ⟨.and φ₁ φ₂, hfs_app,
        isSimpleFO2_of_subset_pair hxy (.and hφ₁s.1 hφ₂s.1 (hfv₁.trans hfv₂.symm)) hall,
        ⟨hφ₁ov, hφ₂ov⟩, hall, fun h => absurd h.1 hα, fun h => absurd h.2 hβ,
        fun h => absurd h.1 hα, ?_,
        fun h => absurd h.2.2 (by simp [



          MatlangExpr.hasDiagFactor_hadamard, hd₁, hd₂])⟩
      intro _
      refine ⟨by simp [hfv₁, hfv₂],
        fun K _ I i hi => by rw [FOFormula.eval_and, hbd₁ K I i hi, zero_mul], fun K _ I i => ?_⟩
      rw [MatlangExpr.evalEntry_hadamard, hev₁ K I i, hev₂ K I i, hprod_app K I, FOFormula.eval_and]
      ac_rfl

/-- Helper: `.mul e₁ (.ones γ)` step of `simpleLang_to_foSimp_with_closed`. -/
private theorem simple_to_foSimp_mul_ones (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e₁ : MatlangExpr M S} {α γ : SizeSym S}
    (hs₁ : e₁.IsSimple Sch) (ht₁ : e₁.HasType Sch (α, γ)) (hγ : γ ∈ Sch.sizes)
    {fs₀ : List (FOFormula arity C)} {φ₁ : FOFormula arity C}
    (hsim : SimpleSimulatesExpr enc x y e₁ (α, γ) ht₁ fs₀ φ₁) :
    ∃ φ : FOFormula arity C,
      SimpleSimulatesExpr enc x y (.mul e₁ (.ones γ)) (α, .one) (.mul ht₁ (.ones hγ)) fs₀ φ := by
  rcases hsim with ⟨hfs₀, hφs, hφov, hφall, h111, h1x, h1y, h1d, h1m⟩
  by_cases hγ1 : γ = .one
  · have hmul1 : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i : ℕ+),
        (MatlangExpr.mul e₁ (.ones γ)).evalEntry I i 1 = e₁.evalEntry I i 1 := fun K _ I i => by
      rw [MatlangExpr.evalEntry_mul I ht₁ (.ones hγ)]
      have h1 : (I.dim γ hγ : ℕ) = 1 := by
        have : I.dim γ hγ = 1 := by
          have : I.dim γ hγ = I.dim .one Sch.one_mem := by congr 1
          rw [this]; exact I.sizeVal_one
        simp [this]
      rw [sum_fin_congr h1 (fun k => e₁.evalEntry I i (succPNat k) *
          (MatlangExpr.ones γ).evalEntry I (succPNat k) 1), Fin.sum_univ_one]
      simp only [Fin.val_zero, succPNat_zero, MatlangExpr.evalEntry_ones I hγ, and_true]
      have : (1 : ℕ+) ≤ I.dim γ hγ := one_le
      simp [this]
    refine ⟨φ₁, hfs₀, hφs, hφov, hφall, ?_, ?_, fun h => absurd rfl h.2,
      fun h => absurd rfl h.2.1, fun h => absurd rfl h.2.1⟩
    · intro hα1
      rcases h111 ⟨hα1.1, hγ1⟩ with ⟨hfv, hev⟩
      exact ⟨hfv, fun K _ I => by rw [hmul1 K I 1, hev K I]⟩
    · intro hαne
      rcases h1x ⟨hαne.1, hγ1⟩ with ⟨hfv, hbd, hev⟩
      exact ⟨hfv, hbd, fun K _ I i => by rw [hmul1 K I i, hev K I i]⟩
  · by_cases hα1 : α = .one
    · rcases h1y ⟨hα1, hγ1⟩ with ⟨hfv₁, hbd₁, hev₁⟩
      have hy_in : y ∈ φ₁.freeVars := hfv₁ ▸ Finset.mem_singleton_self y
      have hall : (FOFormula.ex y φ₁).allVars ⊆ {x, y} := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwy | hw'
        · rw [hwy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        · exact hφall hw'
      refine ⟨.ex y φ₁, hfs₀, isSimpleFO2_of_subset_pair hxy (.ex hφs.1) hall,
        hφov, hall, ?_, fun h => absurd hα1 h.1, fun h => absurd rfl h.2,
        fun h => absurd hα1 h.1, fun h => absurd hα1 h.1⟩
      intro _
      refine ⟨by rw [FOFormula.freeVars_ex, hfv₁]; simp, fun K _ I => ?_⟩
      rw [MatlangExpr.evalEntry_mul I ht₁ (.ones hγ), FOFormula.eval_ex]
      simp only [hy_in, ↓reduceIte]
      rw [finsum_pnat_eq_sum_fin (I.dim γ hγ) _ fun d hd => by
        rw [FOFormula.eval_congr (enc.toDatabase I) (ν₂ := fun _ => d) fun w hw => by
          rw [hfv₁, Finset.mem_singleton] at hw; subst hw; simp]
        exact hbd₁ K I d hd]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MatlangExpr.evalEntry_ones I hγ]
      have hk : succPNat k.val ≤ I.dim γ hγ := k.isLt
      simp only [hk, and_self, ↓reduceIte, mul_one, hev₁ K I (succPNat k.val)]
      congr 1
      exact FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
        rw [hfv₁, Finset.mem_singleton] at hw; subst hw; simp
    · cases hd : e₁.hasDiagFactor
      · rcases h1m ⟨hα1, hγ1, hd⟩ with ⟨hfv₁, hbd₁, hev₁⟩
        have hy_in : y ∈ φ₁.freeVars :=
          hfv₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        have hfv : (FOFormula.ex y φ₁).freeVars = {x} := by
          rw [FOFormula.freeVars_ex, hfv₁]
          ext w; by_cases hwx : w = x <;> simp [hwx, hxy]
        have hall : (FOFormula.ex y φ₁).allVars ⊆ {x, y} := by
          intro w hw
          rcases Finset.mem_insert.mp hw with hwy | hw'
          · rw [hwy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          · exact hφall hw'
        have hupd_eq : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (i d : ℕ+),
            φ₁.eval (enc.toDatabase I) (Function.update (fun _ => i) y d) =
              φ₁.eval (enc.toDatabase I) (Function.update (fun _ => d) x i) := fun K _ I i d =>
          FOFormula.eval_congr (enc.toDatabase I) fun w hw => by
            rw [hfv₁] at hw
            rcases Finset.mem_insert.mp hw with hwx | hw'
            · rw [hwx]; simp [Function.update_of_ne hxy]
            · rw [Finset.mem_singleton.mp hw']; simp [Function.update_of_ne hxy.symm]
        refine ⟨.ex y φ₁, hfs₀, isSimpleFO2_of_subset_pair hxy (.ex hφs.1) hall,
          hφov, hall, fun h => absurd h.1 hα1, ?_, fun h => absurd h.1 hα1,
          fun h => absurd rfl h.2.1, fun h => absurd rfl h.2.1⟩
        intro _
        refine ⟨hfv, fun K _ I i hi => ?_, fun K _ I i => ?_⟩
        · simp only [
          FOFormula.eval_ex, hy_in, ↓reduceIte]
          refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
          rw [hupd_eq K I i d]
          exact hbd₁ K I i d (Or.inl hi)
        · rw [MatlangExpr.evalEntry_mul I ht₁ (.ones hγ), FOFormula.eval_ex]
          simp only [hy_in, ↓reduceIte]
          rw [finsum_pnat_eq_sum_fin (I.dim γ hγ) _ fun d hd => by
            rw [hupd_eq K I i d]
            exact hbd₁ K I i d (Or.inr hd)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [MatlangExpr.evalEntry_ones I hγ]
          have hk : succPNat k.val ≤ I.dim γ hγ := k.isLt
          simp only [hk, and_self, ↓reduceIte, mul_one, hev₁ K I i (succPNat k.val),
            hupd_eq K I i (succPNat k.val)]
      · rcases h1d ⟨hα1, hγ1, hd⟩ with ⟨hfv₁, hbd₁, hev₁⟩
        have hαγ : α = γ := (MatlangExpr.hasDiagFactor_type_eq hs₁.toSimpFc ht₁ hd).1
        refine ⟨φ₁, hfs₀, hφs, hφov, hφall, fun h => absurd h.1 hα1, ?_,
          fun h => absurd h.1 hα1, fun h => absurd rfl h.2.1, fun h => absurd rfl h.2.1⟩
        intro _
        refine ⟨hfv₁, hbd₁, fun K _ I i => ?_⟩
        rw [MatlangExpr.evalEntry_mul I ht₁ (.ones hγ)]
        by_cases hi : i ≤ I.dim γ hγ
        · have hi' : i.val - 1 < (I.dim γ hγ).val := by
            have hp := i.pos; have hle : i.val ≤ (I.dim γ hγ).val := hi; omega
          rw [Finset.sum_eq_single ⟨i.val - 1, hi'⟩]
          · rw [succPNat_pred, MatlangExpr.evalEntry_ones I hγ]
            simp only [hi, and_self, ↓reduceIte, mul_one, hev₁ K I i]
          · intro k _ hkne
            have hneq : i ≠ succPNat k.val := by
              intro h; apply hkne; ext; dsimp
              have := congrArg PNat.val h; simp only [succPNat_val] at this
              have := i.pos; omega
            rw [evalEntry_eq_zero_of_ne_of_hasDiagFactor hs₁.toSimpFc ht₁ hd I hneq, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hi
          have hhiα : I.dim α ht₁.sizes_mem.1 < i := by subst hαγ; exact hi
          rw [hbd₁ K I i hhiα, mul_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hneq : i ≠ succPNat k.val := ne_of_gt (lt_of_le_of_lt k.isLt hi)
          rw [evalEntry_eq_zero_of_ne_of_hasDiagFactor hs₁.toSimpFc ht₁ hd I hneq, zero_mul]

/-- Main inductive translation from `simple-MATLANG` to `simple-FO^∧_2` (with closed scalar
factors `fs₀`, which is empty whenever `e` is scalar-free). -/
public theorem simpleLang_to_foSimp_with_closed (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e : MatlangExpr M S} {t : MatType S}
    (hs : e.IsSimple Sch) (ht : e.HasType Sch t) :
    ∃ (fs₀ : List (FOFormula arity C)) (φ : FOFormula arity C),
      SimpleSimulatesExpr enc x y e t ht fs₀ φ ∧ (e.IsScalarFreeSimple Sch → fs₀ = []) := by
  induction hs generalizing t with
  | @mat A hA =>
    cases ht
    rcases simple_to_foSimp_mat enc hxy hA with ⟨φ, hsim⟩
    exact ⟨[], φ, hsim, fun _ => rfl⟩
  | @ones α hα =>
    cases ht
    by_cases h1 : α = .one
    · subst h1
      let φ : FOFormula arity C := .ex x (.le x .one)
      have hall : φ.allVars ⊆ {x, y} := by simp [φ]
      refine ⟨[], φ, ⟨fun _ h => absurd h (List.not_mem_nil),
        isSimpleFO2_of_subset_pair hxy (.ex (.le x .one)) hall, Voc.one_mem, hall,
        ?_, fun h => absurd rfl h.1, fun h => absurd rfl h.2,
        fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩, fun _ => rfl⟩
      intro _
      refine ⟨by simp [φ], fun K _ I => ?_⟩
      simp only [List.map_nil, List.prod_nil, one_mul, MatlangExpr.evalEntry_ones I hα,
        φ, eval_ex_le_one]
      have : (1 : ℕ+) ≤ I.dim .one hα := one_le
      simp [this]
    · let φ : FOFormula arity C := .le x (enc.constOf α)
      have hall : φ.allVars ⊆ {x, y} := by simp [φ]
      have hcv : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch),
          (enc.toDatabase I).constVal (enc.constOf α) (enc.constOf_mem hα) = I.dim α hα := by
        intro K _ I; simp only [SchemaEncoding.toDatabase_constVal,
          MatInstance.dim_eq]
        congr 1; exact enc.sizeOf_constOf hα
      refine ⟨[], φ, ⟨fun _ h => absurd h (List.not_mem_nil),
        isSimpleFO2_of_subset_pair hxy (.le x _) hall, enc.constOf_mem hα, hall,
        fun h => absurd h.1 h1, ?_, fun h => absurd h.1 h1,
        fun h => absurd rfl h.2.1, fun h => absurd rfl h.2.1⟩, fun _ => rfl⟩
      intro _
      refine ⟨rfl, fun K _ I i hi => ?_, fun K _ I i => ?_⟩
      · simp only [φ, FOFormula.eval_le,
        enc.constOf_mem hα, ↓reduceDIte, hcv K I]
        simp [not_le.mpr hi]
      · simp only [List.map_nil, List.prod_nil, one_mul, MatlangExpr.evalEntry_ones I hα,
          φ, FOFormula.eval_le,
            enc.constOf_mem hα, ↓reduceDIte, hcv K I, and_true]
  | @iden α hα =>
    cases ht
    by_cases h1 : α = .one
    · subst h1
      let φ : FOFormula arity C := .ex x (.le x .one)
      have hall : φ.allVars ⊆ {x, y} := by simp [φ]
      refine ⟨[], φ, ⟨fun _ h => absurd h (List.not_mem_nil),
        isSimpleFO2_of_subset_pair hxy (.ex (.le x .one)) hall, Voc.one_mem, hall,
        ?_, fun h => absurd rfl h.1, fun h => absurd rfl h.2,
        fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩, fun _ => rfl⟩
      intro _
      refine ⟨by simp [φ], fun K _ I => ?_⟩
      simp only [List.map_nil, List.prod_nil, one_mul, MatlangExpr.evalEntry_iden I hα,
        φ, eval_ex_le_one]
      have : (1 : ℕ+) ≤ I.dim .one hα := one_le
      simp [this]
    · let φ : FOFormula arity C := .le x (enc.constOf α)
      have hall : φ.allVars ⊆ {x, y} := by simp [φ]
      have hd : (MatlangExpr.iden (M := M) α).hasDiagFactor = true := by
        simp [
          MatlangExpr.hasDiagFactor_iden,

          h1]
      have hcv : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch),
          (enc.toDatabase I).constVal (enc.constOf α) (enc.constOf_mem hα) = I.dim α hα := by
        intro K _ I; simp only [SchemaEncoding.toDatabase_constVal,
          MatInstance.dim_eq]
        congr 1; exact enc.sizeOf_constOf hα
      refine ⟨[], φ, ⟨fun _ h => absurd h (List.not_mem_nil),
        isSimpleFO2_of_subset_pair hxy (.le x _) hall, enc.constOf_mem hα, hall,
        fun h => absurd h.1 h1, fun h => absurd h.2 h1, fun h => absurd h.1 h1,
        ?_, fun h => absurd hd (by simp [h.2.2])⟩, fun _ => rfl⟩
      intro _
      refine ⟨rfl, fun K _ I i hi => ?_, fun K _ I i => ?_⟩
      · simp only [φ, FOFormula.eval_le,
        enc.constOf_mem hα, ↓reduceDIte, hcv K I]
        simp [not_le.mpr hi]
      · rw [MatlangExpr.evalEntry_iden I hα]
        simp [φ, enc.constOf_mem hα, hcv K I]
  | @trans e₁ hs₁ ih =>
    cases ht with | @trans _ α β ht₁ =>
    rcases ih ht₁ with ⟨fs₀, φ₁, hsim₁, hsf₁⟩
    rcases simple_to_foSimp_trans enc hxy hs₁ ht₁ hsim₁ with ⟨φ, hsim⟩
    exact ⟨fs₀, φ, hsim, fun h => by cases h with | trans h' => exact hsf₁ h'⟩
  | @smul e₁ e₂ hs₁ hs₂ ih₁ ih₂ =>
    cases ht with | smul ht₁ ht₂ =>
    rcases ih₁ ht₁ with ⟨fs₁, φ₁, ⟨hfs₁, hφ₁s, hφ₁ov, hφ₁all, h11, _, _, _, _⟩, _⟩
    rcases ih₂ ht₂ with ⟨fs₂, φ₂, ⟨hfs₂, hφ₂s, hφ₂ov, hφ₂all, h211, h2x, h2y, h2d, h2m⟩, _⟩
    rcases h11 ⟨rfl, rfl⟩ with ⟨hφ₁fv, hev₁⟩
    let fs₀ := fs₁ ++ [φ₁] ++ fs₂
    have hfs₀ : ∀ f ∈ fs₀,
        f.IsSimpleFO2 ∧ f.OverVoc Voc ∧ f.allVars ⊆ {x, y} ∧ f.freeVars = ∅ := by
      intro f hf
      simp only [fs₀, List.mem_append, List.mem_singleton] at hf
      rcases hf with (hf | rfl) | hf
      · exact hfs₁ f hf
      · exact ⟨hφ₁s, hφ₁ov, hφ₁all, hφ₁fv⟩
      · exact hfs₂ f hf
    have hprod : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch),
        (fs₀.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod =
          e₁.evalEntry I 1 1 *
            (fs₂.map (fun f => f.eval (enc.toDatabase I) (fun _ => 1))).prod := fun K _ I => by
      simp only [fs₀, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        hev₁ K I]
    refine ⟨fs₀, φ₂, ⟨hfs₀, hφ₂s, hφ₂ov, hφ₂all, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩
    · intro h; rcases h211 h with ⟨hfv, hev⟩
      exact ⟨hfv, fun K _ I => by rw [MatlangExpr.evalEntry_smul, hev K I, hprod K I, mul_assoc]⟩
    · intro h; rcases h2x h with ⟨hfv, hbd, hev⟩
      exact ⟨hfv, hbd,
        fun K _ I i => by rw [MatlangExpr.evalEntry_smul, hev K I i, hprod K I, mul_assoc]⟩
    · intro h; rcases h2y h with ⟨hfv, hbd, hev⟩
      exact ⟨hfv, hbd,
        fun K _ I j => by rw [MatlangExpr.evalEntry_smul, hev K I j, hprod K I, mul_assoc]⟩
    · intro h; rcases h2d h with ⟨hfv, hbd, hev⟩
      exact ⟨hfv, hbd,
        fun K _ I i => by rw [MatlangExpr.evalEntry_smul, hev K I i, hprod K I, mul_assoc]⟩
    · intro h; rcases h2m h with ⟨hfv, hbd, hev⟩
      exact ⟨hfv, hbd,
        fun K _ I i j => by rw [MatlangExpr.evalEntry_smul, hev K I i j, hprod K I, mul_assoc]⟩
  | @hadamard e₁ e₂ hs₁ hs₂ ih₁ ih₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    rcases ih₁ ht₁ with ⟨fs₁, φ₁, hsim₁, hsf₁⟩
    rcases ih₂ ht₂ with ⟨fs₂, φ₂, hsim₂, hsf₂⟩
    rcases simple_to_foSimp_hadamard enc hxy ht₁ ht₂ hsim₁ hsim₂ with ⟨φ, hsim⟩
    exact ⟨fs₁ ++ fs₂, φ, hsim,
      fun h => by cases h with | hadamard h₁ h₂ => simp [hsf₁ h₁, hsf₂ h₂]⟩
  | @mul_ones e₁ γ hs₁ hγ ih =>
    cases ht with | @mul _ _ α _ _ ht₁ hto =>
    cases hto
    rcases ih ht₁ with ⟨fs₀, φ₁, hsim₁, hsf₁⟩
    rcases simple_to_foSimp_mul_ones enc hxy hs₁ ht₁ hγ hsim₁ with ⟨φ, hsim⟩
    exact ⟨fs₀, φ, hsim, fun h => by cases h with | mul_ones h' _ => exact hsf₁ h'⟩

/-- **Sharp Proposition (`prop:from-simpleLang-to-foSimp`)**: Every well-typed scalar-free
`simple-MATLANG` expression `e` of type `(α, β)` is simulated by a single `simple-FO^∧_2` formula
`φ` (with `allVars ⊆ {x, y}` and `OverVoc Voc`), with `freeVars` matching `(α, β)` and diagonality
uniformly over every `CommSemiring K`. -/
public theorem prop_from_simpleLang_to_foSimp (enc : SchemaEncoding Sch Voc)
    {x y : Var} (hxy : x ≠ y) {e : MatlangExpr M S} {t : MatType S}
    (hsf : e.IsScalarFreeSimple Sch) (ht : e.HasType Sch t) :
    ∃ φ : FOFormula arity C, SimpleSimulatesExpr enc x y e t ht [] φ := by
  rcases simpleLang_to_foSimp_with_closed enc hxy hsf.toSimple ht with ⟨fs₀, φ, hsim, hemp⟩
  rw [hemp hsf] at hsim
  exact ⟨φ, hsim⟩

end SimpleLangToFO2

end

end Papers.arxiv_2310_04118
