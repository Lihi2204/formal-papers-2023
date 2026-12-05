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

public import Papers.arxiv_2310_04118.FOToSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# Translation from `sum-MATLANG` Expressions to `FO⁺_=` (`prop:foplusEq-simulates-expression`)

This module formalizes:
- Fresh variable allocation (`freshVar`) and helpers on `FOEqFormula` (`OverVoc`, `IsBinary`,
  `relOccs`, `HasRelOrLeOne`, `addIneqs`, congruence and bounded existential sum lemmas).
- **Proposition (`prop:foplusEq-simulates-expression`)** combined with
  **Lemma (`lemma:foplusEq-simulates-expression-fixDim`)**: every well-typed `sum-MATLANG`
  expression `e` is simulated by a safe, binary, well-typed `FO⁺_=` formula `φ` preserving
  conjunctivity, matrix/relation symbol occurrences, and fixed-dimension guardedness.
-/

namespace Papers.arxiv_2310_04118

public section

/-- A deterministic fresh variable strictly greater than every element of `s : Finset Var`. -/
@[expose] public def freshVar (s : Finset Var) : Var :=
  s.sup id + 1

public theorem freshVar_not_mem (s : Finset Var) : freshVar s ∉ s := by
  intro h
  have hle : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self (s.sup id) hle

namespace FOEqFormula

variable {R C : Type*} {arity : R → ℕ}

/-- Whether an `FO⁺_=` formula uses only relation and constant symbols from `Voc`. -/
@[expose] public def OverVoc [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C) :
    FOEqFormula arity C → Prop
  | .rel r _ => r ∈ Voc.rels
  | .le _ c => c ∈ Voc.consts
  | .eq _ _ => True
  | .and φ₁ φ₂ => φ₁.OverVoc Voc ∧ φ₂.OverVoc Voc
  | .or φ₁ φ₂ => φ₁.OverVoc Voc ∧ φ₂.OverVoc Voc
  | .ex _ φ => φ.OverVoc Voc

/-- Whether every relational atom in an `FO⁺_=` formula has arity at most 2. -/
@[expose] public def IsBinary : FOEqFormula arity C → Prop
  | .rel r _ => arity r ≤ 2
  | .le _ _ => True
  | .eq _ _ => True
  | .and φ₁ φ₂ => φ₁.IsBinary ∧ φ₂.IsBinary
  | .or φ₁ φ₂ => φ₁.IsBinary ∧ φ₂.IsBinary
  | .ex _ φ => φ.IsBinary

/-- List of relation symbol occurrences in an `FO⁺_=` formula. -/
@[expose] public def relOccs : FOEqFormula arity C → List R
  | .rel r _ => [r]
  | .le _ _ => []
  | .eq _ _ => []
  | .and φ₁ φ₂ => φ₁.relOccs ++ φ₂.relOccs
  | .or φ₁ φ₂ => φ₁.relOccs ++ φ₂.relOccs
  | .ex _ φ => φ.relOccs

/-- Variable `w` occurs free in a relational atom or in a `w ≤ 1` atom of a conjunctive
`FO⁺_=` formula (`lemma:foplusEq-simulates-expression-fixDim`). -/
@[expose] public def HasRelOrLeOne (w : Var) : FOEqFormula arity C → Prop
  | .rel _ args => ∃ i, args i = w
  | .le x c => x = w ∧ c = .one
  | .eq _ _ => False
  | .and φ₁ φ₂ => φ₁.HasRelOrLeOne w ∨ φ₂.HasRelOrLeOne w
  | .or _ _ => False
  | .ex y φ => w ≠ y ∧ φ.HasRelOrLeOne w

/-- Evaluation of an `FO⁺_=` formula depends only on the values of its free variables. -/
public theorem eval_congr_on_freeVars {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) (φ : FOEqFormula arity C)
    {ν₁ ν₂ : Var → ℕ+} (h : ∀ x ∈ φ.freeVars, ν₁ x = ν₂ x) :
    φ.eval db ν₁ = φ.eval db ν₂ := by
  induction φ generalizing ν₁ ν₂ with
  | rel r args =>
    by_cases hr : r ∈ Voc.rels
    · simp only [eval, hr, ↓reduceDIte]
      congr 1; ext i
      exact h (args i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · simp [eval, hr]
  | le x c =>
    by_cases hc : c ∈ Voc.consts
    · simp only [eval, hc, ↓reduceDIte, h x (Finset.mem_singleton_self x)]
    · simp [eval, hc]
  | eq x y =>
    simp only [eval]
    rw [h x (by simp), h y (by simp)]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | ex y φ ih =>
    simp only [eval]
    split_ifs with hy
    · refine finsum_congr fun d => ih fun x hx => ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [Function.update_of_ne hxy]
        exact h x (Finset.mem_erase.mpr ⟨hxy, hx⟩)
    · refine ih fun x hx => h x (Finset.mem_erase.mpr ⟨fun hxy => hy (hxy ▸ hx), hx⟩)

/-- Bounded existential evaluation collapses `∑ᶠ d : ℕ+` to `∑ k : Fin B` whenever `φ` vanishes
above `B`. -/
public theorem eval_ex_eq_sum_of_bound {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) {y : Var}
    {φ : FOEqFormula arity C} (hy : y ∈ φ.freeVars) (ν : Var → ℕ+) (B : ℕ+)
    (hbd : ∀ d : ℕ+, B < d → φ.eval db (Function.update ν y d) = 0) :
    (FOEqFormula.ex y φ).eval db ν =
      ∑ k : Fin B, φ.eval db (Function.update ν y (succPNat k.val)) := by
  simp only [eval, hy, ↓reduceIte]
  let f : Fin B → ℕ+ := fun k => succPNat k.val
  have hsupp : Function.support (fun d : ℕ+ => φ.eval db (Function.update ν y d)) ⊆
      ((Finset.univ.image f : Finset ℕ+) : Set ℕ+) := by
    intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    have hle : d ≤ B := by
      by_contra hgt; push Not at hgt; exact hd (hbd d hgt)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    have hlt : d.val - 1 < (B : ℕ) := by
      have hp := d.pos; have hle' : (d : ℕ) ≤ B := hle; omega
    exact ⟨⟨d.val - 1, hlt⟩, Finset.mem_univ _, succPNat_pred⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
  intro a _ b _ heq
  apply Fin.ext
  have := congrArg PNat.val heq
  simp only [f, succPNat_val] at this
  omega

/-- Conjoin a list of inequality atoms `w ≤ c` onto an `FO⁺_=` formula. -/
@[expose] public def addIneqs : List (Var × ConstSym C) → FOEqFormula arity C → FOEqFormula arity C
  | [], φ => φ
  | (w, c) :: rest, φ => .and (.le w c) (addIneqs rest φ)

public theorem addIneqs_freeVars (l : List (Var × ConstSym C)) (φ : FOEqFormula arity C) :
    (addIneqs l φ).freeVars = (l.map Prod.fst).toFinset ∪ φ.freeVars := by
  induction l with
  | nil => simp [addIneqs]
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    simp only [addIneqs, FOEqFormula.freeVars_le,
      FOEqFormula.freeVars_and,
      ih, List.map_cons, List.toFinset_cons]
    ext v; simp

public theorem addIneqs_isSafe {l : List (Var × ConstSym C)} {φ : FOEqFormula arity C}
    (hs : φ.IsSafe) : (addIneqs l φ).IsSafe := by
  induction l with
  | nil => exact hs
  | cons p rest ih => rcases p with ⟨w, c⟩; exact ⟨trivial, ih⟩

public theorem addIneqs_overVoc [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {l : List (Var × ConstSym C)} {φ : FOEqFormula arity C}
    (hl : ∀ p ∈ l, p.2 ∈ Voc.consts) (hφ : φ.OverVoc Voc) :
    (addIneqs l φ).OverVoc Voc := by
  induction l with
  | nil => exact hφ
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    exact ⟨hl (w, c) (by simp), ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))⟩

public theorem addIneqs_isBinary {l : List (Var × ConstSym C)} {φ : FOEqFormula arity C}
    (hb : φ.IsBinary) : (addIneqs l φ).IsBinary := by
  induction l with
  | nil => exact hb
  | cons p rest ih => rcases p with ⟨w, c⟩; exact ⟨trivial, ih⟩

public theorem addIneqs_relOccs (l : List (Var × ConstSym C)) (φ : FOEqFormula arity C) :
    (addIneqs l φ).relOccs = φ.relOccs := by
  induction l with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨w, c⟩; simpa [addIneqs, relOccs] using ih

public theorem addIneqs_wellTyped {M S : Type*} [DecidableEq M] [DecidableEq S]
    [DecidableEq R] [DecidableEq C] {Sch : MatSchema M S} {Voc : Vocab arity C}
    {enc : SchemaEncoding Sch Voc} {l : List (Var × ConstSym C)} {φ : FOEqFormula arity C}
    {τ : Var → SizeSym S}
    (hl : ∀ p ∈ l, ∃ _hc : p.2 ∈ Voc.consts, τ p.1 = enc.sizeOf p.2)
    (hφ : WellTypedEqFormula enc φ τ) :
    WellTypedEqFormula enc (addIneqs l φ) τ := by
  induction l with
  | nil => exact hφ
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    rcases hl (w, c) (by simp) with ⟨hc, hτ⟩
    exact .and (.le hc τ hτ) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

public theorem addIneqs_eval_of_le {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) {l : List (Var × ConstSym C)}
    {φ : FOEqFormula arity C} {ν : Var → ℕ+}
    (hl : ∀ p ∈ l, ∃ hc : p.2 ∈ Voc.consts, ν p.1 ≤ db.constVal p.2 hc) :
    (addIneqs l φ).eval db ν = φ.eval db ν := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    rcases hl (w, c) (by simp) with ⟨hc, hle⟩
    simp only [addIneqs, eval, hc, ↓reduceDIte, hle, ↓reduceIte, one_mul]
    exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)

public theorem addIneqs_eval_eq_zero_of_gt {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) {l : List (Var × ConstSym C)}
    {φ : FOEqFormula arity C} {ν : Var → ℕ+} {p : Var × ConstSym C} (hp : p ∈ l)
    (hc : p.2 ∈ Voc.consts) (hgt : db.constVal p.2 hc < ν p.1) :
    (addIneqs l φ).eval db ν = 0 := by
  induction l with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨w, c⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · have hnot : ¬ ν w ≤ db.constVal c hc := not_le_of_gt hgt
      simp [addIneqs, eval, hc, hnot]
    · simp only [addIneqs, eval, ih hmem, mul_zero]

public theorem addIneqs_eval_eq_zero_of_body {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) (l : List (Var × ConstSym C))
    {φ : FOEqFormula arity C} {ν : Var → ℕ+} (h0 : φ.eval db ν = 0) :
    (addIneqs l φ).eval db ν = 0 := by
  induction l with
  | nil => exact h0
  | cons q rest ih => rcases q with ⟨w, c⟩; simp [addIneqs, eval, ih]

/-- Structural groundedness of an `FO⁺_=` formula: every equality atom `x = y` is conjoined with
a grounded subformula containing at least one of `x` or `y`, ensuring every variable (bound or
free) in every conjunctive disjunct is connected via equalities to a relational or inequality
atom. -/
public inductive IsWellGrounded : FOEqFormula arity C → Prop
  | rel (r : R) (args : Fin (arity r) → Var) : IsWellGrounded (.rel r args)
  | le (x : Var) (c : ConstSym C) : IsWellGrounded (.le x c)
  | eq_left {x y : Var} {φ : FOEqFormula arity C} :
      IsWellGrounded φ → x ∈ φ.freeVars → IsWellGrounded (.and (.eq x y) φ)
  | eq_right {x y : Var} {φ : FOEqFormula arity C} :
      IsWellGrounded φ → y ∈ φ.freeVars → IsWellGrounded (.and (.eq x y) φ)
  | and {φ₁ φ₂ : FOEqFormula arity C} :
      IsWellGrounded φ₁ → IsWellGrounded φ₂ → IsWellGrounded (.and φ₁ φ₂)
  | or {φ₁ φ₂ : FOEqFormula arity C} :
      IsWellGrounded φ₁ → IsWellGrounded φ₂ → IsWellGrounded (.or φ₁ φ₂)
  | ex (y : Var) {φ : FOEqFormula arity C} : IsWellGrounded φ → IsWellGrounded (.ex y φ)

public theorem addIneqs_isWellGrounded {l : List (Var × ConstSym C)} {φ : FOEqFormula arity C}
    (hφ : φ.IsWellGrounded) : (addIneqs l φ).IsWellGrounded := by
  induction l with
  | nil => exact hφ
  | cons p rest ih => rcases p with ⟨w, c⟩; exact .and (.le w c) ih

end FOEqFormula

section SumToFOEq

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Congruence of `WellTypedEqFormula` when two type maps agree on `φ.freeVars`. -/
public theorem WellTypedEqFormula.congr_type {enc : SchemaEncoding Sch Voc}
    {φ : FOEqFormula arity C} {σ₁ σ₂ : Var → SizeSym S}
    (h : WellTypedEqFormula enc φ σ₁) (heq : ∀ w ∈ φ.freeVars, σ₂ w = σ₁ w) :
    WellTypedEqFormula enc φ σ₂ := by
  induction h generalizing σ₂ with
  | rel0 hr h0 args _ hsc => exact .rel0 hr h0 args σ₂ hsc
  | rel1 hr h1 args α _ hty hσ =>
    refine .rel1 hr h1 args α σ₂ hty ?_
    rw [heq _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), hσ]
  | rel2 hr h2 args _ hσ0 hσ1 =>
    refine .rel2 hr h2 args σ₂ ?_ ?_
    · rw [heq _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), hσ0]
    · rw [heq _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩), hσ1]
  | le hc _ hσ =>
    exact .le hc σ₂ (by rw [heq _ (Finset.mem_singleton_self _), hσ])
  | eq hα _ hσx hσy =>
    exact .eq hα σ₂ (by rw [heq _ (by simp), hσx])
      (by rw [heq _ (by simp), hσy])
  | and _ _ ih₁ ih₂ =>
    exact .and (ih₁ fun w hw => heq w (Finset.mem_union_left _ hw))
      (ih₂ fun w hw => heq w (Finset.mem_union_right _ hw))
  | or _ _ ih₁ ih₂ =>
    exact .or (ih₁ fun w hw => heq w (Finset.mem_union_left _ hw))
      (ih₂ fun w hw => heq w (Finset.mem_union_right _ hw))
  | ex hφ heq' _ =>
    exact .ex hφ fun w hw => (heq w hw).trans (heq' w hw)

public theorem dimOf_toDatabase_constVal {K : Type*} [Zero K]
    (enc : SchemaEncoding Sch Voc) (I : MatInstance K Sch) {α : SizeSym S}
    (hα : α ∈ Sch.sizes) :
    (enc.toDatabase I).constVal (enc.constOf α) (enc.constOf_mem hα) =
      SumMatlangExpr.dimOf I α := by
  simp only [SchemaEncoding.toDatabase_constVal,
    SumMatlangExpr.dimOf_eq, hα, ↓reduceDIte]
  congr 1; exact enc.sizeOf_constOf hα

public theorem dimOf_one_eq_one {K : Type*} (I : MatInstance K Sch) :
    SumMatlangExpr.dimOf I .one = 1 := by
  simp [SumMatlangExpr.dimOf_eq, Sch.one_mem, MatInstance.dim_eq, I.sizeVal_one]

/-- Every free vector variable of a well-typed `sum-MATLANG` expression has size in `Sch.sizes`. -/
public theorem SumMatlangExpr.HasType.freeVar_size_mem {e : SumMatlangExpr M S} {t : MatType S}
    (ht : e.HasType Sch t) {v : VecVar S} (hv : v ∈ e.freeVars) : v.size ∈ Sch.sizes := by
  induction ht with
  | mat _ => simp at hv
  | vec hv' =>
    simp only [SumMatlangExpr.freeVars_vec,
      Finset.mem_singleton] at hv
    subst hv; exact hv'
  | trans _ ih => exact ih hv
  | mul _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hv with h | h
    · exact ih₁ h
    · exact ih₂ h
  | add _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hv with h | h
    · exact ih₁ h
    · exact ih₂ h
  | smul _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hv with h | h
    · exact ih₁ h
    · exact ih₂ h
  | hadamard _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hv with h | h
    · exact ih₁ h
    · exact ih₂ h
  | sumIter _ _ ih => exact ih (Finset.mem_of_mem_erase hv)

/-- Bundled simulation witness produced for a `sum-MATLANG` expression `e : t` at coordinate
variables `(x, y)` and vector-variable naming `vmap`. -/
public structure ExprSimWitness (enc : SchemaEncoding Sch Voc)
    (e : SumMatlangExpr M S) (t : MatType S) (x y : Var) (vmap : VecVar S → Var) where
  /-- Simulating `FO⁺_=` formula. -/
  φ : FOEqFormula arity C
  /-- Type assignment for `φ`. -/
  τ : Var → SizeSym S
  safe : φ.IsSafe
  wg : φ.IsWellGrounded
  overVoc : φ.OverVoc Voc
  binary : φ.IsBinary
  fv : φ.freeVars = {x, y} ∪ e.freeVars.image vmap
  wt : WellTypedEqFormula enc φ τ
  τx : τ x = t.1
  τy : τ y = t.2
  τv : ∀ v ∈ e.freeVars, τ (vmap v) = v.size
  conj : e.IsConj → φ.IsConj
  occs : φ.relOccs = e.matOccs.map enc.relOf
  fix1 : e.IsConj → e.fixDim.1 = true → φ.HasRelOrLeOne x
  fix2 : e.IsConj → e.fixDim.2 = true → φ.HasRelOrLeOne y
  bounded : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
    (∃ w ∈ φ.freeVars, SumMatlangExpr.dimOf I (τ w) < ν w) → φ.eval (enc.toDatabase I) ν = 0
  eval_eq : ∀ (K : Type) [CommSemiring K] (I : MatInstance K Sch) (ν : Var → ℕ+),
    (∀ v ∈ e.freeVars, ν (vmap v) ≤ SumMatlangExpr.dimOf I v.size) →
      φ.eval (enc.toDatabase I) ν =
        e.evalEntry I (fun v => SumMatlangExpr.canonVec (ν (vmap v))) (ν x) (ν y)

private theorem simWitness_mat (enc : SchemaEncoding Sch Voc) {A : M} (hA : A ∈ Sch.mats)
    {x y : Var} (hxy : x ≠ y) (vmap : VecVar S → Var) :
    Nonempty (ExprSimWitness enc (.mat A) (Sch.typeOf A) x y vmap) := by
  classical
  let r := enc.relOf A
  have hr : r ∈ Voc.rels := enc.relOf_mem hA
  have hmr : enc.matOf r = A := enc.matOf_relOf hA
  have har : arity r ≤ 2 := enc.arity_le_two hr
  let τ : Var → SizeSym S := fun w =>
    if w = x then (Sch.typeOf A).1 else if w = y then (Sch.typeOf A).2 else .one
  have hτx : τ x = (Sch.typeOf A).1 := by simp [τ]
  have hτy : τ y = (Sch.typeOf A).2 := by simp [τ, hxy.symm]
  by_cases h0 : arity r = 0
  · have hsc : (Sch.typeOf A).IsScalar := by rw [← hmr]; exact enc.nullary_isScalar hr h0
    have hty1 : (Sch.typeOf A).1 = .one := congrArg Prod.fst hsc
    have hty2 : (Sch.typeOf A).2 = .one := congrArg Prod.snd hsc
    let args : Fin (arity r) → Var := fun i => absurd i.isLt (by omega)
    have himg : Finset.univ.image args = (∅ : Finset Var) := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]; intro i; exact absurd i.isLt (by omega)
    refine ⟨{
      φ := .and (.rel r args) (.and (.le x .one) (.le y .one))
      τ := τ
      safe := ⟨trivial, trivial, trivial⟩
      wg := .and (.rel _ _) (.and (.le _ _) (.le _ _))
      overVoc := ⟨hr, Voc.one_mem, Voc.one_mem⟩
      binary := ⟨har, trivial, trivial⟩
      fv := by ext w; simp [himg]
      wt := .and (.rel0 hr h0 args τ (by rw [hmr]; exact hsc))
        (.and (.le Voc.one_mem τ (by rw [hτx, hty1, enc.sizeOf_one]))
              (.le Voc.one_mem τ (by rw [hτy, hty2, enc.sizeOf_one])))
      τx := hτx, τy := hτy
      τv := by simp
      conj := fun _ => ⟨trivial, trivial, trivial⟩
      occs := by simp [FOEqFormula.relOccs, r]
      fix1 := fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)
      fix2 := fun _ _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
      bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
        simp only [FOEqFormula.freeVars_rel, FOEqFormula.freeVars_le,
          FOEqFormula.freeVars_and, himg,
          Finset.empty_union, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [hτx, hty1, dimOf_one_eq_one] at hgt
          have hnot : ¬ ν w ≤ (enc.toDatabase I).constVal .one Voc.one_mem := by
            rw [(enc.toDatabase I).constVal_one]; exact not_le_of_gt hgt
          simp [Voc.one_mem, hnot]
        · rw [hτy, hty2, dimOf_one_eq_one] at hgt
          have hnot : ¬ ν w ≤ (enc.toDatabase I).constVal .one Voc.one_mem := by
            rw [(enc.toDatabase I).constVal_one]; exact not_le_of_gt hgt
          simp [Voc.one_mem, hnot]
      eval_eq := fun K _ I ν _ => by
        simp only [FOEqFormula.eval_rel, FOEqFormula.eval_le,
          FOEqFormula.eval_and, hr, Voc.one_mem,
          ↓reduceDIte,
          (enc.toDatabase I).constVal_one, SumMatlangExpr.evalEntry_mat,
            hA]
        rw [SchemaEncoding.toDatabase_relVal_apply enc I hr (ν ∘ args),
          enc.tupleToCoords_zero h0]
        simp only [hmr]
        by_cases hx1 : ν x ≤ 1
        · by_cases hy1 : ν y ≤ 1
          · have hx' : ν x = 1 := le_antisymm hx1 one_le
            have hy' : ν y = 1 := le_antisymm hy1 one_le
            simp [hx', hy']
          · simp only [hx1, hy1, ↓reduceIte, mul_zero]
            symm
            have hz := SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I
              (SumMatlangExpr.emptyVecVal K S) (.mat hA) (i := ν x) (j := ν y) (fun h => by
                apply hy1; have := h.2
                have hdim : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = 1 := by
                  simp only [MatInstance.dim_eq]; convert I.sizeVal_one
                rwa [hdim] at this)
            simpa [hA] using hz
        · simp only [hx1, ↓reduceIte, zero_mul, mul_zero]
          symm
          have hz := SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I
            (SumMatlangExpr.emptyVecVal K S) (.mat hA) (i := ν x) (j := ν y) (fun h => by
              apply hx1; have := h.1
              have hdim : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = 1 := by
                simp only [MatInstance.dim_eq]; convert I.sizeVal_one
              rwa [hdim] at this)
          simpa [hA] using hz }⟩
  · by_cases h1 : arity r = 1
    · have hvec : (Sch.typeOf A).IsVector := by rw [← hmr]; exact enc.unary_isVector hr h1
      by_cases h2one : (Sch.typeOf A).2 = .one
      · let args : Fin (arity r) → Var := fun _ => x
        have himg : Finset.univ.image args = ({x} : Finset Var) := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, args]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
        refine ⟨{
          φ := .and (.rel r args) (.le y .one)
          τ := τ
          safe := ⟨trivial, trivial⟩
          wg := .and (.rel _ _) (.le _ _)
          overVoc := ⟨hr, Voc.one_mem⟩
          binary := ⟨har, trivial⟩
          fv := by ext w; simp [himg]
          wt := .and (.rel1 hr h1 args (Sch.typeOf A).1 τ
              (Or.inl (by rw [hmr]; exact Prod.ext rfl h2one)) (by simp [args, hτx]))
            (.le Voc.one_mem τ (by rw [hτy, h2one, enc.sizeOf_one]))
          τx := hτx, τy := hτy
          τv := by simp
          conj := fun _ => ⟨trivial, trivial⟩
          occs := by simp [FOEqFormula.relOccs, r]
          fix1 := fun _ _ => Or.inl ⟨⟨0, by omega⟩, rfl⟩
          fix2 := fun _ _ => Or.inr ⟨rfl, rfl⟩
          bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
            simp only [FOEqFormula.freeVars_rel, FOEqFormula.freeVars_le,
              FOEqFormula.freeVars_and, himg,
              Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · rw [hτx] at hgt
              simp only [FOEqFormula.eval_rel, FOEqFormula.eval_le,
                FOEqFormula.eval_and, hr, ↓reduceDIte]
              rw [SchemaEncoding.toDatabase_relVal_apply enc I hr (ν ∘ args),
                enc.tupleToCoords_one h1]
              simp only [hmr, h2one, ↓reduceIte, Function.comp_apply, args]
              have hout : ¬ (ν w ≤ I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 ∧
                  (1 : ℕ+) ≤ I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) := by
                intro h
                rw [SumMatlangExpr.dimOf_eq_dim I (Sch.type_mem A hA).1] at hgt
                exact not_lt_of_ge h.1 hgt
              have hz := SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I
                (SumMatlangExpr.emptyVecVal K S) (.mat hA) hout
              simp only [SumMatlangExpr.evalEntry_mat,
                hA,
                ↓reduceDIte] at hz
              rw [hz, zero_mul]
            · rw [hτy, h2one, dimOf_one_eq_one] at hgt
              have hnot : ¬ ν w ≤ (enc.toDatabase I).constVal .one Voc.one_mem := by
                rw [(enc.toDatabase I).constVal_one]; exact not_le_of_gt hgt
              simp [Voc.one_mem, hnot]
          eval_eq := fun K _ I ν _ => by
            simp only [FOEqFormula.eval_rel, FOEqFormula.eval_le,
              FOEqFormula.eval_and, hr, Voc.one_mem,
              ↓reduceDIte,
              (enc.toDatabase I).constVal_one, SumMatlangExpr.evalEntry_mat,
                hA]
            rw [SchemaEncoding.toDatabase_relVal_apply enc I hr (ν ∘ args),
              enc.tupleToCoords_one h1]
            simp only [hmr, h2one, ↓reduceIte, Function.comp_apply, args]
            by_cases hy1 : ν y ≤ 1
            · have hy' : ν y = 1 := le_antisymm hy1 one_le; simp [hy']
            · simp only [hy1, ↓reduceIte, mul_zero]
              symm
              have hz := SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I
                (SumMatlangExpr.emptyVecVal K S) (.mat hA) (i := ν x) (j := ν y) (fun h => by
                  apply hy1; have := h.2
                  have hdim : I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 = 1 := by
                    simp only [MatInstance.dim_eq]; convert I.sizeVal_one
                  rwa [hdim] at this)
              simpa [hA] using hz }⟩
      · have h1one : (Sch.typeOf A).1 = .one := by
          rcases hvec with h | h
          · exact h
          · exact absurd h h2one
        let args : Fin (arity r) → Var := fun _ => y
        have himg : Finset.univ.image args = ({y} : Finset Var) := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, args]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
        refine ⟨{
          φ := .and (.le x .one) (.rel r args)
          τ := τ
          safe := ⟨trivial, trivial⟩
          wg := .and (.le _ _) (.rel _ _)
          overVoc := ⟨Voc.one_mem, hr⟩
          binary := ⟨trivial, har⟩
          fv := by ext w; simp [himg]
          wt := .and (.le Voc.one_mem τ (by rw [hτx, h1one, enc.sizeOf_one]))
            (.rel1 hr h1 args (Sch.typeOf A).2 τ
              (Or.inr (by rw [hmr]; exact Prod.ext h1one rfl)) (by simp [args, hτy]))
          τx := hτx, τy := hτy
          τv := by simp
          conj := fun _ => ⟨trivial, trivial⟩
          occs := by simp [FOEqFormula.relOccs, r]
          fix1 := fun _ _ => Or.inl ⟨rfl, rfl⟩
          fix2 := fun _ _ => Or.inr ⟨⟨0, by omega⟩, rfl⟩
          bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
            simp only [FOEqFormula.freeVars_rel, FOEqFormula.freeVars_le,
              FOEqFormula.freeVars_and, himg,
              Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · rw [hτx, h1one, dimOf_one_eq_one] at hgt
              have hnot : ¬ ν w ≤ (enc.toDatabase I).constVal .one Voc.one_mem := by
                rw [(enc.toDatabase I).constVal_one]; exact not_le_of_gt hgt
              simp [Voc.one_mem, hnot]
            · rw [hτy] at hgt
              simp only [FOEqFormula.eval_rel, FOEqFormula.eval_le,
                FOEqFormula.eval_and, hr, ↓reduceDIte]
              rw [SchemaEncoding.toDatabase_relVal_apply enc I hr (ν ∘ args),
                enc.tupleToCoords_one h1]
              simp only [hmr, h2one, ↓reduceIte, Function.comp_apply, args]
              have hout : ¬ ((1 : ℕ+) ≤ I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 ∧
                  ν w ≤ I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) := by
                intro h
                rw [SumMatlangExpr.dimOf_eq_dim I (Sch.type_mem A hA).2] at hgt
                exact not_lt_of_ge h.2 hgt
              have hz := SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I
                (SumMatlangExpr.emptyVecVal K S) (.mat hA) hout
              simp only [SumMatlangExpr.evalEntry_mat,
                hA,
                ↓reduceDIte] at hz
              rw [hz, mul_zero]
          eval_eq := fun K _ I ν _ => by
            simp only [FOEqFormula.eval_rel, FOEqFormula.eval_le,
              FOEqFormula.eval_and, hr, Voc.one_mem,
              ↓reduceDIte,
              (enc.toDatabase I).constVal_one, SumMatlangExpr.evalEntry_mat,
                hA]
            rw [SchemaEncoding.toDatabase_relVal_apply enc I hr (ν ∘ args),
              enc.tupleToCoords_one h1]
            simp only [hmr, h2one, ↓reduceIte, Function.comp_apply, args]
            by_cases hx1 : ν x ≤ 1
            · have hx' : ν x = 1 := le_antisymm hx1 one_le; simp [hx']
            · simp only [hx1, ↓reduceIte, zero_mul]
              symm
              have hz := SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I
                (SumMatlangExpr.emptyVecVal K S) (.mat hA) (i := ν x) (j := ν y) (fun h => by
                  apply hx1; have := h.1
                  have hdim : I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 = 1 := by
                    simp only [MatInstance.dim_eq]; convert I.sizeVal_one
                  rwa [hdim] at this)
              simpa [hA] using hz }⟩
    · have h2 : arity r = 2 := by omega
      let args : Fin (arity r) → Var := fun i => if i.val = 0 then x else y
      have hfv : (FOEqFormula.rel r args : FOEqFormula arity C).freeVars = {x, y} := by
        ext w
        simp only [FOEqFormula.freeVars_rel,
          Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, args]
        constructor
        · rintro ⟨i, rfl⟩; split_ifs <;> simp
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by omega⟩, by simp⟩
          · exact ⟨⟨1, by omega⟩, by simp⟩
      refine ⟨{
        φ := .rel r args
        τ := τ
        safe := trivial, wg := .rel _ _, overVoc := hr, binary := har
        fv := by simp [hfv]
        wt := .rel2 hr h2 args τ (by simp [args, hτx, hmr]) (by simp [args, hτy, hmr])
        τx := hτx, τy := hτy
        τv := by simp
        conj := fun _ => trivial
        occs := by simp [FOEqFormula.relOccs, r]
        fix1 := fun _ _ => ⟨⟨0, by omega⟩, by simp [args]⟩
        fix2 := fun _ _ => ⟨⟨1, by omega⟩, by simp [args]⟩
        bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
          rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [FOEqFormula.eval_rel,
            hr, ↓reduceDIte]
          rw [SchemaEncoding.toDatabase_relVal_apply enc I hr (ν ∘ args),
            enc.tupleToCoords_two h2]
          simp only [hmr, Function.comp_apply, args, ↓reduceIte, Nat.one_ne_zero]
          have hout : ¬ (ν x ≤ I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 ∧
              ν y ≤ I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) := by
            intro h
            rcases hw with rfl | rfl
            · rw [hτx, SumMatlangExpr.dimOf_eq_dim I (Sch.type_mem A hA).1] at hgt
              exact not_lt_of_ge h.1 hgt
            · rw [hτy, SumMatlangExpr.dimOf_eq_dim I (Sch.type_mem A hA).2] at hgt
              exact not_lt_of_ge h.2 hgt
          have hz := SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I
            (SumMatlangExpr.emptyVecVal K S) (.mat hA) hout
          simpa [hA] using hz
        eval_eq := fun K _ I ν _ => by
          simp only [FOEqFormula.eval_rel,
            hr, ↓reduceDIte,
            SumMatlangExpr.evalEntry_mat,
            hA]
          rw [SchemaEncoding.toDatabase_relVal_apply enc I hr (ν ∘ args),
            enc.tupleToCoords_two h2]
          simp [hmr, args] }⟩

private theorem simWitness_vec (enc : SchemaEncoding Sch Voc) {v : VecVar S}
    (hv : v.size ∈ Sch.sizes) {x y : Var} (hxy : x ≠ y) {vmap : VecVar S → Var}
    (hdisj : vmap v ≠ x ∧ vmap v ≠ y) :
    Nonempty (ExprSimWitness enc (.vec v) (v.size, .one) x y vmap) := by
  classical
  let z := vmap v
  have hzx : z ≠ x := hdisj.1
  have hzy : z ≠ y := hdisj.2
  let φ : FOEqFormula arity C :=
    .and (.eq x z) (.and (.le x (enc.constOf v.size)) (.le y .one))
  let τ : Var → SizeSym S := fun w => if w = x ∨ w = z then v.size else .one
  have hτx : τ x = v.size := by simp [τ]
  have hτz : τ z = v.size := by simp [τ]
  have hτy : τ y = .one := by
    simp only [τ, ite_eq_right_iff]
    rintro (h | h)
    · exact absurd h.symm hxy
    · exact absurd h.symm hzy
  have hfv : φ.freeVars = {x, y} ∪ (SumMatlangExpr.vec v : SumMatlangExpr M S).freeVars.image
      vmap := by
    ext w
    simp only [φ, FOEqFormula.freeVars_le, FOEqFormula.freeVars_eq,
      FOEqFormula.freeVars_and,
      SumMatlangExpr.freeVars_vec,
      Finset.image_singleton,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, z]
    tauto
  refine ⟨{
    φ := φ, τ := τ
    safe := ⟨trivial, trivial, trivial⟩
    wg := .eq_left (.and (.le _ _) (.le _ _)) (by simp)
    overVoc := ⟨trivial, enc.constOf_mem hv, Voc.one_mem⟩
    binary := ⟨trivial, trivial, trivial⟩
    fv := hfv
    wt := .and (.eq hv τ hτx hτz)
      (.and (.le (enc.constOf_mem hv) τ (by rw [hτx, enc.sizeOf_constOf hv]))
            (.le Voc.one_mem τ (by rw [hτy, enc.sizeOf_one])))
    τx := hτx, τy := hτy
    τv := fun w hw => by
      simp only [SumMatlangExpr.freeVars_vec,
        Finset.mem_singleton] at hw
      subst hw; exact hτz
    conj := fun _ => ⟨trivial, trivial, trivial⟩
    occs := rfl
    fix1 := fun _ h => by simp at h
    fix2 := fun _ _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
    bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
      rw [hfv] at hw
      simp only [SumMatlangExpr.freeVars_vec,
        Finset.image_singleton, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [φ, FOEqFormula.eval_le, FOEqFormula.eval_eq,
        FOEqFormula.eval_and, enc.constOf_mem hv,
        Voc.one_mem, ↓reduceDIte,
        dimOf_toDatabase_constVal enc I hv, (enc.toDatabase I).constVal_one]
      rcases hw with (h | h) | h
      · subst h; rw [hτx] at hgt
        have hnot : ¬ ν w ≤ SumMatlangExpr.dimOf I v.size := not_le_of_gt hgt
        simp [hnot]
      · subst h; rw [hτy, dimOf_one_eq_one] at hgt
        have hnot : ¬ ν w ≤ 1 := not_le_of_gt hgt
        simp [hnot]
      · subst h; rw [hτz] at hgt
        by_cases heq : ν x = ν (vmap v)
        · have hnot : ¬ ν (vmap v) ≤ SumMatlangExpr.dimOf I v.size := not_le_of_gt hgt
          simp [z, heq, hnot]
        · simp [z, heq]
    eval_eq := fun K _ I ν _ => by
      simp only [φ, FOEqFormula.eval_le, FOEqFormula.eval_eq,
        FOEqFormula.eval_and, enc.constOf_mem hv,
        Voc.one_mem, ↓reduceDIte,
        dimOf_toDatabase_constVal enc I hv, (enc.toDatabase I).constVal_one,
        SumMatlangExpr.evalEntry_vec,
          SumMatlangExpr.canonVec_eq, z]
      have hy1 : ν y ≤ 1 ↔ ν y = 1 := ⟨fun h => le_antisymm h one_le, fun h => h ▸ le_rfl⟩
      by_cases h1 : ν x = ν (vmap v) <;> by_cases h2 : ν x ≤ SumMatlangExpr.dimOf I v.size <;>
        by_cases h3 : ν y = 1
      · simp [h1, h3]
      · have h3' : ¬ ν y ≤ 1 := mt hy1.mp h3
        simp [h1, h3, h3']
      · simp [h1, h3]
      · simp [h1, h3]
      · simp [h1, h3]
      · simp [h1, h3]
      · simp [h1, h3]
      · simp [h1, h3] }⟩

private theorem simWitness_merge_tau (enc : SchemaEncoding Sch Voc)
    {e₁ e₂ : SumMatlangExpr M S} {t : MatType S} {x y : Var} {vmap : VecVar S → Var}
    (hinj : Set.InjOn vmap ((e₁.freeVars ∪ e₂.freeVars : Finset (VecVar S)) : Set (VecVar S)))
    (hdisj : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, vmap v ≠ x ∧ vmap v ≠ y)
    (w₁ : ExprSimWitness enc e₁ t x y vmap) (w₂ : ExprSimWitness enc e₂ t x y vmap) :
    ∃ τ : Var → SizeSym S,
      (∀ w ∈ w₁.φ.freeVars, τ w = w₁.τ w) ∧ (∀ w ∈ w₂.φ.freeVars, τ w = w₂.τ w) := by
  classical
  refine ⟨fun w => if w ∈ w₁.φ.freeVars then w₁.τ w else w₂.τ w,
    fun w hw => by simp [hw], fun w hw => ?_⟩
  by_cases hw₁ : w ∈ w₁.φ.freeVars
  · simp only [hw₁, ↓reduceIte]
    rw [w₁.fv] at hw₁; rw [w₂.fv] at hw
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hw₁ hw
    rcases hw₁ with (rfl | rfl) | ⟨v₁, hv₁, rfl⟩
    · rw [w₁.τx, w₂.τx]
    · rw [w₁.τy, w₂.τy]
    · rcases hw with (h | h) | ⟨v₂, hv₂, h⟩
      · exact absurd h (hdisj v₁ (Finset.mem_union_left _ hv₁)).1
      · exact absurd h (hdisj v₁ (Finset.mem_union_left _ hv₁)).2
      · have hv_eq : v₁ = v₂ :=
          hinj (Finset.mem_union_left _ hv₁) (Finset.mem_union_right _ hv₂) h.symm
        subst hv_eq; rw [w₁.τv v₁ hv₁, w₂.τv v₁ hv₂]
  · simp [hw₁]

private theorem simWitness_mul (enc : SchemaEncoding Sch Voc)
    {e₁ e₂ : SumMatlangExpr M S} {α β γ : SizeSym S}
    (h₁ : e₁.HasType Sch (α, β))
    {x y z : Var} (hxy : x ≠ y) (hzx : x ≠ z) (hzy : z ≠ y)
    {vmap : VecVar S → Var}
    (hinj : Set.InjOn vmap ((e₁.freeVars ∪ e₂.freeVars : Finset (VecVar S)) : Set (VecVar S)))
    (hdisj : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, vmap v ≠ x ∧ vmap v ≠ y)
    (hz_v : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, vmap v ≠ z)
    (w₁ : ExprSimWitness enc e₁ (α, β) x z vmap)
    (w₂ : ExprSimWitness enc e₂ (β, γ) z y vmap) :
    Nonempty (ExprSimWitness enc (.mul e₁ e₂) (α, γ) x y vmap) := by
  classical
  let τ : Var → SizeSym S := fun w => if w ∈ w₁.φ.freeVars then w₁.τ w else w₂.τ w
  have hτ_on₁ : ∀ w ∈ w₁.φ.freeVars, τ w = w₁.τ w := fun w hw => by simp [τ, hw]
  have hτ_on₂ : ∀ w ∈ w₂.φ.freeVars, τ w = w₂.τ w := by
    intro w hw
    by_cases hw₁ : w ∈ w₁.φ.freeVars
    · simp only [τ, hw₁, ↓reduceIte]
      rw [w₁.fv] at hw₁; rw [w₂.fv] at hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hw₁ hw
      rcases hw₁ with (rfl | rfl) | ⟨v₁, hv₁, rfl⟩
      · rcases hw with (h | h) | ⟨v₂, hv₂, h⟩
        · exact absurd h hzx
        · exact absurd h hxy
        · exact absurd h (hdisj v₂ (Finset.mem_union_right _ hv₂)).1
      · rw [w₁.τy, w₂.τx]
      · rcases hw with (h | h) | ⟨v₂, hv₂, h⟩
        · exact absurd h (hz_v v₁ (Finset.mem_union_left _ hv₁))
        · exact absurd h (hdisj v₁ (Finset.mem_union_left _ hv₁)).2
        · have hv_eq : v₁ = v₂ :=
            hinj (Finset.mem_union_left _ hv₁) (Finset.mem_union_right _ hv₂) h.symm
          subst hv_eq; rw [w₁.τv v₁ hv₁, w₂.τv v₁ hv₂]
    · simp [τ, hw₁]
  have hz_in : z ∈ (FOEqFormula.and w₁.φ w₂.φ).freeVars := by
    simp [w₁.fv]
  have hfv : (FOEqFormula.ex z (.and w₁.φ w₂.φ)).freeVars =
      {x, y} ∪ (e₁.freeVars ∪ e₂.freeVars).image vmap := by
    ext w
    simp only [
      FOEqFormula.freeVars_and, FOEqFormula.freeVars_ex, w₁.fv, w₂.fv,
      Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hwz, ((rfl | rfl) | ⟨v, hv, rfl⟩) | ((rfl | rfl) | ⟨v, hv, rfl⟩)⟩
      · exact Or.inl (Or.inl rfl)
      · exact absurd rfl hwz
      · exact Or.inr ⟨v, Or.inl hv, rfl⟩
      · exact absurd rfl hwz
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨v, Or.inr hv, rfl⟩
    · rintro ((rfl | rfl) | ⟨v, hv | hv, rfl⟩)
      · exact ⟨hzx, Or.inl (Or.inl (Or.inl rfl))⟩
      · exact ⟨hzy.symm, Or.inr (Or.inl (Or.inr rfl))⟩
      · exact ⟨hz_v v (Finset.mem_union_left _ hv), Or.inl (Or.inr ⟨v, hv, rfl⟩)⟩
      · exact ⟨hz_v v (Finset.mem_union_right _ hv), Or.inr (Or.inr ⟨v, hv, rfl⟩)⟩
  refine ⟨{
    φ := .ex z (.and w₁.φ w₂.φ), τ := τ
    safe := ⟨w₁.safe, w₂.safe⟩, wg := .ex _ (.and w₁.wg w₂.wg)
    overVoc := ⟨w₁.overVoc, w₂.overVoc⟩
    binary := ⟨w₁.binary, w₂.binary⟩
    fv := hfv
    wt := .ex (.and (w₁.wt.congr_type hτ_on₁) (w₂.wt.congr_type hτ_on₂)) (fun _ _ => rfl)
    τx := by rw [hτ_on₁ x (by simp [w₁.fv]), w₁.τx]
    τy := by rw [hτ_on₂ y (by simp [w₂.fv]), w₂.τy]
    τv := fun v hv => by
      rcases Finset.mem_union.mp hv with h | h
      · rw [hτ_on₁ _ (by rw [w₁.fv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
          w₁.τv v h]
      · rw [hτ_on₂ _ (by rw [w₂.fv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
          w₂.τv v h]
    conj := fun hc => ⟨w₁.conj hc.1, w₂.conj hc.2⟩
    occs := by simp [FOEqFormula.relOccs, w₁.occs, w₂.occs]
    fix1 := fun hc hf => ⟨hzx, Or.inl (w₁.fix1 hc.1 hf)⟩
    fix2 := fun hc hf => ⟨hzy.symm, Or.inr (w₂.fix2 hc.2 hf)⟩
    bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
      have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
      have hw_and : w ∈ (FOEqFormula.and w₁.φ w₂.φ).freeVars := Finset.mem_of_mem_erase hw
      simp only [
        FOEqFormula.eval_and, FOEqFormula.eval_ex, hz_in, ↓reduceIte]
      have hall : ∀ d : ℕ+,
          w₁.φ.eval (enc.toDatabase I) (Function.update ν z d) *
            w₂.φ.eval (enc.toDatabase I) (Function.update ν z d) = 0 := fun d => by
        rcases Finset.mem_union.mp hw_and with hw₁ | hw₂
        · rw [w₁.bounded K I _ ⟨w, hw₁, by
            rw [Function.update_of_ne hwz, ← hτ_on₁ w hw₁]; exact hgt⟩, zero_mul]
        · rw [w₂.bounded K I _ ⟨w, hw₂, by
            rw [Function.update_of_ne hwz, ← hτ_on₂ w hw₂]; exact hgt⟩, mul_zero]
      simp [hall]
    eval_eq := fun K _ I ν hle => by
      rw [FOEqFormula.eval_ex_eq_sum_of_bound (enc.toDatabase I) hz_in ν
        (SumMatlangExpr.dimOf I β) (fun d hgt => by
          simp only [
            FOEqFormula.eval_and]
          rw [w₁.bounded K I _ ⟨z, by simp [w₁.fv], by simp [w₁.τy, hgt]⟩, zero_mul])]
      simp only [
        SumMatlangExpr.evalEntry_mul,
        SumMatlangExpr.inferType_eq_some_iff.mpr h₁,
        FOEqFormula.eval_and]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hev1' := w₁.eval_eq K I (Function.update ν z (succPNat k.val)) (fun v hv => by
        rw [Function.update_of_ne (hz_v v (Finset.mem_union_left _ hv))]
        exact hle v (Finset.mem_union_left _ hv))
      have hev2' := w₂.eval_eq K I (Function.update ν z (succPNat k.val)) (fun v hv => by
        rw [Function.update_of_ne (hz_v v (Finset.mem_union_right _ hv))]
        exact hle v (Finset.mem_union_right _ hv))
      rw [hev1', hev2', Function.update_of_ne hzx, Function.update_self,
        Function.update_of_ne hzy.symm]
      congr 1
      · refine SumMatlangExpr.evalEntry_congr_vecVal I (fun v hv l => ?_) _ _
        rw [Function.update_of_ne (hz_v v (Finset.mem_union_left _ hv))]
      · refine SumMatlangExpr.evalEntry_congr_vecVal I (fun v hv l => ?_) _ _
        rw [Function.update_of_ne (hz_v v (Finset.mem_union_right _ hv))] }⟩

private theorem simWitness_add (enc : SchemaEncoding Sch Voc)
    {e₁ e₂ : SumMatlangExpr M S} {t : MatType S}
    (h₁ : e₁.HasType Sch t) (h₂ : e₂.HasType Sch t)
    {x y : Var} {vmap : VecVar S → Var}
    (hinj : Set.InjOn vmap ((e₁.freeVars ∪ e₂.freeVars : Finset (VecVar S)) : Set (VecVar S)))
    (hdisj : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, vmap v ≠ x ∧ vmap v ≠ y)
    (w₁ : ExprSimWitness enc e₁ t x y vmap)
    (w₂ : ExprSimWitness enc e₂ t x y vmap) :
    Nonempty (ExprSimWitness enc (.add e₁ e₂) t x y vmap) := by
  classical
  let l₁ : List (Var × ConstSym C) :=
    (e₂.freeVars \ e₁.freeVars).toList.map fun v => (vmap v, enc.constOf v.size)
  let l₂ : List (Var × ConstSym C) :=
    (e₁.freeVars \ e₂.freeVars).toList.map fun v => (vmap v, enc.constOf v.size)
  let ψ₁ : FOEqFormula arity C := FOEqFormula.addIneqs l₁ w₁.φ
  let ψ₂ : FOEqFormula arity C := FOEqFormula.addIneqs l₂ w₂.φ
  have hfvψ₁ : ψ₁.freeVars = {x, y} ∪ (e₁.freeVars ∪ e₂.freeVars).image vmap := by
    rw [FOEqFormula.addIneqs_freeVars, w₁.fv]
    ext w
    simp only [l₁, List.map_map, Finset.mem_union, List.mem_toFinset, List.mem_map,
      Finset.mem_toList, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Function.comp_apply]
    constructor
    · rintro (⟨v, ⟨hv₂, _⟩, rfl⟩ | ((rfl | rfl) | ⟨v, hv₁, rfl⟩))
      · exact Or.inr ⟨v, Or.inr hv₂, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨v, Or.inl hv₁, rfl⟩
    · rintro ((rfl | rfl) | ⟨v, hv₁ | hv₂, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr ⟨v, hv₁, rfl⟩)
      · by_cases hv₁ : v ∈ e₁.freeVars
        · exact Or.inr (Or.inr ⟨v, hv₁, rfl⟩)
        · exact Or.inl ⟨v, ⟨hv₂, hv₁⟩, rfl⟩
  have hfvψ₂ : ψ₂.freeVars = {x, y} ∪ (e₁.freeVars ∪ e₂.freeVars).image vmap := by
    rw [FOEqFormula.addIneqs_freeVars, w₂.fv]
    ext w
    simp only [l₂, List.map_map, Finset.mem_union, List.mem_toFinset, List.mem_map,
      Finset.mem_toList, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Function.comp_apply]
    constructor
    · rintro (⟨v, ⟨hv₁, _⟩, rfl⟩ | ((rfl | rfl) | ⟨v, hv₂, rfl⟩))
      · exact Or.inr ⟨v, Or.inl hv₁, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨v, Or.inr hv₂, rfl⟩
    · rintro ((rfl | rfl) | ⟨v, hv₁ | hv₂, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · by_cases hv₂ : v ∈ e₂.freeVars
        · exact Or.inr (Or.inr ⟨v, hv₂, rfl⟩)
        · exact Or.inl ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨v, hv₂, rfl⟩)
  obtain ⟨τ, hτ_on₁, hτ_on₂⟩ := simWitness_merge_tau enc hinj hdisj w₁ w₂
  have hτv : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, τ (vmap v) = v.size := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · rw [hτ_on₁ _ (by rw [w₁.fv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
        w₁.τv v h]
    · rw [hτ_on₂ _ (by rw [w₂.fv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
        w₂.τv v h]
  refine ⟨{
    φ := .or ψ₁ ψ₂, τ := τ
    safe := ⟨FOEqFormula.addIneqs_isSafe w₁.safe, FOEqFormula.addIneqs_isSafe w₂.safe,
      hfvψ₁.trans hfvψ₂.symm⟩
    wg := .or (FOEqFormula.addIneqs_isWellGrounded w₁.wg)
      (FOEqFormula.addIneqs_isWellGrounded w₂.wg)
    overVoc := ⟨FOEqFormula.addIneqs_overVoc (fun p hp => by
      simp only [l₁, List.mem_map, Finset.mem_toList, Finset.mem_sdiff] at hp
      rcases hp with ⟨v, ⟨hv₂, _⟩, rfl⟩
      exact enc.constOf_mem (h₂.freeVar_size_mem hv₂)) w₁.overVoc,
      FOEqFormula.addIneqs_overVoc (fun p hp => by
      simp only [l₂, List.mem_map, Finset.mem_toList, Finset.mem_sdiff] at hp
      rcases hp with ⟨v, ⟨hv₁, _⟩, rfl⟩
      exact enc.constOf_mem (h₁.freeVar_size_mem hv₁)) w₂.overVoc⟩
    binary := ⟨FOEqFormula.addIneqs_isBinary w₁.binary, FOEqFormula.addIneqs_isBinary w₂.binary⟩
    fv := by simp [hfvψ₁, hfvψ₂]
    wt := .or
      (FOEqFormula.addIneqs_wellTyped (fun p hp => by
        simp only [l₁, List.mem_map, Finset.mem_toList, Finset.mem_sdiff] at hp
        rcases hp with ⟨v, ⟨hv₂, _⟩, rfl⟩
        have hsz := h₂.freeVar_size_mem hv₂
        exact ⟨enc.constOf_mem hsz, by
          rw [hτv v (Finset.mem_union_right _ hv₂), enc.sizeOf_constOf hsz]⟩)
        (w₁.wt.congr_type hτ_on₁))
      (FOEqFormula.addIneqs_wellTyped (fun p hp => by
        simp only [l₂, List.mem_map, Finset.mem_toList, Finset.mem_sdiff] at hp
        rcases hp with ⟨v, ⟨hv₁, _⟩, rfl⟩
        have hsz := h₁.freeVar_size_mem hv₁
        exact ⟨enc.constOf_mem hsz, by
          rw [hτv v (Finset.mem_union_left _ hv₁), enc.sizeOf_constOf hsz]⟩)
        (w₂.wt.congr_type hτ_on₂))
    τx := by rw [hτ_on₁ x (by simp [w₁.fv]), w₁.τx]
    τy := by rw [hτ_on₁ y (by simp [w₁.fv]), w₁.τy]
    τv := hτv
    conj := fun hc => absurd hc id
    occs := by
      simp [ψ₁, ψ₂, FOEqFormula.relOccs, FOEqFormula.addIneqs_relOccs,
        w₁.occs, w₂.occs]
    fix1 := fun hc => absurd hc id
    fix2 := fun hc => absurd hc id
    bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
      simp only [
        FOEqFormula.freeVars_or, hfvψ₁, hfvψ₂,
        Finset.union_idempotent] at hw
      simp only [
        FOEqFormula.eval_or]
      have hψ₁0 : ψ₁.eval (enc.toDatabase I) ν = 0 := by
        by_cases hw₁ : w ∈ w₁.φ.freeVars
        · exact FOEqFormula.addIneqs_eval_eq_zero_of_body _ l₁
            (w₁.bounded K I ν ⟨w, hw₁, by rw [← hτ_on₁ w hw₁]; exact hgt⟩)
        · rw [w₁.fv] at hw₁
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image] at hw hw₁
          rcases hw with (rfl | rfl) | ⟨v, hv₁ | hv₂, rfl⟩
          · exact absurd (Or.inl (Or.inl rfl)) hw₁
          · exact absurd (Or.inl (Or.inr rfl)) hw₁
          · exact absurd (Or.inr ⟨v, hv₁, rfl⟩) hw₁
          · have hv_n1 : v ∉ e₁.freeVars := fun h => hw₁ (Or.inr ⟨v, h, rfl⟩)
            have hp : (vmap v, enc.constOf v.size) ∈ l₁ :=
              List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hv₂, hv_n1⟩), rfl⟩
            have hsz := h₂.freeVar_size_mem hv₂
            refine FOEqFormula.addIneqs_eval_eq_zero_of_gt _ hp (enc.constOf_mem hsz) ?_
            rw [dimOf_toDatabase_constVal enc I hsz]
            rwa [hτv v (Finset.mem_union_right _ hv₂)] at hgt
      have hψ₂0 : ψ₂.eval (enc.toDatabase I) ν = 0 := by
        by_cases hw₂ : w ∈ w₂.φ.freeVars
        · exact FOEqFormula.addIneqs_eval_eq_zero_of_body _ l₂
            (w₂.bounded K I ν ⟨w, hw₂, by rw [← hτ_on₂ w hw₂]; exact hgt⟩)
        · rw [w₂.fv] at hw₂
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image] at hw hw₂
          rcases hw with (rfl | rfl) | ⟨v, hv₁ | hv₂, rfl⟩
          · exact absurd (Or.inl (Or.inl rfl)) hw₂
          · exact absurd (Or.inl (Or.inr rfl)) hw₂
          · have hv_n2 : v ∉ e₂.freeVars := fun h => hw₂ (Or.inr ⟨v, h, rfl⟩)
            have hp : (vmap v, enc.constOf v.size) ∈ l₂ :=
              List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hv₁, hv_n2⟩), rfl⟩
            have hsz := h₁.freeVar_size_mem hv₁
            refine FOEqFormula.addIneqs_eval_eq_zero_of_gt _ hp (enc.constOf_mem hsz) ?_
            rw [dimOf_toDatabase_constVal enc I hsz]
            rwa [hτv v (Finset.mem_union_left _ hv₁)] at hgt
          · exact absurd (Or.inr ⟨v, hv₂, rfl⟩) hw₂
      rw [hψ₁0, hψ₂0, add_zero]
    eval_eq := fun K _ I ν hle => by
      simp only [ψ₁, ψ₂,
        FOEqFormula.eval_or,
        SumMatlangExpr.evalEntry_add]
      rw [FOEqFormula.addIneqs_eval_of_le (enc.toDatabase I) (fun p hp => by
            simp only [l₁, List.mem_map, Finset.mem_toList, Finset.mem_sdiff] at hp
            rcases hp with ⟨v, ⟨hv₂, _⟩, rfl⟩
            have hsz := h₂.freeVar_size_mem hv₂
            exact ⟨enc.constOf_mem hsz, by
              rw [dimOf_toDatabase_constVal enc I hsz]
              exact hle v (Finset.mem_union_right _ hv₂)⟩),
          FOEqFormula.addIneqs_eval_of_le (enc.toDatabase I) (fun p hp => by
            simp only [l₂, List.mem_map, Finset.mem_toList, Finset.mem_sdiff] at hp
            rcases hp with ⟨v, ⟨hv₁, _⟩, rfl⟩
            have hsz := h₁.freeVar_size_mem hv₁
            exact ⟨enc.constOf_mem hsz, by
              rw [dimOf_toDatabase_constVal enc I hsz]
              exact hle v (Finset.mem_union_left _ hv₁)⟩),
          w₁.eval_eq K I ν (fun v hv => hle v (Finset.mem_union_left _ hv)),
          w₂.eval_eq K I ν (fun v hv => hle v (Finset.mem_union_right _ hv))] }⟩

private theorem simWitness_smul (enc : SchemaEncoding Sch Voc)
    {e₁ e₂ : SumMatlangExpr M S} {t : MatType S}
    {x y x' y' : Var} (hx'y' : x' ≠ y')
    {vmap : VecVar S → Var}
    (hinj : Set.InjOn vmap ((e₁.freeVars ∪ e₂.freeVars : Finset (VecVar S)) : Set (VecVar S)))
    (hdisj : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, vmap v ≠ x ∧ vmap v ≠ y)
    (hdisj₁ : ∀ v ∈ e₁.freeVars, vmap v ≠ x' ∧ vmap v ≠ y')
    (w₁ : ExprSimWitness enc e₁ (.one, .one) x' y' vmap)
    (w₂ : ExprSimWitness enc e₂ t x y vmap) :
    Nonempty (ExprSimWitness enc (.smul e₁ e₂) t x y vmap) := by
  classical
  let ψ₁ : FOEqFormula arity C := .ex x' (.ex y' w₁.φ)
  have hfvψ₁ : ψ₁.freeVars = e₁.freeVars.image vmap := by
    ext w
    simp only [ψ₁,
      FOEqFormula.freeVars_ex, w₁.fv,
      Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hwx', hwy', (rfl | rfl) | ⟨v, hv, rfl⟩⟩
      · exact absurd rfl hwx'
      · exact absurd rfl hwy'
      · exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(hdisj₁ v hv).1, (hdisj₁ v hv).2, Or.inr ⟨v, hv, rfl⟩⟩
  let τ : Var → SizeSym S := fun w => if w ∈ w₂.φ.freeVars then w₂.τ w else w₁.τ w
  have hτ_on₂ : ∀ w ∈ w₂.φ.freeVars, τ w = w₂.τ w := fun w hw => by simp [τ, hw]
  have hτ_on₁ : ∀ w ∈ ψ₁.freeVars, τ w = w₁.τ w := by
    intro w hw
    rw [hfvψ₁, Finset.mem_image] at hw
    rcases hw with ⟨v₁, hv₁, rfl⟩
    by_cases hw₂ : vmap v₁ ∈ w₂.φ.freeVars
    · simp only [τ, hw₂, ↓reduceIte]
      rw [w₂.fv] at hw₂
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hw₂
      rcases hw₂ with (h | h) | ⟨v₂, hv₂, h⟩
      · exact absurd h (hdisj v₁ (Finset.mem_union_left _ hv₁)).1
      · exact absurd h (hdisj v₁ (Finset.mem_union_left _ hv₁)).2
      · have hv_eq : v₁ = v₂ :=
          hinj (Finset.mem_union_left _ hv₁) (Finset.mem_union_right _ hv₂) h.symm
        subst hv_eq; rw [w₂.τv v₁ hv₂, w₁.τv v₁ hv₁]
    · simp [τ, hw₂]
  have hy'_in : y' ∈ w₁.φ.freeVars := by simp [w₁.fv]
  have hx'_in : x' ∈ (FOEqFormula.ex y' w₁.φ).freeVars := by
    simp [w₁.fv, hx'y']
  refine ⟨{
    φ := .and ψ₁ w₂.φ, τ := τ
    safe := ⟨w₁.safe, w₂.safe⟩, wg := .and (.ex _ (.ex _ w₁.wg)) w₂.wg
    overVoc := ⟨w₁.overVoc, w₂.overVoc⟩
    binary := ⟨w₁.binary, w₂.binary⟩
    fv := by
      rw [FOEqFormula.freeVars_and, hfvψ₁, w₂.fv]
      ext w; simp [Finset.image_union]
    wt := .and (.ex (.ex w₁.wt fun _ _ => rfl) fun w hw => hτ_on₁ w hw)
      (w₂.wt.congr_type hτ_on₂)
    τx := by rw [hτ_on₂ x (by simp [w₂.fv]), w₂.τx]
    τy := by rw [hτ_on₂ y (by simp [w₂.fv]), w₂.τy]
    τv := fun v hv => by
      rcases Finset.mem_union.mp hv with h | h
      · rw [hτ_on₁ _ (by rw [hfvψ₁]; exact Finset.mem_image_of_mem _ h), w₁.τv v h]
      · rw [hτ_on₂ _ (by rw [w₂.fv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
          w₂.τv v h]
    conj := fun hc => ⟨w₁.conj hc.1, w₂.conj hc.2⟩
    occs := by simp [ψ₁, FOEqFormula.relOccs, w₁.occs, w₂.occs]
    fix1 := fun hc hf => Or.inr (w₂.fix1 hc.2 hf)
    fix2 := fun hc hf => Or.inr (w₂.fix2 hc.2 hf)
    bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
      simp only [
        FOEqFormula.eval_and]
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · have hwx' : w ≠ x' := (Finset.mem_erase.mp hw₁).1
        have hwy' : w ≠ y' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw₁)).1
        have hwφ₁ : w ∈ w₁.φ.freeVars :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₁)
        have hψ0 : ψ₁.eval (enc.toDatabase I) ν = 0 := by
          simp only [ψ₁,
            FOEqFormula.eval_ex, hx'_in, hy'_in,
            ↓reduceIte]
          have hall : ∀ d₁ d₂ : ℕ+, w₁.φ.eval (enc.toDatabase I)
              (Function.update (Function.update ν x' d₁) y' d₂) = 0 := fun d₁ d₂ =>
            w₁.bounded K I _ ⟨w, hwφ₁, by
              rw [Function.update_of_ne hwy', Function.update_of_ne hwx', ← hτ_on₁ w hw₁]
              exact hgt⟩
          simp [hall]
        rw [hψ0, zero_mul]
      · rw [w₂.bounded K I ν ⟨w, hw₂, by rw [← hτ_on₂ w hw₂]; exact hgt⟩, mul_zero]
    eval_eq := fun K _ I ν hle => by
      simp only [
        FOEqFormula.eval_and,
        SumMatlangExpr.evalEntry_smul]
      have hψ₁ev : ψ₁.eval (enc.toDatabase I) ν =
          e₁.evalEntry I (fun v => SumMatlangExpr.canonVec (ν (vmap v))) 1 1 := by
        rw [FOEqFormula.eval_ex_eq_sum_of_bound (enc.toDatabase I) hx'_in ν 1 (fun d₁ hgt₁ => by
          simp only [
            FOEqFormula.eval_ex, hy'_in, ↓reduceIte]
          have hall : ∀ d₂ : ℕ+, w₁.φ.eval (enc.toDatabase I)
              (Function.update (Function.update ν x' d₁) y' d₂) = 0 := fun d₂ =>
            w₁.bounded K I _ ⟨x', by simp [w₁.fv], by
              rw [Function.update_of_ne hx'y', Function.update_self, w₁.τx, dimOf_one_eq_one]
              exact hgt₁⟩
          simp [hall])]
        have hone : ((1 : ℕ+) : ℕ) = 1 := rfl
        have hfin0 : ((0 : Fin 1) : ℕ) = 0 := rfl
        rw [sum_fin_congr hone (fun k =>
          (FOEqFormula.ex y' w₁.φ).eval (enc.toDatabase I) (Function.update ν x' (succPNat k))),
          Fin.sum_univ_one, hfin0]
        rw [FOEqFormula.eval_ex_eq_sum_of_bound (enc.toDatabase I) hy'_in _ 1 (fun d₂ hgt₂ =>
          w₁.bounded K I _ ⟨y', by simp [w₁.fv], by
            rw [Function.update_self, w₁.τy, dimOf_one_eq_one]; exact hgt₂⟩),
          sum_fin_congr hone (fun k =>
            w₁.φ.eval (enc.toDatabase I)
              (Function.update (Function.update ν x' (succPNat 0)) y' (succPNat k))),
          Fin.sum_univ_one, hfin0]
        have hs0 : succPNat 0 = 1 := rfl
        rw [hs0, w₁.eval_eq K I _ (fun v hv => by
          rw [Function.update_of_ne (hdisj₁ v hv).2, Function.update_of_ne (hdisj₁ v hv).1]
          exact hle v (Finset.mem_union_left _ hv)),
          Function.update_of_ne hx'y', Function.update_self, Function.update_self]
        refine SumMatlangExpr.evalEntry_congr_vecVal I (fun v hv l => ?_) 1 1
        rw [Function.update_of_ne (hdisj₁ v hv).2, Function.update_of_ne (hdisj₁ v hv).1]
      rw [hψ₁ev, w₂.eval_eq K I ν (fun v hv => hle v (Finset.mem_union_right _ hv))] }⟩

private theorem simWitness_hadamard (enc : SchemaEncoding Sch Voc)
    {e₁ e₂ : SumMatlangExpr M S} {t : MatType S}
    {x y : Var} {vmap : VecVar S → Var}
    (hinj : Set.InjOn vmap ((e₁.freeVars ∪ e₂.freeVars : Finset (VecVar S)) : Set (VecVar S)))
    (hdisj : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, vmap v ≠ x ∧ vmap v ≠ y)
    (w₁ : ExprSimWitness enc e₁ t x y vmap)
    (w₂ : ExprSimWitness enc e₂ t x y vmap) :
    Nonempty (ExprSimWitness enc (.hadamard e₁ e₂) t x y vmap) := by
  classical
  obtain ⟨τ, hτ_on₁, hτ_on₂⟩ := simWitness_merge_tau enc hinj hdisj w₁ w₂
  refine ⟨{
    φ := .and w₁.φ w₂.φ, τ := τ
    safe := ⟨w₁.safe, w₂.safe⟩, wg := .and w₁.wg w₂.wg
    overVoc := ⟨w₁.overVoc, w₂.overVoc⟩
    binary := ⟨w₁.binary, w₂.binary⟩
    fv := by
      ext w
      simp [w₁.fv, w₂.fv, Finset.image_union]
    wt := .and (w₁.wt.congr_type hτ_on₁) (w₂.wt.congr_type hτ_on₂)
    τx := by rw [hτ_on₁ x (by simp [w₁.fv]), w₁.τx]
    τy := by rw [hτ_on₁ y (by simp [w₁.fv]), w₁.τy]
    τv := fun v hv => by
      rcases Finset.mem_union.mp hv with h | h
      · rw [hτ_on₁ _ (by rw [w₁.fv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
          w₁.τv v h]
      · rw [hτ_on₂ _ (by rw [w₂.fv]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
          w₂.τv v h]
    conj := fun hc => ⟨w₁.conj hc.1, w₂.conj hc.2⟩
    occs := by simp [FOEqFormula.relOccs, w₁.occs, w₂.occs]
    fix1 := fun hc hf => by
      simp only [
        SumMatlangExpr.fixDim_hadamard, Bool.or_eq_true] at hf
      rcases hf with h | h
      · exact Or.inl (w₁.fix1 hc.1 h)
      · exact Or.inr (w₂.fix1 hc.2 h)
    fix2 := fun hc hf => by
      simp only [
        SumMatlangExpr.fixDim_hadamard, Bool.or_eq_true] at hf
      rcases hf with h | h
      · exact Or.inl (w₁.fix2 hc.1 h)
      · exact Or.inr (w₂.fix2 hc.2 h)
    bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
      simp only [
        FOEqFormula.eval_and]
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · rw [w₁.bounded K I ν ⟨w, hw₁, by rw [← hτ_on₁ w hw₁]; exact hgt⟩, zero_mul]
      · rw [w₂.bounded K I ν ⟨w, hw₂, by rw [← hτ_on₂ w hw₂]; exact hgt⟩, mul_zero]
    eval_eq := fun K _ I ν hle => by
      simp only [
        FOEqFormula.eval_and,

        SumMatlangExpr.evalEntry_hadamard]
      rw [w₁.eval_eq K I ν (fun v hv => hle v (Finset.mem_union_left _ hv)),
          w₂.eval_eq K I ν (fun v hv => hle v (Finset.mem_union_right _ hv))] }⟩

private theorem simWitness_sumIter (enc : SchemaEncoding Sch Voc)
    {v : VecVar S} (hvsz : v.size ∈ Sch.sizes) {e₁ : SumMatlangExpr M S} {t : MatType S}
    {x y z : Var} (hzx : z ≠ x) (hzy : z ≠ y)
    {vmap : VecVar S → Var}
    (hz_v : ∀ u ∈ e₁.freeVars.erase v, vmap u ≠ z)
    (w₁ : ExprSimWitness enc e₁ t x y (Function.update vmap v z)) :
    Nonempty (ExprSimWitness enc (.sumIter v e₁) t x y vmap) := by
  classical
  let vmap' := Function.update vmap v z
  by_cases hv_mem : v ∈ e₁.freeVars
  · have hz_in : z ∈ w₁.φ.freeVars := by
      rw [w₁.fv]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv_mem, by simp⟩)
    refine ⟨{
      φ := .ex z w₁.φ, τ := w₁.τ
      safe := w₁.safe, wg := .ex _ w₁.wg, overVoc := w₁.overVoc, binary := w₁.binary
      fv := by
        ext w
        simp only [
          FOEqFormula.freeVars_ex, w₁.fv,

          SumMatlangExpr.freeVars_sumIter, Finset.mem_erase,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨hwz, (rfl | rfl) | ⟨u, hu, rfl⟩⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · have huv : u ≠ v := fun h => hwz (by subst h; simp)
            exact Or.inr ⟨u, ⟨huv, hu⟩, by simp [Function.update_of_ne huv]⟩
        · rintro ((rfl | rfl) | ⟨u, ⟨huv, hu⟩, rfl⟩)
          · exact ⟨hzx.symm, Or.inl (Or.inl rfl)⟩
          · exact ⟨hzy.symm, Or.inl (Or.inr rfl)⟩
          · exact ⟨hz_v u (Finset.mem_erase.mpr ⟨huv, hu⟩),
              Or.inr ⟨u, hu, by simp [Function.update_of_ne huv]⟩⟩
      wt := .ex w₁.wt (fun _ _ => rfl)
      τx := w₁.τx, τy := w₁.τy
      τv := fun u hu => by
        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
        simpa [Function.update_of_ne huv] using w₁.τv u (Finset.mem_of_mem_erase hu)
      conj := w₁.conj, occs := w₁.occs
      fix1 := fun hc hf => ⟨hzx.symm, w₁.fix1 hc hf⟩
      fix2 := fun hc hf => ⟨hzy.symm, w₁.fix2 hc hf⟩
      bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
        have hw₁ : w ∈ w₁.φ.freeVars := Finset.mem_of_mem_erase hw
        simp only [
          FOEqFormula.eval_ex, hz_in, ↓reduceIte]
        have hall : ∀ d : ℕ+, w₁.φ.eval (enc.toDatabase I) (Function.update ν z d) = 0 :=
          fun d => w₁.bounded K I _ ⟨w, hw₁, by rw [Function.update_of_ne hwz]; exact hgt⟩
        simp [hall]
      eval_eq := fun K _ I ν hle => by
        have hτ₁z : w₁.τ z = v.size := by simpa using w₁.τv v hv_mem
        rw [FOEqFormula.eval_ex_eq_sum_of_bound (enc.toDatabase I) hz_in ν
          (SumMatlangExpr.dimOf I v.size) (fun d hgt =>
            w₁.bounded K I _ ⟨z, hz_in, by simp [hτ₁z, hgt]⟩)]
        simp only [

          SumMatlangExpr.evalEntry_sumIter]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hev' := w₁.eval_eq K I (Function.update ν z (succPNat k.val)) (fun u hu => by
          by_cases huv : u = v
          · subst huv; simp only [Function.update_self]; exact k.isLt
          · have hne : vmap u ≠ z := hz_v u (Finset.mem_erase.mpr ⟨huv, hu⟩)
            simp only [Function.update_of_ne huv, Function.update_of_ne hne]
            exact hle u (Finset.mem_erase.mpr ⟨huv, hu⟩))
        rw [hev', Function.update_of_ne hzx.symm, Function.update_of_ne hzy.symm]
        refine SumMatlangExpr.evalEntry_congr_vecVal I (fun u hu l => ?_) _ _
        by_cases huv : u = v
        · subst huv; simp
        · have hne : vmap u ≠ z := hz_v u (Finset.mem_erase.mpr ⟨huv, hu⟩)
          simp [Function.update_of_ne huv, Function.update_of_ne hne] }⟩
  · let ψ : FOEqFormula arity C := .and (.le z (enc.constOf v.size)) w₁.φ
    have hz_not_φ₁ : z ∉ w₁.φ.freeVars := by
      rw [w₁.fv]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        not_or, not_exists, not_and]
      refine ⟨⟨hzx, hzy⟩, fun u hu h => ?_⟩
      have huv : u ≠ v := fun heq => hv_mem (heq ▸ hu)
      simp only [Function.update_of_ne huv] at h
      exact hz_v u (Finset.mem_erase.mpr ⟨huv, hu⟩) h
    have hz_in : z ∈ ψ.freeVars := by simp [ψ]
    let τ' : Var → SizeSym S := Function.update w₁.τ z v.size
    refine ⟨{
      φ := .ex z ψ, τ := w₁.τ
      safe := ⟨trivial, w₁.safe⟩, wg := .ex _ (.and (.le _ _) w₁.wg)
      overVoc := ⟨enc.constOf_mem hvsz, w₁.overVoc⟩
      binary := ⟨trivial, w₁.binary⟩
      fv := by
        ext w
        simp only [ψ, FOEqFormula.freeVars_le,
          FOEqFormula.freeVars_and, FOEqFormula.freeVars_ex, w₁.fv,

          SumMatlangExpr.freeVars_sumIter, Finset.mem_erase,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨hwz, rfl | ((rfl | rfl) | ⟨u, hu, rfl⟩)⟩
          · exact absurd rfl hwz
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · have huv : u ≠ v := fun heq => hv_mem (heq ▸ hu)
            exact Or.inr ⟨u, ⟨huv, hu⟩, by simp [Function.update_of_ne huv]⟩
        · rintro ((rfl | rfl) | ⟨u, ⟨huv, hu⟩, rfl⟩)
          · exact ⟨hzx.symm, Or.inr (Or.inl (Or.inl rfl))⟩
          · exact ⟨hzy.symm, Or.inr (Or.inl (Or.inr rfl))⟩
          · exact ⟨hz_v u (Finset.mem_erase.mpr ⟨huv, hu⟩),
              Or.inr (Or.inr ⟨u, hu, by simp [Function.update_of_ne huv]⟩)⟩
      wt := .ex (.and (.le (enc.constOf_mem hvsz) τ' (by simp [τ', enc.sizeOf_constOf hvsz]))
          (w₁.wt.congr_type fun w hw =>
            Function.update_of_ne (fun h => by subst h; exact hz_not_φ₁ hw) _ _))
        (fun w hw => by
          have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
          simp [τ', Function.update_of_ne hwz])
      τx := w₁.τx, τy := w₁.τy
      τv := fun u hu => by
        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
        simpa [Function.update_of_ne huv] using w₁.τv u (Finset.mem_of_mem_erase hu)
      conj := fun hc => ⟨trivial, w₁.conj hc⟩
      occs := by simp [ψ, FOEqFormula.relOccs, w₁.occs]
      fix1 := fun hc hf => ⟨hzx.symm, Or.inr (w₁.fix1 hc hf)⟩
      fix2 := fun hc hf => ⟨hzy.symm, Or.inr (w₁.fix2 hc hf)⟩
      bounded := fun K _ I ν ⟨w, hw, hgt⟩ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
        have hw₁ : w ∈ w₁.φ.freeVars := by
          have := Finset.mem_of_mem_erase hw
          simp only [ψ, FOEqFormula.freeVars_le,
            FOEqFormula.freeVars_and,
            Finset.mem_union, Finset.mem_singleton] at this
          rcases this with rfl | h
          · exact absurd rfl hwz
          · exact h
        simp only [
          FOEqFormula.eval_ex, hz_in, ↓reduceIte]
        have hall : ∀ d : ℕ+, ψ.eval (enc.toDatabase I) (Function.update ν z d) = 0 := fun d => by
          simp only [ψ, FOEqFormula.eval_le,
            FOEqFormula.eval_and]
          rw [w₁.bounded K I _ ⟨w, hw₁, by rw [Function.update_of_ne hwz]; exact hgt⟩, mul_zero]
        simp [hall]
      eval_eq := fun K _ I ν hle => by
        rw [FOEqFormula.eval_ex_eq_sum_of_bound (enc.toDatabase I) hz_in ν
          (SumMatlangExpr.dimOf I v.size) (fun d hgt => by
            have hnot : ¬ d ≤ SumMatlangExpr.dimOf I v.size := not_le_of_gt hgt
            simp [ψ, enc.constOf_mem hvsz,
              dimOf_toDatabase_constVal enc I hvsz, hnot])]
        simp only [

          SumMatlangExpr.evalEntry_sumIter]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk_le : succPNat k.val ≤ SumMatlangExpr.dimOf I v.size := k.isLt
        simp only [ψ, FOEqFormula.eval_le,
          FOEqFormula.eval_and, enc.constOf_mem hvsz,
          ↓reduceDIte,
          dimOf_toDatabase_constVal enc I hvsz, Function.update_self, hk_le, ↓reduceIte, one_mul]
        rw [FOEqFormula.eval_congr_on_freeVars (enc.toDatabase I) w₁.φ
          (ν₁ := Function.update ν z (succPNat k.val)) (ν₂ := ν)
          (fun w hw => Function.update_of_ne (fun h => by subst h; exact hz_not_φ₁ hw) _ _)]
        have hev' := w₁.eval_eq K I ν (fun u hu => by
          have huv : u ≠ v := fun heq => hv_mem (heq ▸ hu)
          simp only [Function.update_of_ne huv]
          exact hle u (Finset.mem_erase.mpr ⟨huv, hu⟩))
        rw [hev']
        refine SumMatlangExpr.evalEntry_congr_vecVal I (fun u hu l => ?_) _ _
        have huv : u ≠ v := fun heq => hv_mem (heq ▸ hu)
        simp [Function.update_of_ne huv] }⟩

/-- **Proposition (`prop:foplusEq-simulates-expression`)** combined with
**Lemma (`lemma:foplusEq-simulates-expression-fixDim`)**:
Every well-typed `sum-MATLANG` expression `e : t` over `Sch` admits an `ExprSimWitness` simulating
`e` by a safe, binary, well-typed `FO⁺_=` formula over `Voc` preserving conjunctivity,
matrix/relation occurrences, and fixed-dimension guardedness. -/
public theorem prop_foplusEq_simulates_expression (enc : SchemaEncoding Sch Voc)
    {e : SumMatlangExpr M S} {t : MatType S} (ht : e.HasType Sch t)
    {x y : Var} (hxy : x ≠ y) (vmap : VecVar S → Var)
    (hinj : Set.InjOn vmap (e.freeVars : Set (VecVar S)))
    (hdisj : ∀ v ∈ e.freeVars, vmap v ≠ x ∧ vmap v ≠ y) :
    Nonempty (ExprSimWitness enc e t x y vmap) := by
  classical
  induction ht generalizing x y vmap with
  | mat hA => exact simWitness_mat enc hA hxy vmap
  | vec hv => exact simWitness_vec enc hv hxy (hdisj _ (Finset.mem_singleton_self _))
  | trans _ ih =>
    obtain ⟨w⟩ := ih hxy.symm vmap hinj (fun v hv => ⟨(hdisj v hv).2, (hdisj v hv).1⟩)
    exact ⟨{
      φ := w.φ, τ := w.τ, safe := w.safe, wg := w.wg
      overVoc := w.overVoc, binary := w.binary
      fv := by rw [w.fv]; ext u; simp; tauto
      wt := w.wt, τx := w.τy, τy := w.τx, τv := w.τv
      conj := w.conj, occs := w.occs
      fix1 := fun hc hf => w.fix2 hc hf
      fix2 := fun hc hf => w.fix1 hc hf
      bounded := w.bounded
      eval_eq := fun K _ I ν hle => by simpa using w.eval_eq K I ν hle }⟩
  | @mul e₁ e₂ α β γ h₁ _ ih₁ ih₂ =>
    let used : Finset Var := {x, y} ∪ (e₁.freeVars ∪ e₂.freeVars).image vmap
    let z : Var := freshVar used
    have hz_not : z ∉ used := freshVar_not_mem used
    have hzx : x ≠ z := fun h => hz_not (by simp [used, ← h])
    have hzy : z ≠ y := fun h => hz_not (by simp [used, h])
    have hz_v : ∀ v ∈ e₁.freeVars ∪ e₂.freeVars, vmap v ≠ z := fun v hv h =>
      hz_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, h⟩))
    obtain ⟨w₁⟩ := ih₁ hzx vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (fun v hv => ⟨(hdisj v (Finset.mem_union_left _ hv)).1,
        hz_v v (Finset.mem_union_left _ hv)⟩)
    obtain ⟨w₂⟩ := ih₂ hzy vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_right))
      (fun v hv => ⟨hz_v v (Finset.mem_union_right _ hv),
        (hdisj v (Finset.mem_union_right _ hv)).2⟩)
    exact simWitness_mul enc h₁ hxy hzx hzy hinj hdisj hz_v w₁ w₂
  | add h₁ h₂ ih₁ ih₂ =>
    obtain ⟨w₁⟩ := ih₁ hxy vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (fun v hv => hdisj v (Finset.mem_union_left _ hv))
    obtain ⟨w₂⟩ := ih₂ hxy vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_right))
      (fun v hv => hdisj v (Finset.mem_union_right _ hv))
    exact simWitness_add enc h₁ h₂ hinj hdisj w₁ w₂
  | @smul e₁ e₂ _ _ _ _ ih₁ ih₂ =>
    let used : Finset Var := {x, y} ∪ (e₁.freeVars ∪ e₂.freeVars).image vmap
    let x' : Var := freshVar used
    let y' : Var := freshVar (insert x' used)
    have hx'_not : x' ∉ used := freshVar_not_mem used
    have hy'_not : y' ∉ insert x' used := freshVar_not_mem (insert x' used)
    have hx'y' : x' ≠ y' := fun h => hy'_not (by simp [h])
    have hdisj₁ : ∀ v ∈ e₁.freeVars, vmap v ≠ x' ∧ vmap v ≠ y' := fun v hv =>
      ⟨fun h => hx'_not (Finset.mem_union_right _
         (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv, h⟩)),
       fun h => hy'_not (Finset.mem_insert_of_mem (Finset.mem_union_right _
         (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv, h⟩)))⟩
    obtain ⟨w₁⟩ := ih₁ hx'y' vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_left)) hdisj₁
    obtain ⟨w₂⟩ := ih₂ hxy vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_right))
      (fun v hv => hdisj v (Finset.mem_union_right _ hv))
    exact simWitness_smul enc hx'y' hinj hdisj hdisj₁ w₁ w₂
  | hadamard _ _ ih₁ ih₂ =>
    obtain ⟨w₁⟩ := ih₁ hxy vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (fun v hv => hdisj v (Finset.mem_union_left _ hv))
    obtain ⟨w₂⟩ := ih₂ hxy vmap
      (hinj.mono (Finset.coe_subset.mpr Finset.subset_union_right))
      (fun v hv => hdisj v (Finset.mem_union_right _ hv))
    exact simWitness_hadamard enc hinj hdisj w₁ w₂
  | @sumIter v e₁ _ _ hvsz _ ih =>
    let used : Finset Var := {x, y} ∪ (e₁.freeVars.erase v).image vmap
    let z : Var := freshVar used
    have hz_not : z ∉ used := freshVar_not_mem used
    have hzx : z ≠ x := fun h => hz_not (by simp [used, h])
    have hzy : z ≠ y := fun h => hz_not (by simp [used, h])
    have hz_v : ∀ u ∈ e₁.freeVars.erase v, vmap u ≠ z := fun u hu h =>
      hz_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, h⟩))
    have hinj' : Set.InjOn (Function.update vmap v z) (e₁.freeVars : Set (VecVar S)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_cases h1v : u₁ = v <;> by_cases h2v : u₂ = v
      · exact h1v.trans h2v.symm
      · exfalso; subst h1v
        simp only [Function.update_self, Function.update_of_ne h2v] at heq
        exact hz_v u₂ (Finset.mem_erase.mpr ⟨h2v, hu₂⟩) heq.symm
      · exfalso; subst h2v
        simp only [Function.update_self, Function.update_of_ne h1v] at heq
        exact hz_v u₁ (Finset.mem_erase.mpr ⟨h1v, hu₁⟩) heq
      · simp only [Function.update_of_ne h1v, Function.update_of_ne h2v] at heq
        exact hinj (Finset.mem_erase.mpr ⟨h1v, hu₁⟩) (Finset.mem_erase.mpr ⟨h2v, hu₂⟩) heq
    have hdisj' : ∀ u ∈ e₁.freeVars,
        Function.update vmap v z u ≠ x ∧ Function.update vmap v z u ≠ y := fun u hu => by
      by_cases huv : u = v
      · subst huv; simp [hzx, hzy]
      · simp only [Function.update_of_ne huv]
        exact hdisj u (Finset.mem_erase.mpr ⟨huv, hu⟩)
    obtain ⟨w₁⟩ := ih hxy (Function.update vmap v z) hinj' hdisj'
    exact simWitness_sumIter enc hvsz hzx hzy hz_v w₁

end SumToFOEq

end

end Papers.arxiv_2310_04118
