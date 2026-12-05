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
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Prenex Normal Form and Flattening for Well-Grounded Conjunctive `FO⁺_=` Formulas

This module defines `PrenexEq` (prenex representation of conjunctive `FO⁺_=` formulas as bound
variables, `CQAtom`s, and equality pairs), bounded-domain prenex evaluation `evalPrenex`,
equality-graph groundedness (`EqReach`, `Grounded`, `HasRelOrLeOneIn`), and proves modular
flattening (`flatten_conj_eq`) for every well-grounded conjunctive `FO⁺_=` formula.
-/

namespace Papers.arxiv_2310_04118

public section

section PrenexEq

variable {R C : Type*} {arity : R → ℕ}

/-- Pointwise variable substitution `w ↦ if w = u then v else w`. -/
@[expose] public def substVarFn (u v w : Var) : Var :=
  if w = u then v else w

/-- Substitute variable `u` by `v` in a `CQAtom`. -/
@[expose] public def CQAtom.substVar (u v : Var) : CQAtom arity C → CQAtom arity C
  | .rel r args => .rel r (fun i => substVarFn u v (args i))
  | .le x c => .le (substVarFn u v x) c

/-- Substitute variable `u` by `v` in an equality pair. -/
@[expose] public def substEqPair (u v : Var) (p : Var × Var) : Var × Var :=
  (substVarFn u v p.1, substVarFn u v p.2)

/-- Prenex conjunctive `FO⁺_=` representation: existential binder list, atom list, and equality
list. -/
public structure PrenexEq (arity : R → ℕ) (C : Type*) where
  /-- Existentially quantified variables. -/
  bound : List Var
  /-- Relational and inequality atoms. -/
  atoms : List (CQAtom arity C)
  /-- Equality constraints `u = v`. -/
  eqs : List (Var × Var)

/-- Variables occurring in a list of `CQAtom`s. -/
@[expose] public def atomsVars (as : List (CQAtom arity C)) : Finset Var :=
  as.foldr (fun a s => a.vars ∪ s) ∅

/-- Variables occurring in a list of equality pairs. -/
@[expose] public def eqsVars (eqs : List (Var × Var)) : Finset Var :=
  eqs.foldr (fun p s => {p.1, p.2} ∪ s) ∅

/-- All variables occurring in a `PrenexEq` (in atoms or equalities). -/
@[expose] public def PrenexEq.vars (p : PrenexEq arity C) : Finset Var :=
  atomsVars p.atoms ∪ eqsVars p.eqs

/-- Relation symbols occurring in a list of `CQAtom`s. -/
@[expose] public def atomsRelSymbols (as : List (CQAtom arity C)) : List R :=
  as.filterMap fun a => match a with | .rel r _ => some r | .le _ _ => none

/-- Undirected reachability in the equality graph induced by `eqs`. -/
@[expose] public def EqReach (eqs : List (Var × Var)) : Var → Var → Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ eqs ∨ (b, a) ∈ eqs)

/-- A variable `w` is grounded by `(atoms, eqs)` if it is connected via `eqs` to some variable
occurring in `atoms`. -/
@[expose] public def Grounded (atoms : List (CQAtom arity C)) (eqs : List (Var × Var))
    (w : Var) : Prop :=
  ∃ a ∈ atomsVars atoms, EqReach eqs w a

/-- Guarded-dimension witness on `(atoms, eqs)`: `w` is connected via `eqs` to some variable `z`
appearing in a relational atom of `atoms` or in `z ≤ 1`. -/
@[expose] public def HasRelOrLeOneIn (atoms : List (CQAtom arity C)) (eqs : List (Var × Var))
    (w : Var) : Prop :=
  ∃ z : Var, EqReach eqs w z ∧
    ((∃ a ∈ atoms, a.isRel = true ∧ z ∈ a.vars) ∨ CQAtom.le z .one ∈ atoms)

/-- Product evaluation of a list of `CQAtom`s. -/
@[expose] public def evalAtoms {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (as : List (CQAtom arity C))
    (ν : Var → ℕ+) : K :=
  (as.map fun a => a.eval db ν).prod

/-- Indicator evaluation of a list of equality constraints. -/
@[expose] public def evalEqs {K : Type*} [CommSemiring K] (eqs : List (Var × Var))
    (ν : Var → ℕ+) : K :=
  if ∀ p ∈ eqs, ν p.1 = ν p.2 then 1 else 0

/-- Bounded-domain prenex evaluation summing each bound variable over `1 .. db.maxVal`. -/
@[expose] public def evalPrenex {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) :
    List Var → List (CQAtom arity C) → List (Var × Var) → (Var → ℕ+) → K
  | [], as, eqs, ν => evalAtoms db as ν * evalEqs eqs ν
  | y :: ys, as, eqs, ν =>
    ∑ d : Fin db.maxVal, evalPrenex db ys as eqs (Function.update ν y (succPNat d.val))

public theorem substVarFn_eq (u v w : Var) : substVarFn u v w = if w = u then v else w := rfl
public theorem substEqPair_eq (u v : Var) (p : Var × Var) :
    substEqPair u v p = (substVarFn u v p.1, substVarFn u v p.2) := rfl
public theorem atomsVars_eq (as : List (CQAtom arity C)) :
    atomsVars as = as.foldr (fun a s => a.vars ∪ s) ∅ := rfl
public theorem eqsVars_eq (eqs : List (Var × Var)) :
    eqsVars eqs = eqs.foldr (fun p s => {p.1, p.2} ∪ s) ∅ := rfl
public theorem evalAtoms_eq {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (as : List (CQAtom arity C)) (ν : Var → ℕ+) :
    evalAtoms db as ν = (as.map fun a => a.eval db ν).prod := rfl
public theorem evalEqs_eq {K : Type*} [CommSemiring K] (eqs : List (Var × Var)) (ν : Var → ℕ+) :
    evalEqs (K := K) eqs ν = if ∀ p ∈ eqs, ν p.1 = ν p.2 then 1 else 0 := rfl
public theorem evalPrenex_nil {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (as : List (CQAtom arity C))
    (eqs : List (Var × Var)) (ν : Var → ℕ+) :
    evalPrenex db [] as eqs ν = evalAtoms db as ν * evalEqs eqs ν := rfl
public theorem evalPrenex_cons {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (y : Var) (ys : List Var)
    (as : List (CQAtom arity C)) (eqs : List (Var × Var)) (ν : Var → ℕ+) :
    evalPrenex db (y :: ys) as eqs ν =
      ∑ d : Fin db.maxVal, evalPrenex db ys as eqs (Function.update ν y (succPNat d.val)) := rfl

public theorem mem_atomsVars_iff {as : List (CQAtom arity C)} {w : Var} :
    w ∈ atomsVars as ↔ ∃ a ∈ as, w ∈ a.vars := by
  induction as with
  | nil => simp [atomsVars]
  | cons a rest ih =>
    change w ∈ a.vars ∪ atomsVars rest ↔ ∃ b ∈ a :: rest, w ∈ b.vars
    rw [Finset.mem_union, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

public theorem mem_eqsVars_iff {eqs : List (Var × Var)} {w : Var} :
    w ∈ eqsVars eqs ↔ ∃ p ∈ eqs, w = p.1 ∨ w = p.2 := by
  induction eqs with
  | nil => simp [eqsVars]
  | cons p rest ih =>
    change w ∈ ({p.1, p.2} : Finset Var) ∪ eqsVars rest ↔ ∃ q ∈ p :: rest, w = q.1 ∨ w = q.2
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

public theorem atomsVars_append (as₁ as₂ : List (CQAtom arity C)) :
    atomsVars (as₁ ++ as₂) = atomsVars as₁ ∪ atomsVars as₂ := by
  ext w
  simp only [mem_atomsVars_iff, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨a, h1 | h2, hw⟩
    · exact Or.inl ⟨a, h1, hw⟩
    · exact Or.inr ⟨a, h2, hw⟩
  · rintro (⟨a, h1, hw⟩ | ⟨a, h2, hw⟩)
    · exact ⟨a, Or.inl h1, hw⟩
    · exact ⟨a, Or.inr h2, hw⟩

public theorem eqsVars_append (e₁ e₂ : List (Var × Var)) :
    eqsVars (e₁ ++ e₂) = eqsVars e₁ ∪ eqsVars e₂ := by
  ext w
  simp only [mem_eqsVars_iff, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨p, h1 | h2, hw⟩
    · exact Or.inl ⟨p, h1, hw⟩
    · exact Or.inr ⟨p, h2, hw⟩
  · rintro (⟨p, h1, hw⟩ | ⟨p, h2, hw⟩)
    · exact ⟨p, Or.inl h1, hw⟩
    · exact ⟨p, Or.inr h2, hw⟩

public theorem atomsRelSymbols_append (as₁ as₂ : List (CQAtom arity C)) :
    atomsRelSymbols (as₁ ++ as₂) = atomsRelSymbols as₁ ++ atomsRelSymbols as₂ := by
  simp [atomsRelSymbols, List.filterMap_append]

public theorem CQAtom.vars_substVar (u v : Var) (a : CQAtom arity C) :
    (a.substVar u v).vars = a.vars.image (substVarFn u v) := by
  cases a with
  | rel r args => ext w; simp [CQAtom.substVar, CQAtom.vars_eq]
  | le x c => ext w; simp [CQAtom.substVar, CQAtom.vars_eq]

public theorem atomsVars_subst (u v : Var) (as : List (CQAtom arity C)) :
    atomsVars (as.map (CQAtom.substVar u v)) = (atomsVars as).image (substVarFn u v) := by
  ext w
  simp only [mem_atomsVars_iff, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hw⟩
    rw [CQAtom.vars_substVar, Finset.mem_image] at hw
    rcases hw with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
  · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩
    refine ⟨a.substVar u v, ⟨a, ha, rfl⟩, ?_⟩
    rw [CQAtom.vars_substVar]
    exact Finset.mem_image_of_mem _ hx

public theorem eqsVars_subst (u v : Var) (eqs : List (Var × Var)) :
    eqsVars (eqs.map (substEqPair u v)) = (eqsVars eqs).image (substVarFn u v) := by
  ext w
  simp only [mem_eqsVars_iff, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h | h⟩
    · exact ⟨p.1, ⟨p, hp, Or.inl rfl⟩, h.symm⟩
    · exact ⟨p.2, ⟨p, hp, Or.inr rfl⟩, h.symm⟩
  · rintro ⟨x, ⟨p, hp, rfl | rfl⟩, rfl⟩
    · exact ⟨substEqPair u v p, ⟨p, hp, rfl⟩, Or.inl rfl⟩
    · exact ⟨substEqPair u v p, ⟨p, hp, rfl⟩, Or.inr rfl⟩

public theorem atomsRelSymbols_subst (u v : Var) (as : List (CQAtom arity C)) :
    atomsRelSymbols (as.map (CQAtom.substVar u v)) = atomsRelSymbols as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | rel r args =>
      change r :: atomsRelSymbols (rest.map (CQAtom.substVar u v)) = r :: atomsRelSymbols rest
      rw [ih]
    | le x c =>
      change atomsRelSymbols (rest.map (CQAtom.substVar u v)) = atomsRelSymbols rest
      exact ih

public theorem eqReach_mono {e₁ e₂ : List (Var × Var)} (hsub : ∀ p ∈ e₁, p ∈ e₂) {u v : Var}
    (h : EqReach e₁ u v) : EqReach e₂ u v := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    refine ih.tail ?_
    rcases hab with h | h
    · exact Or.inl (hsub _ h)
    · exact Or.inr (hsub _ h)

public theorem eqReach_subst {u v : Var} {rest : List (Var × Var)} {a b : Var}
    (h : EqReach ((u, v) :: rest) a b) :
    EqReach (rest.map (substEqPair u v)) (substVarFn u v a) (substVarFn u v b) := by
  have hs : substVarFn u v u = substVarFn u v v := by
    unfold substVarFn
    by_cases hvu : v = u
    · simp [hvu]
    · simp [hvu]
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with hmem | hmem
    · rcases List.mem_cons.mp hmem with heq | hrest
      · cases heq; rw [hs]
      · exact .single (Or.inl (List.mem_map.mpr ⟨_, hrest, rfl⟩))
    · rcases List.mem_cons.mp hmem with heq | hrest
      · cases heq; rw [← hs]
      · exact .single (Or.inr (List.mem_map.mpr ⟨_, hrest, rfl⟩))

public theorem eqReach_subst_all {u v : Var} {eqs : List (Var × Var)} {a b : Var}
    (h : EqReach eqs a b) :
    EqReach (eqs.map (substEqPair u v)) (substVarFn u v a) (substVarFn u v b) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.trans (.single ?_)
    rcases hstep with hmem | hmem
    · exact Or.inl (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, hmem, rfl⟩)

public theorem eqReach_drop_self {u : Var} {rest : List (Var × Var)} {a b : Var}
    (h : EqReach ((u, u) :: rest) a b) : EqReach rest a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with hmem | hmem
    · rcases List.mem_cons.mp hmem with heq | hrest
      · cases heq; exact ih
      · exact ih.tail (Or.inl hrest)
    · rcases List.mem_cons.mp hmem with heq | hrest
      · cases heq; exact ih
      · exact ih.tail (Or.inr hrest)

public theorem eqReach_nil_iff {a b : Var} : EqReach [] a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ => simp at hstep
  · rintro rfl; exact .refl

public theorem eqReach_eval_eq {eqs : List (Var × Var)} {ν : Var → ℕ+}
    (hν : ∀ p ∈ eqs, ν p.1 = ν p.2) {a b : Var} (hr : EqReach eqs a b) :
    ν a = ν b := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with h | h
    · exact ih.trans (hν _ h)
    · exact ih.trans (hν _ h).symm

public theorem grounded_mem_vars {as : List (CQAtom arity C)} {eqs : List (Var × Var)} {w : Var}
    (hg : Grounded as eqs w) : w ∈ atomsVars as ∪ eqsVars eqs := by
  rcases hg with ⟨a, ha, hr⟩
  cases Relation.ReflTransGen.cases_head hr with
  | inl heq => subst heq; exact Finset.mem_union_left _ ha
  | inr hstep =>
    rcases hstep with ⟨z, hxz, _⟩
    refine Finset.mem_union_right _ (mem_eqsVars_iff.mpr ?_)
    rcases hxz with h | h
    · exact ⟨(w, z), h, Or.inl rfl⟩
    · exact ⟨(z, w), h, Or.inr rfl⟩

public theorem grounded_subst {u v : Var} {as : List (CQAtom arity C)} {rest : List (Var × Var)}
    {w : Var} (hg : Grounded as ((u, v) :: rest) w) :
    Grounded (as.map (CQAtom.substVar u v)) (rest.map (substEqPair u v)) (substVarFn u v w) := by
  rcases hg with ⟨a, ha, hr⟩
  refine ⟨substVarFn u v a, ?_, eqReach_subst hr⟩
  rw [atomsVars_subst]
  exact Finset.mem_image_of_mem _ ha

public theorem grounded_subst_all {u v : Var} {as : List (CQAtom arity C)}
    {eqs : List (Var × Var)} {w : Var} (hg : Grounded as eqs w) :
    Grounded (as.map (CQAtom.substVar u v)) (eqs.map (substEqPair u v)) (substVarFn u v w) := by
  rcases hg with ⟨a, ha, hr⟩
  refine ⟨substVarFn u v a, ?_, eqReach_subst_all hr⟩
  rw [atomsVars_subst]
  exact Finset.mem_image_of_mem _ ha

public theorem hasRelOrLeOneIn_subst {u v : Var} {as : List (CQAtom arity C)}
    {rest : List (Var × Var)} {w : Var} (hh : HasRelOrLeOneIn as ((u, v) :: rest) w) :
    HasRelOrLeOneIn (as.map (CQAtom.substVar u v)) (rest.map (substEqPair u v))
      (substVarFn u v w) := by
  rcases hh with ⟨z, hr, hrel | hle⟩
  · rcases hrel with ⟨a, ha, hisrel, hz⟩
    refine ⟨substVarFn u v z, eqReach_subst hr, Or.inl ⟨a.substVar u v,
      List.mem_map.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩⟩
    · cases a <;> exact hisrel
    · rw [CQAtom.vars_substVar]; exact Finset.mem_image_of_mem _ hz
  · exact ⟨substVarFn u v z, eqReach_subst hr, Or.inr (List.mem_map.mpr ⟨_, hle, rfl⟩)⟩

public theorem hasRelOrLeOneIn_subst_all {u v : Var} {as : List (CQAtom arity C)}
    {eqs : List (Var × Var)} {w : Var} (hh : HasRelOrLeOneIn as eqs w) :
    HasRelOrLeOneIn (as.map (CQAtom.substVar u v)) (eqs.map (substEqPair u v))
      (substVarFn u v w) := by
  rcases hh with ⟨z, hr, hrel | hle⟩
  · rcases hrel with ⟨a, ha, hisrel, hz⟩
    refine ⟨substVarFn u v z, eqReach_subst_all hr, Or.inl ⟨a.substVar u v,
      List.mem_map.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩⟩
    · cases a <;> exact hisrel
    · rw [CQAtom.vars_substVar]; exact Finset.mem_image_of_mem _ hz
  · exact ⟨substVarFn u v z, eqReach_subst_all hr, Or.inr (List.mem_map.mpr ⟨_, hle, rfl⟩)⟩

section EvalPrenexLemmas

variable {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

public theorem CQAtom.eval_toFormula (db : Database K Voc) (a : CQAtom arity C)
    (ν : Var → ℕ+) : a.toFormula.eval db ν = a.eval db ν := by
  cases a <;> rfl

public theorem CQAtom.eval_congr (db : Database K Voc) (a : CQAtom arity C) {ν₁ ν₂ : Var → ℕ+}
    (h : ∀ w ∈ a.vars, ν₁ w = ν₂ w) : a.eval db ν₁ = a.eval db ν₂ := by
  cases a with
  | rel r args =>
    simp only [CQAtom.eval_eq]
    split_ifs with hr
    · congr 1; funext i; exact h (args i) (Finset.mem_image_of_mem args (Finset.mem_univ i))
    · rfl
  | le x c =>
    simp only [CQAtom.eval_eq, h x (Finset.mem_singleton_self x)]

public theorem CQAtom.eval_substVar (db : Database K Voc) (u v : Var) (a : CQAtom arity C)
    (ν : Var → ℕ+) : (a.substVar u v).eval db ν = a.eval db (ν ∘ substVarFn u v) := by
  cases a <;> rfl

public theorem CQAtom.eval_eq_zero_of_gt_maxVal (db : Database K Voc) (a : CQAtom arity C)
    {ν : Var → ℕ+} {w : Var} (hw : w ∈ a.vars) (hgt : db.maxVal < ν w) :
    a.eval db ν = 0 := by
  rw [← CQAtom.eval_toFormula]
  have hsafe : a.toFormula.IsSafe := by cases a <;> trivial
  have hfv : w ∈ a.toFormula.freeVars := by
    cases a <;> simpa [CQAtom.toFormula_eq, CQAtom.vars_eq] using hw
  exact FOFormula.eval_eq_zero_of_gt_maxVal db hsafe hfv hgt

public theorem evalAtoms_append (db : Database K Voc) (as₁ as₂ : List (CQAtom arity C))
    (ν : Var → ℕ+) : evalAtoms db (as₁ ++ as₂) ν = evalAtoms db as₁ ν * evalAtoms db as₂ ν := by
  simp [evalAtoms, List.map_append, List.prod_append]

public theorem evalAtoms_congr (db : Database K Voc) (as : List (CQAtom arity C))
    {ν₁ ν₂ : Var → ℕ+} (h : ∀ w ∈ atomsVars as, ν₁ w = ν₂ w) :
    evalAtoms db as ν₁ = evalAtoms db as ν₂ := by
  unfold evalAtoms
  congr 1
  refine List.map_congr_left fun a ha => CQAtom.eval_congr db a fun w hw =>
    h w (mem_atomsVars_iff.mpr ⟨a, ha, hw⟩)

public theorem evalAtoms_subst (db : Database K Voc) (u v : Var) (as : List (CQAtom arity C))
    (ν : Var → ℕ+) :
    evalAtoms db (as.map (CQAtom.substVar u v)) ν = evalAtoms db as (ν ∘ substVarFn u v) := by
  simp only [evalAtoms, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => CQAtom.eval_substVar db u v a ν

public theorem evalAtoms_eq_zero_of_gt_maxVal (db : Database K Voc) {as : List (CQAtom arity C)}
    {ν : Var → ℕ+} {w : Var} (hw : w ∈ atomsVars as) (hgt : db.maxVal < ν w) :
    evalAtoms db as ν = 0 := by
  rcases mem_atomsVars_iff.mp hw with ⟨a, ha, hwa⟩
  have hz : a.eval db ν = 0 := CQAtom.eval_eq_zero_of_gt_maxVal db a hwa hgt
  exact List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, hz⟩)

public theorem evalEqs_append (e₁ e₂ : List (Var × Var)) (ν : Var → ℕ+) :
    evalEqs (K := K) (e₁ ++ e₂) ν = evalEqs (K := K) e₁ ν * evalEqs (K := K) e₂ ν := by
  unfold evalEqs
  have h12 : (∀ p ∈ e₁ ++ e₂, ν p.1 = ν p.2) ↔
      (∀ p ∈ e₁, ν p.1 = ν p.2) ∧ (∀ p ∈ e₂, ν p.1 = ν p.2) := by
    constructor
    · intro h
      exact ⟨fun p hp => h p (List.mem_append_left _ hp),
        fun p hp => h p (List.mem_append_right _ hp)⟩
    · rintro ⟨h1, h2⟩ p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact h1 p hp
      · exact h2 p hp
  simp only [h12]
  split_ifs <;> first | exact (mul_one 1).symm | exact (mul_zero _).symm |
    exact (zero_mul _).symm | tauto

public theorem evalEqs_congr (eqs : List (Var × Var)) {ν₁ ν₂ : Var → ℕ+}
    (h : ∀ w ∈ eqsVars eqs, ν₁ w = ν₂ w) :
    evalEqs (K := K) eqs ν₁ = evalEqs (K := K) eqs ν₂ := by
  unfold evalEqs
  have hiff : (∀ p ∈ eqs, ν₁ p.1 = ν₁ p.2) ↔ (∀ p ∈ eqs, ν₂ p.1 = ν₂ p.2) := by
    refine ⟨fun h1 p hp => ?_, fun h2 p hp => ?_⟩
    · rw [← h p.1 (mem_eqsVars_iff.mpr ⟨p, hp, Or.inl rfl⟩),
          ← h p.2 (mem_eqsVars_iff.mpr ⟨p, hp, Or.inr rfl⟩)]
      exact h1 p hp
    · rw [h p.1 (mem_eqsVars_iff.mpr ⟨p, hp, Or.inl rfl⟩),
          h p.2 (mem_eqsVars_iff.mpr ⟨p, hp, Or.inr rfl⟩)]
      exact h2 p hp
  simp only [hiff]

public theorem evalEqs_subst (u v : Var) (eqs : List (Var × Var)) (ν : Var → ℕ+) :
    evalEqs (K := K) (eqs.map (substEqPair u v)) ν =
      evalEqs (K := K) eqs (ν ∘ substVarFn u v) := by
  unfold evalEqs
  have hiff : (∀ p ∈ eqs.map (substEqPair u v), ν p.1 = ν p.2) ↔
      (∀ p ∈ eqs, (ν ∘ substVarFn u v) p.1 = (ν ∘ substVarFn u v) p.2) := by
    constructor
    · intro h p hp
      exact h (substEqPair u v p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · intro h q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact h p hp
  simp only [hiff]

public theorem evalPrenex_base_eq_zero_of_grounded (db : Database K Voc)
    {as : List (CQAtom arity C)} {eqs : List (Var × Var)} {ν : Var → ℕ+} {w : Var}
    (hg : Grounded as eqs w) (hgt : db.maxVal < ν w) :
    evalAtoms db as ν * evalEqs eqs ν = 0 := by
  unfold evalEqs
  split_ifs with heq
  · rcases hg with ⟨a, ha, hr⟩
    have hwa : ν w = ν a := eqReach_eval_eq heq hr
    rw [evalAtoms_eq_zero_of_gt_maxVal db ha (hwa ▸ hgt), zero_mul]
  · simp

public theorem evalPrenex_eq_zero_of_grounded (db : Database K Voc)
    (bound : List Var) {as : List (CQAtom arity C)} {eqs : List (Var × Var)}
    {ν : Var → ℕ+} {w : Var} (hg : Grounded as eqs w) (hnot : w ∉ bound)
    (hgt : db.maxVal < ν w) :
    evalPrenex db bound as eqs ν = 0 := by
  induction bound generalizing ν with
  | nil => exact evalPrenex_base_eq_zero_of_grounded db hg hgt
  | cons y ys ih =>
    simp only [evalPrenex]
    have hwy : w ≠ y := fun h => hnot (by simp [h])
    have hwys : w ∉ ys := fun h => hnot (List.mem_cons_of_mem _ h)
    refine Finset.sum_eq_zero fun d _ =>
      ih hwys (by rw [Function.update_of_ne hwy]; exact hgt)

public theorem evalPrenex_congr (db : Database K Voc) (bound : List Var)
    (as : List (CQAtom arity C)) (eqs : List (Var × Var)) {ν₁ ν₂ : Var → ℕ+}
    (h : ∀ w ∈ (atomsVars as ∪ eqsVars eqs) \ bound.toFinset, ν₁ w = ν₂ w) :
    evalPrenex db bound as eqs ν₁ = evalPrenex db bound as eqs ν₂ := by
  induction bound generalizing ν₁ ν₂ with
  | nil =>
    simp only [evalPrenex, List.toFinset_nil, Finset.sdiff_empty] at h ⊢
    rw [evalAtoms_congr db as (fun w hw => h w (Finset.mem_union_left _ hw)),
      evalEqs_congr eqs (fun w hw => h w (Finset.mem_union_right _ hw))]
  | cons y ys ih =>
    simp only [evalPrenex]
    refine Finset.sum_congr rfl fun d _ => ih fun w hw => ?_
    by_cases hwy : w = y
    · subst hwy; simp
    · simp only [Function.update_of_ne hwy]
      apply h w
      simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hw ⊢
      exact ⟨hw.1, hwy, hw.2⟩

public theorem evalPrenex_perm (db : Database K Voc) {b₁ b₂ : List Var}
    (hp : b₁.Perm b₂) (as : List (CQAtom arity C)) (eqs : List (Var × Var)) (ν : Var → ℕ+) :
    evalPrenex db b₁ as eqs ν = evalPrenex db b₂ as eqs ν := by
  induction hp generalizing ν with
  | nil => rfl
  | cons x _ ih =>
    simp only [evalPrenex]
    exact Finset.sum_congr rfl fun d _ => ih _
  | swap x y ys =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [evalPrenex]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Function.update_comm (Ne.symm hxy)]
  | trans _ _ ih₁ ih₂ => exact (ih₁ ν).trans (ih₂ ν)

public theorem evalPrenex_append (db : Database K Voc)
    (b₁ b₂ : List Var) (as₁ as₂ : List (CQAtom arity C)) (e₁ e₂ : List (Var × Var))
    (hd₁ : Disjoint b₁.toFinset (atomsVars as₂ ∪ eqsVars e₂))
    (hd₂ : Disjoint b₂.toFinset (atomsVars as₁ ∪ eqsVars e₁))
    (ν : Var → ℕ+) :
    evalPrenex db (b₁ ++ b₂) (as₁ ++ as₂) (e₁ ++ e₂) ν =
      evalPrenex db b₁ as₁ e₁ ν * evalPrenex db b₂ as₂ e₂ ν := by
  induction b₁ generalizing ν with
  | nil =>
    induction b₂ generalizing ν with
    | nil =>
      simp only [List.nil_append, evalPrenex, evalAtoms_append, evalEqs_append]
      exact mul_mul_mul_comm _ _ _ _
    | cons y ys ih₂ =>
      simp only [List.nil_append, evalPrenex]
      have hy_not : y ∉ atomsVars as₁ ∪ eqsVars e₁ := fun h =>
        Finset.disjoint_left.mp hd₂ (by simp) h
      have hd₂' : Disjoint ys.toFinset (atomsVars as₁ ∪ eqsVars e₁) :=
        Finset.disjoint_left.mpr fun w hw => Finset.disjoint_left.mp hd₂ (by simp [hw])
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have ih' := ih₂ hd₂' (Function.update ν y (succPNat d.val))
      simp only [List.nil_append] at ih'
      rw [ih']
      congr 1
      refine evalPrenex_congr db [] as₁ e₁ fun w hw => ?_
      simp only [List.toFinset_nil, Finset.sdiff_empty] at hw
      have hwy : w ≠ y := fun h => hy_not (h ▸ hw)
      exact Function.update_of_ne hwy _ _
  | cons x xs ih₁ =>
    simp only [List.cons_append, evalPrenex]
    have hx_not : x ∉ atomsVars as₂ ∪ eqsVars e₂ := fun h =>
      Finset.disjoint_left.mp hd₁ (by simp) h
    have hd₁' : Disjoint xs.toFinset (atomsVars as₂ ∪ eqsVars e₂) :=
      Finset.disjoint_left.mpr fun w hw => Finset.disjoint_left.mp hd₁ (by simp [hw])
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ih₁ hd₁' _]
    congr 1
    refine evalPrenex_congr db b₂ as₂ e₂ fun w hw => ?_
    have hwx : w ≠ x := fun h => hx_not (h ▸ (Finset.mem_sdiff.mp hw).1)
    exact Function.update_of_ne hwx _ _

public theorem evalPrenex_subst_free (db : Database K Voc) (bound : List Var)
    (as : List (CQAtom arity C)) (eqs : List (Var × Var)) {y y' : Var}
    (hy_not : y ∉ bound) (hy'_not_b : y' ∉ bound)
    (hy'_not_v : y' ∉ atomsVars as ∪ eqsVars eqs) (ν : Var → ℕ+) (d : ℕ+) :
    evalPrenex db bound (as.map (CQAtom.substVar y y')) (eqs.map (substEqPair y y'))
        (Function.update ν y' d) =
      evalPrenex db bound as eqs (Function.update ν y d) := by
  suffices hgen : ∀ (b : List Var) (μ₁ μ₂ : Var → ℕ+),
      y ∉ b → y' ∉ b →
      (∀ w ∈ atomsVars as ∪ eqsVars eqs, w ∉ b → μ₁ (substVarFn y y' w) = μ₂ w) →
      evalPrenex db b (as.map (CQAtom.substVar y y')) (eqs.map (substEqPair y y')) μ₁ =
        evalPrenex db b as eqs μ₂ by
    refine hgen bound (Function.update ν y' d) (Function.update ν y d) hy_not hy'_not_b ?_
    intro w hw _
    by_cases hwy : w = y
    · subst hwy; simp [substVarFn]
    · have hwy' : w ≠ y' := fun h => hy'_not_v (h ▸ hw)
      simp [substVarFn, hwy, hwy']
  intro b
  induction b with
  | nil =>
    intro μ₁ μ₂ _ _ hagree
    simp only [evalPrenex, evalAtoms_subst, evalEqs_subst]
    rw [evalAtoms_congr db as (ν₁ := μ₁ ∘ substVarFn y y')
        (fun w hw => hagree w (Finset.mem_union_left _ hw) (by simp)),
      evalEqs_congr eqs (ν₁ := μ₁ ∘ substVarFn y y')
        (fun w hw => hagree w (Finset.mem_union_right _ hw) (by simp))]
  | cons x xs ih =>
    intro μ₁ μ₂ hyn hy'n hagree
    simp only [evalPrenex]
    have hxy : x ≠ y := fun h => hyn (by simp [h])
    have hxy' : x ≠ y' := fun h => hy'n (by simp [h])
    refine Finset.sum_congr rfl fun e _ => ih _ _ (fun h => hyn (List.mem_cons_of_mem _ h))
      (fun h => hy'n (List.mem_cons_of_mem _ h)) fun w hw hwx => ?_
    by_cases hw_x : w = x
    · subst hw_x
      have hsub : substVarFn y y' w = w := by simp [substVarFn, hxy]
      rw [hsub, Function.update_self, Function.update_self]
    · have hsub_ne : substVarFn y y' w ≠ x := by
        unfold substVarFn
        split_ifs
        · exact hxy'.symm
        · exact hw_x
      rw [Function.update_of_ne hsub_ne, Function.update_of_ne hw_x]
      exact hagree w hw (by simp [hw_x, hwx])

public theorem eval_atomsFormula_eq_evalAtoms (db : Database K Voc)
    {as : List (CQAtom arity C)} (hne : as ≠ []) (ν : Var → ℕ+) :
    (CQ.atomsFormula as).eval db ν = evalAtoms db as ν := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalAtoms, CQAtom.eval_toFormula]
    | cons b bs =>
      simp only [CQ.atomsFormula_cons_cons,
        FOFormula.eval_and,
        evalAtoms, List.map_cons, List.prod_cons,
        CQAtom.eval_toFormula]
      congr 1
      exact ih (List.cons_ne_nil b bs)

public theorem evalPrenex_nil_eq_bodyFormula (db : Database K Voc) (bound : List Var)
    {as : List (CQAtom arity C)} (hne : as ≠ []) (hnodup : bound.Nodup)
    (hsub : ∀ y ∈ bound, y ∈ atomsVars as) (ν : Var → ℕ+) :
    evalPrenex db bound as [] ν = (FOFormula.exList bound (CQ.atomsFormula as)).eval db ν := by
  induction bound generalizing ν with
  | nil =>
    simp [evalPrenex, evalEqs, eval_atomsFormula_eq_evalAtoms db hne]
  | cons y ys ih =>
    rw [List.nodup_cons] at hnodup
    have hy_in : y ∈ (FOFormula.exList ys (CQ.atomsFormula as)).freeVars := by
      rw [FOFormula.exList_freeVars, CQ.atomsFormula_freeVars hne]
      exact Finset.mem_sdiff.mpr ⟨hsub y (by simp), by simpa using hnodup.1⟩
    simp only [evalPrenex, FOFormula.exList_cons]
    have hsum : (FOFormula.ex y (FOFormula.exList ys (CQ.atomsFormula as))).eval db ν =
        ∑ d : Fin db.maxVal,
          (FOFormula.exList ys (CQ.atomsFormula as)).eval db
            (Function.update ν y (succPNat d.val)) := by
      rw [FOFormula.eval_ex_eq_sum db (FOFormula.exList_isSafe (CQ.atomsFormula_isConj as).isSafe)
        hy_in ν]
      refine Finset.sum_congr rfl fun d _ => rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun d _ =>
      ih hnodup.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) _

end EvalPrenexLemmas

end PrenexEq

section FlattenConj

variable {M S R C : Type*} {arity : R → ℕ}
variable [DecidableEq M] [DecidableEq S] [DecidableEq R] [DecidableEq C]
variable {Sch : MatSchema M S} {Voc : Vocab arity C}

/-- Well-typedness of a single `CQAtom` w.r.t. `enc` and type map `τ`. -/
@[expose] public def WellTypedAtom (enc : SchemaEncoding Sch Voc) (a : CQAtom arity C)
    (τ : Var → SizeSym S) : Prop :=
  WellTypedFormula enc a.toFormula τ

public theorem wellTypedAtom_subst {enc : SchemaEncoding Sch Voc} {a : CQAtom arity C}
    {τ : Var → SizeSym S} (hwt : WellTypedAtom enc a τ) {u v : Var} (huv : τ u = τ v) :
    WellTypedAtom enc (a.substVar u v) τ := by
  have hτsub : ∀ w : Var, τ (substVarFn u v w) = τ w := by
    intro w; unfold substVarFn; split_ifs with h
    · subst h; exact huv.symm
    · rfl
  cases a with
  | rel r args =>
    cases hwt with
    | rel0 hr h0 _ _ hsc => exact .rel0 hr h0 _ τ hsc
    | rel1 hr h1 _ α _ hty h0 => exact .rel1 hr h1 _ α τ hty (by simpa [hτsub] using h0)
    | rel2 hr h2 _ _ h0 h1 =>
      exact .rel2 hr h2 _ τ (by simpa [hτsub] using h0) (by simpa [hτsub] using h1)
  | le x c =>
    cases hwt with
    | le hc _ hτ => exact .le hc τ (by simpa [hτsub] using hτ)

public theorem wellTypedAtom_congr {enc : SchemaEncoding Sch Voc} {a : CQAtom arity C}
    {τ₁ τ₂ : Var → SizeSym S} (hwt : WellTypedAtom enc a τ₁)
    (heq : ∀ w ∈ a.vars, τ₁ w = τ₂ w) : WellTypedAtom enc a τ₂ := by
  cases a with
  | rel r args =>
    cases hwt with
    | rel0 hr h0 _ _ hsc => exact .rel0 hr h0 args τ₂ hsc
    | rel1 hr h1 _ α _ hty h0 =>
      exact .rel1 hr h1 args α τ₂ hty (by
        rw [← heq _ (Finset.mem_image_of_mem args (Finset.mem_univ _))]; exact h0)
    | rel2 hr h2 _ _ h0 h1 =>
      exact .rel2 hr h2 args τ₂
        (by rw [← heq _ (Finset.mem_image_of_mem args (Finset.mem_univ _))]; exact h0)
        (by rw [← heq _ (Finset.mem_image_of_mem args (Finset.mem_univ _))]; exact h1)
  | le x c =>
    cases hwt with
    | le hc _ hτ =>
      exact .le hc τ₂ (by rw [← heq _ (Finset.mem_singleton_self _)]; exact hτ)

public theorem wellTypedAtom_subst_fresh {enc : SchemaEncoding Sch Voc} {a : CQAtom arity C}
    {τ : Var → SizeSym S} (hwt : WellTypedAtom enc a τ) {y y' : Var}
    (hy' : y' ∉ a.vars) :
    WellTypedAtom enc (a.substVar y y') (Function.update τ y' (τ y)) := by
  have hτsub : ∀ w ∈ a.vars, Function.update τ y' (τ y) (substVarFn y y' w) = τ w := by
    intro w hw; unfold substVarFn; split_ifs with h
    · subst h; simp
    · exact Function.update_of_ne (fun (heq : w = y') => hy' (heq ▸ hw)) _ _
  cases a with
  | rel r args =>
    cases hwt with
    | rel0 hr h0 _ _ hsc => exact .rel0 hr h0 _ _ hsc
    | rel1 hr h1 _ α _ hty h0 =>
      exact .rel1 hr h1 _ α _ hty (by
        rw [hτsub _ (Finset.mem_image_of_mem args (Finset.mem_univ _))]; exact h0)
    | rel2 hr h2 _ _ h0 h1 =>
      exact .rel2 hr h2 _ _
        (by rw [hτsub _ (Finset.mem_image_of_mem args (Finset.mem_univ _))]; exact h0)
        (by rw [hτsub _ (Finset.mem_image_of_mem args (Finset.mem_univ _))]; exact h1)
  | le x c =>
    cases hwt with
    | le hc _ hτ => exact .le hc _ (by rw [hτsub _ (Finset.mem_singleton_self _)]; exact hτ)

public theorem wellTypedAtoms_atomsFormula {enc : SchemaEncoding Sch Voc}
    {as : List (CQAtom arity C)} (hne : as ≠ []) {τ : Var → SizeSym S}
    (hwt : ∀ a ∈ as, WellTypedAtom enc a τ) :
    WellTypedFormula enc (CQ.atomsFormula as) τ := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact hwt a (by simp)
    | cons b bs =>
      exact .and (hwt a (by simp))
        (ih (List.cons_ne_nil b bs) fun x hx => hwt x (List.mem_cons_of_mem _ hx))

public theorem wellTypedFormula_exList {enc : SchemaEncoding Sch Voc}
    (bound : List Var) {φ : FOFormula arity C} {τ : Var → SizeSym S}
    (hwt : WellTypedFormula enc φ τ) :
    WellTypedFormula enc (FOFormula.exList bound φ) τ := by
  induction bound with
  | nil => exact hwt
  | cons y ys ih => exact .ex ih (fun _ _ => rfl)

omit [DecidableEq R] [DecidableEq C] in
private theorem hasRelOrLeOne_mem_freeVars {φ : FOEqFormula arity C} {u : Var}
    (h : φ.HasRelOrLeOne u) : u ∈ φ.freeVars := by
  induction φ with
  | rel _ args =>
    rcases h with ⟨i, rfl⟩
    exact Finset.mem_image_of_mem args (Finset.mem_univ i)
  | le _ _ => rcases h with ⟨rfl, _⟩; simp
  | eq _ _ => exact absurd h id
  | and _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact Finset.mem_union_left _ (ih₁ h)
    · exact Finset.mem_union_right _ (ih₂ h)
  | or _ _ _ _ => exact absurd h id
  | ex _ _ ih => rcases h with ⟨hne, h⟩; exact Finset.mem_erase.mpr ⟨hne, ih h⟩

/-- Bundled witness produced by flattening a well-grounded conjunctive `FOEqFormula`. -/
public structure FlattenWitness (enc : SchemaEncoding Sch Voc) (φ : FOEqFormula arity C)
    (τ : Var → SizeSym S) (avoid : Finset Var) where
  /-- Flattened prenex formula with equalities. -/
  p : PrenexEq arity C
  /-- Extended size-symbol typing map covering all variables in `p`. -/
  τ' : Var → SizeSym S
  nodup : p.bound.Nodup
  disjAvoid : Disjoint p.bound.toFinset avoid
  disjFree : Disjoint p.bound.toFinset φ.freeVars
  fv : p.vars \ p.bound.toFinset = φ.freeVars
  boundSub : p.bound.toFinset ⊆ p.vars
  atomsNe : p.atoms ≠ []
  grounded : ∀ w ∈ p.vars, Grounded p.atoms p.eqs w
  overVoc : ∀ a ∈ p.atoms, a.OverVoc Voc
  binary : ∀ a ∈ p.atoms, a.IsBinary
  relSyms : atomsRelSymbols p.atoms = φ.relOccs
  wtAtoms : ∀ a ∈ p.atoms, WellTypedAtom enc a τ'
  wtEqs : ∀ q ∈ p.eqs, τ' q.1 = τ' q.2
  τAgree : ∀ w ∈ φ.freeVars, τ' w = τ w
  fixProp : ∀ w ∈ φ.freeVars, φ.HasRelOrLeOne w → HasRelOrLeOneIn p.atoms p.eqs w
  evalEq : ∀ (K : Type) [CommSemiring K] (db : Database K Voc) (ν : Var → ℕ+),
    evalPrenex db p.bound p.atoms p.eqs ν = φ.eval db ν

private theorem flatten_eq_conjoin (enc : SchemaEncoding Sch Voc) {x y : Var}
    {ψ : FOEqFormula arity C} {τ : Var → SizeSym S} {avoid : Finset Var}
    (hτxy : τ x = τ y) (hxy_in : x ∈ ψ.freeVars ∨ y ∈ ψ.freeVars)
    (w : FlattenWitness enc ψ τ (avoid ∪ {x, y})) :
    Nonempty (FlattenWitness enc (.and (.eq x y) ψ) τ avoid) := by
  classical
  let τ' : Var → SizeSym S := fun z => if z ∈ w.p.bound then w.τ' z else τ z
  have hτ'_on_p : ∀ z ∈ w.p.vars, τ' z = w.τ' z := by
    intro z hz
    by_cases hzb : z ∈ w.p.bound
    · simp [τ', hzb]
    · simp only [τ', hzb, ↓reduceIte]
      have hzfv : z ∈ ψ.freeVars := by
        rw [← w.fv]; exact Finset.mem_sdiff.mpr ⟨hz, by simpa using hzb⟩
      exact (w.τAgree z hzfv).symm
  have hx_not_b : x ∉ w.p.bound := fun h =>
    Finset.disjoint_left.mp w.disjAvoid (by simpa using h) (by simp)
  have hy_not_b : y ∉ w.p.bound := fun h =>
    Finset.disjoint_left.mp w.disjAvoid (by simpa using h) (by simp)
  have hgx : Grounded w.p.atoms ((x, y) :: w.p.eqs) x := by
    rcases hxy_in with hx | hy
    · have hx_in : x ∈ w.p.vars := (Finset.mem_sdiff.mp (w.fv.symm ▸ hx)).1
      rcases w.grounded x hx_in with ⟨a, ha, hr⟩
      exact ⟨a, ha, eqReach_mono (fun _ h => List.mem_cons_of_mem _ h) hr⟩
    · have hy_in : y ∈ w.p.vars := (Finset.mem_sdiff.mp (w.fv.symm ▸ hy)).1
      rcases w.grounded y hy_in with ⟨a, ha, hr⟩
      exact ⟨a, ha, Relation.ReflTransGen.head (Or.inl (List.mem_cons_self ..))
        (eqReach_mono (fun _ h => List.mem_cons_of_mem _ h) hr)⟩
  have hgy : Grounded w.p.atoms ((x, y) :: w.p.eqs) y := by
    rcases hgx with ⟨a, ha, hr⟩
    exact ⟨a, ha, Relation.ReflTransGen.head (Or.inr (List.mem_cons_self ..)) hr⟩
  refine ⟨{
    p := ⟨w.p.bound, w.p.atoms, (x, y) :: w.p.eqs⟩, τ' := τ'
    nodup := w.nodup
    disjAvoid := Finset.disjoint_left.mpr fun z hz ha =>
      Finset.disjoint_left.mp w.disjAvoid hz (Finset.mem_union_left _ ha)
    disjFree := Finset.disjoint_left.mpr fun z hz hfv => by
      simp only [FOEqFormula.freeVars_eq,
        FOEqFormula.freeVars_and,
        Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hfv
      rcases hfv with (rfl | rfl) | hψz
      · exact hx_not_b (List.mem_toFinset.mp hz)
      · exact hy_not_b (List.mem_toFinset.mp hz)
      · exact Finset.disjoint_left.mp w.disjFree hz hψz
    fv := by
      ext z
      simp only [PrenexEq.vars, eqsVars, List.foldr_cons,
        FOEqFormula.freeVars_eq, FOEqFormula.freeVars_and,
        Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hza | (rfl | rfl) | hze, hzb⟩
        · exact Or.inr (w.fv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hza, hzb⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (w.fv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hze, hzb⟩)
      · rintro ((rfl | rfl) | hψz)
        · exact ⟨Or.inr (Or.inl (Or.inl rfl)), by simpa using hx_not_b⟩
        · exact ⟨Or.inr (Or.inl (Or.inr rfl)), by simpa using hy_not_b⟩
        · rcases Finset.mem_sdiff.mp (w.fv.symm ▸ hψz) with ⟨hzv, hzb⟩
          rcases Finset.mem_union.mp hzv with hza | hze
          · exact ⟨Or.inl hza, hzb⟩
          · exact ⟨Or.inr (Or.inr hze), hzb⟩
    boundSub := fun z hz => by
      have hzv := w.boundSub hz
      simp only [PrenexEq.vars, eqsVars, List.foldr_cons, Finset.mem_union] at hzv ⊢
      rcases hzv with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    atomsNe := w.atomsNe
    grounded := fun z hz => by
      simp only [PrenexEq.vars, eqsVars, List.foldr_cons, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | (rfl | rfl) | hze
      · rcases w.grounded z (Finset.mem_union_left _ hza) with ⟨a, ha, hr⟩
        exact ⟨a, ha, eqReach_mono (fun _ h => List.mem_cons_of_mem _ h) hr⟩
      · exact hgx
      · exact hgy
      · rcases w.grounded z (Finset.mem_union_right _ hze) with ⟨a, ha, hr⟩
        exact ⟨a, ha, eqReach_mono (fun _ h => List.mem_cons_of_mem _ h) hr⟩
    overVoc := w.overVoc, binary := w.binary
    relSyms := w.relSyms
    wtAtoms := fun a ha => wellTypedAtom_congr (w.wtAtoms a ha) fun z hz =>
      (hτ'_on_p z (Finset.mem_union_left _ (mem_atomsVars_iff.mpr ⟨a, ha, hz⟩))).symm
    wtEqs := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · simp [τ', hx_not_b, hy_not_b, hτxy]
      · rw [hτ'_on_p q.1 (Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q, hq', Or.inl rfl⟩)),
          hτ'_on_p q.2 (Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q, hq', Or.inr rfl⟩))]
        exact w.wtEqs q hq'
    τAgree := fun z hz => by
      have hzb : z ∉ w.p.bound := by
        intro h
        simp only [FOEqFormula.freeVars_eq,
          FOEqFormula.freeVars_and,
          Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl) | hψz
        · exact hx_not_b h
        · exact hy_not_b h
        · exact Finset.disjoint_left.mp w.disjFree (List.mem_toFinset.mpr h) hψz
      simp [τ', hzb]
    fixProp := fun z _ hfix => by
      rcases hfix with hfalse | hψfix
      · exact absurd hfalse id
      · rcases w.fixProp z (hasRelOrLeOne_mem_freeVars hψfix) hψfix with ⟨u, hr, hu⟩
        exact ⟨u, eqReach_mono (fun _ h => List.mem_cons_of_mem _ h) hr, hu⟩
    evalEq := fun K _ db ν => by
      have hev := evalPrenex_append db [] w.p.bound [] w.p.atoms [(x, y)] w.p.eqs
        (by simp) (by
          refine Finset.disjoint_left.mpr fun z hz hxy => ?_
          simp only [atomsVars, List.foldr_nil, Finset.empty_union, eqsVars,
            List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_insert,
            Finset.mem_singleton] at hxy
          rcases hxy with rfl | rfl
          · exact hx_not_b (List.mem_toFinset.mp hz)
          · exact hy_not_b (List.mem_toFinset.mp hz)) ν
      simp only [List.nil_append, List.cons_append] at hev
      rw [hev, w.evalEq K db ν]
      simp [evalPrenex, evalAtoms, evalEqs] }⟩

private theorem flatten_and_step (enc : SchemaEncoding Sch Voc)
    {φ₁ φ₂ : FOEqFormula arity C} {τ : Var → SizeSym S} {avoid : Finset Var}
    (w₁ : FlattenWitness enc φ₁ τ (avoid ∪ φ₂.freeVars))
    (w₂ : FlattenWitness enc φ₂ τ (avoid ∪ φ₁.freeVars ∪ w₁.p.bound.toFinset ∪ w₁.p.vars)) :
    Nonempty (FlattenWitness enc (.and φ₁ φ₂) τ avoid) := by
  classical
  have hd_b1_b2 : Disjoint w₁.p.bound.toFinset w₂.p.bound.toFinset :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp w₂.disjAvoid h2 (by simp [h1])
  have hd_b1_v2 : Disjoint w₁.p.bound.toFinset w₂.p.vars := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    by_cases hzb2 : z ∈ w₂.p.bound.toFinset
    · exact Finset.disjoint_left.mp hd_b1_b2 h1 hzb2
    · have hzφ₂ : z ∈ φ₂.freeVars := by
        rw [← w₂.fv]; exact Finset.mem_sdiff.mpr ⟨h2, hzb2⟩
      exact Finset.disjoint_left.mp w₁.disjAvoid h1 (Finset.mem_union_right _ hzφ₂)
  have hd_b2_v1 : Disjoint w₂.p.bound.toFinset w₁.p.vars :=
    Finset.disjoint_left.mpr fun z h2 h1 =>
      Finset.disjoint_left.mp w₂.disjAvoid h2 (by simp [h1])
  let τ' : Var → SizeSym S :=
    fun z => if z ∈ w₁.p.bound then w₁.τ' z else if z ∈ w₂.p.bound then w₂.τ' z else τ z
  have hτ'_1 : ∀ z ∈ w₁.p.vars, τ' z = w₁.τ' z := by
    intro z hz
    by_cases hb1 : z ∈ w₁.p.bound
    · simp [τ', hb1]
    · have hb2 : z ∉ w₂.p.bound := fun h =>
        Finset.disjoint_left.mp hd_b2_v1 (List.mem_toFinset.mpr h) hz
      simp only [τ', hb1, hb2, ↓reduceIte]
      exact (w₁.τAgree z (by
        rw [← w₁.fv]; exact Finset.mem_sdiff.mpr ⟨hz, by simpa using hb1⟩)).symm
  have hτ'_2 : ∀ z ∈ w₂.p.vars, τ' z = w₂.τ' z := by
    intro z hz
    have hb1 : z ∉ w₁.p.bound := fun h =>
      Finset.disjoint_left.mp hd_b1_v2 (List.mem_toFinset.mpr h) hz
    by_cases hb2 : z ∈ w₂.p.bound
    · simp [τ', hb1, hb2]
    · simp only [τ', hb1, hb2, ↓reduceIte]
      exact (w₂.τAgree z (by
        rw [← w₂.fv]; exact Finset.mem_sdiff.mpr ⟨hz, by simpa using hb2⟩)).symm
  have hvars : (⟨w₁.p.bound ++ w₂.p.bound, w₁.p.atoms ++ w₂.p.atoms,
      w₁.p.eqs ++ w₂.p.eqs⟩ : PrenexEq arity C).vars = w₁.p.vars ∪ w₂.p.vars := by
    simp only [PrenexEq.vars, atomsVars_append, eqsVars_append]
    ext z; simp only [Finset.mem_union]; tauto
  refine ⟨{
    p := ⟨w₁.p.bound ++ w₂.p.bound, w₁.p.atoms ++ w₂.p.atoms, w₁.p.eqs ++ w₂.p.eqs⟩
    τ' := τ'
    nodup := List.nodup_append.mpr ⟨w₁.nodup, w₂.nodup, fun z h1 z' h2 heq =>
      Finset.disjoint_left.mp hd_b1_b2 (List.mem_toFinset.mpr h1)
        (List.mem_toFinset.mpr (heq ▸ h2))⟩
    disjAvoid := Finset.disjoint_left.mpr fun z hz ha => by
      simp only [List.toFinset_append, Finset.mem_union] at hz
      rcases hz with h1 | h2
      · exact Finset.disjoint_left.mp w₁.disjAvoid h1 (Finset.mem_union_left _ ha)
      · exact Finset.disjoint_left.mp w₂.disjAvoid h2 (by simp [ha])
    disjFree := Finset.disjoint_left.mpr fun z hz hfv => by
      simp only [List.toFinset_append,
        FOEqFormula.freeVars_and,
        Finset.mem_union] at hz hfv
      rcases hz with h1 | h2
      · rcases hfv with hf1 | hf2
        · exact Finset.disjoint_left.mp w₁.disjFree h1 hf1
        · exact Finset.disjoint_left.mp w₁.disjAvoid h1 (Finset.mem_union_right _ hf2)
      · rcases hfv with hf1 | hf2
        · exact Finset.disjoint_left.mp w₂.disjAvoid h2 (by simp [hf1])
        · exact Finset.disjoint_left.mp w₂.disjFree h2 hf2
    fv := by
      rw [hvars]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union, List.toFinset_append, not_or,
          FOEqFormula.freeVars_and]
      constructor
      · rintro ⟨h1 | h2, hb1, hb2⟩
        · exact Or.inl (w₁.fv ▸ Finset.mem_sdiff.mpr ⟨h1, hb1⟩)
        · exact Or.inr (w₂.fv ▸ Finset.mem_sdiff.mpr ⟨h2, hb2⟩)
      · rintro (hf1 | hf2)
        · rcases Finset.mem_sdiff.mp (w₁.fv.symm ▸ hf1) with ⟨hv1, hb1⟩
          exact ⟨Or.inl hv1, hb1, fun hb2 => Finset.disjoint_left.mp hd_b2_v1 hb2 hv1⟩
        · rcases Finset.mem_sdiff.mp (w₂.fv.symm ▸ hf2) with ⟨hv2, hb2⟩
          exact ⟨Or.inr hv2, fun hb1 => Finset.disjoint_left.mp hd_b1_v2 hb1 hv2, hb2⟩
    boundSub := by
      rw [hvars]
      intro z hz
      simp only [List.toFinset_append, Finset.mem_union] at hz ⊢
      rcases hz with h1 | h2
      · exact Or.inl (w₁.boundSub h1)
      · exact Or.inr (w₂.boundSub h2)
    atomsNe := fun h => w₁.atomsNe (List.append_eq_nil_iff.mp h).1
    grounded := fun z hz => by
      rw [hvars, Finset.mem_union] at hz
      rcases hz with h1 | h2
      · rcases w₁.grounded z h1 with ⟨a, ha, hr⟩
        exact ⟨a, atomsVars_append _ _ ▸ Finset.mem_union_left _ ha,
          eqReach_mono (fun _ h => List.mem_append_left _ h) hr⟩
      · rcases w₂.grounded z h2 with ⟨a, ha, hr⟩
        exact ⟨a, atomsVars_append _ _ ▸ Finset.mem_union_right _ ha,
          eqReach_mono (fun _ h => List.mem_append_right _ h) hr⟩
    overVoc := fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact w₁.overVoc a h1
      · exact w₂.overVoc a h2
    binary := fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact w₁.binary a h1
      · exact w₂.binary a h2
    relSyms := by rw [atomsRelSymbols_append, w₁.relSyms, w₂.relSyms]; rfl
    wtAtoms := fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact wellTypedAtom_congr (w₁.wtAtoms a h1) fun z hz =>
          (hτ'_1 z (Finset.mem_union_left _ (mem_atomsVars_iff.mpr ⟨a, h1, hz⟩))).symm
      · exact wellTypedAtom_congr (w₂.wtAtoms a h2) fun z hz =>
          (hτ'_2 z (Finset.mem_union_left _ (mem_atomsVars_iff.mpr ⟨a, h2, hz⟩))).symm
    wtEqs := fun q hq => by
      rcases List.mem_append.mp hq with h1 | h2
      · rw [hτ'_1 q.1 (Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q, h1, Or.inl rfl⟩)),
          hτ'_1 q.2 (Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q, h1, Or.inr rfl⟩))]
        exact w₁.wtEqs q h1
      · rw [hτ'_2 q.1 (Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q, h2, Or.inl rfl⟩)),
          hτ'_2 q.2 (Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q, h2, Or.inr rfl⟩))]
        exact w₂.wtEqs q h2
    τAgree := fun z hz => by
      have hb1 : z ∉ w₁.p.bound := fun h => by
        rcases Finset.mem_union.mp hz with hf1 | hf2
        · exact Finset.disjoint_left.mp w₁.disjFree (List.mem_toFinset.mpr h) hf1
        · exact Finset.disjoint_left.mp w₁.disjAvoid (List.mem_toFinset.mpr h)
            (Finset.mem_union_right _ hf2)
      have hb2 : z ∉ w₂.p.bound := fun h => by
        rcases Finset.mem_union.mp hz with hf1 | hf2
        · exact Finset.disjoint_left.mp w₂.disjAvoid (List.mem_toFinset.mpr h) (by simp [hf1])
        · exact Finset.disjoint_left.mp w₂.disjFree (List.mem_toFinset.mpr h) hf2
      simp [τ', hb1, hb2]
    fixProp := fun z _ hfix => by
      rcases hfix with h1 | h2
      · rcases w₁.fixProp z (hasRelOrLeOne_mem_freeVars h1) h1 with ⟨u, hr, hu⟩
        refine ⟨u, eqReach_mono (fun _ h => List.mem_append_left _ h) hr, ?_⟩
        rcases hu with ⟨a, ha, hrel, hua⟩ | hle
        · exact Or.inl ⟨a, List.mem_append_left _ ha, hrel, hua⟩
        · exact Or.inr (List.mem_append_left _ hle)
      · rcases w₂.fixProp z (hasRelOrLeOne_mem_freeVars h2) h2 with ⟨u, hr, hu⟩
        refine ⟨u, eqReach_mono (fun _ h => List.mem_append_right _ h) hr, ?_⟩
        rcases hu with ⟨a, ha, hrel, hua⟩ | hle
        · exact Or.inl ⟨a, List.mem_append_right _ ha, hrel, hua⟩
        · exact Or.inr (List.mem_append_right _ hle)
    evalEq := fun K _ db ν => by
      rw [evalPrenex_append db _ _ _ _ _ _ hd_b1_v2 hd_b2_v1, w₁.evalEq K db ν,
        w₂.evalEq K db ν]
      rfl }⟩

private theorem flatten_ex_step (enc : SchemaEncoding Sch Voc) {y : Var}
    {ψ : FOEqFormula arity C} {τ τψ : Var → SizeSym S} {avoid : Finset Var}
    (hagree : ∀ z ∈ ψ.freeVars.erase y, τ z = τψ z)
    (w : FlattenWitness enc ψ τψ (insert y avoid)) :
    Nonempty (FlattenWitness enc (.ex y ψ) τ avoid) := by
  classical
  by_cases hy_in : y ∈ ψ.freeVars
  · let used : Finset Var := avoid ∪ ψ.freeVars ∪ w.p.bound.toFinset ∪ w.p.vars
    let y' : Var := freshVar used
    have hy'_not : y' ∉ used := freshVar_not_mem used
    have hy'_avoid : y' ∉ avoid := fun h => hy'_not (by simp [used, h])
    have hy'_fv : y' ∉ ψ.freeVars := fun h => hy'_not (by simp [used, h])
    have hy'_b : y' ∉ w.p.bound := fun h => hy'_not (by simp [used, h])
    have hy'_v : y' ∉ w.p.vars := fun h => hy'_not (by simp [used, h])
    have hy_b : y ∉ w.p.bound := fun h =>
      Finset.disjoint_left.mp w.disjAvoid (List.mem_toFinset.mpr h) (by simp)
    have hvars : (⟨y' :: w.p.bound, w.p.atoms.map (CQAtom.substVar y y'),
        w.p.eqs.map (substEqPair y y')⟩ : PrenexEq arity C).vars =
        w.p.vars.image (substVarFn y y') := by
      simp only [PrenexEq.vars, atomsVars_subst, eqsVars_subst, Finset.image_union]
    have hsub_id : ∀ z ∈ w.p.vars, z ≠ y → substVarFn y y' z = z := fun z _ h => by
      simp [substVarFn, h]
    refine ⟨{
      p := ⟨y' :: w.p.bound, w.p.atoms.map (CQAtom.substVar y y'),
        w.p.eqs.map (substEqPair y y')⟩
      τ' := Function.update w.τ' y' (w.τ' y)
      nodup := List.nodup_cons.mpr ⟨hy'_b, w.nodup⟩
      disjAvoid := Finset.disjoint_left.mpr fun z hz ha => by
        simp only [List.toFinset_cons, Finset.mem_insert] at hz
        rcases hz with rfl | hb
        · exact hy'_avoid ha
        · exact Finset.disjoint_left.mp w.disjAvoid hb (Finset.mem_insert_of_mem ha)
      disjFree := Finset.disjoint_left.mpr fun z hz hfv => by
        simp only [List.toFinset_cons, Finset.mem_insert,
          FOEqFormula.freeVars_ex,
          Finset.mem_erase] at hz hfv
        rcases hz with rfl | hb
        · exact hy'_fv hfv.2
        · exact Finset.disjoint_left.mp w.disjFree hb hfv.2
      fv := by
        rw [hvars]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_image, List.toFinset_cons, Finset.mem_insert,
          not_or,
            FOEqFormula.freeVars_ex,
            Finset.mem_erase]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hne', hnb⟩
          by_cases huy : u = y
          · subst huy; simp [substVarFn] at hne'
          · rw [hsub_id u hu huy] at hnb ⊢
            exact ⟨huy, w.fv ▸ Finset.mem_sdiff.mpr ⟨hu, hnb⟩⟩
        · rintro ⟨hzy, hzψ⟩
          rcases Finset.mem_sdiff.mp (w.fv.symm ▸ hzψ) with ⟨hzv, hzb⟩
          have hzy' : z ≠ y' := fun h => hy'_v (h ▸ hzv)
          exact ⟨⟨z, hzv, by simp [substVarFn, hzy]⟩, hzy', hzb⟩
      boundSub := by
        rw [hvars]
        intro z hz
        simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_image] at hz ⊢
        rcases hz with rfl | hb
        · have hy_v : y ∈ w.p.vars := (Finset.mem_sdiff.mp (w.fv.symm ▸ hy_in)).1
          exact ⟨y, hy_v, by simp [substVarFn]⟩
        · have hzv := w.boundSub hb
          have hzy : z ≠ y := fun h => hy_b (List.mem_toFinset.mp (h ▸ hb))
          exact ⟨z, hzv, by simp [substVarFn, hzy]⟩
      atomsNe := by simp [w.atomsNe]
      grounded := fun z hz => by
        rw [hvars, Finset.mem_image] at hz
        rcases hz with ⟨u, hu, rfl⟩
        exact grounded_subst_all (w.grounded u hu)
      overVoc := fun a ha => by
        rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
        have h := w.overVoc a₀ ha₀; cases a₀ <;> exact h
      binary := fun a ha => by
        rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
        have h := w.binary a₀ ha₀; cases a₀ <;> exact h
      relSyms := by rw [atomsRelSymbols_subst, w.relSyms]; rfl
      wtAtoms := fun a ha => by
        rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
        refine wellTypedAtom_subst_fresh (w.wtAtoms a₀ ha₀) fun h =>
          hy'_v (Finset.mem_union_left _ (mem_atomsVars_iff.mpr ⟨a₀, ha₀, h⟩))
      wtEqs := fun q hq => by
        rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
        have hq1 : q₀.1 ∈ w.p.vars :=
          Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q₀, hq₀, Or.inl rfl⟩)
        have hq2 : q₀.2 ∈ w.p.vars :=
          Finset.mem_union_right _ (mem_eqsVars_iff.mpr ⟨q₀, hq₀, Or.inr rfl⟩)
        have hsubτ : ∀ u ∈ w.p.vars,
            Function.update w.τ' y' (w.τ' y) (substVarFn y y' u) = w.τ' u := by
          intro u hu; unfold substVarFn; split_ifs with h
          · subst h; simp
          · exact Function.update_of_ne (fun (heq : u = y') => hy'_v (heq ▸ hu)) _ _
        simp only [substEqPair]
        rw [hsubτ q₀.1 hq1, hsubτ q₀.2 hq2, w.wtEqs q₀ hq₀]
      τAgree := fun z hz => by
        have hzy' : z ≠ y' := fun h => hy'_fv (h ▸ (Finset.mem_erase.mp hz).2)
        rw [Function.update_of_ne hzy', w.τAgree z (Finset.mem_erase.mp hz).2,
          ← hagree z hz]
      fixProp := fun z hz ⟨hzy, hψfix⟩ => by
        have hzψ : z ∈ ψ.freeVars := (Finset.mem_erase.mp hz).2
        have hh := hasRelOrLeOneIn_subst_all (u := y) (v := y') (w.fixProp z hzψ hψfix)
        simpa [substVarFn, hzy] using hh
      evalEq := fun K _ db ν => by
        simp only [evalPrenex]
        have hbd : ∀ d : ℕ+, db.maxVal < d →
            ψ.eval db (Function.update ν y d) = 0 := fun d hgt => by
          rw [← w.evalEq K db (Function.update ν y d)]
          have hy_v : y ∈ w.p.vars := (Finset.mem_sdiff.mp (w.fv.symm ▸ hy_in)).1
          exact evalPrenex_eq_zero_of_grounded db w.p.bound (w.grounded y hy_v) hy_b
            (by simpa using hgt)
        rw [FOEqFormula.eval_ex_eq_sum_of_bound db hy_in ν db.maxVal hbd]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [evalPrenex_subst_free db w.p.bound w.p.atoms w.p.eqs hy_b hy'_b hy'_v ν
          (succPNat d.val), w.evalEq K db _] }⟩
  · have hfv_eq : (FOEqFormula.ex y ψ).freeVars = ψ.freeVars := by
      simp [Finset.erase_eq_of_notMem hy_in]
    refine ⟨{
      p := w.p, τ' := w.τ', nodup := w.nodup
      disjAvoid := Finset.disjoint_left.mpr fun z hz ha =>
        Finset.disjoint_left.mp w.disjAvoid hz (Finset.mem_insert_of_mem ha)
      disjFree := by rw [hfv_eq]; exact w.disjFree
      fv := by rw [hfv_eq]; exact w.fv
      boundSub := w.boundSub, atomsNe := w.atomsNe, grounded := w.grounded
      overVoc := w.overVoc, binary := w.binary, relSyms := w.relSyms
      wtAtoms := w.wtAtoms, wtEqs := w.wtEqs
      τAgree := fun z hz => (w.τAgree z (hfv_eq ▸ hz)).trans (hagree z hz).symm
      fixProp := fun z hz ⟨_, hψfix⟩ => w.fixProp z (hfv_eq ▸ hz) hψfix
      evalEq := fun K _ db ν => by
        rw [w.evalEq K db ν]; simp [hy_in] }⟩

/-- Flatten any well-grounded, well-typed conjunctive `FO⁺_=` formula into a `PrenexEq` with bound
variables avoiding `avoid`. -/
public theorem flatten_conj_eq (enc : SchemaEncoding Sch Voc) {φ : FOEqFormula arity C}
    (hwg : φ.IsWellGrounded) (hconj : φ.IsConj) (hov : φ.OverVoc Voc) (hbin : φ.IsBinary)
    {τ : Var → SizeSym S} (hwt : WellTypedEqFormula enc φ τ) (avoid : Finset Var) :
    Nonempty (FlattenWitness enc φ τ avoid) := by
  classical
  induction hwg generalizing τ avoid with
  | rel r args =>
    refine ⟨{
      p := ⟨[], [.rel r args], []⟩, τ' := τ, nodup := List.nodup_nil
      disjAvoid := by simp, disjFree := by simp
      fv := by ext w; simp [PrenexEq.vars, atomsVars, eqsVars, CQAtom.vars_eq]
      boundSub := by simp, atomsNe := List.cons_ne_nil _ _
      grounded := fun w hw => by
        simp only [PrenexEq.vars, eqsVars, List.foldr_nil, Finset.union_empty] at hw
        exact ⟨w, hw, .refl⟩
      overVoc := fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hov
      binary := fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hbin
      relSyms := rfl
      wtAtoms := fun a ha => by
        simp only [List.mem_singleton] at ha; subst ha
        cases hwt with
        | rel0 hr h0 _ _ hsc => exact .rel0 hr h0 args τ hsc
        | rel1 hr h1 _ α _ hty h0 => exact .rel1 hr h1 args α τ hty h0
        | rel2 hr h2 _ _ h0 h1 => exact .rel2 hr h2 args τ h0 h1
      wtEqs := by simp, τAgree := fun _ _ => rfl
      fixProp := fun w hw _ => ⟨w, .refl, Or.inl ⟨.rel r args, by simp, rfl, by
        simpa [CQAtom.vars_eq] using hw⟩⟩
      evalEq := fun K _ db ν => by
        simp [evalPrenex, evalAtoms, evalEqs, CQAtom.eval_eq] }⟩
  | le x c =>
    refine ⟨{
      p := ⟨[], [.le x c], []⟩, τ' := τ, nodup := List.nodup_nil
      disjAvoid := by simp, disjFree := by simp
      fv := by ext w; simp [PrenexEq.vars, atomsVars, eqsVars, CQAtom.vars_eq]
      boundSub := by simp, atomsNe := List.cons_ne_nil _ _
      grounded := fun w hw => by
        simp only [PrenexEq.vars, eqsVars, List.foldr_nil, Finset.union_empty] at hw
        exact ⟨w, hw, .refl⟩
      overVoc := fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hov
      binary := fun a ha => by simp only [List.mem_singleton] at ha; subst ha; trivial
      relSyms := rfl
      wtAtoms := fun a ha => by
        simp only [List.mem_singleton] at ha; subst ha
        cases hwt with | le hc _ hτ => exact .le hc τ hτ
      wtEqs := by simp, τAgree := fun _ _ => rfl
      fixProp := fun w _ hfix => by
        rcases hfix with ⟨rfl, rfl⟩
        exact ⟨x, .refl, Or.inr (by simp)⟩
      evalEq := fun K _ db ν => by
        simp [evalPrenex, evalAtoms, evalEqs, CQAtom.eval_eq] }⟩
  | @eq_left x y ψ _ hx ih =>
    cases hwt with
    | and hwtEq hwtψ =>
      cases hwtEq with
      | eq _ _ hτx hτy =>
        obtain ⟨w⟩ := ih hconj.2 hov.2 hbin.2 hwtψ (avoid ∪ {x, y})
        exact flatten_eq_conjoin enc (hτx.trans hτy.symm) (Or.inl hx) w
  | @eq_right x y ψ _ hy ih =>
    cases hwt with
    | and hwtEq hwtψ =>
      cases hwtEq with
      | eq _ _ hτx hτy =>
        obtain ⟨w⟩ := ih hconj.2 hov.2 hbin.2 hwtψ (avoid ∪ {x, y})
        exact flatten_eq_conjoin enc (hτx.trans hτy.symm) (Or.inr hy) w
  | @and φ₁ φ₂ _ _ ih₁ ih₂ =>
    cases hwt with
    | and hwt₁ hwt₂ =>
      obtain ⟨w₁⟩ := ih₁ hconj.1 hov.1 hbin.1 hwt₁ (avoid ∪ φ₂.freeVars)
      obtain ⟨w₂⟩ := ih₂ hconj.2 hov.2 hbin.2 hwt₂
        (avoid ∪ φ₁.freeVars ∪ w₁.p.bound.toFinset ∪ w₁.p.vars)
      exact flatten_and_step enc w₁ w₂
  | or _ _ _ _ => exact absurd hconj id
  | @ex y ψ _ ih =>
    cases hwt with
    | ex hwtψ hagree =>
      obtain ⟨w⟩ := ih hconj hov hbin hwtψ (insert y avoid)
      exact flatten_ex_step enc hagree w

end FlattenConj

end

end Papers.arxiv_2310_04118
