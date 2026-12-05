module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "On Program Completion,
   with an Application to the Sum and Product Puzzle", arXiv:2305.15360,
   https://arxiv.org/abs/2305.15360. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15360.Syntax
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Two-Sorted Semantics, Herbrand Interpretations, and Coincidence Lemmas

This module provides the Tarski semantics for two-sorted first-order formulas (Section 2.2),
the Herbrand interpretation construction $S^\uparrow$ (Section 3.4), and coincidence/quantifier
combinator lemmas for Lifschitz, *On Program Completion, with an Application to the Sum and
Product Puzzle* (`arXiv:2305.15360`).
-/

public section

namespace Papers.arxiv_2305_15360

universe u v w

/-- Universal closure of a two-sorted formula over all its free general and integer variables. -/
@[expose]
def Formula.universalClosure {Sym : Type u} (φ : Formula Sym) : Formula Sym :=
  Formula.forallGens φ.freeGenVars.dedup (Formula.forallInts φ.freeIntVars.dedup φ)

/-! ### Two-Sorted Interpretations and Tarski Satisfaction -/

/-- A two-sorted interpretation of the signature with sort `Gen` and subsort `IntDom ↪ Gen`. -/
structure TwoSortedStructure (Sym : Type u) : Type (max u (v + 1) (w + 1)) where
  /-- Universe of sort `general`. -/
  Gen : Type v
  /-- Universe of sort `integer`. -/
  IntDom : Type w
  /-- Subsort embedding of `integer` into `general`. -/
  coeInt : IntDom ↪ Gen
  /-- Interpretation of numerals $\overline{n}$ in the integer sort. -/
  num : ℤ → IntDom
  /-- Interpretation of symbolic constants in the general sort. -/
  sym : Sym → Gen
  /-- Interpretation of arithmetic function symbols `+`, `-`, `×` on the integer sort. -/
  arith : ArithOp → IntDom → IntDom → IntDom
  /-- Interpretation of predicate symbols `p/n`. -/
  pred : Sym → List Gen → Prop
  /-- Interpretation of comparison predicate constants `≠`, `<`, `>`, `≤`, `≥`. -/
  cmp : CmpPred → Gen → Gen → Prop

/-- A variable valuation for a two-sorted interpretation. -/
@[ext]
structure Valuation {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) : Type (max v w) where
  /-- Assignment to general variables. -/
  gen : GenVar → M.Gen
  /-- Assignment to integer variables. -/
  int : IntVar → M.IntDom

/-- Update the assignment of a single general variable. -/
@[expose]
def Valuation.updateGen {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (x : GenVar) (a : M.Gen) : Valuation M where
  gen y := if y = x then a else ρ.gen y
  int := ρ.int

/-- Update the assignment of a single integer variable. -/
@[expose]
def Valuation.updateInt {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (i : IntVar) (a : M.IntDom) : Valuation M where
  gen := ρ.gen
  int j := if j = i then a else ρ.int j

@[simp]
theorem Valuation.updateGen_self {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (x : GenVar) (a : M.Gen) :
    (ρ.updateGen x a).gen x = a := by
  simp [Valuation.updateGen]

@[simp]
theorem Valuation.updateGen_of_ne {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {x y : GenVar} (h : y ≠ x) (a : M.Gen) :
    (ρ.updateGen x a).gen y = ρ.gen y := by
  simp [Valuation.updateGen, h]

@[simp]
theorem Valuation.updateGen_int {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (x : GenVar) (a : M.Gen) :
    (ρ.updateGen x a).int = ρ.int := rfl

@[simp]
theorem Valuation.updateInt_self {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (i : IntVar) (a : M.IntDom) :
    (ρ.updateInt i a).int i = a := by
  simp [Valuation.updateInt]

@[simp]
theorem Valuation.updateInt_of_ne {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {i j : IntVar} (h : j ≠ i) (a : M.IntDom) :
    (ρ.updateInt i a).int j = ρ.int j := by
  simp [Valuation.updateInt, h]

@[simp]
theorem Valuation.updateInt_gen {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (i : IntVar) (a : M.IntDom) :
    (ρ.updateInt i a).gen = ρ.gen := rfl

/-- Evaluate an integer term under a valuation. -/
@[expose]
def evalIntTerm {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) (ρ : Valuation M) :
    IntTerm → M.IntDom
  | .num n => M.num n
  | .var i => ρ.int i
  | .binOp op t₁ t₂ => M.arith op (evalIntTerm M ρ t₁) (evalIntTerm M ρ t₂)

/-- Evaluate a general term under a valuation. -/
@[expose]
def evalGenTerm {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) (ρ : Valuation M) :
    GenTerm Sym → M.Gen
  | .ofInt t => M.coeInt (evalIntTerm M ρ t)
  | .sym c => M.sym c
  | .var x => ρ.gen x

/-- Tarski satisfaction of a two-sorted formula in `M` under valuation `ρ`. -/
@[expose]
def Satisfies {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) :
    Valuation M → Formula Sym → Prop
  | _, .truth => True
  | _, .falsum => False
  | ρ, .atom p ts => M.pred p (ts.map (evalGenTerm M ρ))
  | ρ, .eq t₁ t₂ => evalGenTerm M ρ t₁ = evalGenTerm M ρ t₂
  | ρ, .cmp op t₁ t₂ => M.cmp op (evalGenTerm M ρ t₁) (evalGenTerm M ρ t₂)
  | ρ, .neg φ => ¬ Satisfies M ρ φ
  | ρ, .conj φ ψ => Satisfies M ρ φ ∧ Satisfies M ρ ψ
  | ρ, .disj φ ψ => Satisfies M ρ φ ∨ Satisfies M ρ ψ
  | ρ, .imp φ ψ => Satisfies M ρ φ → Satisfies M ρ ψ
  | ρ, .iff φ ψ => Satisfies M ρ φ ↔ Satisfies M ρ ψ
  | ρ, .forallGen x φ => ∀ a : M.Gen, Satisfies M (ρ.updateGen x a) φ
  | ρ, .existsGen x φ => ∃ a : M.Gen, Satisfies M (ρ.updateGen x a) φ
  | ρ, .forallInt i φ => ∀ a : M.IntDom, Satisfies M (ρ.updateInt i a) φ
  | ρ, .existsInt i φ => ∃ a : M.IntDom, Satisfies M (ρ.updateInt i a) φ

/-- Satisfaction of a formula in `M` under all valuations. -/
@[expose]
def SatisfiesAll {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) (φ : Formula Sym) : Prop :=
  ∀ ρ : Valuation M, Satisfies M ρ φ

/-- Satisfaction of a set of formulas (theory) in `M`. -/
@[expose]
def SatisfiesTheory {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (T : Set (Formula Sym)) : Prop :=
  ∀ φ ∈ T, SatisfiesAll M φ

/-- A two-sorted formula is logically valid if it holds in every interpretation and valuation. -/
@[expose]
def IsLogicallyValid {Sym : Type u} (φ : Formula Sym) : Prop :=
  ∀ (M : TwoSortedStructure.{u, v, w} Sym) (ρ : Valuation M), Satisfies M ρ φ

/-- Two formulas are logically equivalent if they have the same truth value in every
interpretation and valuation. -/
@[expose]
def LogicallyEquiv {Sym : Type u} (φ ψ : Formula Sym) : Prop :=
  ∀ (M : TwoSortedStructure.{u, v, w} Sym) (ρ : Valuation M),
    Satisfies M ρ φ ↔ Satisfies M ρ ψ

/-- Two sets of formulas are logically equivalent if they have the same models. -/
@[expose]
def TheoryEquiv {Sym : Type u} (T₁ T₂ : Set (Formula Sym)) : Prop :=
  ∀ (M : TwoSortedStructure.{u, v, w} Sym), SatisfiesTheory M T₁ ↔ SatisfiesTheory M T₂

/-- The Herbrand interpretation $S^\uparrow$ (Section 3.4) associated to a set `S` of ground
atoms and a total order on precomputed terms. -/
@[expose]
def herbrandStructure {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (S : Set (GroundAtom Sym)) : TwoSortedStructure.{u, u, 0} Sym where
  Gen := PrecomputedTerm Sym
  IntDom := ℤ
  coeInt := PrecomputedTerm.numEmbedding Sym
  num n := n
  sym c := .sym c
  arith := ArithOp.eval
  pred p args := ⟨p, args⟩ ∈ S
  cmp := CmpPred.eval

/-! ### Coincidence and Combinator Lemmas -/

/-- Evaluation of an integer term depends only on the integer variables occurring in it. -/
theorem evalIntTerm_congr {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ₁ ρ₂ : Valuation M} {t : IntTerm} (h : ∀ i ∈ t.intVars, ρ₁.int i = ρ₂.int i) :
    evalIntTerm M ρ₁ t = evalIntTerm M ρ₂ t := by
  induction t with
  | num _ => rfl
  | var i => exact h i (by simp)
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [evalIntTerm]
    rw [ih₁ (fun i hi => h i (by simp [hi])),
      ih₂ (fun i hi => h i (by simp [hi]))]

/-- Evaluation of a general term depends only on its general and integer variables. -/
theorem evalGenTerm_congr {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ₁ ρ₂ : Valuation M} {t : GenTerm Sym}
    (hg : ∀ x ∈ t.genVars, ρ₁.gen x = ρ₂.gen x)
    (hi : ∀ i ∈ t.intVars, ρ₁.int i = ρ₂.int i) :
    evalGenTerm M ρ₁ t = evalGenTerm M ρ₂ t := by
  cases t with
  | ofInt u =>
    simp only [evalGenTerm]
    exact congrArg M.coeInt (evalIntTerm_congr hi)
  | sym _ => rfl
  | var x => exact hg x (by simp)

/-- Coincidence lemma: satisfaction of a formula depends only on its free variables. -/
theorem satisfies_congr {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {φ : Formula Sym} {ρ₁ ρ₂ : Valuation M}
    (hg : ∀ x ∈ φ.freeGenVars, ρ₁.gen x = ρ₂.gen x)
    (hi : ∀ i ∈ φ.freeIntVars, ρ₁.int i = ρ₂.int i) :
    Satisfies M ρ₁ φ ↔ Satisfies M ρ₂ φ := by
  induction φ generalizing ρ₁ ρ₂ with
  | truth => exact Iff.rfl
  | falsum => exact Iff.rfl
  | atom p ts =>
    simp only [Satisfies]
    have hmap : ts.map (evalGenTerm M ρ₁) = ts.map (evalGenTerm M ρ₂) := by
      refine List.map_congr_left ?_
      intro t ht
      refine evalGenTerm_congr (fun x hx => hg x ?_) (fun i hi' => hi i ?_)
      · simp only [Formula.freeGenVars_atom, List.mem_flatMap]
        exact ⟨t, ht, hx⟩
      · simp only [Formula.freeIntVars_atom, List.mem_flatMap]
        exact ⟨t, ht, hi'⟩
    rw [hmap]
  | eq t₁ t₂ =>
    simp only [Satisfies]
    rw [evalGenTerm_congr (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])),
      evalGenTerm_congr (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi']))]
  | cmp op t₁ t₂ =>
    simp only [Satisfies]
    rw [evalGenTerm_congr (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])),
      evalGenTerm_congr (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi']))]
  | neg φ ih =>
    simp only [Satisfies]
    exact not_congr (ih hg hi)
  | conj φ ψ ihφ ihψ =>
    simp only [Satisfies]
    exact and_congr
      (ihφ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
      (ihψ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
  | disj φ ψ ihφ ihψ =>
    simp only [Satisfies]
    exact or_congr
      (ihφ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
      (ihψ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
  | imp φ ψ ihφ ihψ =>
    simp only [Satisfies]
    exact imp_congr
      (ihφ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
      (ihψ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
  | iff φ ψ ihφ ihψ =>
    simp only [Satisfies]
    exact iff_congr
      (ihφ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
      (ihψ (fun x hx => hg x (by simp [hx]))
        (fun i hi' => hi i (by simp [hi'])))
  | forallGen x φ ih =>
    simp only [Satisfies]
    refine forall_congr' fun a => ih ?_ hi
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [Valuation.updateGen_of_ne _ hyx]
      exact hg y (by simp [hy, hyx])
  | existsGen x φ ih =>
    simp only [Satisfies]
    refine exists_congr fun a => ih ?_ hi
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [Valuation.updateGen_of_ne _ hyx]
      exact hg y (by simp [hy, hyx])
  | forallInt i φ ih =>
    simp only [Satisfies]
    refine forall_congr' fun a => ih hg ?_
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [Valuation.updateInt_of_ne _ hji]
      exact hi j (by simp [hj, hji])
  | existsInt i φ ih =>
    simp only [Satisfies]
    refine exists_congr fun a => ih hg ?_
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [Valuation.updateInt_of_ne _ hji]
      exact hi j (by simp [hj, hji])

/-- Updating a general variable not free in `φ` does not change satisfaction. -/
theorem satisfies_updateGen_of_not_mem {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {φ : Formula Sym} {x : GenVar} (hx : x ∉ φ.freeGenVars) (a : M.Gen) :
    Satisfies M (ρ.updateGen x a) φ ↔ Satisfies M ρ φ := by
  refine satisfies_congr ?_ (fun _ _ => rfl)
  intro y hy
  have hyx : y ≠ x := fun h => hx (h ▸ hy)
  exact Valuation.updateGen_of_ne ρ hyx a

/-- Updating an integer variable not free in `φ` does not change satisfaction. -/
theorem satisfies_updateInt_of_not_mem {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {φ : Formula Sym} {i : IntVar} (hi : i ∉ φ.freeIntVars) (a : M.IntDom) :
    Satisfies M (ρ.updateInt i a) φ ↔ Satisfies M ρ φ := by
  refine satisfies_congr (fun _ _ => rfl) ?_
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  exact Valuation.updateInt_of_ne ρ hji a

/-- Satisfaction of a finite conjunction `bigAnd`. -/
theorem satisfies_bigAnd_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {φs : List (Formula Sym)} :
    Satisfies M ρ (Formula.bigAnd φs) ↔ ∀ φ ∈ φs, Satisfies M ρ φ := by
  induction φs with
  | nil => simp [Satisfies]
  | cons φ φs ih =>
    simp [Satisfies, ih]

/-- Satisfaction of a finite disjunction `bigOr`. -/
theorem satisfies_bigOr_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {φs : List (Formula Sym)} :
    Satisfies M ρ (Formula.bigOr φs) ↔ ∃ φ ∈ φs, Satisfies M ρ φ := by
  induction φs with
  | nil => simp [Satisfies]
  | cons φ φs ih =>
    simp [Satisfies, ih]

/-- Satisfaction of `tupleEq` for equal-length lists of terms. -/
theorem satisfies_tupleEq_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {ts us : List (GenTerm Sym)} (hlen : ts.length = us.length) :
    Satisfies M ρ (Formula.tupleEq ts us) ↔
      ts.map (evalGenTerm M ρ) = us.map (evalGenTerm M ρ) := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => simp [Satisfies]
    | cons _ _ => simp at hlen
  | cons t ts ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [Formula.tupleEq_cons_cons, Satisfies, List.map_cons, List.cons.injEq]
      exact and_congr Iff.rfl (ih hlen)

/-- Update a valuation along a list of general variables and corresponding values. -/
@[expose]
def Valuation.updateGens {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym} :
    Valuation M → List GenVar → List M.Gen → Valuation M
  | ρ, x :: xs, a :: as => (ρ.updateGen x a).updateGens xs as
  | ρ, _, _ => ρ

/-- Update a valuation along a list of integer variables and corresponding values. -/
@[expose]
def Valuation.updateInts {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym} :
    Valuation M → List IntVar → List M.IntDom → Valuation M
  | ρ, i :: is, a :: as => (ρ.updateInt i a).updateInts is as
  | ρ, _, _ => ρ

/-- Satisfaction of `forallGens`. -/
theorem satisfies_forallGens_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {xs : List GenVar} {φ : Formula Sym} :
    Satisfies M ρ (Formula.forallGens xs φ) ↔
      ∀ as : List M.Gen, as.length = xs.length → Satisfies M (ρ.updateGens xs as) φ := by
  induction xs generalizing ρ with
  | nil =>
    constructor
    · intro h as has
      cases as with
      | nil => exact h
      | cons _ _ => simp at has
    · intro h
      exact h [] rfl
  | cons x xs ih =>
    simp only [Formula.forallGens_cons, Satisfies]
    constructor
    · intro h as has
      cases as with
      | nil => simp at has
      | cons a as =>
        simp only [List.length_cons, Nat.succ.injEq] at has
        exact (ih.mp (h a)) as has
    · intro h a
      exact ih.mpr fun as has => h (a :: as) (by simp [has])

/-- Satisfaction of `existsGens`. -/
theorem satisfies_existsGens_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {xs : List GenVar} {φ : Formula Sym} :
    Satisfies M ρ (Formula.existsGens xs φ) ↔
      ∃ as : List M.Gen, as.length = xs.length ∧ Satisfies M (ρ.updateGens xs as) φ := by
  induction xs generalizing ρ with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨as, has, h⟩
      cases as with
      | nil => exact h
      | cons _ _ => simp at has
  | cons x xs ih =>
    simp only [Formula.existsGens_cons, Satisfies]
    constructor
    · rintro ⟨a, h⟩
      rcases ih.mp h with ⟨as, has, hsat⟩
      exact ⟨a :: as, by simp [has], hsat⟩
    · rintro ⟨as, has, hsat⟩
      cases as with
      | nil => simp at has
      | cons a as =>
        simp only [List.length_cons, Nat.succ.injEq] at has
        exact ⟨a, ih.mpr ⟨as, has, hsat⟩⟩

/-- Satisfaction of `forallInts`. -/
theorem satisfies_forallInts_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {is : List IntVar} {φ : Formula Sym} :
    Satisfies M ρ (Formula.forallInts is φ) ↔
      ∀ as : List M.IntDom, as.length = is.length → Satisfies M (ρ.updateInts is as) φ := by
  induction is generalizing ρ with
  | nil =>
    constructor
    · intro h as has
      cases as with
      | nil => exact h
      | cons _ _ => simp at has
    · intro h
      exact h [] rfl
  | cons i is ih =>
    simp only [Formula.forallInts_cons, Satisfies]
    constructor
    · intro h as has
      cases as with
      | nil => simp at has
      | cons a as =>
        simp only [List.length_cons, Nat.succ.injEq] at has
        exact (ih.mp (h a)) as has
    · intro h a
      exact ih.mpr fun as has => h (a :: as) (by simp [has])

/-- Satisfaction of `existsInts`. -/
theorem satisfies_existsInts_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {is : List IntVar} {φ : Formula Sym} :
    Satisfies M ρ (Formula.existsInts is φ) ↔
      ∃ as : List M.IntDom, as.length = is.length ∧ Satisfies M (ρ.updateInts is as) φ := by
  induction is generalizing ρ with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨as, has, h⟩
      cases as with
      | nil => exact h
      | cons _ _ => simp at has
  | cons i is ih =>
    simp only [Formula.existsInts_cons, Satisfies]
    constructor
    · rintro ⟨a, h⟩
      rcases ih.mp h with ⟨as, has, hsat⟩
      exact ⟨a :: as, by simp [has], hsat⟩
    · rintro ⟨as, has, hsat⟩
      cases as with
      | nil => simp at has
      | cons a as =>
        simp only [List.length_cons, Nat.succ.injEq] at has
        exact ⟨a, ih.mpr ⟨as, has, hsat⟩⟩

/-- `updateGens` does not alter integer variable assignments. -/
@[simp]
theorem Valuation.updateGens_int {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (xs : List GenVar) (as : List M.Gen) :
    (ρ.updateGens xs as).int = ρ.int := by
  induction xs generalizing ρ as with
  | nil => rfl
  | cons x xs ih =>
    cases as with
    | nil => rfl
    | cons a as => exact ih (ρ.updateGen x a) as

/-- `updateInts` does not alter general variable assignments. -/
@[simp]
theorem Valuation.updateInts_gen {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (is : List IntVar) (as : List M.IntDom) :
    (ρ.updateInts is as).gen = ρ.gen := by
  induction is generalizing ρ as with
  | nil => rfl
  | cons i is ih =>
    cases as with
    | nil => rfl
    | cons a as => exact ih (ρ.updateInt i a) as

/-- `updateGens` leaves variables outside `xs` unchanged. -/
theorem Valuation.updateGens_of_not_mem {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {xs : List GenVar} (as : List M.Gen) {y : GenVar} (hy : y ∉ xs) :
    (ρ.updateGens xs as).gen y = ρ.gen y := by
  induction xs generalizing ρ as with
  | nil => rfl
  | cons x xs ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      have hyx : y ≠ x := fun h => hy (by simp [h])
      have hyxs : y ∉ xs := fun h => hy (by simp [h])
      rw [Valuation.updateGens, ih (ρ.updateGen x a) as hyxs, Valuation.updateGen_of_ne _ hyx]

/-- `updateInts` leaves variables outside `is` unchanged. -/
theorem Valuation.updateInts_of_not_mem {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {is : List IntVar} (as : List M.IntDom) {j : IntVar} (hj : j ∉ is) :
    (ρ.updateInts is as).int j = ρ.int j := by
  induction is generalizing ρ as with
  | nil => rfl
  | cons i is ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      have hji : j ≠ i := fun h => hj (by simp [h])
      have hjis : j ∉ is := fun h => hj (by simp [h])
      rw [Valuation.updateInts, ih (ρ.updateInt i a) as hjis, Valuation.updateInt_of_ne _ hji]

/-- Mapping the updated valuation over a `Nodup` list `xs` recovers `as`. -/
theorem Valuation.map_updateGens_eq {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {xs : List GenVar} {as : List M.Gen}
    (hnodup : xs.Nodup) (hlen : as.length = xs.length) :
    xs.map (ρ.updateGens xs as).gen = as := by
  induction xs generalizing ρ as with
  | nil =>
    cases as with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.nodup_cons.mp hnodup with ⟨hx, hxs⟩
      simp only [List.map_cons, Valuation.updateGens]
      rw [Valuation.updateGens_of_not_mem _ _ hx, Valuation.updateGen_self, ih _ hxs hlen]

/-- Mapping the updated valuation over a `Nodup` list `is` recovers `as`. -/
theorem Valuation.map_updateInts_eq {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {is : List IntVar} {as : List M.IntDom}
    (hnodup : is.Nodup) (hlen : as.length = is.length) :
    is.map (ρ.updateInts is as).int = as := by
  induction is generalizing ρ as with
  | nil =>
    cases as with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons i is ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.nodup_cons.mp hnodup with ⟨hi, his⟩
      simp only [List.map_cons, Valuation.updateInts]
      rw [Valuation.updateInts_of_not_mem _ _ hi, Valuation.updateInt_self, ih _ his hlen]

/-- Reading a variable in `xs` after `updateGens xs (xs.map f)` recovers `f x`. -/
theorem Valuation.updateGens_map_apply {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {xs : List GenVar} (f : GenVar → M.Gen) {x : GenVar} (hx : x ∈ xs) :
    (ρ.updateGens xs (xs.map f)).gen x = f x := by
  induction xs generalizing ρ with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, Valuation.updateGens]
    by_cases hxy : x ∈ ys
    · exact ih (ρ.updateGen y (f y)) hxy
    · have hxeq : x = y := by
        rcases List.mem_cons.mp hx with rfl | h
        · rfl
        · exact absurd h hxy
      subst hxeq
      rw [Valuation.updateGens_of_not_mem _ _ hxy, Valuation.updateGen_self]

/-- Reading a variable in `is` after `updateInts is (is.map f)` recovers `f i`. -/
theorem Valuation.updateInts_map_apply {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) {is : List IntVar} (f : IntVar → M.IntDom) {i : IntVar} (hi : i ∈ is) :
    (ρ.updateInts is (is.map f)).int i = f i := by
  induction is generalizing ρ with
  | nil => cases hi
  | cons j js ih =>
    simp only [List.map_cons, Valuation.updateInts]
    by_cases hij : i ∈ js
    · exact ih (ρ.updateInt j (f j)) hij
    · have hieq : i = j := by
        rcases List.mem_cons.mp hi with rfl | h
        · rfl
        · exact absurd h hij
      subst hieq
      rw [Valuation.updateInts_of_not_mem _ _ hij, Valuation.updateInt_self]

/-- Satisfaction of the universal closure is equivalent to satisfaction under all valuations. -/
theorem satisfies_universalClosure_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {φ : Formula Sym} :
    Satisfies M ρ φ.universalClosure ↔ SatisfiesAll M φ := by
  unfold Formula.universalClosure SatisfiesAll
  rw [satisfies_forallGens_iff]
  constructor
  · intro h ρ'
    have h1 := h (φ.freeGenVars.dedup.map ρ'.gen) (by simp)
    rw [satisfies_forallInts_iff] at h1
    have h2 := h1 (φ.freeIntVars.dedup.map ρ'.int) (by simp)
    refine (satisfies_congr ?_ ?_).mp h2
    · intro x hx
      rw [Valuation.updateInts_gen]
      exact Valuation.updateGens_map_apply ρ ρ'.gen (List.mem_dedup.mpr hx)
    · intro i hi
      exact Valuation.updateInts_map_apply _ ρ'.int (List.mem_dedup.mpr hi)
  · intro h as _
    rw [satisfies_forallInts_iff]
    intro bs _
    exact h _

/-- `existsGens` over a list of general variables satisfies the same formulas regardless of
duplicate-free list order (set of variables). -/
theorem satisfies_existsGens_congr_vars {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {xs ys : List GenVar} {φ : Formula Sym}
    (hxy : ∀ x, x ∈ xs ↔ x ∈ ys) :
    Satisfies M ρ (Formula.existsGens xs φ) ↔ Satisfies M ρ (Formula.existsGens ys φ) := by
  rw [satisfies_existsGens_iff, satisfies_existsGens_iff]
  constructor
  · rintro ⟨as, _, hsat⟩
    refine ⟨ys.map (ρ.updateGens xs as).gen, by simp, ?_⟩
    refine (satisfies_congr ?_ ?_).mp hsat
    · intro z _
      by_cases hzy : z ∈ ys
      · exact (Valuation.updateGens_map_apply ρ _ hzy).symm
      · have hzx : z ∉ xs := fun h => hzy ((hxy z).mp h)
        rw [Valuation.updateGens_of_not_mem _ _ hzx, Valuation.updateGens_of_not_mem _ _ hzy]
    · intro i _
      simp
  · rintro ⟨bs, _, hsat⟩
    refine ⟨xs.map (ρ.updateGens ys bs).gen, by simp, ?_⟩
    refine (satisfies_congr ?_ ?_).mp hsat
    · intro z _
      by_cases hzx : z ∈ xs
      · exact (Valuation.updateGens_map_apply ρ _ hzx).symm
      · have hzy : z ∉ ys := fun h => hzx ((hxy z).mpr h)
        rw [Valuation.updateGens_of_not_mem _ _ hzy, Valuation.updateGens_of_not_mem _ _ hzx]
    · intro i _
      simp

/-- `existsInts` over a list of integer variables depends only on the set of variables. -/
theorem satisfies_existsInts_congr_vars {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {is js : List IntVar} {φ : Formula Sym}
    (hij : ∀ i, i ∈ is ↔ i ∈ js) :
    Satisfies M ρ (Formula.existsInts is φ) ↔ Satisfies M ρ (Formula.existsInts js φ) := by
  rw [satisfies_existsInts_iff, satisfies_existsInts_iff]
  constructor
  · rintro ⟨as, _, hsat⟩
    refine ⟨js.map (ρ.updateInts is as).int, by simp, ?_⟩
    refine (satisfies_congr ?_ ?_).mp hsat
    · intro x _
      simp
    · intro k _
      by_cases hkj : k ∈ js
      · exact (Valuation.updateInts_map_apply ρ _ hkj).symm
      · have hki : k ∉ is := fun h => hkj ((hij k).mp h)
        rw [Valuation.updateInts_of_not_mem _ _ hki, Valuation.updateInts_of_not_mem _ _ hkj]
  · rintro ⟨bs, _, hsat⟩
    refine ⟨is.map (ρ.updateInts js bs).int, by simp, ?_⟩
    refine (satisfies_congr ?_ ?_).mp hsat
    · intro x _
      simp
    · intro k _
      by_cases hki : k ∈ is
      · exact (Valuation.updateInts_map_apply ρ _ hki).symm
      · have hkj : k ∉ js := fun h => hki ((hij k).mpr h)
        rw [Valuation.updateInts_of_not_mem _ _ hkj, Valuation.updateInts_of_not_mem _ _ hki]

private theorem Valuation.updateGen_updateInts_comm {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M) (x : GenVar) (a : M.Gen)
    (is : List IntVar) (bs : List M.IntDom) :
    (ρ.updateGen x a).updateInts is bs = (ρ.updateInts is bs).updateGen x a := by
  induction is generalizing ρ bs with
  | nil => cases bs <;> rfl
  | cons i is ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [Valuation.updateInts]
      have hstep : (ρ.updateGen x a).updateInt i b = (ρ.updateInt i b).updateGen x a := by
        ext <;> rfl
      rw [hstep, ih (ρ.updateInt i b) bs]

/-- `updateInts` and `updateGens` commute. -/
theorem Valuation.updateGens_updateInts_comm {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (xs : List GenVar) (as : List M.Gen) (is : List IntVar) (bs : List M.IntDom) :
    (ρ.updateGens xs as).updateInts is bs = (ρ.updateInts is bs).updateGens xs as := by
  induction xs generalizing ρ as with
  | nil =>
    cases as <;> rfl
  | cons x xs ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [Valuation.updateGens]
      rw [ih (ρ.updateGen x a) as, Valuation.updateGen_updateInts_comm]

/-- Existential quantifiers over general and integer variables commute semantically. -/
theorem satisfies_existsGens_existsInts_comm {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {xs : List GenVar} {is : List IntVar} {φ : Formula Sym} :
    Satisfies M ρ (Formula.existsGens xs (Formula.existsInts is φ)) ↔
      Satisfies M ρ (Formula.existsInts is (Formula.existsGens xs φ)) := by
  rw [satisfies_existsGens_iff, satisfies_existsInts_iff]
  simp only [satisfies_existsInts_iff, satisfies_existsGens_iff]
  constructor
  · rintro ⟨as, has, bs, hbs, hsat⟩
    exact ⟨bs, hbs, as, has, Valuation.updateGens_updateInts_comm ρ xs as is bs ▸ hsat⟩
  · rintro ⟨bs, hbs, as, has, hsat⟩
    exact ⟨as, has, bs, hbs, (Valuation.updateGens_updateInts_comm ρ xs as is bs).symm ▸ hsat⟩


/-! ### Term Evaluation, Valuation, Satisfaction, and Herbrand Structure API -/

theorem Valuation.updateGen_gen {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (x y : GenVar) (a : M.Gen) :
    (ρ.updateGen x a).gen y = if y = x then a else ρ.gen y := rfl

theorem Valuation.updateInt_int {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (i j : IntVar) (a : M.IntDom) :
    (ρ.updateInt i a).int j = if j = i then a else ρ.int j := rfl

@[simp] theorem Valuation.updateGens_nil {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (as : List M.Gen) :
    ρ.updateGens [] as = ρ := by
  cases as <;> rfl

@[simp] theorem Valuation.updateGens_cons {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (x : GenVar) (xs : List GenVar) (a : M.Gen) (as : List M.Gen) :
    ρ.updateGens (x :: xs) (a :: as) = (ρ.updateGen x a).updateGens xs as := rfl

@[simp] theorem Valuation.updateInts_nil {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (as : List M.IntDom) :
    ρ.updateInts [] as = ρ := by
  cases as <;> rfl

@[simp] theorem Valuation.updateInts_cons {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (i : IntVar) (is : List IntVar) (a : M.IntDom) (as : List M.IntDom) :
    ρ.updateInts (i :: is) (a :: as) = (ρ.updateInt i a).updateInts is as := rfl

@[simp] theorem evalIntTerm_num {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (n : ℤ) :
    evalIntTerm M ρ (.num n) = M.num n := rfl

@[simp] theorem evalIntTerm_var {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (i : IntVar) :
    evalIntTerm M ρ (.var i) = ρ.int i := rfl

@[simp] theorem evalIntTerm_binOp {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (op : ArithOp) (t₁ t₂ : IntTerm) :
    evalIntTerm M ρ (.binOp op t₁ t₂) =
      M.arith op (evalIntTerm M ρ t₁) (evalIntTerm M ρ t₂) := rfl

@[simp] theorem evalGenTerm_ofInt {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (t : IntTerm) :
    evalGenTerm M ρ (.ofInt t) = M.coeInt (evalIntTerm M ρ t) := rfl

@[simp] theorem evalGenTerm_sym {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (c : Sym) :
    evalGenTerm M ρ (.sym c) = M.sym c := rfl

@[simp] theorem evalGenTerm_var {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (x : GenVar) :
    evalGenTerm M ρ (.var x) = ρ.gen x := rfl

@[simp] theorem satisfies_truth {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) :
    Satisfies M ρ .truth ↔ True := Iff.rfl

@[simp] theorem satisfies_falsum {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) :
    Satisfies M ρ .falsum ↔ False := Iff.rfl

@[simp] theorem satisfies_atom {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (p : Sym) (ts : List (GenTerm Sym)) :
    Satisfies M ρ (.atom p ts) ↔ M.pred p (ts.map (evalGenTerm M ρ)) := Iff.rfl

@[simp] theorem satisfies_eq {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (t₁ t₂ : GenTerm Sym) :
    Satisfies M ρ (.eq t₁ t₂) ↔ evalGenTerm M ρ t₁ = evalGenTerm M ρ t₂ := Iff.rfl

@[simp] theorem satisfies_cmp {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (op : CmpPred) (t₁ t₂ : GenTerm Sym) :
    Satisfies M ρ (.cmp op t₁ t₂) ↔
      M.cmp op (evalGenTerm M ρ t₁) (evalGenTerm M ρ t₂) := Iff.rfl

@[simp] theorem satisfies_neg {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (φ : Formula Sym) :
    Satisfies M ρ (.neg φ) ↔ ¬ Satisfies M ρ φ := Iff.rfl

theorem satisfies_conj {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (φ ψ : Formula Sym) :
    Satisfies M ρ (.conj φ ψ) ↔ Satisfies M ρ φ ∧ Satisfies M ρ ψ := Iff.rfl

theorem satisfies_disj {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (φ ψ : Formula Sym) :
    Satisfies M ρ (.disj φ ψ) ↔ Satisfies M ρ φ ∨ Satisfies M ρ ψ := Iff.rfl

theorem satisfies_imp {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (φ ψ : Formula Sym) :
    Satisfies M ρ (.imp φ ψ) ↔ (Satisfies M ρ φ → Satisfies M ρ ψ) := Iff.rfl

theorem satisfies_iff {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (φ ψ : Formula Sym) :
    Satisfies M ρ (.iff φ ψ) ↔ (Satisfies M ρ φ ↔ Satisfies M ρ ψ) := Iff.rfl

theorem satisfies_forallGen {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (x : GenVar) (φ : Formula Sym) :
    Satisfies M ρ (.forallGen x φ) ↔ ∀ a : M.Gen, Satisfies M (ρ.updateGen x a) φ := Iff.rfl

theorem satisfies_existsGen {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (x : GenVar) (φ : Formula Sym) :
    Satisfies M ρ (.existsGen x φ) ↔ ∃ a : M.Gen, Satisfies M (ρ.updateGen x a) φ := Iff.rfl

theorem satisfies_forallInt {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (i : IntVar) (φ : Formula Sym) :
    Satisfies M ρ (.forallInt i φ) ↔ ∀ a : M.IntDom, Satisfies M (ρ.updateInt i a) φ := Iff.rfl

theorem satisfies_existsInt {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym)
    (ρ : Valuation M) (i : IntVar) (φ : Formula Sym) :
    Satisfies M ρ (.existsInt i φ) ↔ ∃ a : M.IntDom, Satisfies M (ρ.updateInt i a) φ := Iff.rfl

@[simp] theorem herbrandStructure_pred {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (S : Set (GroundAtom Sym)) (p : Sym) (args : List (PrecomputedTerm Sym)) :
    (herbrandStructure S).pred p args ↔ ⟨p, args⟩ ∈ S := Iff.rfl

@[simp] theorem herbrandStructure_coeInt {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (S : Set (GroundAtom Sym)) (n : ℤ) :
    (herbrandStructure S).coeInt n = .num n := rfl

@[simp] theorem herbrandStructure_num {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (S : Set (GroundAtom Sym)) (n : ℤ) :
    (herbrandStructure S).num n = n := rfl

@[simp] theorem herbrandStructure_sym {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (S : Set (GroundAtom Sym)) (c : Sym) :
    (herbrandStructure S).sym c = .sym c := rfl

@[simp] theorem herbrandStructure_arith {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (S : Set (GroundAtom Sym)) (op : ArithOp) (m n : ℤ) :
    (herbrandStructure S).arith op m n = ArithOp.eval op m n := rfl

@[simp] theorem herbrandStructure_cmp {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    (S : Set (GroundAtom Sym)) (op : CmpPred) (a b : PrecomputedTerm Sym) :
    (herbrandStructure S).cmp op a b ↔ CmpPred.eval op a b := Iff.rfl

end Papers.arxiv_2305_15360
