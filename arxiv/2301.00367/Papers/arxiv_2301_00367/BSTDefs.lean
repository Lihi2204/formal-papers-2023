module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.SIntegrability
public import PaperLib.SetTheory.InnerModel.Defs
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Bounded Set Theory (`BST`) Foundations and Internal Set Operations

This module formalizes the language, axioms, and foundational set-theoretic operations of Bounded
Set Theory (`BST`) from Section 2 and Subsection 3.2 of Hrbacek and Katz (`arXiv:2301.00367`).

We model a standard-based universe of `BST` as a `FirstOrder.Language.set`-structure `M` equipped
with an elementary embedding `e : ZFSet.{u} ↪ₑ[FirstOrder.Language.set] M` satisfying the mixin
`IsBSTExtension e` (Boundedness and Bounded Idealization). Transfer is built directly into the
elementary embedding `e`, and full Standardization (for arbitrary predicates, and in particular
every formula in the `st`-`∈`-language `bstLanguage`) is derived as a theorem from separation in
`ZFSet.{u}`. We also formalize internal Kuratowski pairs, internal functions, evaluation of
standard functions at internal points (`evalAt`), and the monad characterization of continuity.

## Main declarations

- `Papers.arxiv_2301_00367.bstLanguage` : First-order `st`-`∈`-language extending
  `FirstOrder.Language.set` with a unary standardness predicate `st`.
- `Papers.arxiv_2301_00367.IsBSTExtension` : Typeclass mixin on
  `e : ZFSet.{u} ↪ₑ[Language.set] M` axiomatizing Boundedness (`B`) and Bounded Idealization (`BI`).
- `Papers.arxiv_2301_00367.stdSep` : Standardization operator `${}^{\st}\{x \in A \mid P(x)\}$`,
  with existence and uniqueness (`standardization`, `standardization_std`,
  `standardization_bstFormula`, `stdSep_unique`, `stdFun`).
- `Papers.arxiv_2301_00367.zfFun` and `Papers.arxiv_2301_00367.evalAt` : Canonical set-theoretic
  functions on a standard domain `I : ZFSet.{u}` and their evaluation at internal elements
  `w ∈_M e I`, with equality and membership transfer lemmas (`evalAt_eq_iff`, `evalAt_mem_iff`).
- `Papers.arxiv_2301_00367.monad_continuity_iff` : Monad characterization of continuity in a
  standard metric space (Example 2.1).

## Source correspondence

- `main.tex` (`arXiv:2301.00367`):
  - Section 2 (, lines 294–380): axioms `B`, `T`, `S`, `BI`; Example 2.1
    (, lines 370–376).
  - Subsection 3.2 (lines 508–520): standardization set `${}^{\st}\{x \in A \mid \phi(x)\}` and
    uniqueness.

## Formalization Notes

None.
-/

public section

universe u w

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Papers.arxiv_2301_00367

/-! ### The `st`-`∈`-Language and Membership Predicate -/

/-- Relation symbols of the first-order `st`-`∈`-language of `BST`: binary membership `mem` and
unary standardness `st`. -/
inductive BSTRel : ℕ → Type
  | mem : BSTRel 2
  | st : BSTRel 1

/-- The first-order `st`-`∈`-language `L_BST` of internal set theory. -/
@[expose] def bstLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations := BSTRel

/-- The binary membership relation symbol in `bstLanguage`. -/
abbrev bstMemSymb : bstLanguage.Relations 2 := BSTRel.mem

/-- The unary standardness predicate symbol in `bstLanguage`. -/
abbrev bstStSymb : bstLanguage.Relations 1 := BSTRel.st

/-- Canonical language inclusion from `FirstOrder.Language.set` into `bstLanguage`. -/
def setToBstLHom : Language.set →ᴸ bstLanguage where
  onFunction {_} f := Empty.elim f
  onRelation
    | 2, .mem => .mem

/-- Membership relation in a `FirstOrder.Language.set`-structure `M`. -/
def memM {M : Type w} [Language.set.Structure M] (x y : M) : Prop :=
  RelMap (L := Language.set) memSymb ![x, y]

/-- Definitional unfolding of `memM`. -/
lemma memM_def {M : Type w} [Language.set.Structure M] (x y : M) :
    memM x y = RelMap (L := Language.set) memSymb ![x, y] := by
  rfl

/-- Logical equivalence unfolding `memM`. -/
lemma memM_iff {M : Type w} [Language.set.Structure M] {x y : M} :
    memM x y ↔ RelMap (L := Language.set) memSymb ![x, y] := by
  rfl

/-- In `ZFSet.{u}`, `memM` coincides with set membership. -/
@[simp]
lemma memM_zfSet_iff {x y : ZFSet.{u}} : memM x y ↔ x ∈ y := by
  simp [memM]

/-- An elementary embedding `e : ZFSet.{u} ↪ₑ[Language.set] M` preserves and reflects membership. -/
@[simp]
lemma memM_e_iff {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) {x y : ZFSet.{u}} :
    memM (e x) (e y) ↔ x ∈ y := by
  have h := e.map_rel memSymb ![x, y]
  have hcomp : (e ∘ ![x, y]) = ![e x, e y] := by
    ext i
    fin_cases i <;> rfl
  rw [memM, ← hcomp, h, ZFSet.relMap_memSymb]
  rfl

/-- An element `x : M` is *standard* with respect to `e : ZFSet.{u} ↪ₑ[Language.set] M` if it
lies in the image of `e`. -/
def IsStandard {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) (x : M) : Prop :=
  ∃ a : ZFSet.{u}, e a = x

/-- Definitional unfolding of `IsStandard`. -/
lemma isStandard_def {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) (x : M) :
    IsStandard e x = ∃ a : ZFSet.{u}, e a = x := by
  rfl

/-- Logical equivalence unfolding `IsStandard`. -/
lemma isStandard_iff {M : Type w} [Language.set.Structure M]
    {e : ZFSet.{u} ↪ₑ[Language.set] M} {x : M} :
    IsStandard e x ↔ ∃ a : ZFSet.{u}, e a = x := by
  rfl

/-- Every embedded standard set `e a` is standard. -/
@[simp]
lemma isStandard_apply {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) (a : ZFSet.{u}) :
    IsStandard e (e a) :=
  ⟨a, rfl⟩

/-- The `bstLanguage`-structure on `M` induced by `e : ZFSet.{u} ↪ₑ[Language.set] M`,
interpreting `mem` via `Language.set` and `st` as `IsStandard e`. -/
@[instance_reducible]
def bstStructureOfEmb {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) : bstLanguage.Structure M where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 2, .mem => RelMap (L := Language.set) memSymb xs
    | 1, .st => IsStandard e (xs 0)

/-! ### Axioms of Bounded Set Theory (`BST`) -/

/-- A standard-based model of Bounded Set Theory (`BST`): an elementary extension
`e : ZFSet.{u} ↪ₑ[FirstOrder.Language.set] M` satisfying Boundedness (`B`) and Bounded
Idealization (`BI`). Transfer (`T`) is encoded directly by the elementary embedding `e`, and
Standardization (`S`) follows automatically from separation in `ZFSet.{u}`. -/
class IsBSTExtension {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) : Prop where
  /-- **Boundedness (`B`)**: every internal set is an element of some standard set. -/
  bounded : ∀ x : M, ∃ A : ZFSet.{u}, memM x (e A)
  /-- **Bounded Idealization (`BI`)**: for every `∈`-formula `φ` with arbitrary internal
  parameters `p` and every standard set `A`, finite satisfiability over standard subsets of `A`
  is equivalent to simultaneous satisfiability over all standard elements of `A`. -/
  bounded_idealization :
    ∀ {n : ℕ} (φ : Language.set.Formula (Fin n ⊕ Fin 2)) (p : Fin n → M) (A : ZFSet.{u}),
      (∀ s : Finset A, ∃ y : M, ∀ a ∈ s, φ.Realize (Sum.elim p ![e a.1, y])) ↔
        (∃ y : M, ∀ a : A, φ.Realize (Sum.elim p ![e a.1, y]))

section BSTAxioms

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- **Transfer (`T`, universal form)**: if an `∈`-formula with standard parameters holds for all
standard elements, then it holds for all internal elements. -/
theorem bst_transfer_forall {n : ℕ} (φ : Language.set.BoundedFormula (Fin n) 1)
    (p : Fin n → ZFSet.{u}) (h : ∀ a : ZFSet.{u}, φ.Realize (e ∘ p) ![e a]) :
    ∀ x : M, φ.Realize (e ∘ p) ![x] := by
  have hall_zf : Formula.Realize φ.all p := by
    rw [Formula.Realize, BoundedFormula.realize_all]
    intro a
    have hsnoc : (Fin.snoc (default : Fin 0 → ZFSet.{u}) a : Fin 1 → ZFSet.{u}) = ![a] := by
      ext i; fin_cases i; rfl
    have hcomp : (e ∘ ![a]) = ![e a] := by ext i; fin_cases i; rfl
    have h' : φ.Realize (e ∘ p) (e ∘ ![a]) := by rw [hcomp]; exact h a
    have hzf : φ.Realize p ![a] := (e.map_boundedFormula φ p ![a]).mp h'
    exact hsnoc.symm ▸ hzf
  have hall_M : Formula.Realize φ.all (e ∘ p) := (e.map_formula φ.all p).mpr hall_zf
  rw [Formula.Realize, BoundedFormula.realize_all] at hall_M
  intro x
  have hsnoc : (Fin.snoc (default : Fin 0 → M) x : Fin 1 → M) = ![x] := by
    ext i; fin_cases i; rfl
  simpa [hsnoc] using hall_M x

/-- **Transfer (`T`, existential form)**: if an `∈`-formula with standard parameters has an
internal witness, then it has a standard witness. -/
theorem bst_transfer_exists {n : ℕ} (φ : Language.set.BoundedFormula (Fin n) 1)
    (p : Fin n → ZFSet.{u}) (h : ∃ x : M, φ.Realize (e ∘ p) ![x]) :
    ∃ a : ZFSet.{u}, φ.Realize (e ∘ p) ![e a] := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := h
  have hall := bst_transfer_forall e φ.not p (fun a ↦ by
    rw [BoundedFormula.realize_not]
    exact hno a) x
  rw [BoundedFormula.realize_not] at hall
  exact hall hx

/-- **Standardization operator** `${}^{\st}\{x \in A \mid P(x)\}`: for any standard set `A` and
any external property `P : M → Prop`, produces the unique standard subset of `A` whose standard
elements are precisely those standard elements of `A` satisfying `P`. -/
noncomputable def stdSep (A : ZFSet.{u}) (P : M → Prop) : ZFSet.{u} :=
  A.sep fun a ↦ P (e a)

/-- Definitional unfolding of `stdSep`. -/
lemma stdSep_def (A : ZFSet.{u}) (P : M → Prop) :
    stdSep e A P = A.sep (fun a ↦ P (e a)) := by
  rfl

/-- Characterization of standard membership in `stdSep e A P`. -/
@[simp]
lemma mem_stdSep_iff {A : ZFSet.{u}} {P : M → Prop} {a : ZFSet.{u}} :
    a ∈ stdSep e A P ↔ a ∈ A ∧ P (e a) := by
  simp [stdSep]

/-- **Standardization over standard sets** (Subsection 3.2): for any standard set `A : ZFSet.{u}`
and external property `P : M → Prop`, there exists a standard set `S` whose standard elements in
`M` are exactly the standard elements of `e A` satisfying `P`. -/
theorem standardization_std (A : ZFSet.{u}) (P : M → Prop) :
    ∃ S : ZFSet.{u}, ∀ a : ZFSet.{u}, memM (e a) (e S) ↔ memM (e a) (e A) ∧ P (e a) :=
  ⟨stdSep e A P, fun a ↦ by simp⟩

/-- **Standardization (`S`)**: in a `BST` extension, for every internal set `A : M` and external
property `P : M → Prop`, there exists a standard set `S : ZFSet.{u}` whose standard elements in `M`
are precisely the standard elements of `A` satisfying `P`. -/
theorem standardization [IsBSTExtension e] (A : M) (P : M → Prop) :
    ∃ S : ZFSet.{u}, ∀ a : ZFSet.{u}, memM (e a) (e S) ↔ memM (e a) A ∧ P (e a) := by
  obtain ⟨B, hAB⟩ := IsBSTExtension.bounded (e := e) A
  let φ : Language.set.Formula (Fin 2) :=
    (((Term.var (Sum.inr (0 : Fin 2))).bdMem (Term.var (Sum.inl 0)) ⊓
      (Term.var (Sum.inr (1 : Fin 2))).bdMem (Term.var (Sum.inr (0 : Fin 2)))).imp
      ((Term.var (Sum.inr (1 : Fin 2))).bdMem (Term.var (Sum.inl 1)))).all.all
  have hzf : φ.Realize ![B, B.sUnion] := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, Term.realize_bdMem, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, ZFSet.relMap_memSymb]
    intro x y ⟨hxB, hyx⟩
    exact ZFSet.mem_sUnion.mpr ⟨x, by simpa [Fin.snoc] using hxB, by simpa [Fin.snoc] using hyx⟩
  have hM := (e.map_formula φ ![B, B.sUnion]).mpr hzf
  simp only [φ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, Term.realize_bdMem, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← memM_iff] at hM
  refine ⟨stdSep e B.sUnion (fun x ↦ memM x A ∧ P x), fun a ↦ ?_⟩
  rw [memM_e_iff, mem_stdSep_iff]
  constructor
  · rintro ⟨-, haA, haP⟩
    exact ⟨haA, haP⟩
  · rintro ⟨haA, haP⟩
    have haU : memM (e a) (e B.sUnion) := by
      simpa [Fin.snoc] using hM A (e a) ⟨by simpa [Fin.snoc] using hAB,
        by simpa [Fin.snoc] using haA⟩
    exact ⟨(memM_e_iff e).mp haU, haA, haP⟩

/-- **Standardization (`S`) for `st`-`∈`-formulas**: specialization of `standardization` to any
`bstLanguage` formula `φ` with arbitrary internal parameters `p : Fin n → M` evaluated in
`bstStructureOfEmb e`. -/
theorem standardization_bstFormula [IsBSTExtension e] (A : M) {n : ℕ}
    (φ : bstLanguage.Formula (Fin n ⊕ Fin 1)) (p : Fin n → M) :
    ∃ S : ZFSet.{u}, ∀ a : ZFSet.{u},
      memM (e a) (e S) ↔
        memM (e a) A ∧ @Formula.Realize bstLanguage M (bstStructureOfEmb e) (Fin n ⊕ Fin 1) φ
          (Sum.elim p ![e a]) :=
  standardization e A fun x ↦
    @Formula.Realize bstLanguage M (bstStructureOfEmb e) (Fin n ⊕ Fin 1) φ (Sum.elim p ![x])

/-- **Uniqueness of Standardization**: if two standard sets have the same standard elements in `M`,
they are equal. -/
theorem stdSep_unique {S₁ S₂ : ZFSet.{u}}
    (h : ∀ a : ZFSet.{u}, memM (e a) (e S₁) ↔ memM (e a) (e S₂)) : S₁ = S₂ := by
  ext a
  simpa [memM_e_iff] using h a

/-- **Standardization of functions** (Subsection 3.2): if `P` relates each standard element of `A`
to a unique standard element of `B`, then there is a unique function `F : A → B` realizing `P` on
all standard elements of `A`. -/
theorem stdFun (A B : ZFSet.{u}) (P : M → M → Prop)
    (h : ∀ a : A, ∃! b : B, P (e a.1) (e b.1)) :
    ∃! F : A → B, ∀ a : A, P (e a.1) (e (F a).1) := by
  classical
  refine ⟨fun a ↦ (h a).choose, fun a ↦ (h a).choose_spec.1, fun G hG ↦ ?_⟩
  funext a
  exact (h a).choose_spec.2 (G a) (hG a)

/-- Extensionality inside `M`: two internal elements with the same internal members are equal. -/
theorem extM (e : ZFSet.{u} ↪ₑ[Language.set] M) {x y : M}
    (h : ∀ z : M, memM z x ↔ memM z y) : x = y := by
  let φ : Language.set.Sentence :=
    ((((Term.var (Sum.inr (2 : Fin 3))).bdMem (Term.var (Sum.inr (0 : Fin 3)))).iff
      ((Term.var (Sum.inr (2 : Fin 3))).bdMem (Term.var (Sum.inr (1 : Fin 3))))).all.imp
      ((Term.var (Sum.inr (0 : Fin 2))).bdEqual (Term.var (Sum.inr (1 : Fin 2))))).all.all
  have hzf : ZFSet.{u} ⊨ φ := by
    simp only [Sentence.Realize, Formula.Realize, φ, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_iff, Term.realize_bdMem,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a b hab
    ext z
    simpa [Fin.snoc] using hab z
  have hM : M ⊨ φ := (e.map_sentence φ).mp hzf
  simp only [Sentence.Realize, Formula.Realize, φ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, Term.realize_bdMem,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hM
  exact hM x y fun z ↦ by simpa [Fin.snoc, ← memM_iff] using h z

end BSTAxioms

/-! ### Internal Kuratowski Pairs, Standard Functions, and `evalAt` -/

section InternalFunctions

variable {M : Type w} [Language.set.Structure M]

/-- First-order predicate asserting that `u` is the unordered pair `{a, b}` in `M`. -/
def IsUpairM (u a b : M) : Prop :=
  ∀ z : M, memM z u ↔ z = a ∨ z = b

/-- First-order predicate asserting that `p` is the Kuratowski ordered pair `⟨a, b⟩` in `M`. -/
def IsPairM (p a b : M) : Prop :=
  ∃ s t : M, IsUpairM s a a ∧ IsUpairM t a b ∧ IsUpairM p s t

/-- Unordered-pair formula in `Language.set` asserting `u = {a, b}`. -/
def isUpairSetFormula {α : Type*} {n : ℕ}
    (u a b : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  (((Term.var (Sum.inr (Fin.last n))).bdMem (u.liftAt 1 n)).iff
    (((Term.var (Sum.inr (Fin.last n))).bdEqual (a.liftAt 1 n)) ⊔
      ((Term.var (Sum.inr (Fin.last n))).bdEqual (b.liftAt 1 n)))).all

lemma realize_isUpairSetFormula {α : Type*} {n : ℕ}
    (u a b : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (isUpairSetFormula u a b).Realize v xs ↔
      IsUpairM (u.realize (Sum.elim v xs)) (a.realize (Sum.elim v xs))
        (b.realize (Sum.elim v xs)) := by
  simp only [isUpairSetFormula, IsUpairM, memM, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, Term.realize_bdMem,
    BoundedFormula.realize_bdEqual, Term.realize_liftAt_one_self, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last]

/-- Kuratowski ordered-pair formula in `Language.set` asserting `p = ⟨a, b⟩`. -/
def isPairSetFormula {α : Type*} {n : ℕ}
    (p a b : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  let s : Language.set.Term (α ⊕ Fin (n + 2)) :=
    Term.var (Sum.inr (Fin.castSucc (Fin.last n)))
  let t : Language.set.Term (α ⊕ Fin (n + 2)) :=
    Term.var (Sum.inr (Fin.last (n + 1)))
  let p' := (p.liftAt 1 n).liftAt 1 (n + 1)
  let a' := (a.liftAt 1 n).liftAt 1 (n + 1)
  let b' := (b.liftAt 1 n).liftAt 1 (n + 1)
  ((isUpairSetFormula s a' a' ⊓ isUpairSetFormula t a' b') ⊓ isUpairSetFormula p' s t).ex.ex

lemma realize_isPairSetFormula {α : Type*} {n : ℕ}
    (p a b : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (isPairSetFormula p a b).Realize v xs ↔
      IsPairM (p.realize (Sum.elim v xs)) (a.realize (Sum.elim v xs))
        (b.realize (Sum.elim v xs)) := by
  simp only [isPairSetFormula, IsPairM, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isUpairSetFormula, Term.realize_liftAt_one_self, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, and_assoc]

/-- In `ZFSet.{u}`, `IsPairM p a b` holds if and only if `p = ZFSet.pair a b`. -/
@[simp]
lemma isPairM_zfSet_iff {p a b : ZFSet.{u}} : IsPairM p a b ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s = ({a} : ZFSet.{u}) := by
      ext z; simpa [IsUpairM] using hs z
    have ht_eq : t = ({a, b} : ZFSet.{u}) := by
      ext z; simpa [IsUpairM, ZFSet.mem_insert_iff] using ht z
    ext z
    rw [← memM_zfSet_iff, hp z, hs_eq, ht_eq]
    simp [ZFSet.pair, ZFSet.mem_insert_iff]
  · rintro rfl
    refine ⟨{a}, {a, b}, ?_, ?_, ?_⟩
    · intro z; simp
    · intro z; simp [ZFSet.mem_insert_iff]
    · intro z; simp [ZFSet.pair, ZFSet.mem_insert_iff]

/-- Existence and uniqueness of Kuratowski pairs inside `M`. -/
lemma existsUnique_pairM (e : ZFSet.{u} ↪ₑ[Language.set] M) (a b : M) :
    ∃! p : M, IsPairM p a b := by
  let φ : Language.set.Sentence :=
    (((isPairSetFormula (Term.var (Sum.inr (2 : Fin 3)))
        (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (1 : Fin 3)))).ex) ⊓
      ((isPairSetFormula (Term.var (Sum.inr (2 : Fin 4)))
          (Term.var (Sum.inr (0 : Fin 4))) (Term.var (Sum.inr (1 : Fin 4))) ⊓
        isPairSetFormula (Term.var (Sum.inr (3 : Fin 4)))
          (Term.var (Sum.inr (0 : Fin 4))) (Term.var (Sum.inr (1 : Fin 4)))).imp
        ((Term.var (Sum.inr (2 : Fin 4))).bdEqual
          (Term.var (Sum.inr (3 : Fin 4))))).all.all).all.all
  have hzf : ZFSet.{u} ⊨ φ := by
    simp only [Sentence.Realize, Formula.Realize, φ, BoundedFormula.realize_all,
      BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
      realize_isPairSetFormula, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      isPairM_zfSet_iff]
    intro x y
    exact ⟨⟨ZFSet.pair x y, rfl⟩, fun p₁ p₂ ⟨h₁, h₂⟩ ↦ h₁.trans h₂.symm⟩
  have hM : M ⊨ φ := (e.map_sentence φ).mp hzf
  simp only [Sentence.Realize, Formula.Realize, φ, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    realize_isPairSetFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inr] at hM
  obtain ⟨⟨p, hp⟩, huniq⟩ := hM a b
  exact ⟨p, hp, fun q hq ↦ huniq q p ⟨hq, hp⟩⟩

/-- Canonical Kuratowski pair in `M` with respect to `e : ZFSet.{u} ↪ₑ[Language.set] M`. -/
noncomputable def pairM (e : ZFSet.{u} ↪ₑ[Language.set] M) (a b : M) : M :=
  (existsUnique_pairM e a b).choose

/-- `pairM e a b` satisfies `IsPairM`. -/
lemma isPairM_pairM (e : ZFSet.{u} ↪ₑ[Language.set] M) (a b : M) :
    IsPairM (pairM e a b) a b :=
  (existsUnique_pairM e a b).choose_spec.1

/-- Uniqueness characterization of `pairM`. -/
lemma eq_pairM_of_isPairM (e : ZFSet.{u} ↪ₑ[Language.set] M) {p a b : M}
    (hp : IsPairM p a b) : p = pairM e a b :=
  (existsUnique_pairM e a b).choose_spec.2 p hp

/-- `pairM` is injective in both coordinates. -/
lemma pairM_inj (e : ZFSet.{u} ↪ₑ[Language.set] M) {a₁ b₁ a₂ b₂ : M}
    (h : pairM e a₁ b₁ = pairM e a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  let φ : Language.set.Sentence :=
    ((isPairSetFormula (Term.var (Sum.inr (4 : Fin 5)))
        (Term.var (Sum.inr (0 : Fin 5))) (Term.var (Sum.inr (1 : Fin 5))) ⊓
      isPairSetFormula (Term.var (Sum.inr (4 : Fin 5)))
        (Term.var (Sum.inr (2 : Fin 5))) (Term.var (Sum.inr (3 : Fin 5)))).imp
      ((Term.var (Sum.inr (0 : Fin 5))).bdEqual (Term.var (Sum.inr (2 : Fin 5))) ⊓
        (Term.var (Sum.inr (1 : Fin 5))).bdEqual
          (Term.var (Sum.inr (3 : Fin 5))))).all.all.all.all.all
  have hzf : ZFSet.{u} ⊨ φ := by
    simp only [Sentence.Realize, Formula.Realize, φ, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_isPairSetFormula,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, isPairM_zfSet_iff]
    intro x₁ y₁ x₂ y₂ p ⟨hp₁, hp₂⟩
    exact ZFSet.pair_inj.mp (hp₁.symm.trans hp₂)
  have hM : M ⊨ φ := (e.map_sentence φ).mp hzf
  simp only [Sentence.Realize, Formula.Realize, φ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_isPairSetFormula,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hM
  exact hM a₁ b₁ a₂ b₂ (pairM e a₁ b₁) ⟨isPairM_pairM e a₁ b₁, h ▸ isPairM_pairM e a₂ b₂⟩

/-- `e` commutes with Kuratowski pairing. -/
@[simp]
lemma e_pair (e : ZFSet.{u} ↪ₑ[Language.set] M) (a b : ZFSet.{u}) :
    e (ZFSet.pair a b) = pairM e (e a) (e b) := by
  apply eq_pairM_of_isPairM e
  let φ : Language.set.Formula (Fin 3) :=
    isPairSetFormula (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) (Term.var (Sum.inl 2))
  have hzf : φ.Realize ![ZFSet.pair a b, a, b] := by
    simp [Formula.Realize, φ, realize_isPairSetFormula]
  have hM := (e.map_formula φ ![ZFSet.pair a b, a, b]).mpr hzf
  simpa [Formula.Realize, φ, realize_isPairSetFormula] using hM

/-- Predicate asserting that `⟨a, b⟩ ∈_M f` in `M`. -/
def pairMemM (e : ZFSet.{u} ↪ₑ[Language.set] M) (a b f : M) : Prop :=
  memM (pairM e a b) f

/-- Definitional unfolding of `pairMemM`. -/
lemma pairMemM_def (e : ZFSet.{u} ↪ₑ[Language.set] M) (a b f : M) :
    pairMemM e a b f = memM (pairM e a b) f := by rfl

/-- First-order formula asserting `⟨a, b⟩ ∈ f`. -/
def pairMemSetFormula {α : Type*} {n : ℕ}
    (a b f : Language.set.Term (α ⊕ Fin n)) : Language.set.BoundedFormula α n :=
  let p : Language.set.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  (isPairSetFormula p (a.liftAt 1 n) (b.liftAt 1 n) ⊓ p.bdMem (f.liftAt 1 n)).ex

lemma realize_pairMemSetFormula (e : ZFSet.{u} ↪ₑ[Language.set] M) {α : Type*} {n : ℕ}
    (a b f : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (pairMemSetFormula a b f).Realize v xs ↔
      pairMemM e (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs))
        (f.realize (Sum.elim v xs)) := by
  simp only [pairMemSetFormula, pairMemM, memM, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_isPairSetFormula, Term.realize_bdMem,
    Term.realize_liftAt_one_self, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  constructor
  · rintro ⟨p, hp, hpf⟩
    rwa [← eq_pairM_of_isPairM e hp]
  · intro h
    exact ⟨pairM e _ _, isPairM_pairM e _ _, h⟩

lemma realize_pairMemSetFormula_zfSet {α : Type*} {n : ℕ}
    (a b f : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (pairMemSetFormula a b f).Realize v xs ↔
      ZFSet.pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) ∈
        f.realize (Sum.elim v xs) := by
  simp only [pairMemSetFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairSetFormula, Term.realize_bdMem, Term.realize_liftAt_one_self, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, isPairM_zfSet_iff, ZFSet.relMap_memSymb]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, h⟩⟩

/-- Predicate asserting that `f : M` is an internal function (a set of ordered pairs with unique
values). -/
def IsFuncM (e : ZFSet.{u} ↪ₑ[Language.set] M) (f : M) : Prop :=
  (∀ p : M, memM p f → ∃ a b : M, p = pairM e a b) ∧
    ∀ a b₁ b₂ : M, pairMemM e a b₁ f → pairMemM e a b₂ f → b₁ = b₂

/-- Domain membership predicate `x ∈ dom(f)` for an internal set `f : M`. -/
def memDomM (e : ZFSet.{u} ↪ₑ[Language.set] M) (x f : M) : Prop :=
  ∃ y : M, pairMemM e x y f

/-- Internal function application `f(x)` for `f, x : M` (takes the unique value when `f` is an
internal function and `x ∈ dom(f)`, and defaults to `e ∅` otherwise). -/
noncomputable def appM (e : ZFSet.{u} ↪ₑ[Language.set] M) (f x : M) : M := by
  classical
  exact if h : ∃ y : M, pairMemM e x y f then h.choose else e ∅

/-- If `f` is an internal function and `⟨x, y⟩ ∈_M f`, then `appM e f x = y`. -/
lemma appM_eq_of_pairMemM (e : ZFSet.{u} ↪ₑ[Language.set] M) {f x y : M}
    (hf : IsFuncM e f) (hxy : pairMemM e x y f) : appM e f x = y := by
  classical
  have hex : ∃ z : M, pairMemM e x z f := ⟨y, hxy⟩
  have happ : appM e f x = hex.choose := by simp [appM, hex]
  rw [happ]
  exact hf.2 x hex.choose y hex.choose_spec hxy

/-- If `x ∈ dom(f)`, then `⟨x, appM e f x⟩ ∈_M f`. -/
lemma pairMemM_appM (e : ZFSet.{u} ↪ₑ[Language.set] M) {f x : M}
    (hx : memDomM e x f) : pairMemM e x (appM e f x) f := by
  classical
  have hex : ∃ z : M, pairMemM e x z f := hx
  have happ : appM e f x = hex.choose := by simp [appM, hex]
  rw [happ]
  exact hex.choose_spec

/-- Canonical set-theoretic graph in `ZFSet.{u}` of a function `f : I → ZFSet.{u}` on a standard
domain `I : ZFSet.{u}`. -/
noncomputable def zfFun (I : ZFSet.{u}) (f : I → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun a : I ↦ ZFSet.pair a.1 (f a)

/-- Definitional unfolding of `zfFun`. -/
lemma zfFun_def (I : ZFSet.{u}) (f : I → ZFSet.{u}) :
    zfFun I f = ZFSet.range fun a : I ↦ ZFSet.pair a.1 (f a) := by
  rfl

/-- Membership characterization of `zfFun I f`. -/
@[simp]
lemma mem_zfFun_iff {I : ZFSet.{u}} {f : I → ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ zfFun I f ↔ ∃ a : I, ZFSet.pair a.1 (f a) = p := by
  simp [zfFun]

/-- Ordered-pair membership in `zfFun I f`. -/
lemma pair_mem_zfFun_iff {I : ZFSet.{u}} {f : I → ZFSet.{u}} {a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ zfFun I f ↔ ∃ ha : a ∈ I, f ⟨a, ha⟩ = b := by
  simp only [mem_zfFun_iff, ZFSet.pair_inj]
  exact ⟨fun ⟨⟨x, hx⟩, h1, h2⟩ ↦ ⟨h1 ▸ hx, h1 ▸ h2⟩, fun ⟨ha, hb⟩ ↦ ⟨⟨a, ha⟩, rfl, hb⟩⟩

/-- Every standard graph `e (zfFun I f)` is an internal function in `M` with domain `e I`. -/
lemma isFuncM_e_zfFun (e : ZFSet.{u} ↪ₑ[Language.set] M) (I : ZFSet.{u}) (f : I → ZFSet.{u}) :
    IsFuncM e (e (zfFun I f)) ∧
      ∀ x : M, memM x (e I) → ∃! y : M, pairMemM e x y (e (zfFun I f)) := by
  let φ₁ : Language.set.Formula (Fin 1) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      (isPairSetFormula (Term.var (Sum.inr (0 : Fin 3)))
        (Term.var (Sum.inr (1 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))).ex.ex).all
  have h₁_zf : φ₁.Realize ![zfFun I f] := by
    simp only [Formula.Realize, φ₁, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, BoundedFormula.realize_ex, realize_isPairSetFormula, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, ZFSet.relMap_memSymb, isPairM_zfSet_iff]
    intro p hp
    have hp' : p ∈ zfFun I f := by simpa [Fin.snoc] using hp
    obtain ⟨a, rfl⟩ := mem_zfFun_iff.mp hp'
    exact ⟨a.1, f a, by simp [Fin.snoc]⟩
  have h₁_M := (e.map_formula φ₁ ![zfFun I f]).mpr h₁_zf
  simp only [Formula.Realize, φ₁, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_bdMem, BoundedFormula.realize_ex, realize_isPairSetFormula, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h₁_M
  let φ₂ : Language.set.Formula (Fin 1) :=
    ((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (1 : Fin 3)))
        (Term.var (Sum.inl 0)) ⊓
      pairMemSetFormula (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))
        (Term.var (Sum.inl 0))).imp
      ((Term.var (Sum.inr (1 : Fin 3))).bdEqual
        (Term.var (Sum.inr (2 : Fin 3))))).all.all.all
  have h₂_zf : φ₂.Realize ![zfFun I f] := by
    simp only [Formula.Realize, φ₂, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, realize_pairMemSetFormula_zfSet, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    intro a b₁ b₂ h
    have h1 : ZFSet.pair a b₁ ∈ zfFun I f := by simpa [Fin.snoc] using h.1
    have h2 : ZFSet.pair a b₂ ∈ zfFun I f := by simpa [Fin.snoc] using h.2
    obtain ⟨ha, hb1⟩ := pair_mem_zfFun_iff.mp h1
    obtain ⟨_, hb2⟩ := pair_mem_zfFun_iff.mp h2
    simpa [Fin.snoc] using hb1.symm.trans hb2
  have h₂_M := (e.map_formula φ₂ ![zfFun I f]).mpr h₂_zf
  simp only [Formula.Realize, φ₂, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_pairMemSetFormula e, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h₂_M
  let φ₃ : Language.set.Formula (Fin 2) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      (pairMemSetFormula (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))
        (Term.var (Sum.inl 1))).ex).all
  have h₃_zf : φ₃.Realize ![I, zfFun I f] := by
    simp only [Formula.Realize, φ₃, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, BoundedFormula.realize_ex, realize_pairMemSetFormula_zfSet,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a ha
    have ha' : a ∈ I := by simpa [Fin.snoc] using ha
    refine ⟨f ⟨a, ha'⟩, ?_⟩
    simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := I) (f := f)).mpr ⟨ha', rfl⟩
  have h₃_M := (e.map_formula φ₃ ![I, zfFun I f]).mpr h₃_zf
  simp only [Formula.Realize, φ₃, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_bdMem, BoundedFormula.realize_ex, realize_pairMemSetFormula e, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h₃_M
  refine ⟨⟨fun p hp ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := h₁_M p (by simpa [Fin.snoc] using memM_iff.mp hp)
    exact ⟨a, b, eq_pairM_of_isPairM e (by simpa [Fin.snoc] using hab)⟩
  · have hEq := h₂_M a b₁ b₂ ⟨by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2⟩
    simpa [Fin.snoc] using hEq
  · obtain ⟨y, hy⟩ := h₃_M x (by simpa [Fin.snoc] using memM_iff.mp hx)
    have hy' : pairMemM e x y (e (zfFun I f)) := by simpa [Fin.snoc] using hy
    refine ⟨y, hy', fun z hz ↦ ?_⟩
    have hEq := h₂_M x z y ⟨by simpa [Fin.snoc] using hz, by simpa [Fin.snoc] using hy'⟩
    simpa [Fin.snoc] using hEq

/-- Evaluation `f(w)` in `M` of a standard function `f : I → ZFSet.{u}` at an internal point
`w ∈_M e I`. -/
noncomputable def evalAt (e : ZFSet.{u} ↪ₑ[Language.set] M) (I : ZFSet.{u})
    (f : I → ZFSet.{u}) (w : M) : M :=
  appM e (e (zfFun I f)) w

/-- Definitional unfolding of `evalAt`. -/
lemma evalAt_def (e : ZFSet.{u} ↪ₑ[Language.set] M) (I : ZFSet.{u})
    (f : I → ZFSet.{u}) (w : M) :
    evalAt e I f w = appM e (e (zfFun I f)) w := by
  rfl

/-- For `w ∈_M e I`, `⟨w, evalAt e I f w⟩ ∈_M e (zfFun I f)`. -/
lemma pairMemM_evalAt (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}}
    (f : I → ZFSet.{u}) {w : M} (hw : memM w (e I)) :
    pairMemM e w (evalAt e I f w) (e (zfFun I f)) := by
  obtain ⟨y, hy, _⟩ := (isFuncM_e_zfFun e I f).2 w hw
  exact pairMemM_appM e ⟨y, hy⟩

/-- Uniqueness characterization of `evalAt e I f w`. -/
lemma evalAt_eq_of_pairMemM (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}}
    {f : I → ZFSet.{u}} {w y : M} (hy : pairMemM e w y (e (zfFun I f))) :
    evalAt e I f w = y :=
  appM_eq_of_pairMemM e (isFuncM_e_zfFun e I f).1 hy

/-- Evaluating a constant standard function at any `w ∈_M e I` yields `e c`. -/
@[simp]
lemma evalAt_const (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}} (c : ZFSet.{u})
    {w : M} (hw : memM w (e I)) :
    evalAt e I (fun _ ↦ c) w = e c := by
  apply evalAt_eq_of_pairMemM e
  let φ : Language.set.Formula (Fin 3) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      (pairMemSetFormula (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inl 1))
        (Term.var (Sum.inl 2)))).all
  have hzf : φ.Realize ![I, c, zfFun I (fun _ ↦ c)] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, realize_pairMemSetFormula_zfSet, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a ha
    have ha' : a ∈ I := by simpa [Fin.snoc] using ha
    simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := I) (f := fun _ ↦ c)).mpr ⟨ha', rfl⟩
  have hM := (e.map_formula φ ![I, c, zfFun I (fun _ ↦ c)]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply] at hM
  simpa [Fin.snoc] using hM w (by simpa [Fin.snoc] using memM_iff.mp hw)

/-- Evaluating the identity function on `I` at `w ∈_M e I` returns `w`. -/
@[simp]
lemma evalAt_id (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}}
    {w : M} (hw : memM w (e I)) :
    evalAt e I (fun a : I ↦ a.1) w = w := by
  apply evalAt_eq_of_pairMemM e
  let φ : Language.set.Formula (Fin 2) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      (pairMemSetFormula (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1)))
        (Term.var (Sum.inl 1)))).all
  have hzf : φ.Realize ![I, zfFun I (fun a : I ↦ a.1)] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, realize_pairMemSetFormula_zfSet, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a ha
    have ha' : a ∈ I := by simpa [Fin.snoc] using ha
    simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := I) (f := fun x : I ↦ x.1)).mpr ⟨ha', rfl⟩
  have hM := (e.map_formula φ ![I, zfFun I (fun a : I ↦ a.1)]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply] at hM
  simpa [Fin.snoc] using hM w (by simpa [Fin.snoc] using memM_iff.mp hw)

/-- Evaluating a standard function at a standard point `e a` returns `e (f ⟨a, ha⟩)`. -/
@[simp]
lemma evalAt_std (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}}
    (f : I → ZFSet.{u}) {a : ZFSet.{u}} (ha : a ∈ I) :
    evalAt e I f (e a) = e (f ⟨a, ha⟩) := by
  apply evalAt_eq_of_pairMemM e
  rw [pairMemM, ← e_pair, memM_e_iff, pair_mem_zfFun_iff]
  exact ⟨ha, rfl⟩

/-- Equality criterion for `evalAt` (Transfer): `f(w) = g(w)` iff `w` lies in the standard
equalizer `{a ∈ I | f a = g a}`. -/
theorem evalAt_eq_iff (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}}
    (f g : I → ZFSet.{u}) {w : M} (hw : memM w (e I)) :
    evalAt e I f w = evalAt e I g w ↔
      memM w (e (I.sep fun a ↦ ∃ ha : a ∈ I, f ⟨a, ha⟩ = g ⟨a, ha⟩)) := by
  let S : ZFSet.{u} := I.sep fun a ↦ ∃ ha : a ∈ I, f ⟨a, ha⟩ = g ⟨a, ha⟩
  let φ : Language.set.Formula (Fin 4) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      (((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))
            (Term.var (Sum.inl 1)) ⊓
          pairMemSetFormula (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))
            (Term.var (Sum.inl 2))).ex).iff
        ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 3))))).all
  have hzf : φ.Realize ![I, zfFun I f, zfFun I g, S] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      Term.realize_bdMem, realize_pairMemSetFormula_zfSet, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a ha
    have ha' : a ∈ I := by simpa [Fin.snoc] using ha
    constructor
    · rintro ⟨y, hy1, hy2⟩
      have h1 : ZFSet.pair a y ∈ zfFun I f := by simpa [Fin.snoc] using hy1
      have h2 : ZFSet.pair a y ∈ zfFun I g := by simpa [Fin.snoc] using hy2
      obtain ⟨_, hf⟩ := pair_mem_zfFun_iff.mp h1
      obtain ⟨_, hg⟩ := pair_mem_zfFun_iff.mp h2
      have hmemS : a ∈ S := ZFSet.mem_sep.mpr ⟨ha', ha', hf.trans hg.symm⟩
      simpa [Fin.snoc] using hmemS
    · intro hmem
      have hmemS : a ∈ S := by simpa [Fin.snoc] using hmem
      obtain ⟨_, _, hfg⟩ := ZFSet.mem_sep.mp hmemS
      refine ⟨f ⟨a, ha'⟩, ?_, ?_⟩
      · simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := I) (f := f)).mpr ⟨ha', rfl⟩
      · simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := I) (f := g)).mpr ⟨ha', hfg.symm⟩
  have hM := (e.map_formula φ ![I, zfFun I f, zfFun I g, S]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply] at hM
  have hiff : (∃ y : M, pairMemM e w y (e (zfFun I f)) ∧ pairMemM e w y (e (zfFun I g))) ↔
      memM w (e S) := by
    simpa [Fin.snoc, memM_iff] using hM w (by simpa [Fin.snoc] using memM_iff.mp hw)
  rw [← hiff]
  constructor
  · intro hfg
    exact ⟨evalAt e I f w, pairMemM_evalAt e f hw, hfg ▸ pairMemM_evalAt e g hw⟩
  · rintro ⟨y, hyf, hyg⟩
    rw [evalAt_eq_of_pairMemM e hyf, evalAt_eq_of_pairMemM e hyg]

/-- Membership criterion for `evalAt` (Transfer): `f(w) ∈_M g(w)` iff `w` lies in the standard set
`{a ∈ I | f a ∈ g a}`. -/
theorem evalAt_mem_iff (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}}
    (f g : I → ZFSet.{u}) {w : M} (hw : memM w (e I)) :
    memM (evalAt e I f w) (evalAt e I g w) ↔
      memM w (e (I.sep fun a ↦ ∃ ha : a ∈ I, f ⟨a, ha⟩ ∈ g ⟨a, ha⟩)) := by
  let S : ZFSet.{u} := I.sep fun a ↦ ∃ ha : a ∈ I, f ⟨a, ha⟩ ∈ g ⟨a, ha⟩
  let φ : Language.set.Formula (Fin 4) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      ((((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (1 : Fin 3)))
              (Term.var (Sum.inl 1)) ⊓
            pairMemSetFormula (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))
              (Term.var (Sum.inl 2))) ⊓
          ((Term.var (Sum.inr (1 : Fin 3))).bdMem
            (Term.var (Sum.inr (2 : Fin 3))))).ex.ex).iff
        ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 3))))).all
  have hzf : φ.Realize ![I, zfFun I f, zfFun I g, S] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      Term.realize_bdMem, realize_pairMemSetFormula_zfSet, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a ha
    have ha' : a ∈ I := by simpa [Fin.snoc] using ha
    constructor
    · rintro ⟨y, z, ⟨hy1, hz2⟩, hyz⟩
      have h1 : ZFSet.pair a y ∈ zfFun I f := by simpa [Fin.snoc] using hy1
      have h2 : ZFSet.pair a z ∈ zfFun I g := by simpa [Fin.snoc] using hz2
      have h3 : y ∈ z := by simpa [Fin.snoc] using hyz
      obtain ⟨_, hf⟩ := pair_mem_zfFun_iff.mp h1
      obtain ⟨_, hg⟩ := pair_mem_zfFun_iff.mp h2
      have hmemS : a ∈ S := ZFSet.mem_sep.mpr ⟨ha', ha', hf ▸ hg ▸ h3⟩
      simpa [Fin.snoc] using hmemS
    · intro hmem
      have hmemS : a ∈ S := by simpa [Fin.snoc] using hmem
      obtain ⟨_, _, hyz⟩ := ZFSet.mem_sep.mp hmemS
      refine ⟨f ⟨a, ha'⟩, g ⟨a, ha'⟩, ⟨?_, ?_⟩, ?_⟩
      · simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := I) (f := f)).mpr ⟨ha', rfl⟩
      · simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := I) (f := g)).mpr ⟨ha', rfl⟩
      · simpa [Fin.snoc] using hyz
  have hM := (e.map_formula φ ![I, zfFun I f, zfFun I g, S]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply] at hM
  have hiff : (∃ y z : M, (pairMemM e w y (e (zfFun I f)) ∧ pairMemM e w z (e (zfFun I g))) ∧
      memM y z) ↔ memM w (e S) := by
    simpa [Fin.snoc, memM_iff] using hM w (by simpa [Fin.snoc] using memM_iff.mp hw)
  rw [← hiff]
  constructor
  · intro hfg
    exact ⟨evalAt e I f w, evalAt e I g w,
      ⟨pairMemM_evalAt e f hw, pairMemM_evalAt e g hw⟩, hfg⟩
  · rintro ⟨y, z, ⟨hyf, hzg⟩, hyz⟩
    rw [evalAt_eq_of_pairMemM e hyf, evalAt_eq_of_pairMemM e hzg]
    exact hyz

/-- Membership of `evalAt e I f w` in a standard set `e A` reduces to `w` lying in the preimage
`{a ∈ I | f a ∈ A}`. -/
theorem evalAt_mem_std_iff (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}}
    (f : I → ZFSet.{u}) (A : ZFSet.{u}) {w : M} (hw : memM w (e I)) :
    memM (evalAt e I f w) (e A) ↔
      memM w (e (I.sep fun a ↦ ∃ ha : a ∈ I, f ⟨a, ha⟩ ∈ A)) := by
  have h := evalAt_mem_iff e f (fun _ ↦ A) hw
  simpa [evalAt_const e A hw] using h

/-- Composition law for `evalAt`: if `g : J → I` and `f : I → ZFSet.{u}`, then
`(f ∘ g)(z) = f(g(z))` for every `z ∈_M e J`. -/
theorem evalAt_comp (e : ZFSet.{u} ↪ₑ[Language.set] M) {I J : ZFSet.{u}}
    (g : J → I) (f : I → ZFSet.{u}) {z : M} (hz : memM z (e J)) :
    evalAt e J (fun j ↦ f (g j)) z = evalAt e I f (evalAt e J (fun j ↦ (g j).1) z) := by
  have hgz : memM (evalAt e J (fun j ↦ (g j).1) z) (e I) := by
    rw [evalAt_mem_std_iff e _ I hz]
    have heq : (J.sep fun a ↦ ∃ ha : a ∈ J, (g ⟨a, ha⟩).1 ∈ I) = J := by
      ext a
      simp only [ZFSet.mem_sep, and_iff_left_iff_imp]
      exact fun ha ↦ ⟨ha, (g ⟨a, ha⟩).2⟩
    rwa [heq]
  let φ : Language.set.Formula (Fin 4) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      (((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (1 : Fin 3)))
            (Term.var (Sum.inl 1)) ⊓
          pairMemSetFormula (Term.var (Sum.inr (1 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))
            (Term.var (Sum.inl 2))).imp
        (pairMemSetFormula (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr (2 : Fin 3)))
          (Term.var (Sum.inl 3)))).all.all)).all
  have hzf : φ.Realize
      ![J, zfFun J (fun j ↦ (g j).1), zfFun I f, zfFun J (fun j ↦ f (g j))] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, Term.realize_bdMem, realize_pairMemSetFormula_zfSet,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a ha y u h
    have ha' : a ∈ J := by simpa [Fin.snoc] using ha
    have h1 : ZFSet.pair a y ∈ zfFun J (fun j ↦ (g j).1) := by simpa [Fin.snoc] using h.1
    have h2 : ZFSet.pair y u ∈ zfFun I f := by simpa [Fin.snoc] using h.2
    obtain ⟨_, hy⟩ := pair_mem_zfFun_iff.mp h1
    obtain ⟨hyI, hu⟩ := pair_mem_zfFun_iff.mp h2
    have hgu : f (g ⟨a, ha'⟩) = u := by
      have : (⟨y, hyI⟩ : I) = g ⟨a, ha'⟩ := Subtype.ext hy.symm
      rw [← this, hu]
    simpa [Fin.snoc] using (pair_mem_zfFun_iff (I := J) (f := fun j ↦ f (g j))).mpr ⟨ha', hgu⟩
  have hM :=
    (e.map_formula φ ![J, zfFun J (fun j ↦ (g j).1), zfFun I f, zfFun J (fun j ↦ f (g j))]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hM
  have hp := hM z (by simpa [Fin.snoc] using memM_iff.mp hz) (evalAt e J (fun j ↦ (g j).1) z)
    (evalAt e I f (evalAt e J (fun j ↦ (g j).1) z))
    ⟨by simpa [Fin.snoc] using pairMemM_evalAt e (fun j ↦ (g j).1) hz,
      by simpa [Fin.snoc] using pairMemM_evalAt e f hgz⟩
  exact evalAt_eq_of_pairMemM e (by simpa [Fin.snoc] using hp)

end InternalFunctions

/-! ### Example 2.1 (`classuse`): Monad Characterization of Continuity -/

section MonadContinuity

variable {I : Type*} {X : Type*} [MetricSpace X]

/-- **Example 2.1 (`classuse`)**: In a standard metric space `(X, d)`, the external monad
inclusion `f[M(a)] ⊆ M(f(a))` is equivalent to the pointwise infinitesimal implication
`∀ x, d(x, a) ≃ 0 → d(f(x), f(a)) ≃ 0`. -/
theorem monad_continuity_iff (U : Ultrafilter I) (f : X → X) (a : X) :
    (Filter.Germ.map f) '' U.monadSet a ⊆ U.monadSet (f a) ↔
      ∀ x : Filter.Germ (U : Filter I) X,
        U.InfinitesimallyClose (Filter.Germ.map₂ dist x (a : Filter.Germ (U : Filter I) X)) 0 →
        U.InfinitesimallyClose
          (Filter.Germ.map₂ dist (x.map f) (f a : Filter.Germ (U : Filter I) X)) 0 := by
  have hmem : ∀ (c : X) (y : Filter.Germ (U : Filter I) X),
      y ∈ U.monadSet c ↔
        U.InfinitesimallyClose (Filter.Germ.map₂ dist y (c : Filter.Germ (U : Filter I) X)) 0 := by
    intro c y
    refine Filter.Germ.inductionOn y fun g ↦ ?_
    have h1 : (g : Filter.Germ (U : Filter I) X) ∈ U.monadSet c ↔
        Filter.Tendsto g (U : Filter I) (nhds c) := by
      rw [← PaperLib.Ultrafilter.infinitesimallyClose_coe_const_iff_tendsto]
      exact (Ultrafilter.infinitesimallyClose_const_iff_mem_monadSet U).symm
    rw [h1]
    have h2 : Filter.Germ.map₂ dist (g : Filter.Germ (U : Filter I) X)
        (c : Filter.Germ (U : Filter I) X) =
        ((fun i ↦ dist (g i) c) : Filter.Germ (U : Filter I) ℝ) := rfl
    have h0 : (0 : Filter.Germ (U : Filter I) ℝ) = ((0 : ℝ) : Filter.Germ (U : Filter I) ℝ) := rfl
    rw [h2, h0, PaperLib.Ultrafilter.infinitesimallyClose_coe_const_iff_tendsto U
      (fun i ↦ dist (g i) c) 0]
    exact tendsto_iff_dist_tendsto_zero
  constructor
  · intro h x hx
    exact (hmem (f a) (x.map f)).mp (h ⟨x, (hmem a x).mpr hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    exact (hmem (f a) (x.map f)).mpr (h x ((hmem a x).mp hx))

end MonadContinuity

section MonadContinuityBST

variable {M : Type w} [Language.set.Structure M]

/-- Standard `(1 / n)`-entourage relation `{(x, y) ∈ A × A | dist x y < 1 / n}` in `ZFSet.{u}`
for a standard metric space `(A : ZFSet.{u})`. -/
noncomputable def metricEntourageZF (A : ZFSet.{u}) [MetricSpace A] (n : ℕ) : ZFSet.{u} :=
  (ZFSet.prod A A).sep fun p ↦
    ∃ x y : A, p = ZFSet.pair x.1 y.1 ∧ dist x y < 1 / (n : ℝ)

@[simp]
lemma pair_mem_metricEntourageZF_iff {A : ZFSet.{u}} [MetricSpace A] {n : ℕ} {x y : A} :
    ZFSet.pair x.1 y.1 ∈ metricEntourageZF A n ↔ dist x y < 1 / (n : ℝ) := by
  simp only [metricEntourageZF, ZFSet.mem_sep, ZFSet.pair_mem_prod, x.2, y.2, and_self,
    true_and]
  constructor
  · rintro ⟨x', y', hpair, hdist⟩
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.mp hpair
    have hx' : x' = x := Subtype.ext hx.symm
    have hy' : y' = y := Subtype.ext hy.symm
    simpa [hx', hy'] using hdist
  · intro hdist
    exact ⟨x, y, rfl, hdist⟩

/-- Internal infinitesimal-closeness predicate `d(x, y) ≃ 0` in a standard metric space
`(A : ZFSet.{u})` inside a `BST` extension `e : ZFSet.{u} ↪ₑ[Language.set] M`. -/
def infCloseBST (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u}) [MetricSpace A]
    (x y : M) : Prop :=
  memM x (e A) ∧ memM y (e A) ∧
    ∀ n : ℕ, 0 < n → pairMemM e x y (e (metricEntourageZF A n))

/-- Logical equivalence unfolding `infCloseBST`. -/
theorem infCloseBST_iff (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u}) [MetricSpace A]
    (x y : M) :
    infCloseBST e A x y ↔
      memM x (e A) ∧ memM y (e A) ∧
        ∀ n : ℕ, 0 < n → pairMemM e x y (e (metricEntourageZF A n)) := by
  rfl

/-- External monad $\mathbb{M}(a) = \{x \in A \mid d(x, a) \simeq 0\}$ of a standard point
`a : A` inside `e : ZFSet.{u} ↪ₑ[Language.set] M`. -/
def monadBST (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u}) [MetricSpace A]
    (a : A) : Set M :=
  { x : M | infCloseBST e A x (e a.1) }

/-- Internal application of a standard function `f : A → A` to an internal point `x : M`. -/
noncomputable def internalApp (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u})
    (f : A → A) (x : M) : M :=
  appM e (e (zfFun A (fun a ↦ (f a).1))) x

/-- Definitional unfolding of `internalApp`. -/
theorem internalApp_def (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u})
    (f : A → A) (x : M) :
    internalApp e A f x = appM e (e (zfFun A (fun a ↦ (f a).1))) x := by
  rfl

/-- Applying `internalApp e A f` to a standard point `e a.1` returns `e (f a).1`. -/
@[simp]
theorem internalApp_std (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u})
    (f : A → A) (a : A) :
    internalApp e A f (e a.1) = e (f a).1 := by
  rw [internalApp_def, ← evalAt_def, evalAt_std]

@[simp]
lemma mem_monadBST_iff (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u}) [MetricSpace A]
    (a : A) (x : M) :
    x ∈ monadBST e A a ↔ infCloseBST e A x (e a.1) := by
  rfl

/-- **Example 2.1 (`classuse`, `BST` formulation)**: For a standard metric space `A : ZFSet.{u}`,
standard `f : A → A`, and standard `a : A` in a `BST` extension `e`, the external monad
inclusion `f[M(a)] ⊆ M(f(a))` is equivalent to `∀ x, d(x, a) ≃ 0 → d(f(x), f(a)) ≃ 0`. -/
theorem monad_continuity_bst_iff (e : ZFSet.{u} ↪ₑ[Language.set] M)
    (A : ZFSet.{u}) [MetricSpace A] (f : A → A) (a : A) :
    (internalApp e A f) '' monadBST e A a ⊆ monadBST e A (f a) ↔
      ∀ x : M, infCloseBST e A x (e a.1) →
        infCloseBST e A (internalApp e A f x) (e (f a).1) := by
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

private lemma memM_internalApp (e : ZFSet.{u} ↪ₑ[Language.set] M) (A : ZFSet.{u})
    (f : A → A) {x : M} (hx : memM x (e A)) :
    memM (internalApp e A f x) (e A) := by
  let graph : ZFSet.{u} := zfFun A (fun a ↦ (f a).1)
  let φ : Language.set.Formula (Fin 2) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      ((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))
          (Term.var (Sum.inl 1))).imp
        ((Term.var (Sum.inr (1 : Fin 2))).bdMem (Term.var (Sum.inl 0)))).all).all
  have hzf : φ.Realize ![A, graph] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, realize_pairMemSetFormula_zfSet, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFSet.relMap_memSymb]
    intro u hu y hy
    have huA : u ∈ A := by simpa [Fin.snoc] using hu
    have hy' : ZFSet.pair u y ∈ graph := by simpa [Fin.snoc] using hy
    obtain ⟨_, hfu⟩ := pair_mem_zfFun_iff.mp hy'
    simp [Fin.snoc, ← hfu]
  have hM := (e.map_formula φ ![A, graph]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply] at hM
  have hpair : pairMemM e x (internalApp e A f x) (e graph) :=
    pairMemM_appM e ((isFuncM_e_zfFun e A (fun a ↦ (f a).1)).2 x hx).exists
  have hres := hM x (by simpa [Fin.snoc] using memM_iff.mp hx) (internalApp e A f x)
    (by simpa [Fin.snoc] using hpair)
  simpa [Fin.snoc, memM_iff] using hres

private lemma infCloseBST_continuousAt_aux (e : ZFSet.{u} ↪ₑ[Language.set] M)
    (A : ZFSet.{u}) [MetricSpace A] (f : A → A) (a : A) {m n : ℕ}
    (hcont : ∀ b : A, dist b a < 1 / (m : ℝ) → dist (f b) (f a) < 1 / (n : ℝ))
    {x : M} (hxA : memM x (e A)) (hxm : pairMemM e x (e a.1) (e (metricEntourageZF A m))) :
    pairMemM e (internalApp e A f x) (e (f a).1) (e (metricEntourageZF A n)) := by
  let graph : ZFSet.{u} := zfFun A (fun c ↦ (f c).1)
  let Em : ZFSet.{u} := metricEntourageZF A m
  let En : ZFSet.{u} := metricEntourageZF A n
  let φ : Language.set.Formula (Fin 6) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      ((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inl 1))
          (Term.var (Sum.inl 2))).imp
        ((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))
            (Term.var (Sum.inl 3))).imp
          (pairMemSetFormula (Term.var (Sum.inr (1 : Fin 2))) (Term.var (Sum.inl 4))
            (Term.var (Sum.inl 5)))).all)).all
  have hzf : φ.Realize ![A, a.1, Em, graph, (f a).1, En] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Term.realize_bdMem, realize_pairMemSetFormula_zfSet, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFSet.relMap_memSymb]
    intro u hu hum y hy
    have huA : u ∈ A := by simpa [Fin.snoc] using hu
    have hum' : ZFSet.pair u a.1 ∈ Em := by simpa [Fin.snoc] using hum
    have hy' : ZFSet.pair u y ∈ graph := by simpa [Fin.snoc] using hy
    obtain ⟨_, hfu⟩ := pair_mem_zfFun_iff.mp hy'
    have hd_m : dist (⟨u, huA⟩ : A) a < 1 / (m : ℝ) :=
      pair_mem_metricEntourageZF_iff.mp hum'
    have hd_n : dist (f ⟨u, huA⟩) (f a) < 1 / (n : ℝ) := hcont ⟨u, huA⟩ hd_m
    simpa [Fin.snoc, En, ← hfu] using pair_mem_metricEntourageZF_iff.mpr hd_n
  have hM := (e.map_formula φ ![A, a.1, Em, graph, (f a).1, En]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply] at hM
  have hpair : pairMemM e x (internalApp e A f x) (e graph) :=
    pairMemM_appM e ((isFuncM_e_zfFun e A (fun c ↦ (f c).1)).2 x hxA).exists
  have hres := hM x (by simpa [Fin.snoc] using memM_iff.mp hxA)
    (by simpa [Fin.snoc] using hxm) (internalApp e A f x) (by simpa [Fin.snoc] using hpair)
  simpa [Fin.snoc] using hres

private lemma mem_omega_iff_nat {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, x = (n : Ordinal.{u}).toZFSet := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, rfl⟩

private noncomputable def omegaToNat (m : ↥ZFSet.omega.{u}) : ℕ :=
  Classical.choose (p := fun n : ℕ ↦ m.1 = (n : Ordinal.{u}).toZFSet) (mem_omega_iff_nat.mp m.2)

private lemma omegaToNat_spec (m : ↥ZFSet.omega.{u}) :
    m.1 = (omegaToNat m : Ordinal.{u}).toZFSet :=
  Classical.choose_spec (p := fun n : ℕ ↦ m.1 = (n : Ordinal.{u}).toZFSet)
    (mem_omega_iff_nat.mp m.2)

/-- **Example 2.1 (`classuse`, equivalence with standard continuity)**: In any `BST` extension
`e : ZFSet.{u} ↪ₑ[Language.set] M`, a standard function `f : A → A` on a standard metric space
`A : ZFSet.{u}` is continuous at `a : A` if and only if `f[M(a)] ⊆ M(f(a))` inside `M`. -/
theorem continuousAt_iff_monad_continuity_bst (e : ZFSet.{u} ↪ₑ[Language.set] M)
    [IsBSTExtension e] (A : ZFSet.{u}) [MetricSpace A] (f : A → A) (a : A) :
    ContinuousAt f a ↔
      (internalApp e A f) '' monadBST e A a ⊆ monadBST e A (f a) := by
  rw [monad_continuity_bst_iff]
  constructor
  · intro hcont x ⟨hxA, _, hxm⟩
    refine ⟨memM_internalApp e A f hxA, by simp [(f a).2], fun n hn ↦ ?_⟩
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδpos, hδ⟩ := hcont (1 / (n : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hn))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
    have hm' : 1 / ((m + 1 : ℕ) : ℝ) < δ := by
      simpa [Nat.cast_add, Nat.cast_one] using hm
    exact infCloseBST_continuousAt_aux e A f a
      (fun b hb ↦ hδ (hb.trans hm')) hxA (hxm (m + 1) (Nat.succ_pos m))
  · intro hmon
    rw [Metric.continuousAt_iff]
    by_contra! hnot
    obtain ⟨ε, hεpos, hno⟩ := hnot
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hεpos
    let entRel : ZFSet.{u} :=
      (ZFSet.prod ZFSet.omega.{u} A).sep fun p ↦
        ∃ (k : ℕ) (b : A), p = ZFSet.pair (k : Ordinal.{u}).toZFSet b.1 ∧
          dist b a < 1 / ((k : ℝ) + 1)
    let badSet : ZFSet.{u} :=
      A.sep fun b ↦ ∃ hb : b ∈ A, 1 / ((n : ℝ) + 1) ≤ dist (f ⟨b, hb⟩) (f a)
    have hpair_entRel : ∀ (k : ℕ) (b : A),
        ZFSet.pair (k : Ordinal.{u}).toZFSet b.1 ∈ entRel ↔
          dist b a < 1 / ((k : ℝ) + 1) := by
      intro k b
      have hk_mem : (k : Ordinal.{u}).toZFSet ∈ ZFSet.omega.{u} :=
        mem_omega_iff_nat.mpr ⟨k, rfl⟩
      simp only [entRel, ZFSet.mem_sep, ZFSet.pair_mem_prod, hk_mem, b.2, and_self, true_and]
      constructor
      · rintro ⟨k', b', hpair, hdist⟩
        obtain ⟨hk', hb'⟩ := ZFSet.pair_inj.mp hpair
        have hk_eq : k' = k :=
          Nat.cast_injective (Ordinal.toZFSet_injective (by simpa using hk'.symm))
        have hb_eq : b' = b := Subtype.ext hb'.symm
        simpa [hk_eq, hb_eq] using hdist
      · intro hdist
        exact ⟨k, b, rfl, hdist⟩
    let φ : Language.set.Formula (Fin 2 ⊕ Fin 2) :=
      (Term.var (Sum.inl (Sum.inr 1))).bdMem (Term.var (Sum.inl (Sum.inl 0))) ⊓
        pairMemSetFormula (Term.var (Sum.inl (Sum.inr 0)))
          (Term.var (Sum.inl (Sum.inr 1))) (Term.var (Sum.inl (Sum.inl 1)))
    have hfin : ∀ s : Finset ZFSet.omega.{u},
        ∃ y : M, ∀ m ∈ s, φ.Realize (Sum.elim ![e badSet, e entRel] ![e m.1, y]) := by
      intro s
      let K : ℕ := s.sup omegaToNat
      obtain ⟨b, hb1, hb2⟩ := hno (1 / ((K : ℝ) + 1)) (one_div_pos.mpr (by positivity))
      refine ⟨e b.1, fun m hm ↦ ?_⟩
      have hm_nat : m.1 = (omegaToNat m : Ordinal.{u}).toZFSet := omegaToNat_spec m
      have hkm : omegaToNat m ≤ K := Finset.le_sup (f := omegaToNat) hm
      have hdiv : 1 / ((K : ℝ) + 1) ≤ 1 / ((omegaToNat m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkm)
      have hb_bad : b.1 ∈ badSet :=
        ZFSet.mem_sep.mpr ⟨b.2, b.2, (hn.le.trans hb2)⟩
      have hb_ent : ZFSet.pair m.1 b.1 ∈ entRel := by
        rw [hm_nat]
        exact (hpair_entRel _ b).mpr (hb1.trans_le hdiv)
      simp only [Formula.Realize, φ, BoundedFormula.realize_inf, Term.realize_bdMem,
        realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_⟩
      · simpa [memM_iff] using (memM_e_iff e).mpr hb_bad
      · rw [pairMemM, ← e_pair, memM_e_iff]
        exact hb_ent
    obtain ⟨x, hx⟩ := (IsBSTExtension.bounded_idealization φ ![e badSet, e entRel]
      ZFSet.omega.{u}).mp hfin
    have hx_bad : memM x (e badSet) := by
      have h0 := hx ⟨∅, mem_omega_iff_nat.mpr ⟨0, by simp⟩⟩
      simp only [Formula.Realize, φ, BoundedFormula.realize_inf, Term.realize_bdMem,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0
      exact memM_iff.mpr h0.1
    have hxA : memM x (e A) := by
      let ψ : Language.set.Formula (Fin 2) :=
        ((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl 0)) |>.imp
          ((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl 1)))).all
      have hzf : ψ.Realize ![badSet, A] := by
        simp only [Formula.Realize, ψ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          Term.realize_bdMem, Term.realize_var, Sum.elim_inl, Sum.elim_inr, ZFSet.relMap_memSymb]
        intro u hu
        have hu' : u ∈ badSet := by simpa [Fin.snoc] using hu
        simpa [Fin.snoc] using (ZFSet.mem_sep.mp hu').1
      have hM := (e.map_formula ψ ![badSet, A]).mpr hzf
      simp only [Formula.Realize, ψ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        Term.realize_bdMem, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply] at hM
      simpa [Fin.snoc, memM_iff] using hM x (by simpa [Fin.snoc] using memM_iff.mp hx_bad)
    have hx_monad : infCloseBST e A x (e a.1) := by
      refine ⟨hxA, (memM_e_iff e).mpr a.2, fun k hk ↦ ?_⟩
      let km : ZFSet.omega.{u} :=
        ⟨((k - 1 : ℕ) : Ordinal.{u}).toZFSet, mem_omega_iff_nat.mpr ⟨k - 1, rfl⟩⟩
      have hkm_ent : pairMemM e (e km.1) x (e entRel) := by
        have hk0 := hx km
        simp only [Formula.Realize, φ, BoundedFormula.realize_inf, realize_pairMemSetFormula e,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hk0
        exact hk0.2
      let ψ : Language.set.Formula (Fin 5) :=
        ((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl 0)) |>.imp
          ((pairMemSetFormula (Term.var (Sum.inl 1)) (Term.var (Sum.inr 0))
              (Term.var (Sum.inl 2))).imp
            (pairMemSetFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inl 3))
              (Term.var (Sum.inl 4))))).all
      have hzf : ψ.Realize ![A, km.1, entRel, a.1, metricEntourageZF A k] := by
        simp only [Formula.Realize, ψ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          Term.realize_bdMem, realize_pairMemSetFormula_zfSet, Term.realize_var, Sum.elim_inl,
          Sum.elim_inr, ZFSet.relMap_memSymb]
        intro u hu hpair
        have huA : u ∈ A := by simpa [Fin.snoc] using hu
        have hp' : ZFSet.pair km.1 u ∈ entRel := by simpa [Fin.snoc] using hpair
        have hd : dist (⟨u, huA⟩ : A) a < 1 / (((k - 1 : ℕ) : ℝ) + 1) :=
          (hpair_entRel (k - 1) ⟨u, huA⟩).mp hp'
        have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : k - 1 + 1 = k := Nat.sub_add_cancel hk
          exact_mod_cast this
        rw [hk_cast] at hd
        simpa [Fin.snoc] using pair_mem_metricEntourageZF_iff.mpr hd
      have hM := (e.map_formula ψ ![A, km.1, entRel, a.1, metricEntourageZF A k]).mpr hzf
      simp only [Formula.Realize, ψ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        Term.realize_bdMem, realize_pairMemSetFormula e, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply] at hM
      simpa [Fin.snoc] using
        hM x (by simpa [Fin.snoc] using memM_iff.mp hxA) (by simpa [Fin.snoc] using hkm_ent)
    have hfa := (hmon x hx_monad).2.2 (n + 1) (Nat.succ_pos n)
    let graph : ZFSet.{u} := zfFun A (fun c ↦ (f c).1)
    let ψ : Language.set.Formula (Fin 4) :=
      ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
        ((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2)))
            (Term.var (Sum.inl 1))).imp
          (pairMemSetFormula (Term.var (Sum.inr (1 : Fin 2))) (Term.var (Sum.inl 2))
            (Term.var (Sum.inl 3))).not).all).all
    have hzf : ψ.Realize ![badSet, graph, (f a).1, metricEntourageZF A (n + 1)] := by
      simp only [Formula.Realize, ψ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_not, Term.realize_bdMem, realize_pairMemSetFormula_zfSet,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, ZFSet.relMap_memSymb]
      intro u hu y hy hmem
      have hu' : u ∈ badSet := by simpa [Fin.snoc] using hu
      obtain ⟨huA, huA', hbad_le⟩ := ZFSet.mem_sep.mp hu'
      have hy' : ZFSet.pair u y ∈ zfFun A (fun c ↦ (f c).1) := by
        simpa [Fin.snoc, graph] using hy
      obtain ⟨huA'', hfy⟩ := pair_mem_zfFun_iff.mp hy'
      have hmem' : ZFSet.pair (f ⟨u, huA''⟩).1 (f a).1 ∈ metricEntourageZF A (n + 1) := by
        simpa [Fin.snoc, ← hfy] using hmem
      have hlt : dist (f ⟨u, huA''⟩) (f a) < 1 / ((n + 1 : ℕ) : ℝ) :=
        pair_mem_metricEntourageZF_iff.mp hmem'
      have hlt' : dist (f ⟨u, huA'⟩) (f a) < 1 / ((n : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hlt
      linarith
    have hM := (e.map_formula ψ ![badSet, graph, (f a).1, metricEntourageZF A (n + 1)]).mpr hzf
    simp only [Formula.Realize, ψ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, Term.realize_bdMem, realize_pairMemSetFormula e,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hM
    have hpair : pairMemM e x (internalApp e A f x) (e graph) :=
      pairMemM_appM e ((isFuncM_e_zfFun e A (fun c ↦ (f c).1)).2 x hxA).exists
    exact hM x (by simpa [Fin.snoc] using memM_iff.mp hx_bad) (internalApp e A f x)
      (by simpa [Fin.snoc] using hpair) (by simpa [Fin.snoc] using hfa)

end MonadContinuityBST

end Papers.arxiv_2301_00367
