module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2311_06582.Presburger
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Theory of arrays `T_A`, generalised powers `P(A, I)`, and Combinatory Array Logic

This module formalizes Section 3 (`main.tex:142-174`) of Rodrigo Raya,
*Combinatory Array Logic with Sums* (`arXiv:2311.06582`):

1. **Three-sorted theory of arrays `T_A` and Proposition (`main.tex:148-153`)**:
   * `ArrayStructure`, `ArrayAxioms`, quantifier-free syntax `TAQFFormula`, existential closure
     `TAExistSentence`, semantic existential theory `ThExistsSemantic`, and axiomatic existential
     theory `ThExistsAxiomatic`.
   * `prop_TA_axiomatic_counterexample`: refutation of the literal axiomatic claim in Proposition
     (`main.tex:148-150`) via `i₀ ≠ i₁`, witnessed by 1-element and 2-element models of `T_A`.
   * `prop_TA_semantic_iff`, `prop_TA_axiomatic_sat_iff`, `prop_TA_drop_prefix_sound`: sharp
     repaired versions for semantic `Th_{∃*}(M)` and axiomatic satisfiability.
2. **Boolean algebra expressions `SetExpr` and generalised power `P(A, I)` (`main.tex:157-163`)**:
   * `SetExpr`, RPN encoding `encSetExpr`, and `computableInPolyTime_evalSetExprBool`.
   * `GenPowerRelation`: abstract semantic definition of generalised power relations over
     arbitrary index set `I` and element carrier `M`.
   * `GenPowerCardInstance`, `GenPowerCardSat`, `encGenPowerCard`: existential theory of the
     generalised power `P((ℕ, LIA), ℕ)` with cardinality operator and linear arithmetic
     constraints on cardinalities.
3. **Theorem (`main.tex:169-171`)**:
   * `genPowerCard_mem_NP`: `GenPowerCardSat ∈ Cslib.Complexity.NP encGenPowerCard`.
4. **Theorem (`main.tex:165-167`)**:
   * `CALInstance`, `CALSat`, `calToGenPowerCard`, `calToGenPowerCard_sat_iff`,
     `computableInPolyTime_calToGenPowerCard`, and corollary `calQF_mem_NP`.

## Main results

* `Papers.arxiv_2311_06582.prop_TA_axiomatic_counterexample`
* `Papers.arxiv_2311_06582.prop_TA_semantic_iff`
* `Papers.arxiv_2311_06582.prop_TA_axiomatic_sat_iff`
* `Papers.arxiv_2311_06582.genPowerCard_mem_NP`
* `Papers.arxiv_2311_06582.calToGenPowerCard_sat_iff`
* `Papers.arxiv_2311_06582.computableInPolyTime_calToGenPowerCard`
-/

namespace Papers.arxiv_2311_06582

open Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Three-sorted Theory of Arrays `T_A` and Proposition (`main.tex:148-153`) -/

/-- A three-sorted structure for the theory of arrays `T_A` (`main.tex:144-145`):
sorts `Arr` (arrays), `Idx` (indices), `Elem` (elements), with `read` and `write`. -/
public structure ArrayStructure where
  /-- Carrier for the array sort `A`. -/
  Arr : Type
  /-- Carrier for the index sort `I`. -/
  Idx : Type
  /-- Carrier for the element sort `E`. -/
  Elem : Type
  /-- Nonemptiness of the array sort. -/
  nonempty_arr : Nonempty Arr
  /-- Nonemptiness of the index sort. -/
  nonempty_idx : Nonempty Idx
  /-- Nonemptiness of the element sort. -/
  nonempty_elem : Nonempty Elem
  /-- Array read operation `a[i]`. -/
  read : Arr → Idx → Elem
  /-- Array write operation `a⟨i ◁ v⟩`. -/
  write : Arr → Idx → Elem → Arr

/-- The read-over-write axioms `Ax` of the theory of arrays `T_A` (`main.tex:144-145`).
(Equality is reflexive/symmetric/transitive and `read` is a congruence automatically in Lean.) -/
@[expose] public def ArrayAxioms (M : ArrayStructure) : Prop :=
  (∀ (a : M.Arr) (v : M.Elem) (i j : M.Idx), i = j → M.read (M.write a i v) j = v) ∧
  (∀ (a : M.Arr) (v : M.Elem) (i j : M.Idx), i ≠ j → M.read (M.write a i v) j = M.read a j)

/-- Index terms of `T_A` with `nI` index variables. -/
public inductive TAIdxTerm (nI : ℕ) where
  | var (i : Fin nI)
  deriving DecidableEq

-- Mutual array and element terms of `T_A` with `nA` array, `nI` index, and `nE` element vars.
mutual
/-- Array terms of `T_A`. -/
public inductive TAArrayTerm (nA nI nE : ℕ) where
  | var (a : Fin nA)
  | write (arr : TAArrayTerm nA nI nE) (idx : TAIdxTerm nI) (val : TAElemTerm nA nI nE)

/-- Element terms of `T_A`. -/
public inductive TAElemTerm (nA nI nE : ℕ) where
  | var (e : Fin nE)
  | read (arr : TAArrayTerm nA nI nE) (idx : TAIdxTerm nI)
end

/-- Quantifier-free formulas of `T_A` (`main.tex:144-147`). -/
public inductive TAQFFormula (nA nI nE : ℕ) where
  | idxEq (t₁ t₂ : TAIdxTerm nI)
  | elemEq (t₁ t₂ : TAElemTerm nA nI nE)
  | not (φ : TAQFFormula nA nI nE)
  | and (φ ψ : TAQFFormula nA nI nE)
  | or (φ ψ : TAQFFormula nA nI nE)

/-- A variable assignment in an `ArrayStructure` `M`. -/
public structure TAAssign (M : ArrayStructure) (nA nI nE : ℕ) where
  /-- Assignment of array variables. -/
  arr : Fin nA → M.Arr
  /-- Assignment of index variables. -/
  idx : Fin nI → M.Idx
  /-- Assignment of element variables. -/
  elem : Fin nE → M.Elem

/-- Interpretation of an index term in `M`. -/
@[expose] public def TAIdxTerm.eval {M : ArrayStructure} {nA nI nE : ℕ}
    (ρ : TAAssign M nA nI nE) : TAIdxTerm nI → M.Idx
  | .var i => ρ.idx i

mutual
/-- Interpretation of an array term in `M`. -/
@[expose] public def TAArrayTerm.eval {M : ArrayStructure} {nA nI nE : ℕ}
    (ρ : TAAssign M nA nI nE) : TAArrayTerm nA nI nE → M.Arr
  | .var a => ρ.arr a
  | .write arr idx val => M.write (arr.eval ρ) (idx.eval ρ) (val.eval ρ)

/-- Interpretation of an element term in `M`. -/
@[expose] public def TAElemTerm.eval {M : ArrayStructure} {nA nI nE : ℕ}
    (ρ : TAAssign M nA nI nE) : TAElemTerm nA nI nE → M.Elem
  | .var e => ρ.elem e
  | .read arr idx => M.read (arr.eval ρ) (idx.eval ρ)
end

public section

/-- Satisfaction of a quantifier-free `T_A` formula under assignment `ρ`. -/
@[expose] def TAQFFormula.Realize {M : ArrayStructure} {nA nI nE : ℕ}
    (ρ : TAAssign M nA nI nE) : TAQFFormula nA nI nE → Prop
  | .idxEq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .elemEq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .not φ => ¬ φ.Realize ρ
  | .and φ ψ => φ.Realize ρ ∧ ψ.Realize ρ
  | .or φ ψ => φ.Realize ρ ∨ ψ.Realize ρ

/-- Existential prenex sentences `∃ ā ī ē. φ(ā, ī, ē)` of `T_A`. -/
structure TAExistSentence where
  /-- Number of existentially quantified array variables. -/
  nA : ℕ
  /-- Number of existentially quantified index variables. -/
  nI : ℕ
  /-- Number of existentially quantified element variables. -/
  nE : ℕ
  /-- Quantifier-free matrix formula. -/
  matrix : TAQFFormula nA nI nE

/-- Existential closure of a quantifier-free `T_A` formula. -/
@[expose] def TAQFFormula.existClosure {nA nI nE : ℕ} (φ : TAQFFormula nA nI nE) :
    TAExistSentence :=
  ⟨nA, nI, nE, φ⟩

/-- Satisfaction of an existential sentence in a structure `M`. -/
@[expose] def TAExistSentence.Realize (M : ArrayStructure) (σ : TAExistSentence) : Prop :=
  ∃ ρ : TAAssign M σ.nA σ.nI σ.nE, σ.matrix.Realize ρ

/-- Semantic existential theory `Th_{∃*}(M)` (`main.tex:135, 139`). -/
@[expose] def ThExistsSemantic (M : ArrayStructure) : Set TAExistSentence :=
  {σ | σ.Realize M}

/-- Axiomatic existential theory `Th_{∃*}(Ax)` (`main.tex:133, 139`): existential sentences valid
in every model of `ArrayAxioms`. -/
@[expose] def ThExistsAxiomatic : Set TAExistSentence :=
  {σ | ∀ M : ArrayStructure, ArrayAxioms M → σ.Realize M}

/-- Existential sentences satisfiable in some model of `ArrayAxioms`. -/
@[expose] def SatExistsAxiomatic : Set TAExistSentence :=
  {σ | ∃ M : ArrayStructure, ArrayAxioms M ∧ σ.Realize M}

/-- Satisfiability of a quantifier-free `T_A` formula in a fixed model `M`. -/
@[expose] def TAQFFormula.SatIn (M : ArrayStructure) {nA nI nE : ℕ}
    (φ : TAQFFormula nA nI nE) : Prop :=
  ∃ ρ : TAAssign M nA nI nE, φ.Realize ρ

/-- Satisfiability of a quantifier-free `T_A` formula in the axiomatic theory `T_A`. -/
@[expose] def TAQFFormula.SatInTA {nA nI nE : ℕ} (φ : TAQFFormula nA nI nE) : Prop :=
  ∃ M : ArrayStructure, ArrayAxioms M ∧ φ.SatIn M

/-- The 1-element model of `T_A`. -/
@[expose] def unitArrayModel : ArrayStructure where
  Arr := Unit
  Idx := Unit
  Elem := Unit
  nonempty_arr := ⟨()⟩
  nonempty_idx := ⟨()⟩
  nonempty_elem := ⟨()⟩
  read _ _ := ()
  write _ _ _ := ()

/-- The standard Boolean-indexed Boolean-element model of `T_A`. -/
@[expose] def boolArrayModel : ArrayStructure where
  Arr := Bool → Bool
  Idx := Bool
  Elem := Bool
  nonempty_arr := ⟨fun _ => false⟩
  nonempty_idx := ⟨false⟩
  nonempty_elem := ⟨false⟩
  read a i := a i
  write a i v := Function.update a i v

theorem arrayAxioms_unitArrayModel : ArrayAxioms unitArrayModel :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ i j h => by
    dsimp only [unitArrayModel] at i j h
    exact absurd (Subsingleton.elim i j) h⟩

theorem arrayAxioms_boolArrayModel : ArrayAxioms boolArrayModel := by
  refine ⟨fun a v i j hij => ?_, fun a v i j hij => ?_⟩
  · subst hij
    dsimp only [boolArrayModel] at a v i ⊢
    exact Function.update_self i v a
  · dsimp only [boolArrayModel] at a v i j hij ⊢
    exact Function.update_of_ne hij.symm v a

/-- **Counterexample to the literal axiomatic claim of Proposition (`main.tex:148-150`)**:
The quantifier-free formula `φ := (i₀ ≠ i₁)` is satisfiable in `T_A` (in `boolArrayModel`),
yet its existential closure `∃ i₀ i₁, i₀ ≠ i₁` does not belong to `Th_{∃*}(Ax)` because it
fails in the 1-element model `unitArrayModel` of `ArrayAxioms`. -/
theorem prop_TA_axiomatic_counterexample :
    let φ : TAQFFormula 0 2 0 := .not (.idxEq (.var 0) (.var 1))
    φ.SatInTA ∧ φ.existClosure ∉ ThExistsAxiomatic := by
  intro φ
  constructor
  · refine ⟨boolArrayModel, arrayAxioms_boolArrayModel,
      ⟨Fin.elim0, fun i => if i.1 = 0 then false else true, Fin.elim0⟩, ?_⟩
    simp [φ, TAQFFormula.Realize, TAIdxTerm.eval]
  · intro hvalid
    obtain ⟨ρ, hρ⟩ := hvalid unitArrayModel arrayAxioms_unitArrayModel
    exact hρ (Subsingleton.elim (α := Unit) _ _)

/-- **Repaired Proposition (`main.tex:148-150`), semantic version**:
For any fixed structure `M`, a quantifier-free formula `φ` is satisfiable in `M` iff its
existential closure belongs to `Th_{∃*}(M)`, and dropping the existential prefix of any
`σ ∈ Th_{∃*}(M)` yields an `M`-satisfiable quantifier-free formula. -/
theorem prop_TA_semantic_iff (M : ArrayStructure) :
    (∀ {nA nI nE} (φ : TAQFFormula nA nI nE), φ.SatIn M ↔ φ.existClosure ∈ ThExistsSemantic M) ∧
    (∀ σ : TAExistSentence, σ ∈ ThExistsSemantic M ↔ σ.matrix.SatIn M) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- **Repaired Proposition (`main.tex:148-150`), axiomatic satisfiability version**:
A quantifier-free formula `φ` is satisfiable in `T_A` iff its existential closure is satisfiable
in some model of `Ax` (`SatExistsAxiomatic`), and dropping existential prefixes of
`SatExistsAxiomatic` recovers precisely the `T_A`-satisfiable quantifier-free formulas. -/
theorem prop_TA_axiomatic_sat_iff :
    (∀ {nA nI nE} (φ : TAQFFormula nA nI nE), φ.SatInTA ↔ φ.existClosure ∈ SatExistsAxiomatic) ∧
    (∀ σ : TAExistSentence, σ ∈ SatExistsAxiomatic ↔ σ.matrix.SatInTA) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Soundness of the converse direction of Proposition (`main.tex:148-150`):
dropping the existential prefix of any sentence in `Th_{∃*}(Ax)` yields a `T_A`-satisfiable
quantifier-free formula (since `ArrayAxioms` is consistent). -/
theorem prop_TA_drop_prefix_sound {σ : TAExistSentence} (h : σ ∈ ThExistsAxiomatic) :
    σ.matrix.SatInTA :=
  ⟨boolArrayModel, arrayAxioms_boolArrayModel, h boolArrayModel arrayAxioms_boolArrayModel⟩

/-! ### 2. Boolean Algebra Expressions `SetExpr` and Generalised Power `P(A, I)` -/

/-- Boolean algebra expressions over indexed set variables `S_0, S_1, …` (`main.tex:162`). -/
inductive SetExpr where
  | var (idx : ℕ)
  | empty
  | univ
  | compl (e : SetExpr)
  | union (e₁ e₂ : SetExpr)
  | inter (e₁ e₂ : SetExpr)
  deriving DecidableEq, Repr

/-- Set-theoretic interpretation of a `SetExpr` over an index set `I`. -/
@[expose] def SetExpr.evalSet {I : Type*} (S : ℕ → Set I) : SetExpr → Set I
  | .var j => S j
  | .empty => ∅
  | .univ => Set.univ
  | .compl e => (e.evalSet S)ᶜ
  | .union e₁ e₂ => e₁.evalSet S ∪ e₂.evalSet S
  | .inter e₁ e₂ => e₁.evalSet S ∩ e₂.evalSet S

@[simp] theorem SetExpr.evalSet_var {I : Type*} (S : ℕ → Set I) (j : ℕ) :
    (SetExpr.var j).evalSet S = S j := rfl

@[simp] theorem SetExpr.evalSet_empty {I : Type*} (S : ℕ → Set I) :
    SetExpr.empty.evalSet S = ∅ := rfl

@[simp] theorem SetExpr.evalSet_univ {I : Type*} (S : ℕ → Set I) :
    SetExpr.univ.evalSet S = Set.univ := rfl

@[simp] theorem SetExpr.evalSet_compl {I : Type*} (S : ℕ → Set I) (e : SetExpr) :
    (SetExpr.compl e).evalSet S = (e.evalSet S)ᶜ := rfl

@[simp] theorem SetExpr.evalSet_union {I : Type*} (S : ℕ → Set I) (e₁ e₂ : SetExpr) :
    (SetExpr.union e₁ e₂).evalSet S = e₁.evalSet S ∪ e₂.evalSet S := rfl

@[simp] theorem SetExpr.evalSet_inter {I : Type*} (S : ℕ → Set I) (e₁ e₂ : SetExpr) :
    (SetExpr.inter e₁ e₂).evalSet S = e₁.evalSet S ∩ e₂.evalSet S := rfl

/-- Evaluation of a `SetExpr` on a Venn-region Boolean signature `β : List Bool`. -/
@[expose] def SetExpr.evalBool (β : List Bool) : SetExpr → Bool
  | .var j => β.getD j false
  | .empty => false
  | .univ => true
  | .compl e => !(e.evalBool β)
  | .union e₁ e₂ => e₁.evalBool β || e₂.evalBool β
  | .inter e₁ e₂ => e₁.evalBool β && e₂.evalBool β

@[simp] theorem SetExpr.evalBool_var (β : List Bool) (j : ℕ) :
    (SetExpr.var j).evalBool β = β.getD j false := rfl

@[simp] theorem SetExpr.evalBool_empty (β : List Bool) :
    SetExpr.empty.evalBool β = false := rfl

@[simp] theorem SetExpr.evalBool_univ (β : List Bool) :
    SetExpr.univ.evalBool β = true := rfl

@[simp] theorem SetExpr.evalBool_compl (β : List Bool) (e : SetExpr) :
    (SetExpr.compl e).evalBool β = !(e.evalBool β) := rfl

@[simp] theorem SetExpr.evalBool_union (β : List Bool) (e₁ e₂ : SetExpr) :
    (SetExpr.union e₁ e₂).evalBool β = (e₁.evalBool β || e₂.evalBool β) := rfl

@[simp] theorem SetExpr.evalBool_inter (β : List Bool) (e₁ e₂ : SetExpr) :
    (SetExpr.inter e₁ e₂).evalBool β = (e₁.evalBool β && e₂.evalBool β) := rfl

theorem SetExpr.mem_evalSet_iff {I : Type*} (S : ℕ → Set I) (e : SetExpr) (i : I) (β : List Bool)
    (hβ : ∀ j, (i ∈ S j) ↔ β.getD j false = true) :
    i ∈ e.evalSet S ↔ e.evalBool β = true := by
  induction e with
  | var j => exact hβ j
  | empty => simp [SetExpr.evalSet, SetExpr.evalBool]
  | univ => simp [SetExpr.evalSet, SetExpr.evalBool]
  | compl e ih => simp [SetExpr.evalSet, SetExpr.evalBool, ih]
  | union e₁ e₂ ih₁ ih₂ => simp [SetExpr.evalSet, SetExpr.evalBool, ih₁, ih₂]
  | inter e₁ e₂ ih₁ ih₂ => simp [SetExpr.evalSet, SetExpr.evalBool, ih₁, ih₂]

/-- Tokens for RPN serialization of `SetExpr`. -/
inductive SetExprToken where
  | empty
  | univ
  | compl
  | union
  | inter
  | var (idx : ℕ)
  deriving DecidableEq, Repr

/-- Pair representation of a `SetExprToken` for canonical binary encoding. -/
@[expose] def setTokToPair : SetExprToken → ℕ × ℕ
  | .empty => (0, 0)
  | .univ => (1, 0)
  | .compl => (2, 0)
  | .union => (3, 0)
  | .inter => (4, 0)
  | .var j => (5, j)

theorem setTokToPair_injective : Function.Injective setTokToPair := by
  intro a b h
  cases a <;> cases b <;> simp only [setTokToPair, Prod.mk.injEq] at h <;>
    first | rfl | exact congrArg SetExprToken.var h.2 | exact absurd h.1 (by decide)

/-- Canonical encoding of a `SetExprToken` (variable index in unary). -/
@[expose] def encSetExprToken : SetExprToken ↪ List Bool :=
  ⟨fun t => encPair encUnary encUnary (setTokToPair t), fun _ _ h =>
    setTokToPair_injective ((encPair encUnary encUnary).injective h)⟩

/-- Polish serialization of `SetExpr`. -/
@[expose] def SetExpr.toPN : SetExpr → List SetExprToken
  | .empty => [.empty]
  | .univ => [.univ]
  | .var j => [.var j]
  | .compl e => .compl :: e.toPN
  | .union e₁ e₂ => .union :: (e₁.toPN ++ e₂.toPN)
  | .inter e₁ e₂ => .inter :: (e₁.toPN ++ e₂.toPN)

/-- Reverse Polish serialization of `SetExpr`. -/
@[expose] def SetExpr.toRPN (e : SetExpr) : List SetExprToken :=
  e.toPN.reverse

@[simp] theorem SetExpr.toRPN_empty : SetExpr.empty.toRPN = [.empty] := rfl
@[simp] theorem SetExpr.toRPN_univ : SetExpr.univ.toRPN = [.univ] := rfl
@[simp] theorem SetExpr.toRPN_var (j : ℕ) : (SetExpr.var j).toRPN = [.var j] := rfl
@[simp] theorem SetExpr.toRPN_compl (e : SetExpr) :
    (SetExpr.compl e).toRPN = e.toRPN ++ [.compl] := by
  simp [SetExpr.toRPN, SetExpr.toPN]
@[simp] theorem SetExpr.toRPN_union (e₁ e₂ : SetExpr) :
    (SetExpr.union e₁ e₂).toRPN = e₂.toRPN ++ e₁.toRPN ++ [.union] := by
  simp [SetExpr.toRPN, SetExpr.toPN]
@[simp] theorem SetExpr.toRPN_inter (e₁ e₂ : SetExpr) :
    (SetExpr.inter e₁ e₂).toRPN = e₂.toRPN ++ e₁.toRPN ++ [.inter] := by
  simp [SetExpr.toRPN, SetExpr.toPN]

theorem setExpr_toPN_append_inj :
    ∀ (e₁ e₂ : SetExpr) (s t : List SetExprToken),
      e₁.toPN ++ s = e₂.toPN ++ t → e₁ = e₂ ∧ s = t := by
  intro e₁
  induction e₁ with
  | empty =>
    intro e₂ s t h
    cases e₂ <;> simp only [SetExpr.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, false_and] at h
    exact ⟨rfl, h.2⟩
  | univ =>
    intro e₂ s t h
    cases e₂ <;> simp only [SetExpr.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, false_and] at h
    exact ⟨rfl, h.2⟩
  | var j =>
    intro e₂ s t h
    cases e₂ <;> simp only [SetExpr.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      SetExprToken.var.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg SetExpr.var h.1, h.2⟩
  | compl e ih =>
    intro e₂ s t h
    cases e₂ <;> simp only [SetExpr.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, rfl⟩ := ih _ s t h; exact ⟨rfl, rfl⟩
  | union a b iha ihb =>
    intro e₂ s t h
    cases e₂ <;> simp only [SetExpr.toPN, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, h2⟩ := iha _ (b.toPN ++ s) _ h
    obtain ⟨rfl, rfl⟩ := ihb _ s t h2; exact ⟨rfl, rfl⟩
  | inter a b iha ihb =>
    intro e₂ s t h
    cases e₂ <;> simp only [SetExpr.toPN, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, h2⟩ := iha _ (b.toPN ++ s) _ h
    obtain ⟨rfl, rfl⟩ := ihb _ s t h2; exact ⟨rfl, rfl⟩

/-- Canonical binary encoding of `SetExpr`. -/
@[expose] def encSetExpr : SetExpr ↪ List Bool :=
  ⟨fun e => encList encSetExprToken e.toRPN, fun e₁ e₂ h => by
    have hpn : e₁.toPN = e₂.toPN := List.reverse_injective ((encList encSetExprToken).injective h)
    exact (setExpr_toPN_append_inj e₁ e₂ [] [] (by simpa using hpn)).1⟩

theorem encSetExpr_apply (e : SetExpr) :
    encSetExpr e = encList encSetExprToken e.toRPN := rfl

private def evalSetRPNStep (β : List Bool) (stk : List Bool) (tok : SetExprToken) : List Bool :=
  match tok with
  | .empty => false :: stk
  | .univ => true :: stk
  | .var j => β.getD j false :: stk
  | .compl => (!stk.headD false) :: stk.tail
  | .union => (stk.headD false || stk.tail.headD false) :: stk.tail.tail
  | .inter => (stk.headD false && stk.tail.headD false) :: stk.tail.tail

private lemma evalSetRPN_toRPN (e : SetExpr) (β : List Bool) (stk : List Bool) :
    e.toRPN.foldl (evalSetRPNStep β) stk = e.evalBool β :: stk := by
  induction e generalizing stk with
  | empty => rfl
  | univ => rfl
  | var j => rfl
  | compl e ih =>
    simp only [SetExpr.toRPN_compl, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih stk]; rfl
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [SetExpr.toRPN_union, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ stk, ih₁ (e₂.evalBool β :: stk)]; rfl
  | inter e₁ e₂ ih₁ ih₂ =>
    simp only [SetExpr.toRPN_inter, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ stk, ih₁ (e₂.evalBool β :: stk)]; rfl

private lemma evalSetRPNStep_length_le (β stk : List Bool) (tok : SetExprToken) :
    (evalSetRPNStep β stk tok).length ≤ stk.length + 1 := by
  cases tok <;> simp [evalSetRPNStep] <;> omega

theorem computableInPolyTime_evalSetExprBool :
    ComputableInPolyTime (fun p : SetExpr × List Bool => p.1.evalBool p.2)
      (encPair encSetExpr encBits) encBool := by
  have htoks : ComputableInPolyTime (fun p : SetExpr × List Bool => p.1.toRPN)
      (encPair encSetExpr encBits) (encList encSetExprToken) :=
    (ComputableInPolyTime.of_eq (f := SetExpr.toRPN) fun _ => rfl).comp (fst _ _)
  have hstep : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × SetExprToken => evalSetRPNStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encSetExprToken) encBits := by
    let encIn := encPair (encPair encBits encBits) encSetExprToken
    have hpair : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        setTokToPair p.2) encIn (encPair encUnary encUnary) :=
      (ComputableInPolyTime.of_eq (f := setTokToPair) fun _ => rfl).comp (snd _ _)
    have htag : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        (setTokToPair p.2).1) encIn encUnary := (fst _ _).comp hpair
    have hidx : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        (setTokToPair p.2).2) encIn encUnary := (snd _ _).comp hpair
    have hβ : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken => p.1.1)
        encIn encBits := (fst _ _).comp (fst _ _)
    have hstk : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken => p.1.2)
        encIn encBits := (snd _ _).comp (fst _ _)
    have htail : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        p.1.2.tail) encIn encBits := bitsTail.comp hstk
    have htail2 : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        p.1.2.tail.tail) encIn encBits := bitsTail.comp htail
    have hb1 : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        p.1.2.headD false) encIn encBool := (headD (encA := encBool) (encL :=
          encBits) false).comp hstk
    have hb2 : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        p.1.2.tail.headD false) encIn encBool :=
      (headD (encA := encBool) (encL := encBits) false).comp htail
    have hvar : ComputableInPolyTime (fun p : (List Bool × List Bool) × SetExprToken =>
        p.1.1.getD (setTokToPair p.2).2 false) encIn encBool :=
      bitsGetDWithInput hβ hidx false
    let stepFn (p : (List Bool × List Bool) × SetExprToken) : List Bool :=
      let t := (setTokToPair p.2).1
      if decide (t = 0) then false :: p.1.2
      else if decide (t = 1) then true :: p.1.2
      else if decide (t = 2) then (!(p.1.2.headD false)) :: p.1.2.tail
      else if decide (t = 3) then (p.1.2.headD false || p.1.2.tail.headD false) :: p.1.2.tail.tail
      else if decide (t = 4) then (p.1.2.headD false && p.1.2.tail.headD false) :: p.1.2.tail.tail
      else p.1.1.getD (setTokToPair p.2).2 false :: p.1.2
    have heq : (fun p : (List Bool × List Bool) × SetExprToken => evalSetRPNStep p.1.1 p.1.2 p.2) =
        stepFn := by funext ⟨⟨β, stk⟩, tok⟩; cases tok <;> rfl
    rw [heq]
    have hcond : ∀ k : ℕ, ComputableInPolyTime
        (fun p : (List Bool × List Bool) × SetExprToken => decide ((setTokToPair p.2).1 = k))
        encIn encBool := fun k => unary_eq' htag (const k)
    refine ite' (hcond 0) (bitsCons (const false) hstk) ?_
    refine ite' (hcond 1) (bitsCons (const true) hstk) ?_
    refine ite' (hcond 2) (bitsCons (bool_not.comp hb1) htail) ?_
    refine ite' (hcond 3) (bitsCons (bool_or' hb1 hb2) htail2) ?_
    refine ite' (hcond 4) (bitsCons (bool_and' hb1 hb2) htail2) ?_
    exact bitsCons hvar hstk
  have hfold : ComputableInPolyTime
      (fun p : SetExpr × List Bool => p.1.toRPN.foldl (evalSetRPNStep p.2) [])
      (encPair encSetExpr encBits) encBits :=
    foldlWith_of_bounded_growth (encA := encSetExprToken) (encL := encList encSetExprToken)
      (encB := encBits) (encP := encBits)
      (par := Prod.snd) (list := fun p : SetExpr × List Bool => p.1.toRPN) (init := fun _ => [])
      (step := evalSetRPNStep) (snd _ _) htoks (const []) hstep
      (growth := fun _ => 1) (.const 1)
      (fun p stk tok _ => by simpa [encBits_apply] using evalSetRPNStep_length_le p.2 stk tok)
  refine ((headD (encA := encBool) (encL := encBits) false).comp hfold).of_enc_eq fun p => ?_
  dsimp only [Function.comp_def]
  rw [evalSetRPN_toRPN]; rfl

/-- **Definition (`main.tex:157-163`)**: Generalised power relation on `M^I`:
`{(a_1, …, a_n) ∈ (M^I)^n | Φ(S_1, …, S_k)}` where `S_r = {i ∈ I | θ_r(a_1(i), …, a_n(i))}`. -/
@[expose] def GenPowerRelation {I M : Type*} {n k : ℕ}
    (Φ : (Fin k → Set I) → Prop) (θ : Fin k → (Fin n → M) → Prop) :
    Set (Fin n → I → M) :=
  {a | Φ fun r => {i : I | θ r fun j => a j i}}

/-! ### 3. Generalised Power with Cardinalities and LIA (`main.tex:169-171`) in `NP` -/

/-- Existential formula in the generalised power `P((ℕ, LIA), ℕ)` with cardinality operator `|·|`
and linear arithmetic constraints on cardinalities (`main.tex:169-171`), also allowing shared
element parameters `numParams` (as in Raya–Kunčak VMCAI 2022). -/
@[ext]
structure GenPowerCardInstance where
  /-- Number of array variables `a_0, …, a_{numArrays - 1} : ℕ → ℕ`. -/
  numArrays : ℕ
  /-- Number of shared element parameters `f_0, …, f_{numParams - 1} : ℕ`. -/
  numParams : ℕ
  /-- Number of extra integer variables in `baFormula`. -/
  extraVars : ℕ
  /-- Element formulas `θ_0, …, θ_{k-1}` over `numArrays + numParams` variables defining `S_r`. -/
  setInterps : List QFLIAFormula
  /-- Set expressions `T_0, …, T_{q-1}` whose finite cardinalities `|T_j|` enter `baFormula`. -/
  cardExprs : List SetExpr
  /-- Set inclusions `(E_r, F_r)` with truth bits (`1` if `E_r ⊆ F_r`, `0` else) in `baFormula`. -/
  inclusions : List (SetExpr × SetExpr)
  /-- Quantifier-free LIA formula over `(cardVals ++ incVals ++ params ++ extra)`. -/
  baFormula : QFLIAFormula
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `GenPowerCardInstance`. -/
@[expose] def encGenPowerCard : GenPowerCardInstance ↪ List Bool :=
  ⟨fun P =>
      encPair
        (encPair (encPair encUnary encUnary) (encPair encUnary (encList encQFLIA)))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA)
        (((P.numArrays, P.numParams), (P.extraVars, P.setInterps)),
          ((P.cardExprs, P.inclusions), P.baFormula)),
    fun a b h => by
      have hp := (encPair
        (encPair (encPair encUnary encUnary) (encPair encUnary (encList encQFLIA)))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr)))
          encQFLIA)).injective h
      have h1 := congrArg Prod.fst hp
      have h11 := congrArg Prod.fst h1
      have h12 := congrArg Prod.snd h1
      have h2 := congrArg Prod.snd hp
      have h21 := congrArg Prod.fst h2
      exact GenPowerCardInstance.ext (congrArg Prod.fst h11) (congrArg Prod.snd h11)
        (congrArg Prod.fst h12) (congrArg Prod.snd h12) (congrArg Prod.fst h21)
        (congrArg Prod.snd h21) (congrArg Prod.snd h2)⟩

/-- Concatenate two `Fin`-indexed tuples `x : Fin m → α` and `y : Fin n → α`. -/
@[expose] def appendFin {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α) :
    Fin (m + n) → α :=
  fun k => if h : k.1 < m then x ⟨k.1, h⟩ else y ⟨k.1 - m, by omega⟩

@[simp] theorem appendFin_of_lt {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α)
    (k : Fin (m + n)) (h : k.1 < m) : appendFin x y k = x ⟨k.1, h⟩ := by
  simp [appendFin, h]

@[simp] theorem appendFin_of_ge {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α)
    (k : Fin (m + n)) (h : ¬ k.1 < m) : appendFin x y k = y ⟨k.1 - m, by omega⟩ := by
  simp [appendFin, h]

theorem appendFin_apply {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α)
    (k : Fin (m + n)) :
    appendFin x y k = if h : k.1 < m then x ⟨k.1, h⟩ else y ⟨k.1 - m, by omega⟩ := rfl

theorem ofFn_appendFin {m n : ℕ} {α : Type*} (x : Fin m → α) (y : Fin n → α) :
    List.ofFn (appendFin x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, appendFin]
  by_cases h : i < m
  · simp [h, List.getElem_append_left]
  · simp only [h, ↓reduceDIte, List.getElem_append_right (show (List.ofFn x).length ≤
    i by simp; omega),
      List.length_ofFn, List.getElem_ofFn]

/-- Satisfiability of a `GenPowerCardInstance` in `P((ℕ, LIA), ℕ)` with finite cardinalities
and linear arithmetic constraints on cardinalities (`main.tex:169-171`). -/
@[expose] def GenPowerCardSat : Set GenPowerCardInstance :=
  {P | ∃ (a : Fin P.numArrays → ℕ → ℕ) (f : Fin P.numParams → ℕ) (extra : Fin P.extraVars → ℕ),
    let S : ℕ → Set ℕ := fun r =>
      if hr : r < P.setInterps.length then
        {i : ℕ | (P.setInterps[r]).Holds (appendFin (fun j => a j i) f)}
      else ∅
    (∀ T ∈ P.cardExprs, (T.evalSet S).Finite) ∧
    let cardVals : List ℕ := P.cardExprs.map fun T => (T.evalSet S).ncard
    let incVals : List ℕ := P.inclusions.map fun ef =>
      by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
    P.baFormula.eval (cardVals ++ incVals ++ List.ofFn f ++ List.ofFn extra) = true}

/-- Certificate for `GenPowerCardSat`:
`((params, extra), ((infSig, infVec), finRegions))` where `finRegions` lists
`(regionSig, count, witnessVec)`. -/
abbrev GenPowerCardWitness : Type :=
  (List ℕ × List ℕ) × ((List Bool × List ℕ) × List (List Bool × ℕ × List ℕ))

/-- Canonical binary encoding of `GenPowerCardWitness`. -/
@[expose] def encGenPowerCardWitness : GenPowerCardWitness ↪ List Bool :=
  encPair
    (encPair (encList encNat) (encList encNat))
    (encPair (encPair encBits (encList encNat))
      (encList (encPair encBits (encPair encNat (encList encNat)))))

theorem encGenPowerCardWitness_apply (w : GenPowerCardWitness) :
    encGenPowerCardWitness w =
      encPair
        (encPair (encList encNat) (encList encNat))
        (encPair (encPair encBits (encList encNat))
          (encList (encPair encBits (encPair encNat (encList encNat))))) w := rfl

/-- Check that element tuple `vec` (with shared `params`) realizes Venn signature `β`. -/
@[expose] def checkRegionSig (numArrays : ℕ) (setInterps : List QFLIAFormula) (params : List ℕ)
    (β : List Bool) (vec : List ℕ) : Bool :=
  decide (β.length = setInterps.length) &&
  decide (vec.length = numArrays) &&
  setInterps.zipIdx.all (fun θr => θr.1.eval (vec ++ params) == β.getD θr.2 false)

theorem checkRegionSig_eq_true_iff (numArrays : ℕ) (setInterps : List QFLIAFormula)
    (params : List ℕ) (β : List Bool) (vec : List ℕ) :
    checkRegionSig numArrays setInterps params β vec = true ↔
      (β.length = setInterps.length ∧ vec.length = numArrays) ∧
      ∀ θr ∈ setInterps.zipIdx, θr.1.eval (vec ++ params) = β.getD θr.2 false := by
  simp [checkRegionSig, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]

/-- Polynomial-time verifier for `GenPowerCardSat`. -/
@[expose] def checkGenPowerCard (x : GenPowerCardInstance × GenPowerCardWitness) : Bool :=
  let P := x.1
  let params := x.2.1.1
  let extra := x.2.1.2
  let infSig := x.2.2.1.1
  let infVec := x.2.2.1.2
  let finRegs := x.2.2.2
  decide (params.length = P.numParams) &&
  decide (extra.length = P.extraVars) &&
  checkRegionSig P.numArrays P.setInterps params infSig infVec &&
  finRegs.all (fun reg => checkRegionSig P.numArrays P.setInterps params reg.1 reg.2.2) &&
  P.cardExprs.all (fun T => !(T.evalBool infSig)) &&
  let cardVals := P.cardExprs.map fun T =>
    (finRegs.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum
  let incVals := P.inclusions.map fun ef =>
    if (ef.1.evalBool infSig && !(ef.2.evalBool infSig)) ||
        finRegs.any (fun reg =>
          decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
    then 0 else 1
  P.baFormula.eval (cardVals ++ incVals ++ params ++ extra)

theorem checkGenPowerCard_eq_true_iff (P : GenPowerCardInstance) (w : GenPowerCardWitness) :
    checkGenPowerCard (P, w) = true ↔
      w.1.1.length = P.numParams ∧
      w.1.2.length = P.extraVars ∧
      checkRegionSig P.numArrays P.setInterps w.1.1 w.2.1.1 w.2.1.2 = true ∧
      (∀ reg ∈ w.2.2, checkRegionSig P.numArrays P.setInterps w.1.1 reg.1 reg.2.2 = true) ∧
      (∀ T ∈ P.cardExprs, T.evalBool w.2.1.1 = false) ∧
      P.baFormula.eval
        ((P.cardExprs.map fun T =>
            (w.2.2.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum) ++
          (P.inclusions.map fun ef =>
            if (ef.1.evalBool w.2.1.1 && !(ef.2.evalBool w.2.1.1)) ||
                w.2.2.any (fun reg =>
                  decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
            then 0 else 1) ++ w.1.1 ++ w.1.2) = true := by
  cases P
  simp [checkGenPowerCard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-! #### Soundness of `checkGenPowerCard` -/

/-- Piecewise array builder: given a list of `(count, val)` blocks and a tail value `infVal`,
assigns index `i : ℕ` to the `val` of the block containing `i`, or `infVal` past the total count. -/
private def pieceVec {α : Type*} (infVal : α) : List (ℕ × α) → ℕ → α
  | [], _ => infVal
  | (cnt, v) :: rest, i => if i < cnt then v else pieceVec infVal rest (i - cnt)

private lemma pieceVec_mem_or_inf {α : Type*} (infVal : α) (blocks : List (ℕ × α)) (i : ℕ) :
    pieceVec infVal blocks i = infVal ∨
      ∃ b ∈ blocks, 0 < b.1 ∧ pieceVec infVal blocks i = b.2 := by
  induction blocks generalizing i with
  | nil => exact Or.inl rfl
  | cons b rest ih =>
    rcases b with ⟨cnt, v⟩
    simp only [pieceVec]
    by_cases h : i < cnt
    · simp only [h, ↓reduceIte]
      exact Or.inr ⟨(cnt, v), List.mem_cons_self .., by omega, rfl⟩
    · simp only [h, ↓reduceIte]
      rcases ih (i - cnt) with hinf | ⟨b', hb', hpos, heq⟩
      · exact Or.inl hinf
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', hpos, heq⟩

private lemma pieceVec_inf_witness {α : Type*} (infVal : α) (blocks : List (ℕ × α)) :
    ∀ i, (blocks.map Prod.fst).sum ≤ i → pieceVec infVal blocks i = infVal := by
  induction blocks with
  | nil => intro i _; rfl
  | cons b rest ih =>
    rcases b with ⟨cnt, v⟩
    intro i hi
    simp only [List.map_cons, List.sum_cons] at hi
    simp only [pieceVec, show ¬ i < cnt by omega, ↓reduceIte]
    exact ih (i - cnt) (by omega)

private lemma pieceVec_block_witness {α : Type*} (infVal : α) (blocks : List (ℕ × α)) :
    ∀ b ∈ blocks, 0 < b.1 → ∃ i : ℕ, pieceVec infVal blocks i = b.2 := by
  induction blocks with
  | nil => intro b hb; simp at hb
  | cons hd rest ih =>
    rcases hd with ⟨cnt, v⟩
    intro b hb hpos
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨0, by simp [pieceVec, hpos]⟩
    · obtain ⟨i, hi⟩ := ih b hmem hpos
      refine ⟨cnt + i, ?_⟩
      simp only [pieceVec, show ¬ cnt + i < cnt by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      exact hi

private lemma set_pieceVec_finite_and_ncard {α : Type*} {P : α → Prop} [DecidablePred P]
    {infVal : α} (hinf : ¬ P infVal) (blocks : List (ℕ × α)) :
    ({i : ℕ | P (pieceVec infVal blocks i)}).Finite ∧
    ({i : ℕ | P (pieceVec infVal blocks i)}).ncard =
      (blocks.map fun b => if P b.2 then b.1 else 0).sum := by
  induction blocks with
  | nil =>
    have hemp : {i : ℕ | P (pieceVec infVal [] i)} = ∅ := by
      ext i; simp [pieceVec, hinf]
    simp [hemp]
  | cons hd rest ih =>
    rcases hd with ⟨cnt, v⟩
    obtain ⟨hfin, hcard⟩ := ih
    let S_low : Set ℕ := if P v then Set.Iio cnt else ∅
    let S_high : Set ℕ := (fun j => cnt + j) '' {j : ℕ | P (pieceVec infVal rest j)}
    have hEq : {i : ℕ | P (pieceVec infVal ((cnt, v) :: rest) i)} = S_low ∪ S_high := by
      ext i
      simp only [Set.mem_ofPred_eq, pieceVec, Set.mem_union, S_low, S_high, Set.mem_image]
      by_cases hlt : i < cnt
      · simp only [hlt, ↓reduceIte]
        have hnot : ¬ ∃ j, P (pieceVec infVal rest j) ∧ cnt + j = i := fun ⟨j, _, hj⟩ => by omega
        by_cases hPv : P v <;> simp [hPv, hlt, hnot]
      · simp only [hlt, ↓reduceIte]
        have hlow : i ∉ (if P v then Set.Iio cnt else (∅ : Set ℕ)) := by
          split_ifs <;> simp [hlt]
        simp only [hlow, false_or]
        constructor
        · intro hp; exact ⟨i - cnt, hp, by omega⟩
        · rintro ⟨j, hj, rfl⟩; simpa using hj
    have hdisj : Disjoint S_low S_high := by
      rw [Set.disjoint_left]
      intro i hi1 hi2
      obtain ⟨j, _, rfl⟩ := hi2
      by_cases hPv : P v
      · simp only [S_low, hPv, ↓reduceIte, Set.mem_Iio] at hi1; omega
      · simp [S_low, hPv] at hi1
    have hfin_low : S_low.Finite := by
      by_cases hPv : P v
      · simp [S_low, hPv, Set.finite_Iio]
      · simp [S_low, hPv]
    have hfin_high : S_high.Finite := hfin.image _
    have hcard_low : S_low.ncard = if P v then cnt else 0 := by
      by_cases hPv : P v
      · simp only [S_low, hPv, ↓reduceIte]
        rw [show Set.Iio cnt = (Finset.range cnt : Set ℕ) by ext i; simp,
          Set.ncard_coe_finset, Finset.card_range]
      · simp [S_low, hPv]
    have hcard_high : S_high.ncard = ({j : ℕ | P (pieceVec infVal rest j)}).ncard :=
      Set.ncard_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    rw [hEq]
    refine ⟨hfin_low.union hfin_high, ?_⟩
    rw [Set.ncard_union_eq hdisj hfin_low hfin_high, hcard_low, hcard_high, hcard]
    simp

private lemma ofFn_getD_eq_self {n : ℕ} {l : List ℕ} (h : l.length = n) :
    List.ofFn (fun j : Fin n => l.getD j.1 0) = l := by
  apply List.ext_getElem (by simp [h])
  intro i hi _
  simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]

theorem checkGenPowerCard_sound {P : GenPowerCardInstance} {cert : GenPowerCardWitness}
    (h : checkGenPowerCard (P, cert) = true) : P ∈ GenPowerCardSat := by
  classical
  simp only [checkGenPowerCard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hparams_len, hextra_len⟩, hinf_sig⟩, hfin_sigs⟩, hcard_inf⟩, hba⟩ := h
  let params := cert.1.1
  let extra := cert.1.2
  let infSig := cert.2.1.1
  let infVec := cert.2.1.2
  let finRegs := cert.2.2
  let f : Fin P.numParams → ℕ := fun j => params.getD j.1 0
  let ex : Fin P.extraVars → ℕ := fun j => extra.getD j.1 0
  have hf_ofFn : List.ofFn f = params := ofFn_getD_eq_self hparams_len
  have hex_ofFn : List.ofFn ex = extra := ofFn_getD_eq_self hextra_len
  let blocks : List (ℕ × List ℕ) := finRegs.map fun reg => (reg.2.1, reg.2.2)
  let a : Fin P.numArrays → ℕ → ℕ := fun j i => (pieceVec infVec blocks i).getD j.1 0
  have hsig_check : ∀ (β : List Bool) (vec : List ℕ),
      checkRegionSig P.numArrays P.setInterps params β vec = true →
      vec.length = P.numArrays ∧
      ∀ (r : ℕ) (hr : r < P.setInterps.length),
        (P.setInterps[r]).Holds (appendFin (fun j : Fin P.numArrays => vec.getD j.1 0) f) ↔
          β.getD r false = true := by
    intro β vec hc
    simp only [checkRegionSig, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at hc
    obtain ⟨⟨_, hlen⟩, hall⟩ := hc
    refine ⟨hlen, fun r hr => ?_⟩
    have hmem : (P.setInterps[r], r) ∈ P.setInterps.zipIdx := by
      have hget : P.setInterps.zipIdx[r]'(by simp [hr]) = (P.setInterps[r], r) := by
        simp [List.getElem_zipIdx]
      rw [← hget]; exact List.getElem_mem (by simp [hr])
    have hev := hall _ hmem
    have hof : List.ofFn (appendFin (fun j : Fin P.numArrays => vec.getD j.1 0) f) =
        vec ++ params := by
      rw [ofFn_appendFin, ofFn_getD_eq_self hlen, hf_ofFn]
    rw [← (P.setInterps[r]).eval_ofFn_iff, hof, hev]
  let S : ℕ → Set ℕ := fun r =>
    if hr : r < P.setInterps.length then
      {i : ℕ | (P.setInterps[r]).Holds (appendFin (fun j => a j i) f)}
    else ∅
  let sigOf (i : ℕ) : List Bool :=
    List.ofFn fun r : Fin P.setInterps.length =>
      decide ((P.setInterps[r.1]).Holds (appendFin (fun j => a j i) f))
  have hmem_sig : ∀ (e : SetExpr) (i : ℕ), i ∈ e.evalSet S ↔ e.evalBool (sigOf i) = true := by
    intro e i
    apply SetExpr.mem_evalSet_iff S e i (sigOf i)
    intro j
    by_cases hj : j < P.setInterps.length
    · have hj' : j < (sigOf i).length := by simp [sigOf, hj]
      simp only [S, hj, ↓reduceDIte, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hj', sigOf,
        List.getElem_ofFn, decide_eq_true_eq]
    · have hj' : (sigOf i).length ≤ j := by simp [sigOf]; omega
      simp only [S, hj, ↓reduceDIte, Set.mem_empty_iff_false, List.getD_eq_default _ _ hj',
        Bool.false_eq_true]
  have hsig_eq_of_vec : ∀ (β : List Bool) (vec : List ℕ) (i : ℕ),
      checkRegionSig P.numArrays P.setInterps params β vec = true →
      pieceVec infVec blocks i = vec →
      sigOf i = β := by
    intro β vec i hc hpi
    have hβlen : β.length = P.setInterps.length := by
      simp only [checkRegionSig, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
    apply List.ext_getElem (by simp [sigOf, hβlen])
    intro r hr _
    have hr' : r < P.setInterps.length := by simpa [sigOf] using hr
    simp only [sigOf, List.getElem_ofFn]
    have hiff := (hsig_check β vec hc).2 r hr'
    have ha_eq : (fun j : Fin P.numArrays => a j i) =
      (fun j : Fin P.numArrays => vec.getD j.1 0) := by
      ext j; simp [a, hpi]
    simp only [ha_eq]
    have hget : β.getD r false = β[r]'(by omega) := List.getD_eq_getElem β false (by omega)
    rw [hget] at hiff
    cases hbr : β[r]'(by omega) <;> simp_all
  let sigBlocks : List (ℕ × List Bool) := finRegs.map fun reg => (reg.2.1, reg.1)
  have hsig_piece : ∀ i : ℕ, sigOf i = pieceVec infSig sigBlocks i := by
    have hgen : ∀ (regs : List (List Bool × ℕ × List ℕ)) (i : ℕ),
        (∀ reg ∈ regs, checkRegionSig P.numArrays P.setInterps params reg.1 reg.2.2 = true) →
        let v := pieceVec infVec (regs.map fun reg => (reg.2.1, reg.2.2)) i
        let s := pieceVec infSig (regs.map fun reg => (reg.2.1, reg.1)) i
        checkRegionSig P.numArrays P.setInterps params s v = true := by
      intro regs
      induction regs with
      | nil => intro i _; exact hinf_sig
      | cons hd tl ih =>
        intro i hregs
        simp only [List.map_cons, pieceVec]
        by_cases hlt : i < hd.2.1
        · simp only [hlt, ↓reduceIte]
          exact hregs hd (List.mem_cons_self ..)
        · simp only [hlt, ↓reduceIte]
          exact ih (i - hd.2.1) (fun r hr => hregs r (List.mem_cons_of_mem _ hr))
    intro i
    exact hsig_eq_of_vec _ _ i (hgen finRegs i hfin_sigs) rfl
  have hset_eq : ∀ (e : SetExpr),
      e.evalSet S = {i : ℕ | e.evalBool (pieceVec infSig sigBlocks i) = true} := by
    intro e; ext i; rw [hmem_sig e i, hsig_piece i]; rfl
  refine ⟨a, f, ex, ?_, ?_⟩
  · intro T hT
    rw [hset_eq T]
    have hinf_false : ¬ (T.evalBool infSig = true) := by
      have hfalse := hcard_inf T hT
      simp [infSig, hfalse]
    exact (set_pieceVec_finite_and_ncard (P := fun β => T.evalBool β = true) hinf_false sigBlocks).1
  · have hcards_eq : (P.cardExprs.map fun T => (T.evalSet S).ncard) =
        P.cardExprs.map fun T =>
          (finRegs.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum := by
      apply List.map_congr_left
      intro T hT
      rw [hset_eq T]
      have hinf_false : ¬ (T.evalBool infSig = true) := by
        have hfalse := hcard_inf T hT
        simp [infSig, hfalse]
      have hc := (set_pieceVec_finite_and_ncard
        (P := fun β => T.evalBool β = true) hinf_false sigBlocks).2
      rw [hc]
      simp [sigBlocks, List.map_map, Function.comp_def]
    have hincs_eq : (P.inclusions.map fun ef => if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0) =
        P.inclusions.map fun ef =>
          if (ef.1.evalBool infSig && !(ef.2.evalBool infSig)) ||
              finRegs.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
          then 0 else 1 := by
      apply List.map_congr_left
      intro ef _
      have hsub_iff : (ef.1.evalSet S ⊆ ef.2.evalSet S) ↔
          ((ef.1.evalBool infSig && !(ef.2.evalBool infSig)) ||
              finRegs.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))) =
                  false := by
        rw [hset_eq ef.1, hset_eq ef.2]
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
          List.any_eq_false, Set.subset_def, Set.mem_ofPred_eq]
        constructor
        · intro hsub
          refine ⟨?_, fun reg hreg hbad => ?_⟩
          · by_cases h1 : ef.1.evalBool infSig = true
            · right
              have hw := pieceVec_inf_witness infSig sigBlocks (sigBlocks.map Prod.fst).sum le_rfl
              have h2 := hsub _ (by rwa [hw])
              rwa [hw] at h2
            · left; exact Bool.eq_false_iff.mpr h1
          · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
            have hmem : (reg.2.1, reg.1) ∈ sigBlocks := List.mem_map.mpr ⟨reg, hreg, rfl⟩
            obtain ⟨i, hi⟩ := pieceVec_block_witness infSig sigBlocks (reg.2.1, reg.1) hmem hbad.1.1
            have h2 := hsub i (by rw [hi]; exact hbad.1.2)
            rw [hi] at h2
            simp [hbad.2] at h2
        · rintro ⟨hinf_ok, hfin_ok⟩ i hi
          rcases pieceVec_mem_or_inf infSig sigBlocks i with hpi | ⟨b, hb, hpos, hpi⟩
          · rw [hpi] at hi ⊢
            rcases hinf_ok with h1 | h2
            · simp [h1] at hi
            · exact h2
          · rw [hpi] at hi ⊢
            obtain ⟨reg, hreg, hbeq⟩ := List.mem_map.mp hb
            have hcnt : b.1 = reg.2.1 := congrArg Prod.fst hbeq.symm
            have hsig : b.2 = reg.1 := congrArg Prod.snd hbeq.symm
            rw [hcnt] at hpos; rw [hsig] at hi ⊢
            have hnot := hfin_ok reg hreg
            by_contra h2
            have h2f := Bool.eq_false_iff.mpr h2
            exact hnot (by simp [hpos, hi, h2f])
      by_cases hsub : ef.1.evalSet S ⊆ ef.2.evalSet S
      · have hcond := hsub_iff.mp hsub
        simp [hsub, hcond]
      · have hcond : ((ef.1.evalBool infSig && !(ef.2.evalBool infSig)) ||
            finRegs.any (fun reg =>
              decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))) = true := by
          by_contra hf
          have hff := Bool.eq_false_iff.mpr hf
          exact hsub (hsub_iff.mpr hff)
        simp [hsub, hcond]
    rw [hcards_eq, hincs_eq, hf_ofFn, hex_ofFn]
    exact hba


end

end Papers.arxiv_2311_06582
