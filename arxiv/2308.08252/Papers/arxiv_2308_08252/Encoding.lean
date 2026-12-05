module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hirschbrunn, Yevgeny Kazakov,
   "Description Logics Go Second-Order -- Extending EL with Universally Quantified Concepts",
   arXiv:2308.08252, https://arxiv.org/abs/2308.08252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08252.Syntax
public import Mathlib.Computability.Primrec.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polish-Token Encodings, `Primcodable` Instances, and Polynomial-Time Primitives

Provides a prefix-free Polish-notation representation of `ELXConcept ℕ ℕ ℕ` as lists of
`ConceptToken`, yielding:

* `Primcodable` instances for `ConceptToken`, `ELXConcept ℕ ℕ ℕ`, and `ELXAxiom ℕ ℕ ℕ`
  (used for the undecidability theorems in `Undecidability.lean`);
* linear-size binary multi-tape Turing machine encodings `encConcept`, `encAxiom`, `encOntology`,
  and `encELXQuery` (used for polynomial-time decidability in `PolynomialTime.lean`);
* polynomial-time token-level operations (`subTokens`, `topConjuncts`, `substVarTokens`,
  `substOtherTopTokens`) with exact semantic correspondence lemmas to `ELXConcept`.
-/

public section

namespace Papers.arxiv_2308_08252

open Turing.MultiTapeTM

/-- Tokens for prefix (Polish) notation of `ELXConcept ℕ ℕ ℕ`. -/
inductive ConceptToken : Type where
  /-- Top concept `⊤`. -/
  | top : ConceptToken
  /-- Conjunction operator `⊓`. -/
  | and : ConceptToken
  /-- Atomic concept name `A ∈ ℕ`. -/
  | atom (name : ℕ) : ConceptToken
  /-- Concept variable `X ∈ ℕ`. -/
  | var (name : ℕ) : ConceptToken
  /-- Existential restriction prefix `∃r.`. -/
  | existsR (role : ℕ) : ConceptToken
deriving DecidableEq

namespace ConceptToken

/-- Canonical bijection between `ConceptToken` and `Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ`. -/
@[expose] def equivSum : ConceptToken ≃ Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ where
  toFun
    | .top => .inl false
    | .and => .inl true
    | .atom A => .inr (.inl A)
    | .var X => .inr (.inr (.inl X))
    | .existsR r => .inr (.inr (.inr r))
  invFun
    | .inl false => .top
    | .inl true => .and
    | .inr (.inl A) => .atom A
    | .inr (.inr (.inl X)) => .var X
    | .inr (.inr (.inr r)) => .existsR r
  left_inv t := by cases t <;> rfl
  right_inv x := by rcases x with (_ | _) | A | X | r <;> rfl

instance : Primcodable ConceptToken := Primcodable.ofEquiv _ equivSum

/-- Arity of a Polish-notation concept token (`0` for leaves, `1` for `∃r.`, `2` for `⊓`). -/
@[expose] def arity : ConceptToken → ℕ
  | .top | .atom _ | .var _ => 0
  | .existsR _ => 1
  | .and => 2

/-- Whether a token is a concept variable `.var X`. -/
@[expose] def isVar : ConceptToken → Bool
  | .var _ => true
  | _ => false

@[simp] theorem isVar_top : ConceptToken.top.isVar = false := rfl
@[simp] theorem isVar_and : ConceptToken.and.isVar = false := rfl
@[simp] theorem isVar_atom (A : ℕ) : (ConceptToken.atom A).isVar = false := rfl
@[simp] theorem isVar_var (X : ℕ) : (ConceptToken.var X).isVar = true := rfl
@[simp] theorem isVar_existsR (r : ℕ) : (ConceptToken.existsR r).isVar = false := rfl

/-- Extract the variable identifier if the token is `.var X`. -/
@[expose] def getVar? : ConceptToken → Option ℕ
  | .var X => some X
  | _ => none

@[simp] theorem getVar?_top : ConceptToken.top.getVar? = none := rfl
@[simp] theorem getVar?_and : ConceptToken.and.getVar? = none := rfl
@[simp] theorem getVar?_atom (A : ℕ) : (ConceptToken.atom A).getVar? = none := rfl
@[simp] theorem getVar?_var (X : ℕ) : (ConceptToken.var X).getVar? = some X := rfl
@[simp] theorem getVar?_existsR (r : ℕ) : (ConceptToken.existsR r).getVar? = none := rfl

/-- Extract the role identifier if the token is `.existsR r`. -/
@[expose] def getExistsR? : ConceptToken → Option ℕ
  | .existsR r => some r
  | _ => none

@[simp] theorem getExistsR?_top : ConceptToken.top.getExistsR? = none := rfl
@[simp] theorem getExistsR?_and : ConceptToken.and.getExistsR? = none := rfl
@[simp] theorem getExistsR?_atom (A : ℕ) : (ConceptToken.atom A).getExistsR? = none := rfl
@[simp] theorem getExistsR?_var (X : ℕ) : (ConceptToken.var X).getExistsR? = none := rfl
@[simp] theorem getExistsR?_existsR (r : ℕ) : (ConceptToken.existsR r).getExistsR? = some r := rfl

end ConceptToken

/-- Prefix (Polish) serialization of an `ELX` concept over `ℕ`. -/
@[expose] def toTokens : ELXConcept ℕ ℕ ℕ → List ConceptToken
  | .top => [.top]
  | .atom A => [.atom A]
  | .var X => [.var X]
  | .and C D => .and :: (toTokens C ++ toTokens D)
  | .existsR r C => .existsR r :: toTokens C

@[simp] theorem toTokens_top : toTokens (.top : ELXConcept ℕ ℕ ℕ) = [.top] := rfl
@[simp] theorem toTokens_atom (A : ℕ) : toTokens (.atom A : ELXConcept ℕ ℕ ℕ) = [.atom A] := rfl
@[simp] theorem toTokens_var (X : ℕ) : toTokens (.var X : ELXConcept ℕ ℕ ℕ) = [.var X] := rfl
@[simp] theorem toTokens_and (C D : ELXConcept ℕ ℕ ℕ) :
    toTokens (.and C D) = .and :: (toTokens C ++ toTokens D) := rfl
@[simp] theorem toTokens_existsR (r : ℕ) (C : ELXConcept ℕ ℕ ℕ) :
    toTokens (.existsR r C) = .existsR r :: toTokens C := rfl

theorem toTokens_ne_nil (C : ELXConcept ℕ ℕ ℕ) : toTokens C ≠ [] := by
  cases C <;> simp

theorem toTokens_existsChain (rs : List ℕ) (C : ELXConcept ℕ ℕ ℕ) :
    toTokens (ELXConcept.existsChain rs C) = rs.map ConceptToken.existsR ++ toTokens C := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- Prefix-freeness of Polish notation: if `toTokens C₁ ++ r₁ = toTokens C₂ ++ r₂`, then
`C₁ = C₂` and `r₁ = r₂`. -/
theorem toTokens_prefix_inj {C₁ C₂ : ELXConcept ℕ ℕ ℕ} {r₁ r₂ : List ConceptToken}
    (h : toTokens C₁ ++ r₁ = toTokens C₂ ++ r₂) : C₁ = C₂ ∧ r₁ = r₂ := by
  induction C₁ generalizing C₂ r₁ r₂ with
  | top =>
    cases C₂ <;> simp only [toTokens_top, toTokens_atom, toTokens_var, toTokens_and,
      toTokens_existsR, List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq,
      false_and] at h
    exact ⟨rfl, h.2⟩
  | atom A =>
    cases C₂ <;> simp only [toTokens_top, toTokens_atom, toTokens_var, toTokens_and,
      toTokens_existsR, List.cons_append, List.nil_append, List.cons.injEq,
      ConceptToken.atom.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg _ h.1, h.2⟩
  | var X =>
    cases C₂ <;> simp only [toTokens_top, toTokens_atom, toTokens_var, toTokens_and,
      toTokens_existsR, List.cons_append, List.nil_append, List.cons.injEq,
      ConceptToken.var.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg _ h.1, h.2⟩
  | existsR r C ih =>
    cases C₂ <;> simp only [toTokens_top, toTokens_atom, toTokens_var, toTokens_and,
      toTokens_existsR, List.cons_append, List.nil_append, List.cons.injEq,
      ConceptToken.existsR.injEq, reduceCtorEq, false_and] at h
    rcases h with ⟨rfl, htail⟩
    rcases ih htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | and C D ihC ihD =>
    cases C₂ <;> simp only [toTokens_and, toTokens_top, toTokens_atom, toTokens_var,
      toTokens_existsR, List.cons_append, List.cons.injEq, List.append_assoc,
      reduceCtorEq, false_and] at h
    rcases ihC h.2 with ⟨rfl, htail⟩
    rcases ihD htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- `toTokens` is injective. -/
theorem toTokens_injective : Function.Injective toTokens := fun C₁ C₂ h =>
  (toTokens_prefix_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-! ### Token-List Validation and `Primcodable` Instances -/

/-- Step function for validating Polish-notation concept token lists: tracks the number of
expected subtrees (`none` upon premature underflow). -/
@[expose] def validStep : Option ℕ → ConceptToken → Option ℕ
  | none, _ => none
  | some 0, _ => none
  | some (n + 1), t => some (n + t.arity)

/-- Boolean recognizer for valid Polish-notation encodings of `ELXConcept ℕ ℕ ℕ`. -/
@[expose] def isValidTokens (ts : List ConceptToken) : Bool :=
  ts.foldl validStep (some 1) == some 0

private theorem foldl_validStep_none (ts : List ConceptToken) :
    ts.foldl validStep none = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

private theorem foldl_validStep_some_zero_ne {t : ConceptToken} {ts : List ConceptToken} :
    (t :: ts).foldl validStep (some 0) = none := by
  exact foldl_validStep_none ts

theorem foldl_validStep_toTokens (C : ELXConcept ℕ ℕ ℕ) (k : ℕ) :
    (toTokens C).foldl validStep (some (k + 1)) = some k := by
  induction C generalizing k with
  | top | atom _ | var _ => rfl
  | existsR r C ih => exact ih k
  | and C D ihC ihD =>
    simp only [toTokens_and, List.foldl_cons, validStep, ConceptToken.arity, List.foldl_append]
    rw [show k + 2 = (k + 1) + 1 by omega, ihC (k + 1), ihD k]

theorem isValidTokens_toTokens (C : ELXConcept ℕ ℕ ℕ) : isValidTokens (toTokens C) = true := by
  simp [isValidTokens, foldl_validStep_toTokens C 0]

private theorem exists_concepts_of_foldl_validStep :
    ∀ (ts : List ConceptToken) (k : ℕ), ts.foldl validStep (some k) = some 0 →
      ∃ Cs : List (ELXConcept ℕ ℕ ℕ), Cs.length = k ∧ ts = (Cs.map toTokens).flatten
  | [], 0, _ => ⟨[], rfl, rfl⟩
  | [], k + 1, h => by simp at h
  | t :: ts, 0, h => by
    rw [foldl_validStep_some_zero_ne] at h
    exact nomatch h
  | t :: ts, k + 1, h => by
    cases t with
    | top =>
      rcases exists_concepts_of_foldl_validStep ts k h with ⟨Cs, hlen, hts⟩
      exact ⟨.top :: Cs, by simp [hlen], by simp [hts]⟩
    | atom A =>
      rcases exists_concepts_of_foldl_validStep ts k h with ⟨Cs, hlen, hts⟩
      exact ⟨.atom A :: Cs, by simp [hlen], by simp [hts]⟩
    | var X =>
      rcases exists_concepts_of_foldl_validStep ts k h with ⟨Cs, hlen, hts⟩
      exact ⟨.var X :: Cs, by simp [hlen], by simp [hts]⟩
    | existsR r =>
      rcases exists_concepts_of_foldl_validStep ts (k + 1) h with ⟨Cs, hlen, hts⟩
      cases Cs with
      | nil => simp at hlen
      | cons C Cs' =>
        exact ⟨.existsR r C :: Cs', by simpa using hlen, by simp [hts]⟩
    | and =>
      rcases exists_concepts_of_foldl_validStep ts (k + 2) h with ⟨Cs, hlen, hts⟩
      cases Cs with
      | nil => simp at hlen
      | cons C₁ Cs₁ =>
        cases Cs₁ with
        | nil => simp at hlen
        | cons C₂ Cs₂ =>
          refine ⟨.and C₁ C₂ :: Cs₂, ?_, by simp [hts]⟩
          simp only [List.length_cons] at hlen ⊢
          omega

/-- A token list passes `isValidTokens` if and only if it is `toTokens C` for some `ELX` concept. -/
theorem isValidTokens_iff_exists_toTokens (ts : List ConceptToken) :
    isValidTokens ts = true ↔ ∃ C : ELXConcept ℕ ℕ ℕ, toTokens C = ts := by
  constructor
  · intro h
    simp only [isValidTokens, beq_iff_eq] at h
    rcases exists_concepts_of_foldl_validStep ts 1 h with ⟨Cs, hlen, hts⟩
    cases Cs with
    | nil => simp at hlen
    | cons C Cs' =>
      cases Cs' with
      | nil => exact ⟨C, by simpa using hts.symm⟩
      | cons _ _ => simp at hlen
  · rintro ⟨C, rfl⟩
    exact isValidTokens_toTokens C

/-- Equivalence between `ELXConcept ℕ ℕ ℕ` and valid Polish-notation token lists. -/
noncomputable def conceptEquivValidTokens :
    ELXConcept ℕ ℕ ℕ ≃ {ts : List ConceptToken // isValidTokens ts = true} where
  toFun C := ⟨toTokens C, isValidTokens_toTokens C⟩
  invFun s := Classical.choose ((isValidTokens_iff_exists_toTokens s.1).mp s.2)
  left_inv C := toTokens_injective
    (Classical.choose_spec ((isValidTokens_iff_exists_toTokens (toTokens C)).mp
      (isValidTokens_toTokens C)))
  right_inv s := Subtype.ext
    (Classical.choose_spec ((isValidTokens_iff_exists_toTokens s.1).mp s.2))

private theorem primrec_arity : Primrec ConceptToken.arity := by
  let g₂ : ℕ ⊕ ℕ → ℕ := fun z => Sum.casesOn z (fun _ => 0) (fun _ => 1)
  have hg₂ : Primrec g₂ :=
    Primrec.sumCasesOn Primrec.id (Primrec₂.const 0) (Primrec₂.const 1)
  let g₁ : ℕ ⊕ ℕ ⊕ ℕ → ℕ := fun y => Sum.casesOn y (fun _ => 0) g₂
  have hg₁ : Primrec g₁ :=
    Primrec.sumCasesOn Primrec.id (Primrec₂.const 0) (hg₂.comp Primrec.snd).to₂
  let g₀ : Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ → ℕ := fun x =>
    Sum.casesOn x (fun b => bif b then 2 else 0) g₁
  have hg₀ : Primrec g₀ :=
    Primrec.sumCasesOn Primrec.id
      (Primrec.cond Primrec.snd (Primrec.const 2) (Primrec.const 0)).to₂
      (hg₁.comp Primrec.snd).to₂
  have hcomp : Primrec (fun t : ConceptToken => g₀ (ConceptToken.equivSum t)) :=
    hg₀.comp (Primrec.of_equiv (e := ConceptToken.equivSum))
  exact hcomp.of_eq fun t => by cases t <;> rfl

private theorem primrec₂_validStep : Primrec₂ validStep := by
  let hinnerFn : (Option ℕ × ConceptToken) × ℕ → Option ℕ :=
    fun q => (q.2.casesOn (none : Option ℕ) fun n => some (n + q.1.2.arity) : Option ℕ)
  have hinner : Primrec hinnerFn := by
    refine Primrec.nat_casesOn (f := Prod.snd) Primrec.snd (Primrec.const (none : Option ℕ)) ?_
    exact (Primrec.option_some.comp
      (Primrec.nat_add.comp Primrec.snd
        (primrec_arity.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).to₂
  have h : Primrec (fun p : Option ℕ × ConceptToken => validStep p.1 p.2) := by
    refine (Primrec.option_casesOn Primrec.fst (Primrec.const (none : Option ℕ))
      hinner.to₂).of_eq fun p => by
      cases p.1 with
      | none => rfl
      | some n => cases n <;> rfl
  exact h.to₂

theorem primrecPred_isValidTokens :
    PrimrecPred (fun ts : List ConceptToken => isValidTokens ts = true) := by
  have hfold : Primrec (fun ts : List ConceptToken => ts.foldl validStep (some 1)) :=
    Primrec.list_foldl Primrec.id (Primrec.const (some 1))
      (primrec₂_validStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.eq.comp hfold (Primrec.const (some 0))).of_eq fun ts => by
    simp [isValidTokens]

instance : Primcodable {ts : List ConceptToken // isValidTokens ts = true} :=
  Primcodable.subtype primrecPred_isValidTokens

noncomputable instance : Primcodable (ELXConcept ℕ ℕ ℕ) :=
  Primcodable.ofEquiv _ conceptEquivValidTokens

/-- Canonical equivalence between `ELXAxiom NC NR NX` and pairs of concepts. -/
@[expose] def ELXAxiom.equivProd {NC NR NX : Type*} :
    ELXAxiom NC NR NX ≃ ELXConcept NC NR NX × ELXConcept NC NR NX where
  toFun α := (α.lhs, α.rhs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Primcodable (ELXAxiom ℕ ℕ ℕ) :=
  Primcodable.ofEquiv _ ELXAxiom.equivProd

/-- Building an `ELXConcept` from a primitive recursive function returning valid token lists
is primitive recursive. -/
theorem primrec_of_toTokens {α : Type*} [Primcodable α] {f : α → ELXConcept ℕ ℕ ℕ}
    (hf : Primrec (fun a => toTokens (f a))) : Primrec f := by
  have hsub : Primrec (fun a => (⟨toTokens (f a), isValidTokens_toTokens (f a)⟩ :
      {ts : List ConceptToken // isValidTokens ts = true})) :=
    Primrec.subtype_mk hf
  have hback : Primrec (fun a =>
      conceptEquivValidTokens.symm ⟨toTokens (f a), isValidTokens_toTokens (f a)⟩) :=
    (Primrec.of_equiv_symm (e := conceptEquivValidTokens)).comp hsub
  exact hback.of_eq fun a => conceptEquivValidTokens.left_inv (f a)

theorem primrec_existsR_token : Primrec ConceptToken.existsR := by
  have h : Primrec (fun r : ℕ =>
      ConceptToken.equivSum.symm (.inr (.inr (.inr r)))) :=
    (Primrec.of_equiv_symm (e := ConceptToken.equivSum)).comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr))
  exact h.of_eq fun _ => rfl

theorem primrec_existsChain_atom (A : ℕ) :
    Primrec (fun rs : List ℕ =>
      (ELXConcept.existsChain rs (.atom A) : ELXConcept ℕ ℕ ℕ)) := by
  apply primrec_of_toTokens
  have h : Primrec (fun rs : List ℕ => rs.map ConceptToken.existsR ++ [ConceptToken.atom A]) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id (primrec_existsR_token.comp Primrec.snd).to₂)
      (Primrec.const [ConceptToken.atom A])
  exact h.of_eq fun rs => (toTokens_existsChain rs (.atom A)).symm

theorem primrec₂_elxAxiom_mk :
    Primrec₂ (ELXAxiom.mk : ELXConcept ℕ ℕ ℕ → ELXConcept ℕ ℕ ℕ → ELXAxiom ℕ ℕ ℕ) :=
  (Primrec.of_equiv_symm (e := ELXAxiom.equivProd)).to₂.of_eq fun _ _ => rfl

/-! ### Multi-Tape Binary Encodings for Polynomial-Time Complexity -/

/-- Binary encoding of `ConceptToken` via `ConceptToken ≃ Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ`. -/
@[expose] def encToken : ConceptToken ↪ List Bool :=
  ConceptToken.equivSum.toEmbedding.trans
    (encSum encBool (encSum encNat (encSum encNat encNat)))

theorem encToken_equivSum_symm (x : Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ) :
    encToken (ConceptToken.equivSum.symm x) =
      (encSum encBool (encSum encNat (encSum encNat encNat))) x := by
  simp only [encToken, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.apply_symm_apply]

/-- Binary encoding of a token list `List ConceptToken`. -/
abbrev encTokens : List ConceptToken ↪ List Bool :=
  encList encToken

/-- Binary encoding of an `ELX` concept via its Polish-notation token list. -/
@[expose] def encConcept : ELXConcept ℕ ℕ ℕ ↪ List Bool :=
  ⟨fun C => encTokens (toTokens C),
    fun _ _ h => toTokens_injective (encTokens.injective h)⟩

/-- Binary encoding of an `ELX` axiom `C ⊑ D`. -/
@[expose] def encAxiom : ELXAxiom ℕ ℕ ℕ ↪ List Bool :=
  ELXAxiom.equivProd.toEmbedding.trans (encPair encConcept encConcept)

/-- Binary encoding of a finite `ELX` ontology `List (ELXAxiom ℕ ℕ ℕ)`. -/
abbrev encOntology : List (ELXAxiom ℕ ℕ ℕ) ↪ List Bool :=
  encList encAxiom

/-- Binary encoding of an entailment query `(K, α)` consisting of a finite ontology and axiom. -/
abbrev encELXQuery :
    (List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) ↪ List Bool :=
  encPair encOntology encAxiom

/-- Token-pair representation of an `ELX` axiom. -/
@[expose] def axiomToTokens (α : ELXAxiom ℕ ℕ ℕ) : List ConceptToken × List ConceptToken :=
  (toTokens α.lhs, toTokens α.rhs)

@[simp] theorem axiomToTokens_fst (α : ELXAxiom ℕ ℕ ℕ) :
    (axiomToTokens α).1 = toTokens α.lhs := rfl
@[simp] theorem axiomToTokens_snd (α : ELXAxiom ℕ ℕ ℕ) :
    (axiomToTokens α).2 = toTokens α.rhs := rfl

theorem axiomToTokens_eq_pair (α : ELXAxiom ℕ ℕ ℕ) :
    axiomToTokens α = (toTokens α.lhs, toTokens α.rhs) := rfl

/-- Token-level representation of a finite `ELX` ontology. -/
@[expose] def ontologyToTokens (K : List (ELXAxiom ℕ ℕ ℕ)) :
    List (List ConceptToken × List ConceptToken) :=
  K.map axiomToTokens

@[simp] theorem ontologyToTokens_nil : ontologyToTokens [] = [] := rfl
@[simp] theorem ontologyToTokens_cons (β : ELXAxiom ℕ ℕ ℕ) (K : List (ELXAxiom ℕ ℕ ℕ)) :
    ontologyToTokens (β :: K) = axiomToTokens β :: ontologyToTokens K := rfl

theorem mem_ontologyToTokens_iff {K : List (ELXAxiom ℕ ℕ ℕ)}
    {ax : List ConceptToken × List ConceptToken} :
    ax ∈ ontologyToTokens K ↔ ∃ β ∈ K, axiomToTokens β = ax := by
  simp only [ontologyToTokens, List.mem_map]

theorem ontologyToTokens_map {α : Type*} (f : α → ELXAxiom ℕ ℕ ℕ) (l : List α) :
    ontologyToTokens (l.map f) = l.map (fun x => axiomToTokens (f x)) := by
  simp only [ontologyToTokens, List.map_map, Function.comp_def]

theorem ontologyToTokens_flatMap {α : Type*} (f : α → List (ELXAxiom ℕ ℕ ℕ)) (l : List α) :
    ontologyToTokens (l.flatMap f) = l.flatMap (fun x => ontologyToTokens (f x)) := by
  simp only [ontologyToTokens, List.map_flatMap]

theorem map_ontologyToTokens {α : Type*}
    (f : List ConceptToken × List ConceptToken → α) (K : List (ELXAxiom ℕ ℕ ℕ)) :
    (ontologyToTokens K).map f = K.map (fun β => f (axiomToTokens β)) := by
  simp only [ontologyToTokens, List.map_map, Function.comp_def]

theorem flatMap_ontologyToTokens {α : Type*}
    (f : List ConceptToken × List ConceptToken → List α) (K : List (ELXAxiom ℕ ℕ ℕ)) :
    (ontologyToTokens K).flatMap f = K.flatMap (fun β => f (axiomToTokens β)) := by
  simp only [ontologyToTokens, List.flatMap_map]

/-- Token-level representation of an entailment query `(K, α)`. -/
@[expose] def queryToTokens (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :
    List (List ConceptToken × List ConceptToken) × (List ConceptToken × List ConceptToken) :=
  (ontologyToTokens p.1, axiomToTokens p.2)

@[simp] theorem queryToTokens_fst (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :
    (queryToTokens p).1 = ontologyToTokens p.1 := rfl
@[simp] theorem queryToTokens_snd (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :
    (queryToTokens p).2 = axiomToTokens p.2 := rfl

theorem queryToTokens_eq_pair (K : List (ELXAxiom ℕ ℕ ℕ)) (α : ELXAxiom ℕ ℕ ℕ) :
    queryToTokens (K, α) = (ontologyToTokens K, axiomToTokens α) := rfl

/-- Binary encoding of a token-level entailment query (bit-identical to `encELXQuery`). -/
abbrev encTokenQuery :
    (List (List ConceptToken × List ConceptToken) ×
      (List ConceptToken × List ConceptToken)) ↪ List Bool :=
  encPair (encList (encPair encTokens encTokens)) (encPair encTokens encTokens)

theorem encTokenQuery_queryToTokens (p : List (ELXAxiom ℕ ℕ ℕ) × ELXAxiom ℕ ℕ ℕ) :
    encTokenQuery (queryToTokens p) = encELXQuery p := by
  rcases p with ⟨K, α⟩
  have hK : encList (encPair encTokens encTokens) (ontologyToTokens K) = encOntology K := by
    induction K with
    | nil => rfl
    | cons β K ih =>
      simp only [ontologyToTokens, List.map_cons, encList_cons]
      change frame (encAxiom β) ++ encList (encPair encTokens encTokens) (ontologyToTokens K) = _
      rw [ih]
  simp only [encTokenQuery, encELXQuery, queryToTokens, encPair_apply, hK]
  rfl

@[fun_prop]
theorem computableInPolyTime_queryToTokens :
    ComputableInPolyTime queryToTokens encELXQuery encTokenQuery :=
  ComputableInPolyTime.of_eq encTokenQuery_queryToTokens

/-! ### Polynomial-Time Primitives on `ConceptToken` -/

private abbrev encTokenSum : (Bool ⊕ ℕ ⊕ ℕ ⊕ ℕ) ↪ List Bool :=
  encSum encBool (encSum encNat (encSum encNat encNat))

private theorem computableInPolyTime_toSum :
    ComputableInPolyTime ConceptToken.equivSum encToken encTokenSum :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_ofSum :
    ComputableInPolyTime ConceptToken.equivSum.symm encTokenSum encToken :=
  ComputableInPolyTime.of_eq fun x => by
    simp only [encToken, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.apply_symm_apply]

@[fun_prop]
theorem computableInPolyTime_tokenArity :
    ComputableInPolyTime ConceptToken.arity encToken encUnary := by
  have h : ConceptToken.arity = (Sum.elim (fun b : Bool => if b then (2 : ℕ) else 0)
      (Sum.elim (fun _ : ℕ => (0 : ℕ))
        (Sum.elim (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (1 : ℕ))))) ∘
      ConceptToken.equivSum := by
    funext t; cases t <;> rfl
  rw [h]
  refine (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.ite' .id' (.const 2) (.const 0))
    (ComputableInPolyTime.sumElim (.const 0)
      (ComputableInPolyTime.sumElim (.const 0) (.const 1)))).comp computableInPolyTime_toSum

@[fun_prop]
theorem computableInPolyTime_isVar :
    ComputableInPolyTime ConceptToken.isVar encToken encBool := by
  have h : ConceptToken.isVar = (Sum.elim (fun _ : Bool => false)
      (Sum.elim (fun _ : ℕ => false)
        (Sum.elim (fun _ : ℕ => true) (fun _ : ℕ => false)))) ∘
      ConceptToken.equivSum := by
    funext t; cases t <;> rfl
  rw [h]
  exact (ComputableInPolyTime.sumElim (.const false)
    (ComputableInPolyTime.sumElim (.const false)
      (ComputableInPolyTime.sumElim (.const true) (.const false)))).comp
    computableInPolyTime_toSum

@[fun_prop]
theorem computableInPolyTime_getVar? :
    ComputableInPolyTime ConceptToken.getVar? encToken (encOption encNat) := by
  have h : ConceptToken.getVar? = (Sum.elim (fun _ : Bool => (none : Option ℕ))
      (Sum.elim (fun _ : ℕ => (none : Option ℕ))
        (Sum.elim (fun X : ℕ => some X) (fun _ : ℕ => (none : Option ℕ))))) ∘
      ConceptToken.equivSum := by
    funext t; cases t <;> rfl
  rw [h]
  exact (ComputableInPolyTime.sumElim (.const none)
    (ComputableInPolyTime.sumElim (.const none)
      (ComputableInPolyTime.sumElim (by fun_prop) (.const none)))).comp
    computableInPolyTime_toSum

@[fun_prop]
theorem computableInPolyTime_getExistsR? :
    ComputableInPolyTime ConceptToken.getExistsR? encToken (encOption encNat) := by
  have h : ConceptToken.getExistsR? = (Sum.elim (fun _ : Bool => (none : Option ℕ))
      (Sum.elim (fun _ : ℕ => (none : Option ℕ))
        (Sum.elim (fun _ : ℕ => (none : Option ℕ)) (fun r : ℕ => some r)))) ∘
      ConceptToken.equivSum := by
    funext t; cases t <;> rfl
  rw [h]
  exact (ComputableInPolyTime.sumElim (.const none)
    (ComputableInPolyTime.sumElim (.const none)
      (ComputableInPolyTime.sumElim (.const none) (by fun_prop)))).comp
    computableInPolyTime_toSum

@[fun_prop]
theorem computableInPolyTime_mkVar :
    ComputableInPolyTime ConceptToken.var encNat encToken := by
  have h : ConceptToken.var = ConceptToken.equivSum.symm ∘
      (Sum.inr ∘ Sum.inr ∘ Sum.inl) := rfl
  rw [h]
  exact computableInPolyTime_ofSum.comp
    ((ComputableInPolyTime.sumInr encBool _).comp
      ((ComputableInPolyTime.sumInr encNat _).comp
        (ComputableInPolyTime.sumInl encNat encNat)))

@[fun_prop]
theorem computableInPolyTime_mkExistsR :
    ComputableInPolyTime ConceptToken.existsR encNat encToken := by
  have h : ConceptToken.existsR = ConceptToken.equivSum.symm ∘
      (Sum.inr ∘ Sum.inr ∘ Sum.inr) := rfl
  rw [h]
  exact computableInPolyTime_ofSum.comp
    ((ComputableInPolyTime.sumInr encBool _).comp
      ((ComputableInPolyTime.sumInr encNat _).comp
        (ComputableInPolyTime.sumInr encNat encNat)))

/-! ### Prefix Extraction, Subconcepts, Top-Level Conjuncts, and Substitutions on Tokens -/

/-- Step function for computing the length of the leading complete concept in a token list. -/
@[expose] def prefixLenStep (st : ℕ × ℕ) (t : ConceptToken) : ℕ × ℕ :=
  if st.1 == 0 then st else (st.1 - 1 + t.arity, st.2 + 1)

/-- Length of the leading complete Polish-notation concept in `ts`. -/
@[expose] def prefixLen (ts : List ConceptToken) : ℕ :=
  (ts.foldl prefixLenStep (1, 0)).2

/-- Extract the leading complete Polish-notation concept from `ts`. -/
@[expose] def extractPrefix (ts : List ConceptToken) : List ConceptToken :=
  ts.take (prefixLen ts)

/-- All subconcepts of a Polish-notation concept `ts`, in prefix order. -/
@[expose] def subTokens (ts : List ConceptToken) : List (List ConceptToken) :=
  (List.range ts.length).map fun i => extractPrefix (ts.drop i)

@[simp] theorem length_subTokens (ts : List ConceptToken) :
    (subTokens ts).length = ts.length := by
  simp [subTokens]

private theorem foldl_prefixLenStep_zero (ts : List ConceptToken) (m : ℕ) :
    ts.foldl prefixLenStep (0, m) = (0, m) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [prefixLenStep] using ih

theorem foldl_prefixLenStep_toTokens (C : ELXConcept ℕ ℕ ℕ) (k m : ℕ) :
    (toTokens C).foldl prefixLenStep (k + 1, m) = (k, m + (toTokens C).length) := by
  induction C generalizing k m with
  | top | atom _ | var _ => simp [prefixLenStep, ConceptToken.arity]
  | existsR r C ih =>
    simp only [toTokens_existsR, List.foldl_cons, prefixLenStep, beq_iff_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      ConceptToken.arity, List.length_cons]
    rw [ih k (m + 1)]
    congr 1
    omega
  | and C D ihC ihD =>
    simp only [toTokens_and, List.foldl_cons, prefixLenStep, beq_iff_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      ConceptToken.arity, List.foldl_append, List.length_cons, List.length_append]
    rw [show k + 2 = (k + 1) + 1 by omega, ihC (k + 1) (m + 1), ihD k]
    congr 1
    omega

theorem prefixLen_toTokens_append (C : ELXConcept ℕ ℕ ℕ) (rest : List ConceptToken) :
    prefixLen (toTokens C ++ rest) = (toTokens C).length := by
  simp only [prefixLen, List.foldl_append, foldl_prefixLenStep_toTokens C 0 0,
    Nat.zero_add, foldl_prefixLenStep_zero]

theorem extractPrefix_toTokens_append (C : ELXConcept ℕ ℕ ℕ) (rest : List ConceptToken) :
    extractPrefix (toTokens C ++ rest) = toTokens C := by
  simp only [extractPrefix, prefixLen_toTokens_append, List.take_left]

private theorem drop_toTokens_exists_subconcept (C : ELXConcept ℕ ℕ ℕ) :
    ∀ i < (toTokens C).length,
      ∃ D ∈ C.subconcepts, ∃ rest, (toTokens C).drop i = toTokens D ++ rest := by
  induction C with
  | top | atom _ | var _ =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨_, ELXConcept.self_mem_subconcepts _, [], by simp⟩
  | existsR r C ih =>
    intro i hi
    cases i with
    | zero => exact ⟨_, ELXConcept.self_mem_subconcepts _, [], by simp⟩
    | succ j =>
      simp only [toTokens_existsR, List.length_cons] at hi
      rcases ih j (by omega) with ⟨D, hD, rest, hdrop⟩
      exact ⟨D, by simp [hD], rest, by simpa [toTokens_existsR] using hdrop⟩
  | and C₁ C₂ ih₁ ih₂ =>
    intro i hi
    cases i with
    | zero => exact ⟨_, ELXConcept.self_mem_subconcepts _, [], by simp⟩
    | succ j =>
      simp only [toTokens_and, List.length_cons, List.length_append] at hi
      by_cases hj : j < (toTokens C₁).length
      · rcases ih₁ j hj with ⟨D, hD, rest, hdrop⟩
        refine ⟨D, by simp [hD], rest ++ toTokens C₂, ?_⟩
        simp only [toTokens_and, List.drop_succ_cons, List.drop_append_of_le_length hj.le,
          hdrop, List.append_assoc]
      · have hj₂ : j - (toTokens C₁).length < (toTokens C₂).length := by omega
        rcases ih₂ (j - (toTokens C₁).length) hj₂ with ⟨D, hD, rest, hdrop⟩
        refine ⟨D, by simp [hD], rest, ?_⟩
        simp only [toTokens_and, List.drop_succ_cons, List.drop_append,
          List.drop_of_length_le (Nat.le_of_not_lt hj), List.nil_append, hdrop]

private theorem exists_drop_toTokens_of_mem_subconcepts {C D : ELXConcept ℕ ℕ ℕ}
    (hD : D ∈ C.subconcepts) :
    ∃ i < (toTokens C).length, ∃ rest, (toTokens C).drop i = toTokens D ++ rest := by
  induction C with
  | top | atom _ | var _ =>
    simp only [ELXConcept.subconcepts_top, ELXConcept.subconcepts_atom, ELXConcept.subconcepts_var,
      Set.mem_singleton_iff] at hD
    subst hD
    exact ⟨0, by simp, [], by simp⟩
  | existsR r C ih =>
    simp only [ELXConcept.subconcepts_existsR, Set.mem_insert_iff] at hD
    rcases hD with rfl | hD
    · exact ⟨0, by simp, [], by simp⟩
    · rcases ih hD with ⟨i, hi, rest, hdrop⟩
      exact ⟨i + 1, by simp; omega, rest, by simpa [toTokens_existsR] using hdrop⟩
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [ELXConcept.subconcepts_and, Set.mem_insert_iff, Set.mem_union] at hD
    rcases hD with rfl | h₁ | h₂
    · exact ⟨0, by simp, [], by simp⟩
    · rcases ih₁ h₁ with ⟨i, hi, rest, hdrop⟩
      refine ⟨i + 1, by simp; omega, rest ++ toTokens C₂, ?_⟩
      simp only [toTokens_and, List.drop_succ_cons, List.drop_append_of_le_length hi.le,
        hdrop, List.append_assoc]
    · rcases ih₂ h₂ with ⟨i, hi, rest, hdrop⟩
      refine ⟨1 + (toTokens C₁).length + i, by simp; omega, rest, ?_⟩
      rw [show 1 + (toTokens C₁).length + i = ((toTokens C₁).length + i) + 1 by omega]
      simp only [toTokens_and, List.drop_succ_cons, List.drop_append,
        List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, hdrop]

/-- Exact characterization of `subTokens (toTokens C)`: its elements are precisely the Polish
encodings of the subconcepts of `C`. -/
theorem mem_subTokens_iff (C : ELXConcept ℕ ℕ ℕ) (u : List ConceptToken) :
    u ∈ subTokens (toTokens C) ↔ ∃ D ∈ C.subconcepts, u = toTokens D := by
  simp only [subTokens, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases drop_toTokens_exists_subconcept C i hi with ⟨D, hD, rest, hdrop⟩
    exact ⟨D, hD, by rw [hdrop, extractPrefix_toTokens_append]⟩
  · rintro ⟨D, hD, rfl⟩
    rcases exists_drop_toTokens_of_mem_subconcepts hD with ⟨i, hi, rest, hdrop⟩
    exact ⟨i, hi, by rw [hdrop, extractPrefix_toTokens_append]⟩

theorem prefixLen_le_length (ts : List ConceptToken) : prefixLen ts ≤ ts.length := by
  have hinv : ∀ (l : List ConceptToken) (a b : ℕ),
      (l.foldl prefixLenStep (a, b)).2 ≤ b + l.length := by
    intro l
    induction l with
    | nil => intro a b; simp
    | cons t l ih =>
      intro a b
      simp only [List.foldl_cons, prefixLenStep, List.length_cons]
      split_ifs
      · exact (ih a b).trans (by omega)
      · exact (ih _ (b + 1)).trans (by omega)
  simpa [prefixLen] using hinv ts 1 0

@[fun_prop]
theorem computableInPolyTime_prefixLen :
    ComputableInPolyTime prefixLen encTokens encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ConceptToken => prefixLenStep p.1 p.2)
      (encPair (encPair encUnary encUnary) encToken) (encPair encUnary encUnary) := by
    unfold prefixLenStep
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ConceptToken => p.1.1 == 0)
        (encPair (encPair encUnary encUnary) encToken) encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (.const 0)
    have hbr : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ConceptToken => (p.1.1 - 1 + p.2.arity, p.1.2 + 1))
        (encPair (encPair encUnary encUnary) encToken) (encPair encUnary encUnary) := by
      refine ComputableInPolyTime.pair (enc₁ := encUnary) (enc₂ := encUnary) ?_ ?_
      · exact ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_sub' (by fun_prop) (.const 1))
          (computableInPolyTime_tokenArity.comp (ComputableInPolyTime.snd _ _))
      · exact ComputableInPolyTime.unary_add' (by fun_prop) (.const 1)
    exact ComputableInPolyTime.ite' hcond (by fun_prop) hbr
  have hspec := ComputableInPolyTime.foldl_spec (encIn := encTokens) (encA := encToken)
    (encB := encPair encUnary encUnary) (encL := encTokens)
    (list := id) (init := fun _ => (1, 0)) (step := prefixLenStep)
    .id' (.const (1, 0)) hstep
    (fun _ consumed st => st.1 ≤ 1 + consumed.length ∧ st.2 ≤ consumed.length)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun _ consumed st t _ hst => by
      simp only [prefixLenStep, List.length_append, List.length_singleton]
      split_ifs with h0
      · exact ⟨by omega, by omega⟩
      · have har : t.arity ≤ 2 := by cases t <;> simp [ConceptToken.arity]
        have hpos : 1 ≤ st.1 := by
          have : st.1 ≠ 0 := by simpa using h0
          omega
        exact ⟨by omega, by omega⟩)
    (size := fun ts => 3 * ts.length + 5)
    (by
      have hlen : ComputableInPolyTime (fun ts : List ConceptToken => 3 * ts.length + 5)
          encTokens encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 3) (by fun_prop)) (.const 5)
      exact hlen.polyBounded)
    (fun ts consumed st hpref hst => by
      have hcl : consumed.length ≤ ts.length := hpref.length_le
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact (ComputableInPolyTime.snd encUnary encUnary).comp hspec.1

@[fun_prop]
theorem computableInPolyTime_extractPrefix :
    ComputableInPolyTime extractPrefix encTokens encTokens :=
  ComputableInPolyTime.listTakeWithInput .id' computableInPolyTime_prefixLen

@[fun_prop]
theorem computableInPolyTime_subTokens :
    ComputableInPolyTime subTokens encTokens (encList encTokens) := by
  unfold subTokens
  have hrange : ComputableInPolyTime (fun ts : List ConceptToken => List.range ts.length)
      encTokens (encList encUnary) := by fun_prop
  refine ComputableInPolyTime.mapWithInput hrange ?_
  exact computableInPolyTime_extractPrefix.comp
    (ComputableInPolyTime.listDropWithInput (by fun_prop) (by fun_prop))

/-! ### Top-Level Conjuncts on Polish Tokens -/

/-- The list of top-level non-conjunction conjuncts of an `ELX` concept. -/
@[expose] def ELXConcept.conjunctList {NC NR NX : Type*} :
    ELXConcept NC NR NX → List (ELXConcept NC NR NX)
  | .and C D => C.conjunctList ++ D.conjunctList
  | C => [C]

@[simp] theorem ELXConcept.conjunctList_top {NC NR NX : Type*} :
    (ELXConcept.top : ELXConcept NC NR NX).conjunctList = [.top] := rfl
@[simp] theorem ELXConcept.conjunctList_atom {NC NR NX : Type*} (A : NC) :
    (ELXConcept.atom A : ELXConcept NC NR NX).conjunctList = [.atom A] := rfl
@[simp] theorem ELXConcept.conjunctList_var {NC NR NX : Type*} (X : NX) :
    (ELXConcept.var X : ELXConcept NC NR NX).conjunctList = [.var X] := rfl
@[simp] theorem ELXConcept.conjunctList_and {NC NR NX : Type*} (C D : ELXConcept NC NR NX) :
    (ELXConcept.and C D).conjunctList = C.conjunctList ++ D.conjunctList := rfl
@[simp] theorem ELXConcept.conjunctList_existsR {NC NR NX : Type*} (r : NR)
    (C : ELXConcept NC NR NX) :
    (ELXConcept.existsR r C).conjunctList = [.existsR r C] := rfl

/-- Step function for detecting top-level conjunct boundaries in Polish notation. -/
@[expose] def remStep (rem : ℕ) (t : ConceptToken) : ℕ :=
  if rem == 0 then
    if t == .and then 0 else t.arity
  else
    rem - 1 + t.arity

/-- Top-level conjuncts of a Polish-notation concept `ts`. -/
@[expose] def topConjuncts (ts : List ConceptToken) : List (List ConceptToken) :=
  ((List.range ts.length).filter fun i =>
    ((ts.take i).foldl remStep 0 == 0) && !(ts.getD i .top == .and)).map
    fun i => extractPrefix (ts.drop i)

private theorem foldl_remStep_pos (C : ELXConcept ℕ ℕ ℕ) (k : ℕ) :
    (toTokens C).foldl remStep (k + 1) = k := by
  induction C generalizing k with
  | top | atom _ | var _ => simp [remStep, ConceptToken.arity]
  | existsR r C ih =>
    simp only [toTokens_existsR, List.foldl_cons, remStep, beq_iff_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      ConceptToken.arity]
    exact ih k
  | and C D ihC ihD =>
    simp only [toTokens_and, List.foldl_cons, remStep, beq_iff_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      ConceptToken.arity, List.foldl_append]
    rw [show k + 2 = (k + 1) + 1 by omega, ihC (k + 1), ihD k]

theorem foldl_remStep_toTokens (C : ELXConcept ℕ ℕ ℕ) :
    (toTokens C).foldl remStep 0 = 0 := by
  cases C with
  | top | atom _ | var _ => rfl
  | existsR r C => exact foldl_remStep_pos C 0
  | and C D =>
    simp only [toTokens_and, List.foldl_cons, remStep, beq_self_eq_true, ↓reduceIte,
      List.foldl_append]
    rw [foldl_remStep_toTokens C, foldl_remStep_toTokens D]

private theorem foldl_remStep_take_pos (C : ELXConcept ℕ ℕ ℕ) (k : ℕ) :
    ∀ j, j < (toTokens C).length → 0 < ((toTokens C).take j).foldl remStep (k + 1) := by
  induction C generalizing k with
  | top | atom _ | var _ =>
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp
  | existsR r C ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ j' =>
      simp only [toTokens_existsR, List.length_cons] at hj
      simp only [toTokens_existsR, List.take_succ_cons, List.foldl_cons, remStep,
        beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ConceptToken.arity]
      exact ih k j' (by omega)
  | and C₁ C₂ ih₁ ih₂ =>
    intro j hj
    cases j with
    | zero => simp
    | succ j' =>
      simp only [toTokens_and, List.length_cons, List.length_append] at hj
      simp only [toTokens_and, List.take_succ_cons, List.foldl_cons, remStep,
        beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ConceptToken.arity]
      by_cases h1 : j' < (toTokens C₁).length
      · rw [List.take_append_of_le_length h1.le, show k + 2 = (k + 1) + 1 by omega]
        exact ih₁ (k + 1) j' h1
      · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt h1),
          List.foldl_append, show k + 2 = (k + 1) + 1 by omega, foldl_remStep_pos C₁ (k + 1)]
        exact ih₂ k (j' - (toTokens C₁).length) (by omega)

private theorem topConjuncts_append_eq {u v : List ConceptToken}
    (hu : u.foldl remStep 0 = 0)
    (hext : ∀ i < u.length, ((u.take i).foldl remStep 0 == 0) && !(u.getD i .top == .and) = true →
      extractPrefix ((u ++ v).drop i) = extractPrefix (u.drop i)) :
    topConjuncts (u ++ v) = topConjuncts u ++ topConjuncts v := by
  unfold topConjuncts
  rw [List.length_append, List.range_add, List.filter_append, List.map_append]
  congr 1
  · have hfilt : (List.range u.length).filter (fun i =>
        (((u ++ v).take i).foldl remStep 0 == 0) && !((u ++ v).getD i .top == .and)) =
        (List.range u.length).filter (fun i =>
          ((u.take i).foldl remStep 0 == 0) && !(u.getD i .top == .and)) := by
      apply List.filter_congr
      intro i hi
      rw [List.mem_range] at hi
      rw [List.take_append_of_le_length hi.le]
      have hget : (u ++ v).getD i .top = u.getD i .top := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rw [hget]
    rw [hfilt]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_filter, List.mem_range] at hi
    exact hext i hi.1 hi.2
  · rw [List.filter_map, List.map_map]
    have hfilt : (List.range v.length).filter (fun j =>
        (((u ++ v).take (u.length + j)).foldl remStep 0 == 0) &&
          !((u ++ v).getD (u.length + j) .top == .and)) =
        (List.range v.length).filter (fun j =>
          ((v.take j).foldl remStep 0 == 0) && !(v.getD j .top == .and)) := by
      apply List.filter_congr
      intro j hj
      rw [List.mem_range] at hj
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.foldl_append, hu]
      have hget : (u ++ v).getD (u.length + j) .top = v.getD j .top := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
      rw [hget]
    simp only [Function.comp_def]
    rw [hfilt]
    apply List.map_congr_left
    intro j _
    rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.nil_append]

private theorem topConjuncts_nonAnd {C : ELXConcept ℕ ℕ ℕ}
    (hC : ∀ C₁ C₂, C ≠ .and C₁ C₂) :
    topConjuncts (toTokens C) = [toTokens C] := by
  cases C with
  | top | atom _ | var _ => simp [topConjuncts, extractPrefix, prefixLen, prefixLenStep]
  | and C₁ C₂ => exact (hC C₁ C₂ rfl).elim
  | existsR r C =>
    unfold topConjuncts
    have hfilt : (List.range (toTokens (.existsR r C)).length).filter (fun i =>
        (((toTokens (.existsR r C)).take i).foldl remStep 0 == 0) &&
          !((toTokens (.existsR r C)).getD i .top == .and)) = [0] := by
      rw [toTokens_existsR, List.length_cons, List.range_succ_eq_map, List.filter_cons]
      have h0 : ((((ConceptToken.existsR r :: toTokens C).take 0).foldl remStep 0 == 0) &&
          !((ConceptToken.existsR r :: toTokens C).getD 0 .top == .and)) = true := by
        simp
      simp only [h0, ↓reduceIte, List.filter_map]
      have hempty : (List.range (toTokens C).length).filter (fun j =>
          (((ConceptToken.existsR r :: toTokens C).take (j + 1)).foldl remStep 0 == 0) &&
            !((ConceptToken.existsR r :: toTokens C).getD (j + 1) .top == .and)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        rw [List.mem_range] at hj
        simp only [List.take_succ_cons, List.foldl_cons, remStep, beq_self_eq_true, ↓reduceIte,
          reduceCtorEq, ConceptToken.arity, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨hzero, -⟩
        have hpos := foldl_remStep_take_pos C 0 j hj
        rw [Nat.zero_add] at hpos
        omega
      simp only [Function.comp_def]
      rw [hempty]
      rfl
    rw [hfilt]
    simp only [List.map_cons, List.map_nil, List.drop_zero]
    have hpre := extractPrefix_toTokens_append (C := .existsR r C) (rest := [])
    simp only [List.append_nil] at hpre
    rw [hpre]

/-- Exact correspondence: `topConjuncts (toTokens C)` lists the Polish encodings of all
top-level non-conjunction conjuncts of `C`. -/
theorem topConjuncts_toTokens (C : ELXConcept ℕ ℕ ℕ) :
    topConjuncts (toTokens C) = C.conjunctList.map toTokens := by
  induction C with
  | top | atom _ | var _ =>
    exact topConjuncts_nonAnd fun _ _ h => nomatch h
  | existsR r C =>
    exact topConjuncts_nonAnd fun _ _ h => nomatch h
  | and C₁ C₂ ih₁ ih₂ =>
    have hcons : topConjuncts (.and :: (toTokens C₁ ++ toTokens C₂)) =
        topConjuncts (toTokens C₁ ++ toTokens C₂) := by
      have := topConjuncts_append_eq (u := [.and]) (v := toTokens C₁ ++ toTokens C₂)
        (by rfl) (by
          intro i hi hcond
          simp only [List.length_singleton, Nat.lt_one_iff] at hi
          subst hi
          simp at hcond)
      simpa [topConjuncts] using this
    rw [toTokens_and, hcons]
    have happ := topConjuncts_append_eq (u := toTokens C₁) (v := toTokens C₂)
      (foldl_remStep_toTokens C₁) (by
        intro i hi _
        rcases drop_toTokens_exists_subconcept C₁ i hi with ⟨D, -, rest, hdrop⟩
        rw [List.drop_append_of_le_length hi.le, hdrop, List.append_assoc,
          extractPrefix_toTokens_append, extractPrefix_toTokens_append])
    rw [happ, ih₁, ih₂]
    simp [ELXConcept.conjunctList]

@[fun_prop]
theorem computableInPolyTime_remFold :
    ComputableInPolyTime (fun ts : List ConceptToken => ts.foldl remStep 0)
      encTokens encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ConceptToken => remStep p.1 p.2)
      (encPair encUnary encToken) encUnary := by
    unfold remStep
    have h0 : ComputableInPolyTime (fun p : ℕ × ConceptToken => p.1 == 0)
        (encPair encUnary encToken) encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (.const 0)
    have hand : ComputableInPolyTime (fun p : ℕ × ConceptToken => p.2 == .and)
        (encPair encUnary encToken) encBool := by fun_prop
    have harity : ComputableInPolyTime (fun p : ℕ × ConceptToken => p.2.arity)
        (encPair encUnary encToken) encUnary :=
      computableInPolyTime_tokenArity.comp (ComputableInPolyTime.snd encUnary encToken)
    have hbr0 : ComputableInPolyTime
        (fun p : ℕ × ConceptToken => if p.2 == .and then 0 else p.2.arity)
        (encPair encUnary encToken) encUnary :=
      ComputableInPolyTime.ite' hand (.const 0) harity
    have hbr1 : ComputableInPolyTime
        (fun p : ℕ × ConceptToken => p.1 - 1 + p.2.arity)
        (encPair encUnary encToken) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_sub' (by fun_prop) (.const 1)) harity
    exact ComputableInPolyTime.ite' h0 hbr0 hbr1
  have hspec := ComputableInPolyTime.foldl_spec (encIn := encTokens) (encA := encToken)
    (encB := encUnary) (encL := encTokens)
    (list := id) (init := fun _ => 0) (step := remStep)
    .id' (.const 0) hstep
    (fun _ consumed rem => rem ≤ 2 * consumed.length)
    (fun _ => le_rfl)
    (fun _ consumed rem t _ hrem => by
      simp only [remStep, List.length_append, List.length_singleton]
      have har : t.arity ≤ 2 := by cases t <;> simp [ConceptToken.arity]
      split_ifs <;> omega)
    (size := fun ts => 2 * ts.length)
    (by
      have hlen : ComputableInPolyTime (fun ts : List ConceptToken => 2 * ts.length)
          encTokens encUnary :=
        ComputableInPolyTime.unary_mul' (.const 2) (by fun_prop)
      exact hlen.polyBounded)
    (fun ts consumed rem hpref hrem => by
      have hcl : consumed.length ≤ ts.length := hpref.length_le
      simp only [encUnary_apply, List.length_replicate]
      omega)
  exact hspec.1

@[fun_prop]
theorem computableInPolyTime_topConjuncts :
    ComputableInPolyTime topConjuncts encTokens (encList encTokens) := by
  unfold topConjuncts
  have hrange : ComputableInPolyTime (fun ts : List ConceptToken => List.range ts.length)
      encTokens (encList encUnary) := by fun_prop
  have hpred : ComputableInPolyTime
      (fun p : List ConceptToken × ℕ =>
        ((p.1.take p.2).foldl remStep 0 == 0) && !(p.1.getD p.2 ConceptToken.top == .and))
      (encPair encTokens encUnary) encBool := by
    have htake : ComputableInPolyTime (fun p : List ConceptToken × ℕ => p.1.take p.2)
        (encPair encTokens encUnary) encTokens :=
      ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.fst encTokens encUnary)
        (ComputableInPolyTime.snd encTokens encUnary)
    have hrem0 : ComputableInPolyTime
        (fun p : List ConceptToken × ℕ => (p.1.take p.2).foldl remStep 0 == 0)
        (encPair encTokens encUnary) encBool :=
      ComputableInPolyTime.unary_beq (computableInPolyTime_remFold.comp htake) (.const 0)
    have hget : ComputableInPolyTime
        (fun p : List ConceptToken × ℕ => p.1.getD p.2 ConceptToken.top)
        (encPair encTokens encUnary) encToken :=
      ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.fst encTokens encUnary)
        (ComputableInPolyTime.snd encTokens encUnary) ConceptToken.top
    have hnotand : ComputableInPolyTime
        (fun p : List ConceptToken × ℕ => !(p.1.getD p.2 ConceptToken.top == .and))
        (encPair encTokens encUnary) encBool := by
      have heq : ComputableInPolyTime
          (fun p : List ConceptToken × ℕ => p.1.getD p.2 ConceptToken.top == .and)
          (encPair encTokens encUnary) encBool := by fun_prop
      exact ComputableInPolyTime.bool_not.comp heq
    exact ComputableInPolyTime.bool_and.comp (hrem0.prod hnotand)
  have hfilt : ComputableInPolyTime
      (fun ts : List ConceptToken => (List.range ts.length).filter fun i =>
        ((ts.take i).foldl remStep 0 == 0) && !(ts.getD i ConceptToken.top == .and))
      encTokens (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange hpred
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact computableInPolyTime_extractPrefix.comp
    (ComputableInPolyTime.listDropWithInput (by fun_prop) (by fun_prop))

/-! ### Single-Variable Substitution and `⊤`-Substitution on Tokens -/

/-- Replace every occurrence of variable `X` in `ts` with token list `E`. -/
@[expose] def substVarTokens (X : ℕ) (E ts : List ConceptToken) : List ConceptToken :=
  ts.flatMap fun t => if t == .var X then E else [t]

theorem substVarTokens_toTokens (X : ℕ) (E C : ELXConcept ℕ ℕ ℕ) :
    substVarTokens X (toTokens E) (toTokens C) =
      toTokens (C.subst (fun Y => if Y = X then E else .var Y)) := by
  induction C with
  | top | atom _ => simp [substVarTokens]
  | var Y =>
    simp only [toTokens_var, substVarTokens, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ELXConcept.subst_var, beq_iff_eq, ConceptToken.var.injEq]
    split_ifs <;> rfl
  | existsR r C ih =>
    simp only [toTokens_existsR, substVarTokens, List.flatMap_cons, reduceCtorEq,
      beq_iff_eq, ↓reduceIte, List.singleton_append, ELXConcept.subst_existsR] at ih ⊢
    exact congrArg _ ih
  | and C D ihC ihD =>
    simp only [toTokens_and, substVarTokens, List.flatMap_cons, List.flatMap_append,
      reduceCtorEq, beq_iff_eq, ↓reduceIte, List.singleton_append, ELXConcept.subst_and]
      at ihC ihD ⊢
    rw [ihC, ihD]

@[fun_prop]
theorem computableInPolyTime_substVarTokens :
    ComputableInPolyTime
      (fun p : (ℕ × List ConceptToken) × List ConceptToken =>
        substVarTokens p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encTokens) encTokens) encTokens := by
  unfold substVarTokens
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × List ConceptToken) × List ConceptToken) × ConceptToken =>
        q.2 == .var q.1.1.1)
      (encPair (encPair (encPair encNat encTokens) encTokens) encToken) encBool := by fun_prop
  have hsnd : ComputableInPolyTime
      (fun q : ((ℕ × List ConceptToken) × List ConceptToken) × ConceptToken => q.2)
      (encPair (encPair (encPair encNat encTokens) encTokens) encToken) encToken :=
    ComputableInPolyTime.snd _ _
  have hsing : ComputableInPolyTime
      (fun q : ((ℕ × List ConceptToken) × List ConceptToken) × ConceptToken => [q.2])
      (encPair (encPair (encPair encNat encTokens) encTokens) encToken) encTokens :=
    (ComputableInPolyTime.cons encToken).comp (hsnd.prod (.const []))
  exact ComputableInPolyTime.ite' hcond (by fun_prop) hsing

/-- Replace every concept variable other than `keep` (all variables if `keep = none`) by `.top`. -/
@[expose] def substOtherTopTokens (keep : Option ℕ) (ts : List ConceptToken) :
    List ConceptToken :=
  ts.map fun t =>
    if t.isVar then
      if t.getVar? == keep then t else .top
    else t

theorem substOtherTopTokens_toTokens (keep : Option ℕ) (C : ELXConcept ℕ ℕ ℕ) :
    substOtherTopTokens keep (toTokens C) =
      toTokens (C.subst (fun Y => if some Y = keep then .var Y else .top)) := by
  induction C with
  | top | atom _ => simp [substOtherTopTokens, ConceptToken.isVar]
  | var Y =>
    simp only [toTokens_var, substOtherTopTokens, List.map_cons, List.map_nil,
      ConceptToken.isVar, ConceptToken.getVar?, ↓reduceIte, beq_iff_eq, ELXConcept.subst_var]
    split_ifs <;> rfl
  | existsR r C ih =>
    simp only [toTokens_existsR, substOtherTopTokens, List.map_cons, ConceptToken.isVar,
      Bool.false_eq_true, ↓reduceIte, ELXConcept.subst_existsR] at ih ⊢
    exact congrArg _ ih
  | and C D ihC ihD =>
    simp only [toTokens_and, substOtherTopTokens, List.map_cons, List.map_append,
      ConceptToken.isVar, Bool.false_eq_true, ↓reduceIte, ELXConcept.subst_and] at ihC ihD ⊢
    rw [ihC, ihD]

@[fun_prop]
theorem computableInPolyTime_substOtherTopTokens :
    ComputableInPolyTime
      (fun p : Option ℕ × List ConceptToken => substOtherTopTokens p.1 p.2)
      (encPair (encOption encNat) encTokens) encTokens := by
  unfold substOtherTopTokens
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have hkeep : ComputableInPolyTime
      (fun q : (Option ℕ × List ConceptToken) × ConceptToken => q.1.1)
      (encPair (encPair (encOption encNat) encTokens) encToken) (encOption encNat) :=
    (ComputableInPolyTime.fst (encOption encNat) encTokens).comp
      (ComputableInPolyTime.fst (encPair (encOption encNat) encTokens) encToken)
  have hvar : ComputableInPolyTime
      (fun q : (Option ℕ × List ConceptToken) × ConceptToken => q.2.getVar?)
      (encPair (encPair (encOption encNat) encTokens) encToken) (encOption encNat) :=
    computableInPolyTime_getVar?.comp (ComputableInPolyTime.snd _ _)
  have heq : ComputableInPolyTime
      (fun q : (Option ℕ × List ConceptToken) × ConceptToken => q.2.getVar? == q.1.1)
      (encPair (encPair (encOption encNat) encTokens) encToken) encBool :=
    ComputableInPolyTime.beq hvar hkeep
  have hinner : ComputableInPolyTime
      (fun q : (Option ℕ × List ConceptToken) × ConceptToken =>
        if q.2.getVar? == q.1.1 then q.2 else ConceptToken.top)
      (encPair (encPair (encOption encNat) encTokens) encToken) encToken :=
    ComputableInPolyTime.ite' heq (by fun_prop) (.const ConceptToken.top)
  exact ComputableInPolyTime.ite' (by fun_prop) hinner (by fun_prop)

end Papers.arxiv_2308_08252
