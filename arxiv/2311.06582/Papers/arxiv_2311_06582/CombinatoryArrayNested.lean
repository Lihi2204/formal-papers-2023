module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06582.CombinatoryArray
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested Combinatory Array Logic Terms and Flattening (`main.tex:165-167`)

This module extends `CombinatoryArray.lean` from flattened top-level `arrDefs` to arbitrary nested
combinatory array terms `CALArrayTerm` (`var`, `const`, `write`, `add`, `sub`, `smul`, `ite`) over
`(ℕ, QFLIA)` (`main.tex:165-167`), providing syntax, denotational semantics, RPN serialization,
canonical binary encodings, QFLIA combinator specifications, and the recursive/fold flattening
translation `flattenCAL` (paired with `CombinatoryArrayNestedSat.lean`,
`CombinatoryArrayNestedTermPoly.lean`, and `CombinatoryArrayNestedPolyTime.lean`).
-/

open Turing.MultiTapeTM

namespace Papers.arxiv_2311_06582

public section

/-! ### 1. Nested Combinatory Array Logic syntax and semantics -/

/-- Nested combinatory array terms over `(ℕ, QFLIA)` (`main.tex:165-167`, de Moura–Bjørner 2009):
array variables, constant arrays, stores (`write`), and pointwise LIA combinators (`add`, `sub`,
`smul`, `ite`). -/
inductive CALArrayTerm : Type
  | var (idx : ℕ)
  | const (val : ℕ)
  | write (arr : CALArrayTerm) (idx val : ℕ)
  | add (t₁ t₂ : CALArrayTerm)
  | sub (t₁ t₂ : CALArrayTerm)
  | smul (c : ℕ) (t : CALArrayTerm)
  | ite (cond : QFLIAFormula) (t₁ t₂ : CALArrayTerm)
  deriving DecidableEq, Repr

/-- Denotational semantics of a nested `CALArrayTerm` under arrays `a`, indices `p`, and
elements `v`. -/
@[expose] def CALArrayTerm.eval {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALArrayTerm → ℕ → ℕ
  | .var idx, i => if h : idx < n then a ⟨idx, h⟩ i else 0
  | .const val, _ => if h : val < e then v ⟨val, h⟩ else 0
  | .write arr idx val, i =>
      if hidx : idx < m then
        if hval : val < e then
          if i = p ⟨idx, hidx⟩ then v ⟨val, hval⟩ else arr.eval a p v i
        else 0
      else 0
  | .add t₁ t₂, i => t₁.eval a p v i + t₂.eval a p v i
  | .sub t₁ t₂, i => t₁.eval a p v i - t₂.eval a p v i
  | .smul c t, i => c * t.eval a p v i
  | .ite cond t₁ t₂, i =>
      if cond.eval (List.ofFn (appendFin (fun j => a j i) v)) then t₁.eval a p v i
      else t₂.eval a p v i

/-- Well-typedness check for a `CALArrayTerm`. -/
@[expose] def CALArrayTerm.wellFormed (n m e : ℕ) : CALArrayTerm → Bool
  | .var idx => decide (idx < n)
  | .const val => decide (val < e)
  | .write arr idx val => arr.wellFormed n m e && decide (idx < m) && decide (val < e)
  | .add t₁ t₂ => t₁.wellFormed n m e && t₂.wellFormed n m e
  | .sub t₁ t₂ => t₁.wellFormed n m e && t₂.wellFormed n m e
  | .smul _ t => t.wellFormed n m e
  | .ite _ t₁ t₂ => t₁.wellFormed n m e && t₂.wellFormed n m e

/-- Atomic formulas of nested Combinatory Array Logic. -/
inductive CALNestedAtom : Type
  | arrEq (t₁ t₂ : CALArrayTerm)
  | idxEq (p₁ p₂ : ℕ)
  | readEq (t : CALArrayTerm) (idx val : ℕ)
  | elemIneq (ineq : LinearIneq)
  deriving DecidableEq, Repr

/-- Quantifier-free Boolean combinations of `CALNestedAtom`. -/
inductive CALNestedFormula : Type
  | tt
  | ff
  | atom (a : CALNestedAtom)
  | not (φ : CALNestedFormula)
  | and (φ₁ φ₂ : CALNestedFormula)
  | or (φ₁ φ₂ : CALNestedFormula)
  deriving DecidableEq, Repr

/-- Well-typedness check for a `CALNestedAtom`. -/
@[expose] def CALNestedAtom.wellFormed (n m e : ℕ) : CALNestedAtom → Bool
  | .arrEq t₁ t₂ => t₁.wellFormed n m e && t₂.wellFormed n m e
  | .idxEq p₁ p₂ => decide (p₁ < m) && decide (p₂ < m)
  | .readEq t idx val => t.wellFormed n m e && decide (idx < m) && decide (val < e)
  | .elemIneq _ => true

/-- Semantics of a `CALNestedAtom`. -/
@[expose] def CALNestedAtom.Holds {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALNestedAtom → Prop
  | .arrEq t₁ t₂ =>
      t₁.wellFormed n m e = true ∧ t₂.wellFormed n m e = true ∧
      ∀ i : ℕ, t₁.eval a p v i = t₂.eval a p v i
  | .idxEq p₁ p₂ =>
      ∃ (h₁ : p₁ < m) (h₂ : p₂ < m), p ⟨p₁, h₁⟩ = p ⟨p₂, h₂⟩
  | .readEq t idx val =>
      t.wellFormed n m e = true ∧
      ∃ (hp : idx < m) (hv : val < e), t.eval a p v (p ⟨idx, hp⟩) = v ⟨val, hv⟩
  | .elemIneq ineq => ineq.Holds v

/-- Semantics of a `CALNestedFormula`. -/
@[expose] def CALNestedFormula.Holds {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALNestedFormula → Prop
  | .tt => True
  | .ff => False
  | .atom at0 => at0.Holds a p v
  | .not ψ => ¬ ψ.Holds a p v
  | .and ψ₁ ψ₂ => ψ₁.Holds a p v ∧ ψ₂.Holds a p v
  | .or ψ₁ ψ₂ => ψ₁.Holds a p v ∨ ψ₂.Holds a p v

/-- Nested quantifier-free Combinatory Array Logic instance (`main.tex:165-167`). -/
@[ext]
structure CALNestedInstance where
  /-- Number of base array variables `a_0, …, a_{numArrays - 1} : ℕ → ℕ`. -/
  numArrays : ℕ
  /-- Number of index variables `p_0, …, p_{numIndices - 1} : ℕ`. -/
  numIndices : ℕ
  /-- Number of element variables `v_0, …, v_{numElems - 1} : ℕ`. -/
  numElems : ℕ
  /-- Pointwise LIA relations over `(a_0(i), …, a_{numArrays - 1}(i), v_0, …, v_{numElems - 1})`. -/
  mapDefs : List QFLIAFormula
  /-- Quantifier-free formula with nested combinatory array terms. -/
  formula : CALNestedFormula
  deriving DecidableEq, Repr

/-! ### 2. RPN tokenization and canonical binary encodings -/

/-- RPN tokens for `CALArrayTerm`. -/
inductive CALTermToken : Type
  | var (idx : ℕ)
  | const (val : ℕ)
  | write (idx val : ℕ)
  | add
  | sub
  | smul (c : ℕ)
  | ite (cond : QFLIAFormula)
  deriving DecidableEq, Repr

/-- Prefix serialization of `CALArrayTerm`. -/
@[expose] def CALArrayTerm.toPN : CALArrayTerm → List CALTermToken
  | .var idx => [.var idx]
  | .const val => [.const val]
  | .write arr idx val => .write idx val :: arr.toPN
  | .add t₁ t₂ => .add :: (t₁.toPN ++ t₂.toPN)
  | .sub t₁ t₂ => .sub :: (t₁.toPN ++ t₂.toPN)
  | .smul c t => .smul c :: t.toPN
  | .ite cond t₁ t₂ => .ite cond :: (t₁.toPN ++ t₂.toPN)

/-- Reverse Polish serialization of `CALArrayTerm`. -/
@[expose] def CALArrayTerm.toRPN (t : CALArrayTerm) : List CALTermToken :=
  t.toPN.reverse

@[simp] theorem CALArrayTerm.toRPN_var (idx : ℕ) :
    (CALArrayTerm.var idx).toRPN = [.var idx] := rfl
@[simp] theorem CALArrayTerm.toRPN_const (val : ℕ) :
    (CALArrayTerm.const val).toRPN = [.const val] := rfl
@[simp] theorem CALArrayTerm.toRPN_write (arr : CALArrayTerm) (idx val : ℕ) :
    (CALArrayTerm.write arr idx val).toRPN = arr.toRPN ++ [.write idx val] := by
  simp [CALArrayTerm.toRPN, CALArrayTerm.toPN]
@[simp] theorem CALArrayTerm.toRPN_add (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.add t₁ t₂).toRPN = t₂.toRPN ++ t₁.toRPN ++ [.add] := by
  simp [CALArrayTerm.toRPN, CALArrayTerm.toPN]
@[simp] theorem CALArrayTerm.toRPN_sub (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.sub t₁ t₂).toRPN = t₂.toRPN ++ t₁.toRPN ++ [.sub] := by
  simp [CALArrayTerm.toRPN, CALArrayTerm.toPN]
@[simp] theorem CALArrayTerm.toRPN_smul (c : ℕ) (t : CALArrayTerm) :
    (CALArrayTerm.smul c t).toRPN = t.toRPN ++ [.smul c] := by
  simp [CALArrayTerm.toRPN, CALArrayTerm.toPN]
@[simp] theorem CALArrayTerm.toRPN_ite (cond : QFLIAFormula) (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.ite cond t₁ t₂).toRPN = t₂.toRPN ++ t₁.toRPN ++ [.ite cond] := by
  simp [CALArrayTerm.toRPN, CALArrayTerm.toPN]

private theorem calArrayTerm_toPN_append_inj :
    ∀ (t₁ t₂ : CALArrayTerm) (s₁ s₂ : List CALTermToken),
      t₁.toPN ++ s₁ = t₂.toPN ++ s₂ → t₁ = t₂ ∧ s₁ = s₂ := by
  intro t₁
  induction t₁ with
  | var idx =>
    intro t₂ s₁ s₂ h
    cases t₂ <;> simp only [CALArrayTerm.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      CALTermToken.var.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg CALArrayTerm.var h.1, h.2⟩
  | const val =>
    intro t₂ s₁ s₂ h
    cases t₂ <;> simp only [CALArrayTerm.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      CALTermToken.const.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg CALArrayTerm.const h.1, h.2⟩
  | write arr idx val ih =>
    intro t₂ s₁ s₂ h
    cases t₂ <;> simp only [CALArrayTerm.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      CALTermToken.write.injEq, reduceCtorEq, false_and] at h
    obtain ⟨⟨rfl, rfl⟩, hrest⟩ := h
    obtain ⟨rfl, rfl⟩ := ih _ s₁ s₂ hrest; exact ⟨rfl, rfl⟩
  | add a b iha ihb =>
    intro t₂ s₁ s₂ h
    cases t₂ <;> simp only [CALArrayTerm.toPN, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, h2⟩ := iha _ (b.toPN ++ s₁) _ h
    obtain ⟨rfl, rfl⟩ := ihb _ s₁ s₂ h2; exact ⟨rfl, rfl⟩
  | sub a b iha ihb =>
    intro t₂ s₁ s₂ h
    cases t₂ <;> simp only [CALArrayTerm.toPN, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, h2⟩ := iha _ (b.toPN ++ s₁) _ h
    obtain ⟨rfl, rfl⟩ := ihb _ s₁ s₂ h2; exact ⟨rfl, rfl⟩
  | smul c t ih =>
    intro t₂ s₁ s₂ h
    cases t₂ <;> simp only [CALArrayTerm.toPN, List.cons_append, List.nil_append, List.cons.injEq,
      CALTermToken.smul.injEq, reduceCtorEq, false_and] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨rfl, rfl⟩ := ih _ s₁ s₂ hrest; exact ⟨rfl, rfl⟩
  | ite cond a b iha ihb =>
    intro t₂ s₁ s₂ h
    cases t₂ <;> simp only [CALArrayTerm.toPN, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, CALTermToken.ite.injEq, reduceCtorEq, false_and] at h
    obtain ⟨rfl, h1⟩ := h
    obtain ⟨rfl, h2⟩ := iha _ (b.toPN ++ s₁) _ h1
    obtain ⟨rfl, rfl⟩ := ihb _ s₁ s₂ h2; exact ⟨rfl, rfl⟩

/-- Canonical binary encoding of `CALTermToken`. -/
@[expose] def encCALTermToken : CALTermToken ↪ List Bool :=
  let encBody := encPair (encPair encUnary encUnary) encQFLIA
  ⟨fun tok =>
      match tok with
      | .var idx => encPair encUnary encBody (0, ((idx, 0), .tt))
      | .const val => encPair encUnary encBody (1, ((val, 0), .tt))
      | .write idx val => encPair encUnary encBody (2, ((idx, val), .tt))
      | .add => encPair encUnary encBody (3, ((0, 0), .tt))
      | .sub => encPair encUnary encBody (4, ((0, 0), .tt))
      | .smul c => encPair encUnary encBody (5, ((c, 0), .tt))
      | .ite cond => encPair encUnary encBody (6, ((0, 0), cond)),
    fun a b h => by
      cases a <;> cases b <;>
        (have hp := (encPair encUnary encBody).injective h
         simp only [Prod.mk.injEq] at hp)
      all_goals try omega
      all_goals try rfl
      · exact congrArg CALTermToken.var hp.2.1.1
      · exact congrArg CALTermToken.const hp.2.1.1
      · rw [hp.2.1.1, hp.2.1.2]
      · exact congrArg CALTermToken.smul hp.2.1.1
      · exact congrArg CALTermToken.ite hp.2.2⟩

theorem encCALTermToken_apply (tok : CALTermToken) :
    encCALTermToken tok = encPair encUnary (encPair (encPair encUnary encUnary) encQFLIA)
      (match tok with
       | .var idx => (0, ((idx, 0), .tt))
       | .const val => (1, ((val, 0), .tt))
       | .write idx val => (2, ((idx, val), .tt))
       | .add => (3, ((0, 0), .tt))
       | .sub => (4, ((0, 0), .tt))
       | .smul c => (5, ((c, 0), .tt))
       | .ite cond => (6, ((0, 0), cond))) := by cases tok <;> rfl

/-- Canonical binary encoding of `CALArrayTerm`. -/
@[expose] def encCALArrayTerm : CALArrayTerm ↪ List Bool :=
  ⟨fun t => encList encCALTermToken t.toRPN,
    fun t₁ t₂ h => by
      have hpn : t₁.toPN = t₂.toPN := List.reverse_injective ((encList encCALTermToken).injective h)
      exact (calArrayTerm_toPN_append_inj t₁ t₂ [] [] (by simpa using hpn)).1⟩

theorem encCALArrayTerm_apply (t : CALArrayTerm) :
    encCALArrayTerm t = encList encCALTermToken t.toRPN := rfl

/-- Canonical binary encoding of `CALNestedAtom`. -/
@[expose] def encCALNestedAtom : CALNestedAtom ↪ List Bool :=
  let encBody := encPair (encPair encCALArrayTerm encCALArrayTerm)
    (encPair (encPair encUnary encUnary) encLinearIneq)
  ⟨fun a =>
      match a with
      | .arrEq t₁ t₂ => encPair encUnary encBody (0, ((t₁, t₂), ((0, 0), ⟨[], 0⟩)))
      | .idxEq p₁ p₂ => encPair encUnary encBody (1, ((.var 0, .var 0), ((p₁, p₂), ⟨[], 0⟩)))
      | .readEq t idx val => encPair encUnary encBody (2, ((t, .var 0), ((idx, val), ⟨[], 0⟩)))
      | .elemIneq ineq => encPair encUnary encBody (3, ((.var 0, .var 0), ((0, 0), ineq))),
    fun a b h => by
      cases a <;> cases b <;>
        (have hp := (encPair encUnary encBody).injective h
         simp only [Prod.mk.injEq] at hp)
      all_goals try omega
      · rw [hp.2.1.1, hp.2.1.2]
      · rw [hp.2.2.1.1, hp.2.2.1.2]
      · rw [hp.2.1.1, hp.2.2.1.1, hp.2.2.1.2]
      · exact congrArg CALNestedAtom.elemIneq hp.2.2.2⟩

theorem encCALNestedAtom_apply (a : CALNestedAtom) :
    encCALNestedAtom a = encPair encUnary
      (encPair (encPair encCALArrayTerm encCALArrayTerm)
        (encPair (encPair encUnary encUnary) encLinearIneq))
      (match a with
       | .arrEq t₁ t₂ => (0, ((t₁, t₂), ((0, 0), ⟨[], 0⟩)))
       | .idxEq p₁ p₂ => (1, ((.var 0, .var 0), ((p₁, p₂), ⟨[], 0⟩)))
       | .readEq t idx val => (2, ((t, .var 0), ((idx, val), ⟨[], 0⟩)))
       | .elemIneq ineq => (3, ((.var 0, .var 0), ((0, 0), ineq)))) := by cases a <;> rfl

/-- Prefix / RPN tokens for `CALNestedFormula`. -/
inductive CALNestedToken : Type
  | tt
  | ff
  | not
  | and
  | or
  | atom (a : CALNestedAtom)
  deriving DecidableEq, Repr

/-- Prefix serialization of `CALNestedFormula`. -/
@[expose] def CALNestedFormula.toPN : CALNestedFormula → List CALNestedToken
  | .tt => [.tt]
  | .ff => [.ff]
  | .atom a => [.atom a]
  | .not ψ => .not :: ψ.toPN
  | .and ψ₁ ψ₂ => .and :: (ψ₁.toPN ++ ψ₂.toPN)
  | .or ψ₁ ψ₂ => .or :: (ψ₁.toPN ++ ψ₂.toPN)

/-- Reverse Polish serialization of `CALNestedFormula`. -/
@[expose] def CALNestedFormula.toRPN (φ : CALNestedFormula) : List CALNestedToken :=
  φ.toPN.reverse

@[simp] theorem CALNestedFormula.toRPN_not (ψ : CALNestedFormula) :
    (CALNestedFormula.not ψ).toRPN = ψ.toRPN ++ [.not] := by
  simp [CALNestedFormula.toRPN, CALNestedFormula.toPN]
@[simp] theorem CALNestedFormula.toRPN_and (ψ₁ ψ₂ : CALNestedFormula) :
    (CALNestedFormula.and ψ₁ ψ₂).toRPN = ψ₂.toRPN ++ ψ₁.toRPN ++ [.and] := by
  simp [CALNestedFormula.toRPN, CALNestedFormula.toPN]
@[simp] theorem CALNestedFormula.toRPN_or (ψ₁ ψ₂ : CALNestedFormula) :
    (CALNestedFormula.or ψ₁ ψ₂).toRPN = ψ₂.toRPN ++ ψ₁.toRPN ++ [.or] := by
  simp [CALNestedFormula.toRPN, CALNestedFormula.toPN]

theorem calNestedFormula_toPN_inj : Function.Injective CALNestedFormula.toPN := by
  have hprefix : ∀ (φ₁ φ₂ : CALNestedFormula) (r₁ r₂ : List CALNestedToken),
      φ₁.toPN ++ r₁ = φ₂.toPN ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
    intro φ₁
    induction φ₁ with
    | tt | ff =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALNestedFormula.toPN, List.cons_append, List.nil_append,
        List.cons.injEq, reduceCtorEq, false_and] at h
      exact ⟨rfl, h.2⟩
    | atom a =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALNestedFormula.toPN, List.cons_append, List.nil_append,
        List.cons.injEq, CALNestedToken.atom.injEq, reduceCtorEq, false_and] at h
      exact ⟨congrArg CALNestedFormula.atom h.1, h.2⟩
    | not ψ₁ ih =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALNestedFormula.toPN, List.cons_append, List.nil_append,
        List.cons.injEq, reduceCtorEq, false_and, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih _ _ _ h; exact ⟨rfl, rfl⟩
    | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALNestedFormula.toPN, List.cons_append, List.nil_append,
        List.append_assoc, List.cons.injEq, reduceCtorEq, false_and, true_and] at h
      obtain ⟨rfl, hrest⟩ := ih₁ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ hrest; exact ⟨rfl, rfl⟩
  intro φ₁ φ₂ h
  exact (hprefix φ₁ φ₂ [] [] (by simpa using h)).1

/-- Canonical binary encoding of `CALNestedToken`. -/
@[expose] def encCALNestedToken : CALNestedToken ↪ List Bool :=
  ⟨fun t =>
      match t with
      | .tt => encPair encUnary encCALNestedAtom (0, .idxEq 0 0)
      | .ff => encPair encUnary encCALNestedAtom (1, .idxEq 0 0)
      | .not => encPair encUnary encCALNestedAtom (2, .idxEq 0 0)
      | .and => encPair encUnary encCALNestedAtom (3, .idxEq 0 0)
      | .or => encPair encUnary encCALNestedAtom (4, .idxEq 0 0)
      | .atom a => encPair encUnary encCALNestedAtom (5, a),
    fun a b h => by
      cases a <;> cases b <;>
        (have hp := (encPair encUnary encCALNestedAtom).injective h
         simp only [Prod.mk.injEq] at hp)
      all_goals try omega
      all_goals try rfl
      exact congrArg CALNestedToken.atom hp.2⟩

theorem encCALNestedToken_apply (t : CALNestedToken) :
    encCALNestedToken t = encPair encUnary encCALNestedAtom
      (match t with
       | .tt => (0, .idxEq 0 0) | .ff => (1, .idxEq 0 0) | .not => (2, .idxEq 0 0)
       | .and => (3, .idxEq 0 0) | .or => (4, .idxEq 0 0) | .atom a => (5, a)) := by
  cases t <;> rfl

/-- Canonical binary encoding of `CALNestedFormula`. -/
@[expose] def encCALNestedFormula : CALNestedFormula ↪ List Bool :=
  ⟨fun φ => encList encCALNestedToken φ.toRPN,
    fun _ _ h => calNestedFormula_toPN_inj
      (List.reverse_injective ((encList encCALNestedToken).injective h))⟩

theorem encCALNestedFormula_apply (φ : CALNestedFormula) :
    encCALNestedFormula φ = encList encCALNestedToken φ.toRPN := rfl

/-- Canonical binary encoding of `CALNestedInstance`. -/
@[expose] def encCALNested : CALNestedInstance ↪ List Bool :=
  ⟨fun I =>
      encPair
        (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList encQFLIA) encCALNestedFormula)
        (((I.numArrays, I.numIndices), I.numElems), (I.mapDefs, I.formula)),
    fun a b h => by
      have hp := (encPair
        (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList encQFLIA) encCALNestedFormula)).injective h
      have h1 := congrArg Prod.fst hp
      have h11 := congrArg Prod.fst h1
      have h2 := congrArg Prod.snd hp
      exact CALNestedInstance.ext (congrArg Prod.fst h11) (congrArg Prod.snd h11)
        (congrArg Prod.snd h1) (congrArg Prod.fst h2) (congrArg Prod.snd h2)⟩

theorem encCALNested_apply (I : CALNestedInstance) :
    encCALNested I = encPair (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encQFLIA) encCALNestedFormula)
      (((I.numArrays, I.numIndices), I.numElems), (I.mapDefs, I.formula)) := rfl

/-- Well-typedness check for a `CALNestedToken`. -/
@[expose] def CALNestedToken.wellFormed (n m e : ℕ) : CALNestedToken → Bool
  | .atom a => a.wellFormed n m e
  | _ => true

/-- Well-typedness check for a `CALArrayTerm` via its RPN token list. -/
@[expose] def CALTermToken.wellFormed (n m e : ℕ) : CALTermToken → Bool
  | .var idx => decide (idx < n)
  | .const val => decide (val < e)
  | .write idx val => decide (idx < m) && decide (val < e)
  | _ => true

theorem calArrayTerm_wellFormed_iff_rpn (n m e : ℕ) (t : CALArrayTerm) :
    t.wellFormed n m e = true ↔ t.toRPN.all (CALTermToken.wellFormed n m e) = true := by
  induction t with
  | var idx => simp [CALArrayTerm.wellFormed, CALTermToken.wellFormed]
  | const val => simp [CALArrayTerm.wellFormed, CALTermToken.wellFormed]
  | write arr idx val ih =>
    simp [CALArrayTerm.wellFormed, CALTermToken.wellFormed, ih, and_assoc]
  | add t₁ t₂ ih₁ ih₂ =>
    simp [CALArrayTerm.wellFormed, CALTermToken.wellFormed, ih₁, ih₂, and_comm]
  | sub t₁ t₂ ih₁ ih₂ =>
    simp [CALArrayTerm.wellFormed, CALTermToken.wellFormed, ih₁, ih₂, and_comm]
  | smul c t ih =>
    simp [CALArrayTerm.wellFormed, CALTermToken.wellFormed, ih]
  | ite cond t₁ t₂ ih₁ ih₂ =>
    simp [CALArrayTerm.wellFormed, CALTermToken.wellFormed, ih₁, ih₂, and_comm]

/-- Well-typedness check for a `CALNestedInstance`. -/
@[expose] def CALNestedInstance.wellFormed (I : CALNestedInstance) : Bool :=
  I.formula.toRPN.all (CALNestedToken.wellFormed I.numArrays I.numIndices I.numElems)

/-- Satisfiability of a `CALNestedInstance` (`main.tex:165-167`). -/
@[expose] def CALNestedSat : Set CALNestedInstance :=
  {I | I.wellFormed = true ∧
    ∃ (a : Fin I.numArrays → ℕ → ℕ) (p : Fin I.numIndices → ℕ) (v : Fin I.numElems → ℕ),
      (∀ spec ∈ I.mapDefs, ∀ i : ℕ, spec.Holds (appendFin (fun j => a j i) v)) ∧
      I.formula.Holds a p v}

/-! ### 3. QFLIA combinator specs and flattening translation -/

/-- Three-variable coefficient vector for nested `add` / `sub` specs. -/
@[expose] def nestedThreeVarCoeffs (i j k : ℕ) (ci cj ck : ℤ) : List ℤ :=
  (List.range (max (max i j) k + 1)).map fun idx =>
    (if idx == i then ci else 0) + (if idx == j then cj else 0) + (if idx == k then ck else 0)

/-- `QFLIAFormula` asserting `x_i + x_j = x_k`. -/
@[expose] def nestedAddVarsEqQFLIA (i j k : ℕ) : QFLIAFormula :=
  .and (.atom ⟨nestedThreeVarCoeffs i j k 1 1 (-1), 0⟩)
       (.atom ⟨nestedThreeVarCoeffs i j k (-1) (-1) 1, 0⟩)

theorem nestedAddVarsEqQFLIA_toRPN (i j k : ℕ) :
    (nestedAddVarsEqQFLIA i j k).toRPN =
      [.atom ⟨nestedThreeVarCoeffs i j k (-1) (-1) 1, 0⟩,
       .atom ⟨nestedThreeVarCoeffs i j k 1 1 (-1), 0⟩, .and] := by
  simp [nestedAddVarsEqQFLIA, QFLIAFormula.toRPN_and, QFLIAFormula.toRPN_atom]

/-- `QFLIAFormula` asserting `x_res = x_r₁ + x_r₂`. -/
@[expose] def nestedAddQFLIA (res r₁ r₂ : ℕ) : QFLIAFormula :=
  nestedAddVarsEqQFLIA r₁ r₂ res

/-- `QFLIAFormula` asserting `x_res = x_r₁ - x_r₂` (truncated subtraction in `ℕ`). -/
@[expose] def nestedSubQFLIA (res r₁ r₂ : ℕ) : QFLIAFormula :=
  .or
    (.and (.atom ⟨twoVarCoeffs r₂ r₁ 1 (-1), 0⟩) (nestedAddVarsEqQFLIA res r₂ r₁))
    (.and (.atom ⟨twoVarCoeffs r₁ r₂ 1 (-1), -1⟩) (varEqConstQFLIA res 0))

/-- `QFLIAFormula` asserting `x_res = c * x_r`. -/
@[expose] def nestedSmulQFLIA (res c r : ℕ) : QFLIAFormula :=
  .and (.atom ⟨twoVarCoeffs r res (c : ℤ) (-1), 0⟩)
       (.atom ⟨twoVarCoeffs r res (-(c : ℤ)) 1, 0⟩)

/-- `QFLIAFormula` asserting `x_res = if cond(a_0..a_{n-1}, v) then x_r₁ else x_r₂`. -/
@[expose] def nestedIteQFLIA (n newTotal res : ℕ) (cond : QFLIAFormula) (r₁ r₂ : ℕ) :
    QFLIAFormula :=
  .or
    (.and (shiftQFLIA n newTotal cond) (eqVarsQFLIA res r₁))
    (.and (.not (shiftQFLIA n newTotal cond)) (eqVarsQFLIA res r₂))

private lemma nestedThreeVarCoeffs_getD (i j k idx : ℕ) (ci cj ck : ℤ) :
    (nestedThreeVarCoeffs i j k ci cj ck).getD idx 0 =
      (if idx = i then ci else 0) + (if idx = j then cj else 0) +
        (if idx = k then ck else 0) := by
  simp only [nestedThreeVarCoeffs]
  by_cases h : idx < max (max i j) k + 1
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]; simp
  · have hi : idx ≠ i := by omega
    have hj : idx ≠ j := by omega
    have hk : idx ≠ k := by omega
    simp only [hi, hj, hk, ↓reduceIte, add_zero]
    rw [List.getD_eq_default _ _ (by simp; omega)]

private lemma twoVarCoeffs_holds_le {d : ℕ} (i j : ℕ) (hi : i < d) (hj : j < d) (b : ℤ)
    (x : Fin d → ℕ) :
    (LinearIneq.mk (twoVarCoeffs i j 1 (-1)) b).Holds x ↔ (x ⟨i, hi⟩ : ℤ) - x ⟨j, hj⟩ ≤ b := by
  rw [LinearIneq.holds_iff_sum_le]
  have hsum : (∑ k : Fin d, (twoVarCoeffs i j 1 (-1)).getD k.1 0 * (x k : ℤ)) =
      (x ⟨i, hi⟩ : ℤ) - x ⟨j, hj⟩ := by
    have hget : ∀ k : Fin d, (twoVarCoeffs i j 1 (-1)).getD k.1 0 =
        (if k.1 = i then 1 else 0) + (if k.1 = j then (-1 : ℤ) else 0) := by
      intro k
      rw [twoVarCoeffs_eq]
      by_cases h : k.1 < max i j + 1
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]; simp
      · have h1 : k.1 ≠ i := by omega
        have h2 : k.1 ≠ j := by omega
        simp only [h1, h2, ↓reduceIte, add_zero]
        rw [List.getD_eq_default _ _ (by simp; omega)]
    have hsplit : (∑ k : Fin d, (twoVarCoeffs i j 1 (-1)).getD k.1 0 * (x k : ℤ)) =
        (∑ k : Fin d, (if k.1 = i then (1 : ℤ) else 0) * (x k : ℤ)) +
        (∑ k : Fin d, (if k.1 = j then (-1 : ℤ) else 0) * (x k : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hget k, add_mul]
    rw [hsplit]
    have h1 : (∑ k : Fin d, (if k.1 = i then (1 : ℤ) else 0) * (x k : ℤ)) = x ⟨i, hi⟩ := by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ i from fun heq => hb (Fin.ext heq)]
      · simp
    have h2 : (∑ k : Fin d, (if k.1 = j then (-1 : ℤ) else 0) * (x k : ℤ)) = -(x ⟨j, hj⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ j from fun heq => hb (Fin.ext heq)]
      · simp
    rw [h1, h2]; ring
  rw [hsum]

theorem nestedAddVarsEqQFLIA_holds {d : ℕ} (i j k : ℕ) (hi : i < d) (hj : j < d)
    (hk : k < d) (x : Fin d → ℕ) :
    (nestedAddVarsEqQFLIA i j k).Holds x ↔ x ⟨i, hi⟩ + x ⟨j, hj⟩ = x ⟨k, hk⟩ := by
  have hsum : ∀ ci cj ck : ℤ,
      (∑ t : Fin d, (nestedThreeVarCoeffs i j k ci cj ck).getD t.1 0 * (x t : ℤ)) =
        ci * (x ⟨i, hi⟩ : ℤ) + cj * (x ⟨j, hj⟩ : ℤ) + ck * (x ⟨k, hk⟩ : ℤ) := by
    intro ci cj ck
    have h1 : (∑ t : Fin d, (nestedThreeVarCoeffs i j k ci cj ck).getD t.1 0 * (x t : ℤ)) =
        (∑ t : Fin d, (if t.1 = i then ci else 0) * (x t : ℤ)) +
        (∑ t : Fin d, (if t.1 = j then cj else 0) * (x t : ℤ)) +
        (∑ t : Fin d, (if t.1 = k then ck else 0) * (x t : ℤ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by rw [nestedThreeVarCoeffs_getD, add_mul, add_mul]
    rw [h1]
    have hsi : (∑ t : Fin d, (if t.1 = i then ci else 0) * (x t : ℤ)) = ci * (x ⟨i, hi⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ i from fun heq => hb (Fin.ext heq)]
      · simp
    have hsj : (∑ t : Fin d, (if t.1 = j then cj else 0) * (x t : ℤ)) = cj * (x ⟨j, hj⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ j from fun heq => hb (Fin.ext heq)]
      · simp
    have hsk : (∑ t : Fin d, (if t.1 = k then ck else 0) * (x t : ℤ)) = ck * (x ⟨k, hk⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ k from fun heq => hb (Fin.ext heq)]
      · simp
    rw [hsi, hsj, hsk]
  simp only [nestedAddVarsEqQFLIA, QFLIAFormula.holds_and, QFLIAFormula.holds_atom,
    LinearIneq.holds_iff_sum_le, hsum]
  omega

theorem nestedSubQFLIA_holds {d : ℕ} (res r₁ r₂ : ℕ) (hres : res < d) (hr₁ : r₁ < d)
    (hr₂ : r₂ < d) (x : Fin d → ℕ) :
    (nestedSubQFLIA res r₁ r₂).Holds x ↔ x ⟨res, hres⟩ = x ⟨r₁, hr₁⟩ - x ⟨r₂, hr₂⟩ := by
  simp only [nestedSubQFLIA, QFLIAFormula.holds_or, QFLIAFormula.holds_and,
    QFLIAFormula.holds_atom, twoVarCoeffs_holds_le _ _ hr₂ hr₁,
    twoVarCoeffs_holds_le _ _ hr₁ hr₂, nestedAddVarsEqQFLIA_holds res r₂ r₁ hres hr₂ hr₁,
    varEqConstQFLIA_holds res hres 0]
  omega

theorem nestedSmulQFLIA_holds {d : ℕ} (res c r : ℕ) (hres : res < d) (hr : r < d)
    (x : Fin d → ℕ) :
    (nestedSmulQFLIA res c r).Holds x ↔ x ⟨res, hres⟩ = c * x ⟨r, hr⟩ := by
  have hsum : ∀ ci cj : ℤ,
      (∑ k : Fin d, (twoVarCoeffs r res ci cj).getD k.1 0 * (x k : ℤ)) =
        ci * (x ⟨r, hr⟩ : ℤ) + cj * (x ⟨res, hres⟩ : ℤ) := by
    intro ci cj
    have hget : ∀ k : Fin d, (twoVarCoeffs r res ci cj).getD k.1 0 =
        (if k.1 = r then ci else 0) + (if k.1 = res then cj else 0) := by
      intro k
      rw [twoVarCoeffs_eq]
      by_cases h : k.1 < max r res + 1
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]; simp
      · have h1 : k.1 ≠ r := by omega
        have h2 : k.1 ≠ res := by omega
        simp only [h1, h2, ↓reduceIte, add_zero]
        rw [List.getD_eq_default _ _ (by simp; omega)]
    have hsplit : (∑ k : Fin d, (twoVarCoeffs r res ci cj).getD k.1 0 * (x k : ℤ)) =
        (∑ k : Fin d, (if k.1 = r then ci else 0) * (x k : ℤ)) +
        (∑ k : Fin d, (if k.1 = res then cj else 0) * (x k : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hget k, add_mul]
    rw [hsplit]
    have h1 : (∑ k : Fin d, (if k.1 = r then ci else 0) * (x k : ℤ)) = ci * (x ⟨r, hr⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨r, hr⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ r from fun heq => hb (Fin.ext heq)]
      · simp
    have h2 : (∑ k : Fin d, (if k.1 = res then cj else 0) * (x k : ℤ)) =
        cj * (x ⟨res, hres⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨res, hres⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ res from fun heq => hb (Fin.ext heq)]
      · simp
    rw [h1, h2]
  simp only [nestedSmulQFLIA, QFLIAFormula.holds_and, QFLIAFormula.holds_atom,
    LinearIneq.holds_iff_sum_le, hsum]
  constructor
  · rintro ⟨h1, h2⟩
    have heq : (x ⟨res, hres⟩ : ℤ) = (c : ℤ) * (x ⟨r, hr⟩ : ℤ) := by linarith
    exact Int.ofNat.inj (by simpa [Nat.cast_mul] using heq)
  · intro heq
    have hZ : (x ⟨res, hres⟩ : ℤ) = (c : ℤ) * (x ⟨r, hr⟩ : ℤ) := by exact_mod_cast heq
    constructor <;> linarith

theorem shiftQFLIA_holds_nested {n newTotal e : ℕ} (φ : QFLIAFormula)
    (a : Fin (n + newTotal) → ℕ) (v : Fin e → ℕ) :
    (shiftQFLIA n newTotal φ).Holds (appendFin a v) ↔
      φ.Holds (appendFin (fun j : Fin n => a ⟨j.1, by omega⟩) v) := by
  let av : Fin n → ℕ := fun j => a ⟨j.1, by omega⟩
  let bv : Fin newTotal → ℕ := fun j => a ⟨n + j.1, by omega⟩
  have ha_eq : appendFin av bv = a := by
    ext k
    by_cases hk : k.1 < n
    · simp [appendFin_of_lt, hk, av]
    · simp only [appendFin_of_ge _ _ _ hk, bv]
      congr 1; ext; dsimp; omega
  have hs : ∀ (a' : LinearIneq),
      (shiftLinearIneq n newTotal a').Holds (appendFin (appendFin av bv) v) ↔
        a'.Holds (appendFin av v) := by
    intro a'
    rw [shiftLinearIneq_eq, LinearIneq.holds_iff_sum_le, LinearIneq.holds_iff_sum_le]
    let f1 : ℕ → ℤ := fun k =>
      if hk : k < n + newTotal + e then
        (if a'.coeffs.length ≤ n then a'.coeffs
          else a'.coeffs.take n ++ List.replicate newTotal 0 ++ a'.coeffs.drop n).getD k 0 *
          ((appendFin (appendFin av bv) v ⟨k, hk⟩ : ℕ) : ℤ)
      else 0
    let f2 : ℕ → ℤ := fun k =>
      if hk : k < n + e then a'.coeffs.getD k 0 * ((appendFin av v ⟨k, hk⟩ : ℕ) : ℤ) else 0
    have hlhs : (∑ k : Fin (n + newTotal + e),
        (if a'.coeffs.length ≤ n then a'.coeffs
          else a'.coeffs.take n ++ List.replicate newTotal 0 ++ a'.coeffs.drop n).getD k.1 0 *
          ((appendFin (appendFin av bv) v k : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (n + newTotal + e), f1 k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp [f1, k.2]
    have hrhs : (∑ k : Fin (n + e), a'.coeffs.getD k.1 0 * ((appendFin av v k : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (n + e), f2 k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp [f2, k.2]
    rw [hlhs, hrhs, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have hpart1 : ∑ k ∈ Finset.range n, f1 k = ∑ k ∈ Finset.range n, f2 k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [f1, f2, show k < n + newTotal + e by omega, show k < n + e by omega, ↓reduceDIte,
        appendFin_apply, show k < n + newTotal by omega, hkn]
      congr 1
      split_ifs with hlen
      · rfl
      · have hkn_lt : k < a'.coeffs.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_take, List.getD_eq_getElem _ _ hkn_lt]
    have hpart2 : ∑ k ∈ Finset.range newTotal, f1 (n + k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k < newTotal := Finset.mem_range.mp hk
      simp only [f1, show n + k < n + newTotal + e by omega, ↓reduceDIte]
      have hzero : (if a'.coeffs.length ≤ n then a'.coeffs
          else a'.coeffs.take n ++ List.replicate newTotal 0 ++ a'.coeffs.drop n).getD
            (n + k) 0 = 0 := by
        split_ifs with hlen
        · exact List.getD_eq_default _ _ (by omega)
        · have htake : (a'.coeffs.take n).length = n := by simp; omega
          rw [List.getD_eq_getElem _ _ (by simp [htake]; omega),
            List.getElem_append_left (by simp [htake]; omega),
            List.getElem_append_right (by omega)]
          simp [htake]
      rw [hzero, zero_mul]
    have hpart3 :
        ∑ k ∈ Finset.range e, f1 (n + newTotal + k) = ∑ k ∈ Finset.range e, f2 (n + k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hke : k < e := Finset.mem_range.mp hk
      simp only [f1, f2, show n + newTotal + k < n + newTotal + e by omega,
        show n + k < n + e by omega, appendFin_apply,
        show ¬(n + newTotal + k < n + newTotal) by omega, show ¬(n + k < n) by omega, ↓reduceDIte]
      have hsub1 : n + newTotal + k - (n + newTotal) = k := by omega
      have hsub2 : n + k - n = k := by omega
      simp only [hsub1, hsub2]
      congr 1
      split_ifs with hlen
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      · have htake : (a'.coeffs.take n).length = n := by simp; omega
        by_cases hlt : n + k < a'.coeffs.length
        · rw [List.getD_eq_getElem _ _ (by simp [htake]; omega),
            List.getElem_append_right (by simp [htake]),
            List.getElem_drop, List.getD_eq_getElem _ _ hlt]
          congr 1; simp [htake]
        · rw [List.getD_eq_default _ _ (by simp [htake]; omega),
            List.getD_eq_default _ _ (by omega)]
    rw [hpart1, hpart2, hpart3, add_zero]
  have hav_eq : (fun j : Fin n => (appendFin av bv) ⟨j.1, by omega⟩) = av := by
    ext j
    exact congrArg (fun f => f) (appendFin_of_lt av bv ⟨j.1, by omega⟩ j.2)
  rw [← ha_eq, hav_eq]
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom a' =>
    rw [shiftQFLIA_atom, QFLIAFormula.holds_atom, QFLIAFormula.holds_atom]
    exact hs a'
  | not ψ ih =>
    rw [shiftQFLIA_not, QFLIAFormula.holds_not, QFLIAFormula.holds_not]; exact not_congr ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [shiftQFLIA_and, QFLIAFormula.holds_and, QFLIAFormula.holds_and]
    exact and_congr ih₁ ih₂
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    rw [shiftQFLIA_or, QFLIAFormula.holds_or, QFLIAFormula.holds_or]
    exact or_congr ih₁ ih₂

theorem nestedIteQFLIA_holds {n newTotal e : ℕ} (res : ℕ) (cond : QFLIAFormula)
    (r₁ r₂ : ℕ) (hres : res < n + newTotal) (hr₁ : r₁ < n + newTotal) (hr₂ : r₂ < n + newTotal)
    (a : Fin (n + newTotal) → ℕ) (v : Fin e → ℕ) :
    (nestedIteQFLIA n newTotal res cond r₁ r₂).Holds (appendFin a v) ↔
      a ⟨res, hres⟩ =
        if cond.eval (List.ofFn (appendFin (fun j : Fin n => a ⟨j.1, by omega⟩) v))
        then a ⟨r₁, hr₁⟩ else a ⟨r₂, hr₂⟩ := by
  have hev := cond.eval_ofFn_iff (appendFin (fun j : Fin n => a ⟨j.1, by omega⟩) v)
  by_cases hc : cond.eval (List.ofFn (appendFin (fun j : Fin n => a ⟨j.1, by omega⟩) v)) = true
  · have hholds : cond.Holds (appendFin (fun j : Fin n => a ⟨j.1, by omega⟩) v) := hev.mp hc
    simp only [nestedIteQFLIA, QFLIAFormula.holds_or, QFLIAFormula.holds_and,
      QFLIAFormula.holds_not, shiftQFLIA_holds_nested, hc, ↓reduceIte]
    constructor
    · rintro (⟨_, h1⟩ | ⟨hn, _⟩)
      · have h1' := (eqVarsQFLIA_holds res r₁ (by omega) (by omega) (appendFin a v)).mp h1
        simpa [appendFin_of_lt, hres, hr₁] using h1'
      · exact False.elim (hn hholds)
    · intro heq
      left
      refine ⟨hholds, (eqVarsQFLIA_holds res r₁ (by omega) (by omega) (appendFin a v)).mpr ?_⟩
      simp [appendFin_of_lt, hres, hr₁, heq]
  · have hnholds : ¬ cond.Holds (appendFin (fun j : Fin n => a ⟨j.1, by omega⟩) v) :=
      fun h => hc (hev.mpr h)
    simp only [nestedIteQFLIA, QFLIAFormula.holds_or, QFLIAFormula.holds_and,
      QFLIAFormula.holds_not, shiftQFLIA_holds_nested, hc, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro (⟨hh, _⟩ | ⟨_, h2⟩)
      · exact False.elim (hnholds hh)
      · have h2' := (eqVarsQFLIA_holds res r₂ (by omega) (by omega) (appendFin a v)).mp h2
        simpa [appendFin_of_lt, hres, hr₂] using h2'
    · intro heq
      right
      refine ⟨hnholds, (eqVarsQFLIA_holds res r₂ (by omega) (by omega) (appendFin a v)).mpr ?_⟩
      simp [appendFin_of_lt, hres, hr₂, heq]

/-- Number of fresh array variables allocated by flattening a `CALArrayTerm`. -/
@[expose] def CALArrayTerm.newCount : CALArrayTerm → ℕ
  | .var _ => 0
  | .const _ => 1
  | .write arr _ _ => arr.newCount + 1
  | .add t₁ t₂ => t₂.newCount + t₁.newCount + 1
  | .sub t₁ t₂ => t₂.newCount + t₁.newCount + 1
  | .smul _ t => t.newCount + 1
  | .ite _ t₁ t₂ => t₂.newCount + t₁.newCount + 1

/-- Number of fresh array variables allocated by flattening a `CALNestedAtom`. -/
@[expose] def CALNestedAtom.newCount : CALNestedAtom → ℕ
  | .arrEq t₁ t₂ => t₂.newCount + t₁.newCount
  | .idxEq _ _ => 0
  | .readEq t _ _ => t.newCount
  | .elemIneq _ => 0

/-- Number of fresh array variables allocated by flattening a `CALNestedToken`. -/
@[expose] def CALNestedToken.newCount : CALNestedToken → ℕ
  | .atom a => a.newCount
  | _ => 0

/-- Total number of fresh array variables allocated by flattening a `CALNestedFormula`. -/
@[expose] def CALNestedFormula.newCount : CALNestedFormula → ℕ
  | .tt => 0
  | .ff => 0
  | .atom a => a.newCount
  | .not ψ => ψ.newCount
  | .and ψ₁ ψ₂ => ψ₂.newCount + ψ₁.newCount
  | .or ψ₁ ψ₂ => ψ₂.newCount + ψ₁.newCount

theorem calNestedFormula_newCount_eq_rpn (φ : CALNestedFormula) :
    φ.newCount = (φ.toRPN.map CALNestedToken.newCount).sum := by
  induction φ with
  | tt | ff => simp [CALNestedFormula.newCount, CALNestedFormula.toRPN, CALNestedFormula.toPN,
      CALNestedToken.newCount]
  | atom a => simp [CALNestedFormula.newCount, CALNestedFormula.toRPN, CALNestedFormula.toPN,
      CALNestedToken.newCount]
  | not ψ ih => simp [CALNestedFormula.newCount, CALNestedToken.newCount, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [CALNestedFormula.newCount, CALNestedToken.newCount, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [CALNestedFormula.newCount, CALNestedToken.newCount, ih₁, ih₂]

/-- RPN step flattening a `CALArrayTerm`. State is `(nextIdx, defsRev, stk)`. -/
@[expose] def flattenTermStep (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ)
    (tok : CALTermToken) : ℕ × List CALArrDef × List ℕ :=
  let nextIdx := st.1
  let defsRev := st.2.1
  let stk := st.2.2
  match tok with
  | .var idx => (nextIdx, defsRev, idx :: stk)
  | .const val => (nextIdx + 1, .constArr nextIdx val :: defsRev, nextIdx :: stk)
  | .write idx val =>
      (nextIdx + 1, .writeArr nextIdx (stk.headD 0) idx val :: defsRev, nextIdx :: stk.tail)
  | .smul c =>
      (nextIdx + 1, .mapPointwise (nestedSmulQFLIA nextIdx c (stk.headD 0)) :: defsRev,
        nextIdx :: stk.tail)
  | .add =>
      (nextIdx + 1,
        .mapPointwise (nestedAddQFLIA nextIdx (stk.headD 0) (stk.tail.headD 0)) :: defsRev,
        nextIdx :: stk.tail.tail)
  | .sub =>
      (nextIdx + 1,
        .mapPointwise (nestedSubQFLIA nextIdx (stk.headD 0) (stk.tail.headD 0)) :: defsRev,
        nextIdx :: stk.tail.tail)
  | .ite cond =>
      (nextIdx + 1,
        .mapPointwise (nestedIteQFLIA n newTotal nextIdx cond
          (stk.headD 0) (stk.tail.headD 0)) :: defsRev,
        nextIdx :: stk.tail.tail)

/-- Recursive flattening of a `CALArrayTerm`, returning `(rootIdx, defsRev)`. -/
@[expose] def flattenTermRec (n newTotal base : ℕ) : CALArrayTerm → ℕ × List CALArrDef
  | .var idx => (idx, [])
  | .const val => (base, [.constArr base val])
  | .write arr idx val =>
      let res := flattenTermRec n newTotal base arr
      let nextIdx := base + arr.newCount
      (nextIdx, .writeArr nextIdx res.1 idx val :: res.2)
  | .smul c t =>
      let res := flattenTermRec n newTotal base t
      let nextIdx := base + t.newCount
      (nextIdx, .mapPointwise (nestedSmulQFLIA nextIdx c res.1) :: res.2)
  | .add t₁ t₂ =>
      let res₂ := flattenTermRec n newTotal base t₂
      let res₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      let nextIdx := base + t₂.newCount + t₁.newCount
      (nextIdx, .mapPointwise (nestedAddQFLIA nextIdx res₁.1 res₂.1) :: (res₁.2 ++ res₂.2))
  | .sub t₁ t₂ =>
      let res₂ := flattenTermRec n newTotal base t₂
      let res₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      let nextIdx := base + t₂.newCount + t₁.newCount
      (nextIdx, .mapPointwise (nestedSubQFLIA nextIdx res₁.1 res₂.1) :: (res₁.2 ++ res₂.2))
  | .ite cond t₁ t₂ =>
      let res₂ := flattenTermRec n newTotal base t₂
      let res₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      let nextIdx := base + t₂.newCount + t₁.newCount
      (nextIdx,
        .mapPointwise (nestedIteQFLIA n newTotal nextIdx cond res₁.1 res₂.1) :: (res₁.2 ++ res₂.2))

theorem flattenTermRec_foldl (n newTotal base : ℕ) (t : CALArrayTerm)
    (defsRev : List CALArrDef) (stk : List ℕ) :
    t.toRPN.foldl (flattenTermStep n newTotal) (base, defsRev, stk) =
      let res := flattenTermRec n newTotal base t
      (base + t.newCount, res.2 ++ defsRev, res.1 :: stk) := by
  induction t generalizing base defsRev stk with
  | var idx => simp [flattenTermStep, flattenTermRec, CALArrayTerm.newCount]
  | const val => simp [flattenTermStep, flattenTermRec, CALArrayTerm.newCount]
  | write arr idx val ih =>
    simp only [CALArrayTerm.toRPN_write, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, flattenTermStep, flattenTermRec, CALArrayTerm.newCount, List.headD_cons, List.tail_cons,
      Nat.add_assoc, List.cons_append]
  | smul c t ih =>
    simp only [CALArrayTerm.toRPN_smul, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, flattenTermStep, flattenTermRec, CALArrayTerm.newCount, List.headD_cons, List.tail_cons,
      Nat.add_assoc, List.cons_append]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [CALArrayTerm.toRPN_add, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih₂, ih₁, flattenTermStep, flattenTermRec, CALArrayTerm.newCount, List.headD_cons,
      List.tail_cons, Nat.add_assoc, List.cons_append, List.append_assoc]
  | sub t₁ t₂ ih₁ ih₂ =>
    simp only [CALArrayTerm.toRPN_sub, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih₂, ih₁, flattenTermStep, flattenTermRec, CALArrayTerm.newCount, List.headD_cons,
      List.tail_cons, Nat.add_assoc, List.cons_append, List.append_assoc]
  | ite cond t₁ t₂ ih₁ ih₂ =>
    simp only [CALArrayTerm.toRPN_ite, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih₂, ih₁, flattenTermStep, flattenTermRec, CALArrayTerm.newCount, List.headD_cons,
      List.tail_cons, Nat.add_assoc, List.cons_append, List.append_assoc]

/-- Recursive flattening of a `CALNestedFormula`, returning `(flatFormula, defsRev)`. -/
@[expose] def flattenFormulaRec (n newTotal base : ℕ) :
    CALNestedFormula → CALFormula × List CALArrDef
  | .tt => (.tt, [])
  | .ff => (.ff, [])
  | .not ψ =>
      let res := flattenFormulaRec n newTotal base ψ
      (.not res.1, res.2)
  | .and ψ₁ ψ₂ =>
      let res₂ := flattenFormulaRec n newTotal base ψ₂
      let res₁ := flattenFormulaRec n newTotal (base + ψ₂.newCount) ψ₁
      (.and res₁.1 res₂.1, res₁.2 ++ res₂.2)
  | .or ψ₁ ψ₂ =>
      let res₂ := flattenFormulaRec n newTotal base ψ₂
      let res₁ := flattenFormulaRec n newTotal (base + ψ₂.newCount) ψ₁
      (.or res₁.1 res₂.1, res₁.2 ++ res₂.2)
  | .atom (.arrEq t₁ t₂) =>
      let r₂ := flattenTermRec n newTotal base t₂
      let r₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      (.atom (.arrEq r₁.1 r₂.1), r₁.2 ++ r₂.2)
  | .atom (.idxEq p₁ p₂) => (.atom (.idxEq p₁ p₂), [])
  | .atom (.readEq t idx val) =>
      let r := flattenTermRec n newTotal base t
      (.atom (.readEq r.1 idx val), r.2)
  | .atom (.elemIneq ineq) => (.atom (.elemIneq ineq), [])

/-- RPN step flattening a `CALNestedFormula`. State is `(nextIdx, defsRev, toksRev)`. -/
@[expose] def flattenFormStep (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken)
    (tok : CALNestedToken) : ℕ × List CALArrDef × List CALToken :=
  let nextIdx := st.1
  let defsRev := st.2.1
  let toksRev := st.2.2
  match tok with
  | .tt => (nextIdx, defsRev, .tt :: toksRev)
  | .ff => (nextIdx, defsRev, .ff :: toksRev)
  | .not => (nextIdx, defsRev, .not :: toksRev)
  | .and => (nextIdx, defsRev, .and :: toksRev)
  | .or => (nextIdx, defsRev, .or :: toksRev)
  | .atom (.idxEq p₁ p₂) => (nextIdx, defsRev, .atom (.idxEq p₁ p₂) :: toksRev)
  | .atom (.elemIneq ineq) => (nextIdx, defsRev, .atom (.elemIneq ineq) :: toksRev)
  | .atom (.readEq t idx val) =>
      let stT := t.toRPN.foldl (flattenTermStep n newTotal) (nextIdx, [], [])
      (stT.1, stT.2.1 ++ defsRev, .atom (.readEq (stT.2.2.headD 0) idx val) :: toksRev)
  | .atom (.arrEq t₁ t₂) =>
      let st₂ := t₂.toRPN.foldl (flattenTermStep n newTotal) (nextIdx, [], [])
      let st₁ := t₁.toRPN.foldl (flattenTermStep n newTotal) (st₂.1, [], [])
      (st₁.1, st₁.2.1 ++ st₂.2.1 ++ defsRev,
        .atom (.arrEq (st₁.2.2.headD 0) (st₂.2.2.headD 0)) :: toksRev)

theorem flattenFormulaRec_foldl (n newTotal base : ℕ) (φ : CALNestedFormula)
    (defsRev : List CALArrDef) (toksRev : List CALToken) :
    φ.toRPN.foldl (flattenFormStep n newTotal) (base, defsRev, toksRev) =
      let res := flattenFormulaRec n newTotal base φ
      (base + φ.newCount, res.2 ++ defsRev, res.1.toRPN.reverse ++ toksRev) := by
  induction φ generalizing base defsRev toksRev with
  | tt =>
    simp [CALNestedFormula.toRPN, CALNestedFormula.toPN, flattenFormStep, flattenFormulaRec,
      CALNestedFormula.newCount, CALFormula.toRPN_tt]
  | ff =>
    simp [CALNestedFormula.toRPN, CALNestedFormula.toPN, flattenFormStep, flattenFormulaRec,
      CALNestedFormula.newCount, CALFormula.toRPN_ff]
  | not ψ ih =>
    simp only [CALNestedFormula.toRPN_not, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, flattenFormStep, flattenFormulaRec, CALNestedFormula.newCount, CALFormula.toRPN_not,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [CALNestedFormula.toRPN_and, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih₂, ih₁, flattenFormStep, flattenFormulaRec, CALNestedFormula.newCount, CALFormula.toRPN_and,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, Nat.add_assoc, List.append_assoc]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [CALNestedFormula.toRPN_or, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih₂, ih₁, flattenFormStep, flattenFormulaRec, CALNestedFormula.newCount, CALFormula.toRPN_or,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, Nat.add_assoc, List.append_assoc]
  | atom a =>
    cases a with
    | idxEq p₁ p₂ =>
      simp [CALNestedFormula.toRPN, CALNestedFormula.toPN, flattenFormStep, flattenFormulaRec,
        CALNestedFormula.newCount, CALNestedAtom.newCount, CALFormula.toRPN_atom]
    | elemIneq ineq =>
      simp [CALNestedFormula.toRPN, CALNestedFormula.toPN, flattenFormStep, flattenFormulaRec,
        CALNestedFormula.newCount, CALNestedAtom.newCount, CALFormula.toRPN_atom]
    | readEq t idx val =>
      simp only [CALNestedFormula.toRPN, CALNestedFormula.toPN, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil, flattenFormStep,
        flattenTermRec_foldl, List.append_nil, List.headD_cons, flattenFormulaRec,
        CALNestedFormula.newCount, CALNestedAtom.newCount, CALFormula.toRPN_atom, List.cons_append]
    | arrEq t₁ t₂ =>
      simp only [CALNestedFormula.toRPN, CALNestedFormula.toPN, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil, flattenFormStep,
        flattenTermRec_foldl, List.append_nil, List.headD_cons, flattenFormulaRec,
        CALNestedFormula.newCount, CALNestedAtom.newCount, CALFormula.toRPN_atom, List.append_assoc,
        List.cons_append, Nat.add_assoc]

/-- Fixed unsatisfiable `CALInstance` returned for ill-typed `CALNestedInstance` inputs. -/
@[expose] def unsatCAL : CALInstance :=
  { numArrays := 0
    numIndices := 0
    numElems := 0
    arrDefs := []
    formula := .ff }

/-- Explicit polynomial-time flattening of a `CALNestedInstance` into a `CALInstance`
(`main.tex:165-167`). -/
@[expose] def flattenCAL (I : CALNestedInstance) : CALInstance :=
  if !I.wellFormed then unsatCAL
  else
    let newTotal := I.formula.newCount
    let mapDefsFlat := I.mapDefs.map fun spec =>
      CALArrDef.mapPointwise (shiftQFLIA I.numArrays newTotal spec)
    let flat := flattenFormulaRec I.numArrays newTotal I.numArrays I.formula
    { numArrays := I.numArrays + newTotal
      numIndices := I.numIndices
      numElems := I.numElems
      arrDefs := mapDefsFlat ++ flat.2.reverse
      formula := flat.1 }

/-! ### 4. Public equation lemmas for downstream modules -/

theorem CALArrayTerm.eval_var {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (idx i : ℕ) :
    (CALArrayTerm.var idx).eval a p v i = if h : idx < n then a ⟨idx, h⟩ i else 0 := rfl
theorem CALArrayTerm.eval_const {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (val i : ℕ) :
    (CALArrayTerm.const val).eval a p v i = if h : val < e then v ⟨val, h⟩ else 0 := rfl
theorem CALArrayTerm.eval_write {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (arr : CALArrayTerm) (idx val i : ℕ) :
    (CALArrayTerm.write arr idx val).eval a p v i =
      if hidx : idx < m then
        if hval : val < e then
          if i = p ⟨idx, hidx⟩ then v ⟨val, hval⟩ else arr.eval a p v i
        else 0
      else 0 := rfl
theorem CALArrayTerm.eval_add {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (t₁ t₂ : CALArrayTerm) (i : ℕ) :
    (CALArrayTerm.add t₁ t₂).eval a p v i = t₁.eval a p v i + t₂.eval a p v i := rfl
theorem CALArrayTerm.eval_sub {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (t₁ t₂ : CALArrayTerm) (i : ℕ) :
    (CALArrayTerm.sub t₁ t₂).eval a p v i = t₁.eval a p v i - t₂.eval a p v i := rfl
theorem CALArrayTerm.eval_smul {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (c : ℕ) (t : CALArrayTerm) (i : ℕ) :
    (CALArrayTerm.smul c t).eval a p v i = c * t.eval a p v i := rfl
theorem CALArrayTerm.eval_ite {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (cond : QFLIAFormula) (t₁ t₂ : CALArrayTerm) (i : ℕ) :
    (CALArrayTerm.ite cond t₁ t₂).eval a p v i =
      if cond.eval (List.ofFn (appendFin (fun j => a j i) v)) then t₁.eval a p v i
      else t₂.eval a p v i := rfl

theorem CALArrayTerm.wellFormed_var (n m e idx : ℕ) :
    (CALArrayTerm.var idx).wellFormed n m e = decide (idx < n) := rfl
theorem CALArrayTerm.wellFormed_const (n m e val : ℕ) :
    (CALArrayTerm.const val).wellFormed n m e = decide (val < e) := rfl
theorem CALArrayTerm.wellFormed_write (n m e : ℕ) (arr : CALArrayTerm) (idx val : ℕ) :
    (CALArrayTerm.write arr idx val).wellFormed n m e =
      (arr.wellFormed n m e && decide (idx < m) && decide (val < e)) := rfl
theorem CALArrayTerm.wellFormed_add (n m e : ℕ) (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.add t₁ t₂).wellFormed n m e = (t₁.wellFormed n m e && t₂.wellFormed n m e) :=
  rfl
theorem CALArrayTerm.wellFormed_sub (n m e : ℕ) (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.sub t₁ t₂).wellFormed n m e = (t₁.wellFormed n m e && t₂.wellFormed n m e) :=
  rfl
theorem CALArrayTerm.wellFormed_smul (n m e c : ℕ) (t : CALArrayTerm) :
    (CALArrayTerm.smul c t).wellFormed n m e = t.wellFormed n m e := rfl
theorem CALArrayTerm.wellFormed_ite (n m e : ℕ) (cond : QFLIAFormula) (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.ite cond t₁ t₂).wellFormed n m e =
      (t₁.wellFormed n m e && t₂.wellFormed n m e) := rfl

theorem CALNestedAtom.wellFormed_arrEq (n m e : ℕ) (t₁ t₂ : CALArrayTerm) :
    (CALNestedAtom.arrEq t₁ t₂).wellFormed n m e =
      (t₁.wellFormed n m e && t₂.wellFormed n m e) := rfl
theorem CALNestedAtom.wellFormed_idxEq (n m e p₁ p₂ : ℕ) :
    (CALNestedAtom.idxEq p₁ p₂).wellFormed n m e = (decide (p₁ < m) && decide (p₂ < m)) := rfl
theorem CALNestedAtom.wellFormed_readEq (n m e : ℕ) (t : CALArrayTerm) (idx val : ℕ) :
    (CALNestedAtom.readEq t idx val).wellFormed n m e =
      (t.wellFormed n m e && decide (idx < m) && decide (val < e)) := rfl
theorem CALNestedAtom.wellFormed_elemIneq (n m e : ℕ) (ineq : LinearIneq) :
    (CALNestedAtom.elemIneq ineq).wellFormed n m e = true := rfl

theorem CALNestedToken.wellFormed_atom (n m e : ℕ) (a : CALNestedAtom) :
    (CALNestedToken.atom a).wellFormed n m e = a.wellFormed n m e := rfl
theorem CALNestedToken.wellFormed_tt (n m e : ℕ) :
    CALNestedToken.tt.wellFormed n m e = true := rfl
theorem CALNestedToken.wellFormed_ff (n m e : ℕ) :
    CALNestedToken.ff.wellFormed n m e = true := rfl
theorem CALNestedToken.wellFormed_not (n m e : ℕ) :
    CALNestedToken.not.wellFormed n m e = true := rfl
theorem CALNestedToken.wellFormed_and (n m e : ℕ) :
    CALNestedToken.and.wellFormed n m e = true := rfl
theorem CALNestedToken.wellFormed_or (n m e : ℕ) :
    CALNestedToken.or.wellFormed n m e = true := rfl

theorem CALNestedAtom.holds_arrEq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (t₁ t₂ : CALArrayTerm) :
    (CALNestedAtom.arrEq t₁ t₂).Holds a p v =
      (t₁.wellFormed n m e = true ∧ t₂.wellFormed n m e = true ∧
        ∀ i : ℕ, t₁.eval a p v i = t₂.eval a p v i) := rfl
theorem CALNestedAtom.holds_idxEq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (p₁ p₂ : ℕ) :
    (CALNestedAtom.idxEq p₁ p₂).Holds a p v =
      (∃ (h₁ : p₁ < m) (h₂ : p₂ < m), p ⟨p₁, h₁⟩ = p ⟨p₂, h₂⟩) := rfl
theorem CALNestedAtom.holds_readEq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (t : CALArrayTerm) (idx val : ℕ) :
    (CALNestedAtom.readEq t idx val).Holds a p v =
      (t.wellFormed n m e = true ∧
        ∃ (hp : idx < m) (hv : val < e), t.eval a p v (p ⟨idx, hp⟩) = v ⟨val, hv⟩) := rfl
theorem CALNestedAtom.holds_elemIneq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (ineq : LinearIneq) :
    (CALNestedAtom.elemIneq ineq).Holds a p v = ineq.Holds v := rfl

theorem CALNestedFormula.holds_tt {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALNestedFormula.tt.Holds a p v = True := rfl
theorem CALNestedFormula.holds_ff {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALNestedFormula.ff.Holds a p v = False := rfl
theorem CALNestedFormula.holds_atom {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (at0 : CALNestedAtom) :
    (CALNestedFormula.atom at0).Holds a p v = at0.Holds a p v := rfl
theorem CALNestedFormula.holds_not {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (ψ : CALNestedFormula) :
    (CALNestedFormula.not ψ).Holds a p v = (¬ ψ.Holds a p v) := rfl
theorem CALNestedFormula.holds_and {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (ψ₁ ψ₂ : CALNestedFormula) :
    (CALNestedFormula.and ψ₁ ψ₂).Holds a p v = (ψ₁.Holds a p v ∧ ψ₂.Holds a p v) := rfl
theorem CALNestedFormula.holds_or {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (ψ₁ ψ₂ : CALNestedFormula) :
    (CALNestedFormula.or ψ₁ ψ₂).Holds a p v = (ψ₁.Holds a p v ∨ ψ₂.Holds a p v) := rfl

theorem CALNestedFormula.toRPN_tt : CALNestedFormula.tt.toRPN = [.tt] := rfl
theorem CALNestedFormula.toRPN_ff : CALNestedFormula.ff.toRPN = [.ff] := rfl
theorem CALNestedFormula.toRPN_atom (a : CALNestedAtom) :
    (CALNestedFormula.atom a).toRPN = [.atom a] := rfl

theorem CALNestedSat_mem_iff (I : CALNestedInstance) :
    I ∈ CALNestedSat ↔ I.wellFormed = true ∧
      ∃ (a : Fin I.numArrays → ℕ → ℕ) (p : Fin I.numIndices → ℕ) (v : Fin I.numElems → ℕ),
        (∀ spec ∈ I.mapDefs, ∀ i : ℕ, spec.Holds (appendFin (fun j => a j i) v)) ∧
        I.formula.Holds a p v := by cases I; exact Iff.rfl

theorem nestedThreeVarCoeffs_eq (i j k : ℕ) (ci cj ck : ℤ) :
    nestedThreeVarCoeffs i j k ci cj ck =
      (List.range (max (max i j) k + 1)).map fun idx =>
        (if idx == i then ci else 0) + (if idx == j then cj else 0) +
          (if idx == k then ck else 0) := rfl

theorem nestedAddQFLIA_eq (res r₁ r₂ : ℕ) :
    nestedAddQFLIA res r₁ r₂ = nestedAddVarsEqQFLIA r₁ r₂ res := rfl

theorem nestedSubQFLIA_eq (res r₁ r₂ : ℕ) :
    nestedSubQFLIA res r₁ r₂ =
      .or (.and (.atom ⟨twoVarCoeffs r₂ r₁ 1 (-1), 0⟩) (nestedAddVarsEqQFLIA res r₂ r₁))
        (.and (.atom ⟨twoVarCoeffs r₁ r₂ 1 (-1), -1⟩) (varEqConstQFLIA res 0)) := rfl

theorem nestedSmulQFLIA_eq (res c r : ℕ) :
    nestedSmulQFLIA res c r =
      .and (.atom ⟨twoVarCoeffs r res (c : ℤ) (-1), 0⟩)
        (.atom ⟨twoVarCoeffs r res (-(c : ℤ)) 1, 0⟩) := rfl

theorem nestedIteQFLIA_eq (n newTotal res : ℕ) (cond : QFLIAFormula) (r₁ r₂ : ℕ) :
    nestedIteQFLIA n newTotal res cond r₁ r₂ =
      .or (.and (shiftQFLIA n newTotal cond) (eqVarsQFLIA res r₁))
        (.and (.not (shiftQFLIA n newTotal cond)) (eqVarsQFLIA res r₂)) := rfl

theorem CALArrayTerm.newCount_var (idx : ℕ) : (CALArrayTerm.var idx).newCount = 0 := rfl
theorem CALArrayTerm.newCount_const (val : ℕ) : (CALArrayTerm.const val).newCount = 1 := rfl
theorem CALArrayTerm.newCount_write (arr : CALArrayTerm) (idx val : ℕ) :
    (CALArrayTerm.write arr idx val).newCount = arr.newCount + 1 := rfl
theorem CALArrayTerm.newCount_add (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.add t₁ t₂).newCount = t₂.newCount + t₁.newCount + 1 := rfl
theorem CALArrayTerm.newCount_sub (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.sub t₁ t₂).newCount = t₂.newCount + t₁.newCount + 1 := rfl
theorem CALArrayTerm.newCount_smul (c : ℕ) (t : CALArrayTerm) :
    (CALArrayTerm.smul c t).newCount = t.newCount + 1 := rfl
theorem CALArrayTerm.newCount_ite (cond : QFLIAFormula) (t₁ t₂ : CALArrayTerm) :
    (CALArrayTerm.ite cond t₁ t₂).newCount = t₂.newCount + t₁.newCount + 1 := rfl

theorem CALNestedAtom.newCount_arrEq (t₁ t₂ : CALArrayTerm) :
    (CALNestedAtom.arrEq t₁ t₂).newCount = t₂.newCount + t₁.newCount := rfl
theorem CALNestedAtom.newCount_idxEq (p₁ p₂ : ℕ) :
    (CALNestedAtom.idxEq p₁ p₂).newCount = 0 := rfl
theorem CALNestedAtom.newCount_readEq (t : CALArrayTerm) (idx val : ℕ) :
    (CALNestedAtom.readEq t idx val).newCount = t.newCount := rfl
theorem CALNestedAtom.newCount_elemIneq (ineq : LinearIneq) :
    (CALNestedAtom.elemIneq ineq).newCount = 0 := rfl

theorem CALNestedToken.newCount_atom (a : CALNestedAtom) :
    (CALNestedToken.atom a).newCount = a.newCount := rfl
theorem CALNestedToken.newCount_tt : CALNestedToken.tt.newCount = 0 := rfl
theorem CALNestedToken.newCount_ff : CALNestedToken.ff.newCount = 0 := rfl
theorem CALNestedToken.newCount_not : CALNestedToken.not.newCount = 0 := rfl
theorem CALNestedToken.newCount_and : CALNestedToken.and.newCount = 0 := rfl
theorem CALNestedToken.newCount_or : CALNestedToken.or.newCount = 0 := rfl

theorem CALNestedFormula.newCount_tt : CALNestedFormula.tt.newCount = 0 := rfl
theorem CALNestedFormula.newCount_ff : CALNestedFormula.ff.newCount = 0 := rfl
theorem CALNestedFormula.newCount_atom (a : CALNestedAtom) :
    (CALNestedFormula.atom a).newCount = a.newCount := rfl
theorem CALNestedFormula.newCount_not (ψ : CALNestedFormula) :
    (CALNestedFormula.not ψ).newCount = ψ.newCount := rfl
theorem CALNestedFormula.newCount_and (ψ₁ ψ₂ : CALNestedFormula) :
    (CALNestedFormula.and ψ₁ ψ₂).newCount = ψ₂.newCount + ψ₁.newCount := rfl
theorem CALNestedFormula.newCount_or (ψ₁ ψ₂ : CALNestedFormula) :
    (CALNestedFormula.or ψ₁ ψ₂).newCount = ψ₂.newCount + ψ₁.newCount := rfl

theorem flattenTermStep_var (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ) (idx : ℕ) :
    flattenTermStep n newTotal st (.var idx) = (st.1, st.2.1, idx :: st.2.2) := rfl
theorem flattenTermStep_const (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ) (val : ℕ) :
    flattenTermStep n newTotal st (.const val) =
      (st.1 + 1, .constArr st.1 val :: st.2.1, st.1 :: st.2.2) := rfl
theorem flattenTermStep_write (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ)
    (idx val : ℕ) :
    flattenTermStep n newTotal st (.write idx val) =
      (st.1 + 1, .writeArr st.1 (st.2.2.headD 0) idx val :: st.2.1, st.1 :: st.2.2.tail) := rfl
theorem flattenTermStep_smul (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ) (c : ℕ) :
    flattenTermStep n newTotal st (.smul c) =
      (st.1 + 1, .mapPointwise (nestedSmulQFLIA st.1 c (st.2.2.headD 0)) :: st.2.1,
        st.1 :: st.2.2.tail) := rfl
theorem flattenTermStep_add (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ) :
    flattenTermStep n newTotal st .add =
      (st.1 + 1,
        .mapPointwise (nestedAddQFLIA st.1 (st.2.2.headD 0) (st.2.2.tail.headD 0)) :: st.2.1,
        st.1 :: st.2.2.tail.tail) := rfl
theorem flattenTermStep_sub (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ) :
    flattenTermStep n newTotal st .sub =
      (st.1 + 1,
        .mapPointwise (nestedSubQFLIA st.1 (st.2.2.headD 0) (st.2.2.tail.headD 0)) :: st.2.1,
        st.1 :: st.2.2.tail.tail) := rfl
theorem flattenTermStep_ite (n newTotal : ℕ) (st : ℕ × List CALArrDef × List ℕ)
    (cond : QFLIAFormula) :
    flattenTermStep n newTotal st (.ite cond) =
      (st.1 + 1,
        .mapPointwise (nestedIteQFLIA n newTotal st.1 cond
          (st.2.2.headD 0) (st.2.2.tail.headD 0)) :: st.2.1,
        st.1 :: st.2.2.tail.tail) := rfl

theorem flattenTermRec_var (n newTotal base idx : ℕ) :
    flattenTermRec n newTotal base (.var idx) = (idx, []) := rfl
theorem flattenTermRec_const (n newTotal base val : ℕ) :
    flattenTermRec n newTotal base (.const val) = (base, [.constArr base val]) := rfl
theorem flattenTermRec_write (n newTotal base : ℕ) (arr : CALArrayTerm) (idx val : ℕ) :
    flattenTermRec n newTotal base (.write arr idx val) =
      let res := flattenTermRec n newTotal base arr
      let nextIdx := base + arr.newCount
      (nextIdx, .writeArr nextIdx res.1 idx val :: res.2) := rfl
theorem flattenTermRec_smul (n newTotal base c : ℕ) (t : CALArrayTerm) :
    flattenTermRec n newTotal base (.smul c t) =
      let res := flattenTermRec n newTotal base t
      let nextIdx := base + t.newCount
      (nextIdx, .mapPointwise (nestedSmulQFLIA nextIdx c res.1) :: res.2) := rfl
theorem flattenTermRec_add (n newTotal base : ℕ) (t₁ t₂ : CALArrayTerm) :
    flattenTermRec n newTotal base (.add t₁ t₂) =
      let res₂ := flattenTermRec n newTotal base t₂
      let res₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      let nextIdx := base + t₂.newCount + t₁.newCount
      (nextIdx, .mapPointwise (nestedAddQFLIA nextIdx res₁.1 res₂.1) :: (res₁.2 ++ res₂.2)) :=
  rfl
theorem flattenTermRec_sub (n newTotal base : ℕ) (t₁ t₂ : CALArrayTerm) :
    flattenTermRec n newTotal base (.sub t₁ t₂) =
      let res₂ := flattenTermRec n newTotal base t₂
      let res₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      let nextIdx := base + t₂.newCount + t₁.newCount
      (nextIdx, .mapPointwise (nestedSubQFLIA nextIdx res₁.1 res₂.1) :: (res₁.2 ++ res₂.2)) :=
  rfl
theorem flattenTermRec_ite (n newTotal base : ℕ) (cond : QFLIAFormula) (t₁ t₂ : CALArrayTerm) :
    flattenTermRec n newTotal base (.ite cond t₁ t₂) =
      let res₂ := flattenTermRec n newTotal base t₂
      let res₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      let nextIdx := base + t₂.newCount + t₁.newCount
      (nextIdx,
        .mapPointwise (nestedIteQFLIA n newTotal nextIdx cond res₁.1 res₂.1) ::
          (res₁.2 ++ res₂.2)) := rfl

theorem flattenFormStep_tt (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken) :
    flattenFormStep n newTotal st .tt = (st.1, st.2.1, .tt :: st.2.2) := rfl
theorem flattenFormStep_ff (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken) :
    flattenFormStep n newTotal st .ff = (st.1, st.2.1, .ff :: st.2.2) := rfl
theorem flattenFormStep_not (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken) :
    flattenFormStep n newTotal st .not = (st.1, st.2.1, .not :: st.2.2) := rfl
theorem flattenFormStep_and (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken) :
    flattenFormStep n newTotal st .and = (st.1, st.2.1, .and :: st.2.2) := rfl
theorem flattenFormStep_or (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken) :
    flattenFormStep n newTotal st .or = (st.1, st.2.1, .or :: st.2.2) := rfl
theorem flattenFormStep_idxEq (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken)
    (p₁ p₂ : ℕ) :
    flattenFormStep n newTotal st (.atom (.idxEq p₁ p₂)) =
      (st.1, st.2.1, .atom (.idxEq p₁ p₂) :: st.2.2) := rfl
theorem flattenFormStep_elemIneq (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken)
    (ineq : LinearIneq) :
    flattenFormStep n newTotal st (.atom (.elemIneq ineq)) =
      (st.1, st.2.1, .atom (.elemIneq ineq) :: st.2.2) := rfl
theorem flattenFormStep_readEq (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken)
    (t : CALArrayTerm) (idx val : ℕ) :
    flattenFormStep n newTotal st (.atom (.readEq t idx val)) =
      let stT := t.toRPN.foldl (flattenTermStep n newTotal) (st.1, [], [])
      (stT.1, stT.2.1 ++ st.2.1, .atom (.readEq (stT.2.2.headD 0) idx val) :: st.2.2) := rfl
theorem flattenFormStep_arrEq (n newTotal : ℕ) (st : ℕ × List CALArrDef × List CALToken)
    (t₁ t₂ : CALArrayTerm) :
    flattenFormStep n newTotal st (.atom (.arrEq t₁ t₂)) =
      let st₂ := t₂.toRPN.foldl (flattenTermStep n newTotal) (st.1, [], [])
      let st₁ := t₁.toRPN.foldl (flattenTermStep n newTotal) (st₂.1, [], [])
      (st₁.1, st₁.2.1 ++ st₂.2.1 ++ st.2.1,
        .atom (.arrEq (st₁.2.2.headD 0) (st₂.2.2.headD 0)) :: st.2.2) := rfl

theorem flattenFormulaRec_tt (n newTotal base : ℕ) :
    flattenFormulaRec n newTotal base .tt = (.tt, []) := rfl
theorem flattenFormulaRec_ff (n newTotal base : ℕ) :
    flattenFormulaRec n newTotal base .ff = (.ff, []) := rfl
theorem flattenFormulaRec_not (n newTotal base : ℕ) (ψ : CALNestedFormula) :
    flattenFormulaRec n newTotal base (.not ψ) =
      let res := flattenFormulaRec n newTotal base ψ
      (.not res.1, res.2) := rfl
theorem flattenFormulaRec_and (n newTotal base : ℕ) (ψ₁ ψ₂ : CALNestedFormula) :
    flattenFormulaRec n newTotal base (.and ψ₁ ψ₂) =
      let res₂ := flattenFormulaRec n newTotal base ψ₂
      let res₁ := flattenFormulaRec n newTotal (base + ψ₂.newCount) ψ₁
      (.and res₁.1 res₂.1, res₁.2 ++ res₂.2) := rfl
theorem flattenFormulaRec_or (n newTotal base : ℕ) (ψ₁ ψ₂ : CALNestedFormula) :
    flattenFormulaRec n newTotal base (.or ψ₁ ψ₂) =
      let res₂ := flattenFormulaRec n newTotal base ψ₂
      let res₁ := flattenFormulaRec n newTotal (base + ψ₂.newCount) ψ₁
      (.or res₁.1 res₂.1, res₁.2 ++ res₂.2) := rfl
theorem flattenFormulaRec_arrEq (n newTotal base : ℕ) (t₁ t₂ : CALArrayTerm) :
    flattenFormulaRec n newTotal base (.atom (.arrEq t₁ t₂)) =
      let r₂ := flattenTermRec n newTotal base t₂
      let r₁ := flattenTermRec n newTotal (base + t₂.newCount) t₁
      (.atom (.arrEq r₁.1 r₂.1), r₁.2 ++ r₂.2) := rfl
theorem flattenFormulaRec_idxEq (n newTotal base p₁ p₂ : ℕ) :
    flattenFormulaRec n newTotal base (.atom (.idxEq p₁ p₂)) = (.atom (.idxEq p₁ p₂), []) := rfl
theorem flattenFormulaRec_readEq (n newTotal base : ℕ) (t : CALArrayTerm) (idx val : ℕ) :
    flattenFormulaRec n newTotal base (.atom (.readEq t idx val)) =
      let r := flattenTermRec n newTotal base t
      (.atom (.readEq r.1 idx val), r.2) := rfl
theorem flattenFormulaRec_elemIneq (n newTotal base : ℕ) (ineq : LinearIneq) :
    flattenFormulaRec n newTotal base (.atom (.elemIneq ineq)) =
      (.atom (.elemIneq ineq), []) := rfl

theorem unsatCAL_eq :
    unsatCAL =
      { numArrays := 0, numIndices := 0, numElems := 0, arrDefs := [], formula := .ff } := rfl

theorem flattenCAL_eq (I : CALNestedInstance) :
    flattenCAL I =
      if !I.wellFormed then unsatCAL
      else
        let newTotal := I.formula.newCount
        let mapDefsFlat := I.mapDefs.map fun spec =>
          CALArrDef.mapPointwise (shiftQFLIA I.numArrays newTotal spec)
        let flat := flattenFormulaRec I.numArrays newTotal I.numArrays I.formula
        { numArrays := I.numArrays + newTotal
          numIndices := I.numIndices
          numElems := I.numElems
          arrDefs := mapDefsFlat ++ flat.2.reverse
          formula := flat.1 } := rfl

end

end Papers.arxiv_2311_06582
