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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2311_06582.ArrayTheory
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Combinatory Array Logic to Generalised Power Reduction (`main.tex:165-167`)

This module formalizes the polynomial-time satisfiability-preserving reduction from quantifier-free
Combinatory Array Logic (de Moura & Bjørner 2009) over linear integer arithmetic to the existential
theory of the generalised power structure `P((ℕ, LIA), ℕ)` with cardinalities (`GenPowerCardSat`),
corresponding to the first Theorem of Section 3 (`main.tex:165-167`) in Rodrigo Raya,
*Combinatory Array Logic with Sums* (`arXiv:2311.06582`).

## Main definitions

* `CALArrDef`: combinator array definitions (`constArr`, `writeArr`, `mapPointwise`).
* `CALAtom`, `CALFormula`, `CALInstance`, `encCAL`, `CALSat`: quantifier-free Combinatory Array
  Logic formulas over arrays `ℕ → ℕ`, index variables `ℕ`, and LIA element variables `ℕ`.
* `calToGenPowerCard`: explicit polynomial-time translation to `GenPowerCardInstance`.

## Main results

* `calToGenPowerCard_sat_iff`: satisfiability preservation `I ∈ CALSat ↔ calToGenPowerCard I ∈
  GenPowerCardSat`.
* `computableInPolyTime_calToGenPowerCard`: polynomial-time computability of the translation.
* `calToGenPowerCard_polyTime_reduction`: **Theorem (`main.tex:165-167`)** — polynomial-time
  many-one reduction from `CALSat` to `GenPowerCardSat`.
* `calQF_mem_NP`: corollary that quantifier-free Combinatory Array Logic over LIA is in `NP`.
* `calSat_nondegenerate_witness`: unconditional non-degenerate satisfiable witness exercising
  `constArr`, `writeArr`, `mapPointwise`, `readEq`, `arrEq`, `idxEq`, and `elemIneq`.
-/

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_2311_06582

public section

/-! ### 1. Quantifier-free Combinatory Array Logic syntax and semantics -/

/-- Combinator definitions of arrays in Combinatory Array Logic over LIA (`main.tex:155-167`):
* `constArr res val`: `a_res = const(v_val)`, i.e. `∀ i, a_res(i) = v_val`.
* `writeArr res src idx val`: `a_res = write(a_src, p_idx, v_val)`.
* `mapPointwise spec`: pointwise combinator `∀ i, spec(a_0(i), …, a_{n-1}(i), v_0, …, v_{e-1})`. -/
inductive CALArrDef : Type
  | constArr (res val : ℕ)
  | writeArr (res src idx val : ℕ)
  | mapPointwise (spec : QFLIAFormula)
  deriving DecidableEq, Repr

/-- Atomic formulas of quantifier-free Combinatory Array Logic. -/
inductive CALAtom : Type
  | arrEq (a₁ a₂ : ℕ)
  | idxEq (p₁ p₂ : ℕ)
  | readEq (arr idx val : ℕ)
  | elemIneq (ineq : LinearIneq)
  deriving DecidableEq, Repr

/-- Quantifier-free Boolean combinations of `CALAtom`. -/
inductive CALFormula : Type
  | tt
  | ff
  | atom (a : CALAtom)
  | not (φ : CALFormula)
  | and (φ₁ φ₂ : CALFormula)
  | or (φ₁ φ₂ : CALFormula)
  deriving DecidableEq, Repr

/-- Prefix / RPN tokens for `CALFormula`. -/
inductive CALToken : Type
  | tt
  | ff
  | not
  | and
  | or
  | atom (a : CALAtom)
  deriving DecidableEq, Repr

/-- Prefix-notation tokenization of `CALFormula`. -/
@[expose] def CALFormula.toPN : CALFormula → List CALToken
  | .tt => [.tt]
  | .ff => [.ff]
  | .atom a => [.atom a]
  | .not ψ => .not :: ψ.toPN
  | .and ψ₁ ψ₂ => .and :: (ψ₁.toPN ++ ψ₂.toPN)
  | .or ψ₁ ψ₂ => .or :: (ψ₁.toPN ++ ψ₂.toPN)

/-- Reverse Polish notation (RPN) tokenization of `CALFormula`. -/
@[expose] def CALFormula.toRPN (φ : CALFormula) : List CALToken :=
  φ.toPN.reverse

theorem CALFormula.toRPN_tt : CALFormula.tt.toRPN = [.tt] := rfl
theorem CALFormula.toRPN_ff : CALFormula.ff.toRPN = [.ff] := rfl
theorem CALFormula.toRPN_atom (a : CALAtom) : (CALFormula.atom a).toRPN = [.atom a] := rfl
@[simp] theorem CALFormula.toRPN_not (ψ : CALFormula) :
    (CALFormula.not ψ).toRPN = ψ.toRPN ++ [.not] := by simp [CALFormula.toRPN, CALFormula.toPN]
@[simp] theorem CALFormula.toRPN_and (ψ₁ ψ₂ : CALFormula) :
    (CALFormula.and ψ₁ ψ₂).toRPN = ψ₂.toRPN ++ ψ₁.toRPN ++ [.and] := by
  simp [CALFormula.toRPN, CALFormula.toPN]
@[simp] theorem CALFormula.toRPN_or (ψ₁ ψ₂ : CALFormula) :
    (CALFormula.or ψ₁ ψ₂).toRPN = ψ₂.toRPN ++ ψ₁.toRPN ++ [.or] := by
  simp [CALFormula.toRPN, CALFormula.toPN]

theorem calToPN_injective : Function.Injective CALFormula.toPN := by
  have hprefix : ∀ (φ₁ φ₂ : CALFormula) (r₁ r₂ : List CALToken),
      φ₁.toPN ++ r₁ = φ₂.toPN ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
    intro φ₁
    induction φ₁ with
    | tt | ff =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALFormula.toPN, List.cons_append, List.nil_append, List.cons.injEq,
        reduceCtorEq, false_and] at h
      exact ⟨rfl, h.2⟩
    | atom a =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALFormula.toPN, List.cons_append, List.nil_append, List.cons.injEq,
        CALToken.atom.injEq, reduceCtorEq, false_and] at h
      exact ⟨congrArg CALFormula.atom h.1, h.2⟩
    | not ψ₁ ih =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALFormula.toPN, List.cons_append, List.nil_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih _ _ _ h; exact ⟨rfl, rfl⟩
    | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp only [CALFormula.toPN, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, reduceCtorEq, false_and, true_and] at h
      obtain ⟨rfl, hrest⟩ := ih₁ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ hrest; exact ⟨rfl, rfl⟩
  intro φ₁ φ₂ h
  exact (hprefix φ₁ φ₂ [] [] (by simpa using h)).1

/-- Quantifier-free Combinatory Array Logic instance (`main.tex:165-167`). -/
@[ext]
structure CALInstance where
  /-- Number of array variables `a_0, …, a_{numArrays - 1} : ℕ → ℕ`. -/
  numArrays : ℕ
  /-- Number of index variables `p_0, …, p_{numIndices - 1} : ℕ`. -/
  numIndices : ℕ
  /-- Number of element variables `v_0, …, v_{numElems - 1} : ℕ`. -/
  numElems : ℕ
  /-- Combinator definitions (`constArr`, `writeArr`, `mapPointwise`). -/
  arrDefs : List CALArrDef
  /-- Quantifier-free Boolean constraint over arrays, indices, reads, and LIA elements. -/
  formula : CALFormula
  deriving DecidableEq, Repr

/-- Well-typedness check for a `CALArrDef`. -/
@[expose] def CALArrDef.wellFormed (n m e : ℕ) : CALArrDef → Bool
  | .constArr res val => decide (res < n) && decide (val < e)
  | .writeArr res src idx val =>
      decide (res < n) && decide (src < n) && decide (idx < m) && decide (val < e)
  | .mapPointwise _ => true

/-- Well-typedness check for a `CALAtom`. -/
@[expose] def CALAtom.wellFormed (n m e : ℕ) : CALAtom → Bool
  | .arrEq a₁ a₂ => decide (a₁ < n) && decide (a₂ < n)
  | .idxEq p₁ p₂ => decide (p₁ < m) && decide (p₂ < m)
  | .readEq a p v => decide (a < n) && decide (p < m) && decide (v < e)
  | .elemIneq _ => true

/-- Well-typedness check for a `CALToken`. -/
@[expose] def CALToken.wellFormed (n m e : ℕ) : CALToken → Bool
  | .atom a => a.wellFormed n m e
  | _ => true

/-- Well-typedness check for a `CALInstance`: all array, index, and element variable indices lie
within their declared bounds. -/
@[expose] def CALInstance.wellFormed (I : CALInstance) : Bool :=
  I.arrDefs.all (CALArrDef.wellFormed I.numArrays I.numIndices I.numElems) &&
  I.formula.toRPN.all (CALToken.wellFormed I.numArrays I.numIndices I.numElems)

theorem CALArrDef.wellFormed_constArr (n m e res val : ℕ) :
    (CALArrDef.constArr res val).wellFormed n m e = (decide (res < n) && decide (val < e)) := rfl
theorem CALArrDef.wellFormed_writeArr (n m e res src idx val : ℕ) :
    (CALArrDef.writeArr res src idx val).wellFormed n m e =
      (decide (res < n) && decide (src < n) && decide (idx < m) && decide (val < e)) := rfl
theorem CALArrDef.wellFormed_mapPointwise (n m e : ℕ) (spec : QFLIAFormula) :
    (CALArrDef.mapPointwise spec).wellFormed n m e = true := rfl
theorem CALAtom.wellFormed_arrEq (n m e a₁ a₂ : ℕ) :
    (CALAtom.arrEq a₁ a₂).wellFormed n m e = (decide (a₁ < n) && decide (a₂ < n)) := rfl
theorem CALAtom.wellFormed_idxEq (n m e p₁ p₂ : ℕ) :
    (CALAtom.idxEq p₁ p₂).wellFormed n m e = (decide (p₁ < m) && decide (p₂ < m)) := rfl
theorem CALAtom.wellFormed_readEq (n m e a p v : ℕ) :
    (CALAtom.readEq a p v).wellFormed n m e =
      (decide (a < n) && decide (p < m) && decide (v < e)) := rfl
theorem CALAtom.wellFormed_elemIneq (n m e : ℕ) (ineq : LinearIneq) :
    (CALAtom.elemIneq ineq).wellFormed n m e = true := rfl
theorem CALToken.wellFormed_atom (n m e : ℕ) (a : CALAtom) :
    (CALToken.atom a).wellFormed n m e = a.wellFormed n m e := rfl
theorem CALToken.wellFormed_tt (n m e : ℕ) : CALToken.tt.wellFormed n m e = true := rfl
theorem CALToken.wellFormed_ff (n m e : ℕ) : CALToken.ff.wellFormed n m e = true := rfl
theorem CALToken.wellFormed_not (n m e : ℕ) : CALToken.not.wellFormed n m e = true := rfl
theorem CALToken.wellFormed_and (n m e : ℕ) : CALToken.and.wellFormed n m e = true := rfl
theorem CALToken.wellFormed_or (n m e : ℕ) : CALToken.or.wellFormed n m e = true := rfl
theorem CALInstance.wellFormed_eq (I : CALInstance) :
    I.wellFormed = (I.arrDefs.all (CALArrDef.wellFormed I.numArrays I.numIndices I.numElems) &&
      I.formula.toRPN.all (CALToken.wellFormed I.numArrays I.numIndices I.numElems)) := rfl

/-- Semantics of a `CALArrDef` on arrays `a`, indices `p`, and elements `v`. -/
@[expose] def CALArrDef.Holds {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALArrDef → Prop
  | .constArr res val =>
      ∃ (hres : res < n) (hval : val < e), ∀ i : ℕ, a ⟨res, hres⟩ i = v ⟨val, hval⟩
  | .writeArr res src idx val =>
      ∃ (hres : res < n) (hsrc : src < n) (hidx : idx < m) (hval : val < e),
        ∀ i : ℕ, a ⟨res, hres⟩ i = if i = p ⟨idx, hidx⟩ then v ⟨val, hval⟩ else a ⟨src, hsrc⟩ i
  | .mapPointwise spec =>
      ∀ i : ℕ, spec.Holds (appendFin (fun j => a j i) v)

/-- Semantics of a `CALAtom` on arrays `a`, indices `p`, and elements `v`. -/
@[expose] def CALAtom.Holds {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALAtom → Prop
  | .arrEq a₁ a₂ =>
      ∃ (h₁ : a₁ < n) (h₂ : a₂ < n), ∀ i : ℕ, a ⟨a₁, h₁⟩ i = a ⟨a₂, h₂⟩ i
  | .idxEq p₁ p₂ =>
      ∃ (h₁ : p₁ < m) (h₂ : p₂ < m), p ⟨p₁, h₁⟩ = p ⟨p₂, h₂⟩
  | .readEq arr idx val =>
      ∃ (ha : arr < n) (hp : idx < m) (hv : val < e), a ⟨arr, ha⟩ (p ⟨idx, hp⟩) = v ⟨val, hv⟩
  | .elemIneq ineq => ineq.Holds v

/-- Semantics of a `CALFormula` on arrays `a`, indices `p`, and elements `v`. -/
@[expose] def CALFormula.Holds {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) : CALFormula → Prop
  | .tt => True
  | .ff => False
  | .atom at0 => at0.Holds a p v
  | .not ψ => ¬ ψ.Holds a p v
  | .and ψ₁ ψ₂ => ψ₁.Holds a p v ∧ ψ₂.Holds a p v
  | .or ψ₁ ψ₂ => ψ₁.Holds a p v ∨ ψ₂.Holds a p v

theorem CALAtom.holds_arrEq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (a₁ a₂ : ℕ) : (CALAtom.arrEq a₁ a₂).Holds a p v =
      (∃ (h₁ : a₁ < n) (h₂ : a₂ < n), ∀ i : ℕ, a ⟨a₁, h₁⟩ i = a ⟨a₂, h₂⟩ i) := rfl
theorem CALAtom.holds_idxEq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (p₁ p₂ : ℕ) : (CALAtom.idxEq p₁ p₂).Holds a p v =
      (∃ (h₁ : p₁ < m) (h₂ : p₂ < m), p ⟨p₁, h₁⟩ = p ⟨p₂, h₂⟩) := rfl
theorem CALAtom.holds_readEq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (arr idx val : ℕ) : (CALAtom.readEq arr idx val).Holds a p v =
      (∃ (ha : arr < n) (hp : idx < m) (hv : val < e),
        a ⟨arr, ha⟩ (p ⟨idx, hp⟩) = v ⟨val, hv⟩) := rfl
theorem CALAtom.holds_elemIneq {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (ineq : LinearIneq) :
    (CALAtom.elemIneq ineq).Holds a p v ↔ ineq.Holds v := by cases ineq; exact Iff.rfl

theorem CALFormula.holds_tt {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ) :
    CALFormula.tt.Holds a p v = True := rfl
theorem CALFormula.holds_ff {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ) :
    CALFormula.ff.Holds a p v = False := rfl
theorem CALFormula.holds_atom {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (at0 : CALAtom) :
    (CALFormula.atom at0).Holds a p v ↔ at0.Holds a p v := Iff.rfl
theorem CALFormula.holds_not {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (ψ : CALFormula) : (CALFormula.not ψ).Holds a p v = (¬ ψ.Holds a p v) := rfl
theorem CALFormula.holds_and {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (ψ₁ ψ₂ : CALFormula) : (CALFormula.and ψ₁ ψ₂).Holds a p v = (ψ₁.Holds a p v ∧ ψ₂.Holds a p v) :=
  rfl
theorem CALFormula.holds_or {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (ψ₁ ψ₂ : CALFormula) : (CALFormula.or ψ₁ ψ₂).Holds a p v = (ψ₁.Holds a p v ∨ ψ₂.Holds a p v) :=
  rfl

/-- Satisfiability of a quantifier-free Combinatory Array Logic formula (`main.tex:165-167`). -/
@[expose] def CALSat : Set CALInstance :=
  {I | I.wellFormed = true ∧
    ∃ (a : Fin I.numArrays → ℕ → ℕ) (p : Fin I.numIndices → ℕ) (v : Fin I.numElems → ℕ),
      (∀ d ∈ I.arrDefs, d.Holds a p v) ∧ I.formula.Holds a p v}

theorem CALSat_mem_iff (I : CALInstance) :
    I ∈ CALSat ↔ I.wellFormed = true ∧
      ∃ (a : Fin I.numArrays → ℕ → ℕ) (p : Fin I.numIndices → ℕ) (v : Fin I.numElems → ℕ),
        (∀ d ∈ I.arrDefs, d.Holds a p v) ∧ I.formula.Holds a p v := by cases I; exact Iff.rfl

/-! ### 2. Canonical encodings for `CALInstance` -/

/-- Canonical binary encoding of `CALArrDef`. -/
@[expose] def encCALArrDef : CALArrDef ↪ List Bool :=
  let encBody := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encQFLIA
  ⟨fun d =>
      match d with
      | .constArr res val => encPair encUnary encBody (0, (((res, val), (0, 0)), .tt))
      | .writeArr res src idx val =>
          encPair encUnary encBody (1, (((res, src), (idx, val)), .tt))
      | .mapPointwise spec => encPair encUnary encBody (2, (((0, 0), (0, 0)), spec)),
    fun a b h => by
      cases a <;> cases b <;>
        (have hp := (encPair encUnary encBody).injective h
         simp only [Prod.mk.injEq] at hp)
      all_goals try omega
      · exact congrArg₂ CALArrDef.constArr hp.2.1.1.1 hp.2.1.1.2
      · rw [hp.2.1.1.1, hp.2.1.1.2, hp.2.1.2.1, hp.2.1.2.2]
      · exact congrArg CALArrDef.mapPointwise hp.2.2⟩

theorem encCALArrDef_apply (d : CALArrDef) :
    encCALArrDef d = encPair encUnary
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encQFLIA)
      (match d with
       | .constArr res val => (0, (((res, val), (0, 0)), .tt))
       | .writeArr res src idx val => (1, (((res, src), (idx, val)), .tt))
       | .mapPointwise spec => (2, (((0, 0), (0, 0)), spec))) := by cases d <;> rfl

/-- Canonical binary encoding of `CALAtom`. -/
@[expose] def encCALAtom : CALAtom ↪ List Bool :=
  let encBody := encPair (encPair (encPair encUnary encUnary) encUnary) encLinearIneq
  ⟨fun a =>
      match a with
      | .arrEq a₁ a₂ => encPair encUnary encBody (0, (((a₁, a₂), 0), ⟨[], 0⟩))
      | .idxEq p₁ p₂ => encPair encUnary encBody (1, (((p₁, p₂), 0), ⟨[], 0⟩))
      | .readEq arr idx val => encPair encUnary encBody (2, (((arr, idx), val), ⟨[], 0⟩))
      | .elemIneq ineq => encPair encUnary encBody (3, (((0, 0), 0), ineq)),
    fun a b h => by
      cases a <;> cases b <;>
        (have hp := (encPair encUnary encBody).injective h
         simp only [Prod.mk.injEq] at hp)
      all_goals try omega
      · exact congrArg₂ CALAtom.arrEq hp.2.1.1.1 hp.2.1.1.2
      · exact congrArg₂ CALAtom.idxEq hp.2.1.1.1 hp.2.1.1.2
      · rw [hp.2.1.1.1, hp.2.1.1.2, hp.2.1.2]
      · exact congrArg CALAtom.elemIneq hp.2.2⟩

theorem encCALAtom_apply (a : CALAtom) :
    encCALAtom a = encPair encUnary
      (encPair (encPair (encPair encUnary encUnary) encUnary) encLinearIneq)
      (match a with
       | .arrEq a₁ a₂ => (0, (((a₁, a₂), 0), ⟨[], 0⟩))
       | .idxEq p₁ p₂ => (1, (((p₁, p₂), 0), ⟨[], 0⟩))
       | .readEq arr idx val => (2, (((arr, idx), val), ⟨[], 0⟩))
       | .elemIneq ineq => (3, (((0, 0), 0), ineq))) := by cases a <;> rfl

/-- Canonical binary encoding of `CALToken`. -/
@[expose] def encCALToken : CALToken ↪ List Bool :=
  ⟨fun t =>
      match t with
      | .tt => encPair encUnary encCALAtom (0, .arrEq 0 0)
      | .ff => encPair encUnary encCALAtom (1, .arrEq 0 0)
      | .not => encPair encUnary encCALAtom (2, .arrEq 0 0)
      | .and => encPair encUnary encCALAtom (3, .arrEq 0 0)
      | .or => encPair encUnary encCALAtom (4, .arrEq 0 0)
      | .atom a => encPair encUnary encCALAtom (5, a),
    fun a b h => by
      cases a <;> cases b <;>
        (have hp := (encPair encUnary encCALAtom).injective h
         simp only [Prod.mk.injEq] at hp)
      all_goals try omega
      all_goals try rfl
      exact congrArg CALToken.atom hp.2⟩

theorem encCALToken_apply (t : CALToken) :
    encCALToken t = encPair encUnary encCALAtom
      (match t with
       | .tt => (0, .arrEq 0 0) | .ff => (1, .arrEq 0 0) | .not => (2, .arrEq 0 0)
       | .and => (3, .arrEq 0 0) | .or => (4, .arrEq 0 0) | .atom a => (5, a)) := by
  cases t <;> rfl

/-- Canonical binary encoding of `CALFormula` via its RPN token list. -/
@[expose] def encCALFormula : CALFormula ↪ List Bool :=
  ⟨fun φ => encList encCALToken φ.toRPN,
    fun _ _ h => calToPN_injective (List.reverse_injective ((encList encCALToken).injective h))⟩

theorem encCALFormula_apply (φ : CALFormula) : encCALFormula φ = encList encCALToken φ.toRPN := rfl

/-- Canonical binary encoding of `CALInstance`. -/
@[expose] def encCAL : CALInstance ↪ List Bool :=
  ⟨fun I =>
      encPair
        (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList encCALArrDef) encCALFormula)
        (((I.numArrays, I.numIndices), I.numElems), (I.arrDefs, I.formula)),
    fun a b h => by
      have hp := (encPair
        (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList encCALArrDef) encCALFormula)).injective h
      have h1 := congrArg Prod.fst hp
      have h11 := congrArg Prod.fst h1
      have h2 := congrArg Prod.snd hp
      exact CALInstance.ext (congrArg Prod.fst h11) (congrArg Prod.snd h11)
        (congrArg Prod.snd h1) (congrArg Prod.fst h2) (congrArg Prod.snd h2)⟩

theorem encCAL_apply (I : CALInstance) :
    encCAL I = encPair (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encCALArrDef) encCALFormula)
      (((I.numArrays, I.numIndices), I.numElems), (I.arrDefs, I.formula)) := rfl

/-! ### 3. Polynomial-time translation `calToGenPowerCard` -/

/-- Coefficient list with `c` at position `i` and `0` elsewhere. -/
@[expose] def unitCoeffs (i : ℕ) (c : ℤ) : List ℤ :=
  List.replicate i 0 ++ [c]

theorem unitCoeffs_eq (i : ℕ) (c : ℤ) : unitCoeffs i c = List.replicate i 0 ++ [c] := rfl

/-- Coefficient list with `ci` at position `i` and `cj` at position `j` (added if `i = j`). -/
@[expose] def twoVarCoeffs (i j : ℕ) (ci cj : ℤ) : List ℤ :=
  (List.range (max i j + 1)).map fun k => (if k == i then ci else 0) + (if k == j then cj else 0)

theorem twoVarCoeffs_eq (i j : ℕ) (ci cj : ℤ) :
    twoVarCoeffs i j ci cj =
      (List.range (max i j + 1)).map fun k =>
        (if k == i then ci else 0) + (if k == j then cj else 0) := rfl

/-- `QFLIAFormula` asserting `x_i = c`. -/
@[expose] def varEqConstQFLIA (i : ℕ) (c : ℤ) : QFLIAFormula :=
  .and (.atom ⟨unitCoeffs i 1, c⟩) (.atom ⟨unitCoeffs i (-1), -c⟩)

theorem varEqConstQFLIA_toRPN (i : ℕ) (c : ℤ) :
    (varEqConstQFLIA i c).toRPN =
      [.atom ⟨unitCoeffs i (-1), -c⟩, .atom ⟨unitCoeffs i 1, c⟩, .and] := rfl

/-- `QFLIAFormula` asserting `x_i = x_j`. -/
@[expose] def eqVarsQFLIA (i j : ℕ) : QFLIAFormula :=
  .and (.atom ⟨twoVarCoeffs i j 1 (-1), 0⟩) (.atom ⟨twoVarCoeffs i j (-1) 1, 0⟩)

theorem eqVarsQFLIA_toRPN (i j : ℕ) :
    (eqVarsQFLIA i j).toRPN =
      [.atom ⟨twoVarCoeffs i j (-1) 1, 0⟩, .atom ⟨twoVarCoeffs i j 1 (-1), 0⟩, .and] := rfl

/-- Insert `m` zero coefficients at position `n` in a `LinearIneq` (moving element variables past
`m` newly introduced indicator array variables). -/
@[expose] def shiftLinearIneq (n m : ℕ) (a : LinearIneq) : LinearIneq :=
  ⟨if a.coeffs.length ≤ n then a.coeffs
    else a.coeffs.take n ++ List.replicate m 0 ++ a.coeffs.drop n, a.rhs⟩

theorem shiftLinearIneq_eq (n m : ℕ) (a : LinearIneq) :
    shiftLinearIneq n m a =
      ⟨if a.coeffs.length ≤ n then a.coeffs
        else a.coeffs.take n ++ List.replicate m 0 ++ a.coeffs.drop n, a.rhs⟩ := rfl

/-- Shift every atom in a `QFLIAFormula` by inserting `m` zero coefficients at position `n`. -/
@[expose] def shiftQFLIA (n m : ℕ) : QFLIAFormula → QFLIAFormula
  | .tt => .tt
  | .ff => .ff
  | .atom a => .atom (shiftLinearIneq n m a)
  | .not ψ => .not (shiftQFLIA n m ψ)
  | .and ψ₁ ψ₂ => .and (shiftQFLIA n m ψ₁) (shiftQFLIA n m ψ₂)
  | .or ψ₁ ψ₂ => .or (shiftQFLIA n m ψ₁) (shiftQFLIA n m ψ₂)

theorem shiftQFLIA_atom (n m : ℕ) (a : LinearIneq) :
    shiftQFLIA n m (.atom a) = .atom (shiftLinearIneq n m a) := rfl
theorem shiftQFLIA_not (n m : ℕ) (ψ : QFLIAFormula) :
    shiftQFLIA n m (.not ψ) = .not (shiftQFLIA n m ψ) := rfl
theorem shiftQFLIA_and (n m : ℕ) (ψ₁ ψ₂ : QFLIAFormula) :
    shiftQFLIA n m (.and ψ₁ ψ₂) = .and (shiftQFLIA n m ψ₁) (shiftQFLIA n m ψ₂) := rfl
theorem shiftQFLIA_or (n m : ℕ) (ψ₁ ψ₂ : QFLIAFormula) :
    shiftQFLIA n m (.or ψ₁ ψ₂) = .or (shiftQFLIA n m ψ₁) (shiftQFLIA n m ψ₂) := rfl

/-- Conjunction of a list of linear inequalities. -/
@[expose] def conjAtoms : List LinearIneq → QFLIAFormula
  | [] => .tt
  | a :: rest => .and (.atom a) (conjAtoms rest)

theorem conjAtoms_cons (a : LinearIneq) (rest : List LinearIneq) :
    conjAtoms (a :: rest) = .and (.atom a) (conjAtoms rest) := rfl

/-- Pair of set interpretations (of fixed length 2) associated to a `CALArrDef`. -/
@[expose] def arrDefSetInterps (n m : ℕ) : CALArrDef → List QFLIAFormula
  | .constArr res val => [eqVarsQFLIA res (n + m + val), .tt]
  | .writeArr res src _ val => [eqVarsQFLIA res (n + m + val), eqVarsQFLIA res src]
  | .mapPointwise spec => [shiftQFLIA n m spec, .tt]

/-- Pair of set inclusions (of fixed length 2) associated to `(d, idx)` in `arrDefs.zipIdx`. -/
@[expose] def arrDefInclusions (m : ℕ) (p : CALArrDef × ℕ) : List (SetExpr × SetExpr) :=
  match p.1 with
  | .constArr _ _ => [(.compl .empty, .var (m + 2 * p.2)), (.empty, .empty)]
  | .writeArr _ _ idx _ =>
      [(.var idx, .var (m + 2 * p.2)), (.compl (.var idx), .var (m + 2 * p.2 + 1))]
  | .mapPointwise _ => [(.compl .empty, .var (m + 2 * p.2)), (.empty, .empty)]

/-- Set interpretation associated to a single RPN token of `I.formula`. -/
@[expose] def calTokenSetInterp (n m : ℕ) : CALToken → QFLIAFormula
  | .atom (.arrEq a₁ a₂) => eqVarsQFLIA a₁ a₂
  | .atom (.readEq a _ v) => eqVarsQFLIA a (n + m + v)
  | _ => .tt

/-- Set inclusion associated to `(tok, t)` in `I.formula.toRPN.zipIdx`. -/
@[expose] def calTokenInclusion (setBase : ℕ) (p : CALToken × ℕ) : SetExpr × SetExpr :=
  match p.1 with
  | .atom (.arrEq _ _) => (.compl .empty, .var (setBase + p.2))
  | .atom (.idxEq p₁ p₂) => (.var p₁, .var p₂)
  | .atom (.readEq _ idx _) => (.var idx, .var (setBase + p.2))
  | _ => (.empty, .empty)

/-- Translate a `CALFormula` to a `QFLIAFormula` over `cardVals ++ incVals ++ params`, where
`incBase = m + 2 * D` is the offset of `formInclusions` and `paramOff = m + 2 * D + R` is the
offset of `params`. Parameter `pos` tracks the starting index in `toRPN`. -/
@[expose] def translateCALFormula (incBase paramOff : ℕ) : CALFormula → ℕ → QFLIAFormula
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .atom (.elemIneq ineq), _ => .atom ⟨List.replicate paramOff 0 ++ ineq.coeffs, ineq.rhs⟩
  | .atom _, pos => .atom ⟨unitCoeffs (incBase + pos) (-1), -1⟩
  | .not ψ, pos => .not (translateCALFormula incBase paramOff ψ pos)
  | .and ψ₁ ψ₂, pos =>
      .and (translateCALFormula incBase paramOff ψ₁ (pos + ψ₂.toRPN.length))
        (translateCALFormula incBase paramOff ψ₂ pos)
  | .or ψ₁ ψ₂, pos =>
      .or (translateCALFormula incBase paramOff ψ₁ (pos + ψ₂.toRPN.length))
        (translateCALFormula incBase paramOff ψ₂ pos)

theorem translateCALFormula_not (incBase paramOff : ℕ) (ψ : CALFormula) (pos : ℕ) :
    translateCALFormula incBase paramOff (.not ψ) pos =
      .not (translateCALFormula incBase paramOff ψ pos) := rfl
theorem translateCALFormula_and (incBase paramOff : ℕ) (ψ₁ ψ₂ : CALFormula) (pos : ℕ) :
    translateCALFormula incBase paramOff (.and ψ₁ ψ₂) pos =
      .and (translateCALFormula incBase paramOff ψ₁ (pos + ψ₂.toRPN.length))
        (translateCALFormula incBase paramOff ψ₂ pos) := rfl
theorem translateCALFormula_or (incBase paramOff : ℕ) (ψ₁ ψ₂ : CALFormula) (pos : ℕ) :
    translateCALFormula incBase paramOff (.or ψ₁ ψ₂) pos =
      .or (translateCALFormula incBase paramOff ψ₁ (pos + ψ₂.toRPN.length))
        (translateCALFormula incBase paramOff ψ₂ pos) := rfl

/-- Fixed unsatisfiable `GenPowerCardInstance` returned for ill-typed `CALInstance` inputs. -/
@[expose] def unsatGenPowerCard : GenPowerCardInstance :=
  { numArrays := 0
    numParams := 0
    extraVars := 0
    setInterps := []
    cardExprs := []
    inclusions := []
    baFormula := .ff }

theorem unsatGenPowerCard_baFormula : unsatGenPowerCard.baFormula = .ff := rfl

/-- Explicit polynomial-time translation of a quantifier-free Combinatory Array Logic instance
into a `GenPowerCardInstance` (`main.tex:165-167`). -/
@[expose] def calToGenPowerCard (I : CALInstance) : GenPowerCardInstance :=
  if !I.wellFormed then unsatGenPowerCard
  else
    let n := I.numArrays
    let m := I.numIndices
    let e := I.numElems
    let D := I.arrDefs.length
    let R := I.formula.toRPN.length
    let indSetInterps := (List.range m).map fun r => varEqConstQFLIA (n + r) 1
    let defSetInterps := I.arrDefs.flatMap (arrDefSetInterps n m)
    let formSetInterps := I.formula.toRPN.map (calTokenSetInterp n m)
    let cardExprs := (List.range m).map SetExpr.var
    let defInclusions := I.arrDefs.zipIdx.flatMap (arrDefInclusions m)
    let formInclusions := I.formula.toRPN.zipIdx.map (calTokenInclusion (m + 2 * D))
    let cardAtoms := (List.range m).flatMap fun r =>
      [⟨unitCoeffs r 1, 1⟩, ⟨unitCoeffs r (-1), -1⟩]
    let defAtoms := (List.range (2 * D)).map fun k => ⟨unitCoeffs (m + k) (-1), -1⟩
    let baFormula :=
      .and (conjAtoms (cardAtoms ++ defAtoms))
        (translateCALFormula (m + 2 * D) (m + 2 * D + R) I.formula 0)
    { numArrays := n + m
      numParams := e
      extraVars := 0
      setInterps := indSetInterps ++ defSetInterps ++ formSetInterps
      cardExprs := cardExprs
      inclusions := defInclusions ++ formInclusions
      baFormula := baFormula }

/-! ### 4. Semantic evaluation lemmas for the building blocks -/

private lemma unitCoeffs_getD (i k : ℕ) (c : ℤ) :
    (unitCoeffs i c).getD k 0 = if k = i then c else 0 := by
  simp only [unitCoeffs]
  by_cases h : k < i
  · have hne : k ≠ i := Nat.ne_of_lt h
    simp only [hne, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · by_cases heq : k = i
    · subst heq
      simp only [↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
      simp
    · simp only [heq, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by simp; omega)]

private lemma linearIneq_unitCoeffs_holds {d : ℕ} (i : ℕ) (hi : i < d) (c b : ℤ)
    (x : Fin d → ℕ) :
    (LinearIneq.mk (unitCoeffs i c) b).Holds x ↔ c * (x ⟨i, hi⟩ : ℤ) ≤ b := by
  rw [LinearIneq.holds_iff_sum_le]
  have hsum : (∑ k : Fin d, (unitCoeffs i c).getD k.1 0 * (x k : ℤ)) = c * (x ⟨i, hi⟩ : ℤ) := by
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [unitCoeffs_getD, ↓reduceIte]
    · intro k _ hne
      have hk : k.1 ≠ i := fun h => hne (Fin.ext h)
      simp only [unitCoeffs_getD, hk, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]

private lemma linearIneq_unitCoeffs_eval (i : ℕ) (c b : ℤ) (xs : List ℕ) (hi : i < xs.length) :
    (LinearIneq.mk (unitCoeffs i c) b).eval xs = decide (c * (xs[i] : ℤ) ≤ b) := by
  have hof : List.ofFn (fun k : Fin xs.length => xs[k.1]) = xs := by
    apply List.ext_getElem (by simp)
    intro k hk _; simp
  have hiff := (LinearIneq.mk (unitCoeffs i c) b).eval_ofFn_iff (fun k : Fin xs.length => xs[k.1])
  rw [hof, linearIneq_unitCoeffs_holds i hi] at hiff
  by_cases hc : c * (xs[i] : ℤ) ≤ b
  · simp only [hc, decide_true]; exact hiff.mpr hc
  · simp only [hc, decide_false]; exact Bool.eq_false_iff.mpr fun ht => hc (hiff.mp ht)

private lemma twoVarCoeffs_getD (i j k : ℕ) (ci cj : ℤ) :
    (twoVarCoeffs i j ci cj).getD k 0 = (if k = i then ci else 0) + (if k = j then cj else 0) := by
  simp only [twoVarCoeffs]
  by_cases h : k < max i j + 1
  · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map, List.getElem_range]
    simp
  · have hni : k ≠ i := by omega
    have hnj : k ≠ j := by omega
    simp only [hni, hnj, ↓reduceIte, add_zero]
    rw [List.getD_eq_default _ _ (by simp; omega)]

theorem eqVarsQFLIA_holds {d : ℕ} (i j : ℕ) (hi : i < d) (hj : j < d) (x : Fin d → ℕ) :
    (eqVarsQFLIA i j).Holds x ↔ x ⟨i, hi⟩ = x ⟨j, hj⟩ := by
  have hsum : ∀ ci cj : ℤ,
      (∑ k : Fin d, (twoVarCoeffs i j ci cj).getD k.1 0 * (x k : ℤ)) =
        ci * (x ⟨i, hi⟩ : ℤ) + cj * (x ⟨j, hj⟩ : ℤ) := by
    intro ci cj
    have h1 : (∑ k : Fin d, (twoVarCoeffs i j ci cj).getD k.1 0 * (x k : ℤ)) =
        (∑ k : Fin d, (if k.1 = i then ci else 0) * (x k : ℤ)) +
        (∑ k : Fin d, (if k.1 = j then cj else 0) * (x k : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [twoVarCoeffs_getD, add_mul]
    rw [h1]
    have hsi : (∑ k : Fin d, (if k.1 = i then ci else 0) * (x k : ℤ)) = ci * (x ⟨i, hi⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hne; have : k.1 ≠ i := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsj : (∑ k : Fin d, (if k.1 = j then cj else 0) * (x k : ℤ)) = cj * (x ⟨j, hj⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hne; have : k.1 ≠ j := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsi, hsj]
  simp only [eqVarsQFLIA, QFLIAFormula.holds_and, QFLIAFormula.holds_atom,
    LinearIneq.holds_iff_sum_le, hsum]
  omega

theorem varEqConstQFLIA_holds {d : ℕ} (i : ℕ) (hi : i < d) (c : ℤ) (x : Fin d → ℕ) :
    (varEqConstQFLIA i c).Holds x ↔ (x ⟨i, hi⟩ : ℤ) = c := by
  simp only [varEqConstQFLIA, QFLIAFormula.holds_and, QFLIAFormula.holds_atom,
    linearIneq_unitCoeffs_holds i hi]
  omega

private lemma shiftLinearIneq_holds {n m e : ℕ} (a : LinearIneq)
    (av : Fin n → ℕ) (bv : Fin m → ℕ) (vv : Fin e → ℕ) :
    (shiftLinearIneq n m a).Holds (appendFin (appendFin av bv) vv) ↔
      a.Holds (appendFin av vv) := by
  simp only [shiftLinearIneq, LinearIneq.holds_iff_sum_le]
  have hsum :
      (∑ k : Fin (n + m + e),
        (if a.coeffs.length ≤ n then a.coeffs
          else a.coeffs.take n ++ List.replicate m 0 ++ a.coeffs.drop n).getD k.1 0 *
          ((appendFin (appendFin av bv) vv k : ℕ) : ℤ)) =
      ∑ k : Fin (n + e), a.coeffs.getD k.1 0 * ((appendFin av vv k : ℕ) : ℤ) := by
    let f1 : ℕ → ℤ := fun k =>
      if hk : k < n + m + e then
        (if a.coeffs.length ≤ n then a.coeffs
          else a.coeffs.take n ++ List.replicate m 0 ++ a.coeffs.drop n).getD k 0 *
          ((appendFin (appendFin av bv) vv ⟨k, hk⟩ : ℕ) : ℤ)
      else 0
    let f2 : ℕ → ℤ := fun k =>
      if hk : k < n + e then
        a.coeffs.getD k 0 * ((appendFin av vv ⟨k, hk⟩ : ℕ) : ℤ)
      else 0
    have hlhs : (∑ k : Fin (n + m + e),
        (if a.coeffs.length ≤ n then a.coeffs
          else a.coeffs.take n ++ List.replicate m 0 ++ a.coeffs.drop n).getD k.1 0 *
          ((appendFin (appendFin av bv) vv k : ℕ) : ℤ)) = ∑ k ∈ Finset.range (n + m + e), f1 k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [f1, k.2]
    have hrhs : (∑ k : Fin (n + e), a.coeffs.getD k.1 0 * ((appendFin av vv k : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (n + e), f2 k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [f2, k.2]
    rw [hlhs, hrhs, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have hpart1 : ∑ k ∈ Finset.range n, f1 k = ∑ k ∈ Finset.range n, f2 k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [f1, f2, show k < n + m + e by omega, show k < n + e by omega, ↓reduceDIte,
        appendFin_apply, show k < n + m by omega, hkn]
      congr 1
      split_ifs with hlen
      · rfl
      · have hkn_lt : k < a.coeffs.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_take, List.getD_eq_getElem _ _ hkn_lt]
    have hpart2 : ∑ k ∈ Finset.range m, f1 (n + k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      simp only [f1, show n + k < n + m + e by omega, ↓reduceDIte]
      have hzero : (if a.coeffs.length ≤ n then a.coeffs
          else a.coeffs.take n ++ List.replicate m 0 ++ a.coeffs.drop n).getD (n + k) 0 = 0 := by
        split_ifs with hlen
        · exact List.getD_eq_default _ _ (by omega)
        · have htake : (a.coeffs.take n).length = n := by simp; omega
          rw [List.getD_eq_getElem _ _ (by simp [htake]; omega),
            List.getElem_append_left (by simp [htake]; omega),
            List.getElem_append_right (by omega)]
          simp [htake]
      rw [hzero, zero_mul]
    have hpart3 : ∑ k ∈ Finset.range e, f1 (n + m + k) = ∑ k ∈ Finset.range e, f2 (n + k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hke : k < e := Finset.mem_range.mp hk
      simp only [f1, f2, show n + m + k < n + m + e by omega, show n + k < n + e by omega,
        appendFin_apply, show ¬(n + m + k < n + m) by omega, show ¬(n + k < n) by omega,
        ↓reduceDIte]
      have hsub1 : n + m + k - (n + m) = k := by omega
      have hsub2 : n + k - n = k := by omega
      simp only [hsub1, hsub2]
      congr 1
      split_ifs with hlen
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      · have htake : (a.coeffs.take n).length = n := by simp; omega
        by_cases hlt : n + k < a.coeffs.length
        · rw [List.getD_eq_getElem _ _ (by simp [htake]; omega),
            List.getElem_append_right (by simp [htake]),
            List.getElem_drop, List.getD_eq_getElem _ _ hlt]
          congr 1; simp [htake]
        · rw [List.getD_eq_default _ _ (by simp [htake]; omega),
            List.getD_eq_default _ _ (by omega)]
    rw [hpart1, hpart2, hpart3, add_zero]
  rw [hsum]

private lemma shiftQFLIA_holds {n m e : ℕ} (φ : QFLIAFormula)
    (av : Fin n → ℕ) (bv : Fin m → ℕ) (vv : Fin e → ℕ) :
    (shiftQFLIA n m φ).Holds (appendFin (appendFin av bv) vv) ↔
      φ.Holds (appendFin av vv) := by
  induction φ with
  | tt => simp [shiftQFLIA]
  | ff => simp [shiftQFLIA]
  | atom a => exact shiftLinearIneq_holds a av bv vv
  | not ψ ih => simp [shiftQFLIA, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [shiftQFLIA, QFLIAFormula.holds_and, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [shiftQFLIA, QFLIAFormula.holds_or, ih₁, ih₂]

private lemma conjAtoms_eval (l : List LinearIneq) (xs : List ℕ) :
    (conjAtoms l).eval xs = true ↔ ∀ a ∈ l, a.eval xs = true := by
  induction l with
  | nil => simp [conjAtoms]
  | cons a rest ih =>
    simp [conjAtoms, ih]

private lemma elemIneq_shifted_eval {e : ℕ} (paramOff : ℕ) (ineq : LinearIneq)
    (prefixList : List ℕ) (hpref : prefixList.length = paramOff) (v : Fin e → ℕ) :
    (LinearIneq.mk (List.replicate paramOff 0 ++ ineq.coeffs) ineq.rhs).eval
        (prefixList ++ List.ofFn v) = true ↔ ineq.Holds v := by
  have hlen : (prefixList ++ List.ofFn v).length = paramOff + e := by simp [hpref]
  let f : Fin (paramOff + e) → ℕ := fun k => (prefixList ++ List.ofFn v).getD k.1 0
  have hof : List.ofFn f = prefixList ++ List.ofFn v := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk _
    simp only [List.getElem_ofFn, f, List.getD_eq_getElem _ _ (by omega)]
  rw [← hof, LinearIneq.eval_ofFn_iff, LinearIneq.holds_iff_sum_le, LinearIneq.holds_iff_sum_le]
  have hsum :
      (∑ k : Fin (paramOff + e),
        (List.replicate paramOff 0 ++ ineq.coeffs).getD k.1 0 * (f k : ℤ)) =
      ∑ k : Fin e, ineq.coeffs.getD k.1 0 * (v k : ℤ) := by
    let g1 : ℕ → ℤ := fun k =>
      if hk : k < paramOff + e then
        (List.replicate paramOff 0 ++ ineq.coeffs).getD k 0 * (f ⟨k, hk⟩ : ℤ)
      else 0
    let g2 : ℕ → ℤ := fun k =>
      if hk : k < e then ineq.coeffs.getD k 0 * (v ⟨k, hk⟩ : ℤ) else 0
    have hl : (∑ k : Fin (paramOff + e),
        (List.replicate paramOff 0 ++ ineq.coeffs).getD k.1 0 * (f k : ℤ)) =
        ∑ k ∈ Finset.range (paramOff + e), g1 k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [g1, k.2]
    have hr : (∑ k : Fin e, ineq.coeffs.getD k.1 0 * (v k : ℤ)) =
        ∑ k ∈ Finset.range e, g2 k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [g2, k.2]
    rw [hl, hr, Finset.sum_range_add]
    have hzero : ∑ k ∈ Finset.range paramOff, g1 k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkp : k < paramOff := Finset.mem_range.mp hk
      simp only [g1, show k < paramOff + e by omega, ↓reduceDIte]
      rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate, zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hke : k < e := Finset.mem_range.mp hk
    simp only [g1, g2, show paramOff + k < paramOff + e by omega, hke, ↓reduceDIte]
    have hfval : f ⟨paramOff + k, by omega⟩ = v ⟨k, hke⟩ := by
      have hge : prefixList.length ≤ paramOff + k := by omega
      dsimp only [f]
      rw [List.getD_eq_getElem _ _ (by simp [hpref]; omega), List.getElem_append_right hge]
      simp [hpref]
    rw [hfval]
    congr 1
    by_cases hkc : k < ineq.coeffs.length
    · have hrp : (List.replicate paramOff (0 : ℤ)).length ≤ paramOff + k := by simp
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right hrp,
        List.getD_eq_getElem _ _ hkc]
      simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
  rw [hsum]

/-! ### 5. Satisfiability preservation (`calToGenPowerCard_sat_iff`) -/

private lemma calToken_wellFormed_of_formula {n m e : ℕ} (φ : CALFormula)
    (hwf : φ.toRPN.all (CALToken.wellFormed n m e) = true) :
    match φ with
    | .tt => True
    | .ff => True
    | .atom a => a.wellFormed n m e = true
    | .not ψ => ψ.toRPN.all (CALToken.wellFormed n m e) = true
    | .and ψ₁ ψ₂ =>
        ψ₁.toRPN.all (CALToken.wellFormed n m e) = true ∧
        ψ₂.toRPN.all (CALToken.wellFormed n m e) = true
    | .or ψ₁ ψ₂ =>
        ψ₁.toRPN.all (CALToken.wellFormed n m e) = true ∧
        ψ₂.toRPN.all (CALToken.wellFormed n m e) = true := by
  cases φ with
  | tt => trivial
  | ff => trivial
  | atom a => simpa [CALFormula.toRPN, CALFormula.toPN, CALToken.wellFormed] using hwf
  | not ψ =>
    simp only [CALFormula.toRPN, CALFormula.toPN, List.reverse_cons, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwf
    exact hwf.1
  | and ψ₁ ψ₂ =>
    simp only [CALFormula.toRPN, CALFormula.toPN, List.reverse_cons, List.reverse_append,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwf
    exact ⟨hwf.1.2, hwf.1.1⟩
  | or ψ₁ ψ₂ =>
    simp only [CALFormula.toRPN, CALFormula.toPN, List.reverse_cons, List.reverse_append,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwf
    exact ⟨hwf.1.2, hwf.1.1⟩

private lemma unsatGenPowerCard_not_mem : unsatGenPowerCard ∉ GenPowerCardSat := by
  rintro ⟨_, _, _, _, hba⟩
  simp [unsatGenPowerCard] at hba

private lemma setInterps_eval_eq_of_ind {n m e : ℕ}
    (a : Fin n → ℕ → ℕ) (b : Fin m → ℕ → ℕ) (v : Fin e → ℕ)
    (I : CALInstance) :
    let ab : Fin (n + m) → ℕ → ℕ := fun j i => appendFin (fun k => a k i) (fun r => b r i) j
    let setInterps :=
      ((List.range m).map fun r => varEqConstQFLIA (n + r) 1) ++
      (I.arrDefs.flatMap (arrDefSetInterps n m)) ++
      (I.formula.toRPN.map (calTokenSetInterp n m))
    let S : ℕ → Set ℕ := fun r =>
      if hr : r < setInterps.length then
        {i : ℕ | (setInterps[r]).Holds (appendFin (fun j => ab j i) v)}
      else ∅
    ∀ r (hr : r < m), S r = {i : ℕ | b ⟨r, hr⟩ i = 1} := by
  intro ab setInterps S r hr
  ext i
  have hlt1 : r < ((List.range m).map fun r => varEqConstQFLIA (n + r) 1).length := by simp [hr]
  have hlt : r < setInterps.length := by simp [setInterps]; omega
  simp only [S, hlt, ↓reduceDIte, Set.mem_ofPred_eq]
  have hget : setInterps[r] = varEqConstQFLIA (n + r) 1 := by
    simp only [setInterps]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt1,
      List.getElem_map, List.getElem_range]
  rw [hget, varEqConstQFLIA_holds (n + r) (by omega)]
  have hval : appendFin (fun j => ab j i) v ⟨n + r, by omega⟩ = b ⟨r, hr⟩ i := by
    simp only [appendFin_apply, show n + r < n + m by omega, ab,
      show ¬(n + r < n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hval]
  omega

private lemma rpn_slice_bin {R pos : ℕ} {fullRPN : List CALToken} (hR : fullRPN.length = R)
    (f : CALFormula → CALFormula → CALFormula) (tok : CALToken)
    (hf : ∀ a b, (f a b).toRPN = b.toRPN ++ a.toRPN ++ [tok]) (ψ₁ ψ₂ : CALFormula)
    (hslice : ∀ k (hk : k < (f ψ₁ ψ₂).toRPN.length),
      ∃ hpos : pos + k < R, fullRPN[pos + k]'(by omega) = (f ψ₁ ψ₂).toRPN[k]) :
    (∀ k (hk : k < ψ₂.toRPN.length),
      ∃ hpos : pos + k < R, fullRPN[pos + k]'(by omega) = ψ₂.toRPN[k]) ∧
    (∀ k (hk : k < ψ₁.toRPN.length),
      ∃ hpos : pos + ψ₂.toRPN.length + k < R,
        fullRPN[pos + ψ₂.toRPN.length + k]'(by omega) = ψ₁.toRPN[k]) := by
  have hlen : (f ψ₁ ψ₂).toRPN.length = ψ₂.toRPN.length + ψ₁.toRPN.length + 1 := by
    simp [hf, Nat.add_assoc]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨hpos, heq⟩ := hslice k (by omega)
    exact ⟨hpos, heq.trans (by simp [hf, List.getElem_append_left hk])⟩
  · obtain ⟨hpos, heq⟩ := hslice (ψ₂.toRPN.length + k) (by omega)
    refine ⟨by omega, ?_⟩
    have heq' : fullRPN[pos + ψ₂.toRPN.length + k]'(by omega) =
        (f ψ₁ ψ₂).toRPN[ψ₂.toRPN.length + k]'(by omega) := by simpa [Nat.add_assoc] using heq
    rw [heq']
    simp [hf, List.getElem_append_left hk]

/-- Helper relating `translateCALFormula` evaluation to `CALFormula.Holds` for any subformula `ψ`
occurring as a slice of `I.formula.toRPN` starting at position `pos`. -/
private lemma translateCALFormula_eval_iff {n m e : ℕ}
    (a : Fin n → ℕ → ℕ) (b : Fin m → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (D R : ℕ) (fullRPN : List CALToken) (hR : fullRPN.length = R)
    (S : ℕ → Set ℕ)
    (hS_ind : ∀ r (hr : r < m), S r = {p ⟨r, hr⟩})
    (hS_form : ∀ t (ht : t < R),
      S (m + 2 * D + t) = {i : ℕ | (calTokenSetInterp n m fullRPN[t]).Holds
        (appendFin (appendFin (fun j => a j i) (fun r => b r i)) v)})
    (cardVals incVals : List ℕ) (hcardLen : cardVals.length = m)
    (hincLen : incVals.length = 2 * D + R)
    (hincForm : ∀ t (ht : t < R),
      incVals[2 * D + t]'(by omega) =
        by classical exact
          if (calTokenInclusion (m + 2 * D) (fullRPN[t], t)).1.evalSet S ⊆
             (calTokenInclusion (m + 2 * D) (fullRPN[t], t)).2.evalSet S
          then 1 else 0)
    (ψ : CALFormula) (pos : ℕ)
    (hslice : ∀ k (hk : k < ψ.toRPN.length),
      ∃ hpos : pos + k < R, fullRPN[pos + k]'(by omega) = ψ.toRPN[k])
    (hwf : ψ.toRPN.all (CALToken.wellFormed n m e) = true) :
    (translateCALFormula (m + 2 * D) (m + 2 * D + R) ψ pos).eval
        (cardVals ++ incVals ++ List.ofFn v) = true ↔ ψ.Holds a p v := by
  classical
  induction ψ generalizing pos with
  | tt => simp [translateCALFormula, CALFormula.Holds]
  | ff => simp [translateCALFormula, CALFormula.Holds]
  | not ψ ih =>
    have hwf' := calToken_wellFormed_of_formula (.not ψ) hwf
    have hslice' : ∀ k (hk : k < ψ.toRPN.length),
        ∃ hpos : pos + k < R, fullRPN[pos + k]'(by omega) = ψ.toRPN[k] := by
      intro k hk
      obtain ⟨hpos, heq⟩ := hslice k (by simp [CALFormula.toRPN_not]; omega)
      exact ⟨hpos, heq.trans (by simp [CALFormula.toRPN_not, List.getElem_append_left hk])⟩
    simp only [translateCALFormula, QFLIAFormula.eval_not, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, ih pos hslice' hwf', CALFormula.Holds]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨hwf₁, hwf₂⟩ := calToken_wellFormed_of_formula (.and ψ₁ ψ₂) hwf
    obtain ⟨hslice₂, hslice₁⟩ :=
      rpn_slice_bin hR .and .and CALFormula.toRPN_and ψ₁ ψ₂ hslice
    simp only [translateCALFormula, QFLIAFormula.eval_and, Bool.and_eq_true,
      ih₁ (pos + ψ₂.toRPN.length) hslice₁ hwf₁, ih₂ pos hslice₂ hwf₂, CALFormula.Holds]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨hwf₁, hwf₂⟩ := calToken_wellFormed_of_formula (.or ψ₁ ψ₂) hwf
    obtain ⟨hslice₂, hslice₁⟩ :=
      rpn_slice_bin hR .or .or CALFormula.toRPN_or ψ₁ ψ₂ hslice
    simp only [translateCALFormula, QFLIAFormula.eval_or, Bool.or_eq_true,
      ih₁ (pos + ψ₂.toRPN.length) hslice₁ hwf₁, ih₂ pos hslice₂ hwf₂, CALFormula.Holds]
  | atom at0 =>
    have hwf' : at0.wellFormed n m e = true := calToken_wellFormed_of_formula (.atom at0) hwf
    obtain ⟨hposR, htok⟩ := hslice 0 (by simp [CALFormula.toRPN, CALFormula.toPN])
    have hposR' : pos < R := by omega
    have htok' : fullRPN[pos]'(by omega) = CALToken.atom at0 := by
      simpa [CALFormula.toRPN, CALFormula.toPN] using htok
    have hxs_len : m + 2 * D + pos < (cardVals ++ incVals ++ List.ofFn v).length := by
      simp [hcardLen, hincLen]; omega
    have hxs_get : (cardVals ++ incVals ++ List.ofFn v)[m + 2 * D + pos]'hxs_len =
        incVals[2 * D + pos]'(by omega) := by
      rw [List.getElem_append_left (by simp [hcardLen, hincLen]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    cases at0 with
    | elemIneq ineq =>
      simp only [translateCALFormula, QFLIAFormula.eval_atom, CALFormula.Holds, CALAtom.Holds]
      exact elemIneq_shifted_eval (m + 2 * D + R) ineq (cardVals ++ incVals)
        (by simp [hcardLen, hincLen]; omega) v
    | arrEq a₁ a₂ =>
      simp only [CALAtom.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf'
      obtain ⟨ha₁, ha₂⟩ := hwf'
      simp only [translateCALFormula, QFLIAFormula.eval_atom,
        linearIneq_unitCoeffs_eval (m + 2 * D + pos) (-1) (-1) _ hxs_len,
        decide_eq_true_eq, hxs_get, hincForm pos hposR', htok', calTokenInclusion,
        SetExpr.evalSet_compl, SetExpr.evalSet_empty, SetExpr.evalSet_var,
        Set.compl_empty, Set.univ_subset_iff]
      rw [hS_form pos hposR', htok']
      simp only [calTokenSetInterp]
      have hset : {i : ℕ | (eqVarsQFLIA a₁ a₂).Holds
          (appendFin (appendFin (fun j => a j i) (fun r => b r i)) v)} = Set.univ ↔
          ∀ i : ℕ, a ⟨a₁, ha₁⟩ i = a ⟨a₂, ha₂⟩ i := by
        rw [Set.eq_univ_iff_forall]
        refine forall_congr' fun i => ?_
        rw [Set.mem_ofPred_eq, eqVarsQFLIA_holds a₁ a₂ (by omega) (by omega)]
        simp [appendFin_of_lt, ha₁, ha₂, show a₁ < n + m by omega, show a₂ < n + m by omega]
      simp only [hset]
      constructor
      · intro h
        have h1 : ∀ i : ℕ, a ⟨a₁, ha₁⟩ i = a ⟨a₂, ha₂⟩ i := by
          by_contra hc; simp [hc] at h
        exact ⟨ha₁, ha₂, h1⟩
      · rintro ⟨_, _, h⟩
        simp [h]
    | idxEq p₁ p₂ =>
      simp only [CALAtom.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf'
      obtain ⟨hp₁, hp₂⟩ := hwf'
      simp only [translateCALFormula, QFLIAFormula.eval_atom,
        linearIneq_unitCoeffs_eval (m + 2 * D + pos) (-1) (-1) _ hxs_len,
        decide_eq_true_eq, hxs_get, hincForm pos hposR', htok', calTokenInclusion,
        SetExpr.evalSet_var, hS_ind p₁ hp₁, hS_ind p₂ hp₂, Set.singleton_subset_singleton]
      constructor
      · intro h
        have h1 : p ⟨p₁, hp₁⟩ = p ⟨p₂, hp₂⟩ := by by_contra hc; simp [hc] at h
        exact ⟨hp₁, hp₂, h1⟩
      · rintro ⟨_, _, h⟩
        simp [h]
    | readEq arr idx val =>
      simp only [CALAtom.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf'
      obtain ⟨⟨harr, hidx⟩, hval⟩ := hwf'
      simp only [translateCALFormula, QFLIAFormula.eval_atom,
        linearIneq_unitCoeffs_eval (m + 2 * D + pos) (-1) (-1) _ hxs_len,
        decide_eq_true_eq, hxs_get, hincForm pos hposR', htok', calTokenInclusion,
        SetExpr.evalSet_var, hS_ind idx hidx, Set.singleton_subset_iff]
      rw [hS_form pos hposR', htok']
      simp only [calTokenSetInterp, Set.mem_ofPred_eq]
      have heq_read : (eqVarsQFLIA arr (n + m + val)).Holds
          (appendFin (appendFin (fun j => a j (p ⟨idx, hidx⟩))
            (fun r => b r (p ⟨idx, hidx⟩))) v) ↔
          a ⟨arr, harr⟩ (p ⟨idx, hidx⟩) = v ⟨val, hval⟩ := by
        rw [eqVarsQFLIA_holds arr (n + m + val) (by omega) (by omega)]
        have hLHS : appendFin (appendFin (fun j => a j (p ⟨idx, hidx⟩))
            (fun r => b r (p ⟨idx, hidx⟩))) v ⟨arr, by omega⟩ =
            a ⟨arr, harr⟩ (p ⟨idx, hidx⟩) := by
          simp [appendFin_of_lt, harr, show arr < n + m by omega]
        have hRHS : appendFin (appendFin (fun j => a j (p ⟨idx, hidx⟩))
            (fun r => b r (p ⟨idx, hidx⟩))) v ⟨n + m + val, by omega⟩ = v ⟨val, hval⟩ := by
          simp [appendFin_of_ge]
        rw [hLHS, hRHS]
      simp only [heq_read]
      constructor
      · intro h
        have h1 : a ⟨arr, harr⟩ (p ⟨idx, hidx⟩) = v ⟨val, hval⟩ := by
          by_contra hc; simp [hc] at h
        exact ⟨harr, hidx, hval, h1⟩
      · rintro ⟨_, _, _, h⟩
        simp [h]

private lemma length_flatMap_two {α β : Type*} (f : α → List β) (hf : ∀ x, (f x).length = 2)
    (l : List α) : (l.flatMap f).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [hf x, ih]; omega

private lemma getElem_flatMap_two {α β : Type*} (f : α → List β) (hf : ∀ x, (f x).length = 2)
    (l : List α) (d : ℕ) (hd : d < l.length) :
    ((l.flatMap f)[2 * d]'(by rw [length_flatMap_two f hf]; omega) =
      (f l[d])[0]'(by rw [hf]; omega)) ∧
    ((l.flatMap f)[2 * d + 1]'(by rw [length_flatMap_two f hf]; omega) =
      (f l[d])[1]'(by rw [hf]; omega)) := by
  induction l generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    cases d with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact ⟨List.getElem_append_left (by rw [hf]; omega),
        List.getElem_append_left (by rw [hf]; omega)⟩
    | succ d' =>
      have hd' : d' < xs.length := by simpa using hd
      obtain ⟨h0, h1⟩ := ih d' hd'
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      constructor
      · rw [List.getElem_append_right (by rw [hf]; omega)]
        simpa [hf x, show 2 * (d' + 1) - 2 = 2 * d' by omega] using h0
      · rw [List.getElem_append_right (by rw [hf]; omega)]
        simpa [hf x, show 2 * (d' + 1) + 1 - 2 = 2 * d' + 1 by omega] using h1

private lemma arrDefSetInterps_length (n m : ℕ) (d : CALArrDef) :
    (arrDefSetInterps n m d).length = 2 := by
  cases d <;> rfl

private lemma arrDefInclusions_length (m : ℕ) (p : CALArrDef × ℕ) :
    (arrDefInclusions m p).length = 2 := by
  rcases p with ⟨d, k⟩
  cases d <;> rfl

/-- **Satisfiability preservation (`main.tex:165-167`)**: `calToGenPowerCard` preserves
satisfiability identically for every `CALInstance`. -/
theorem calToGenPowerCard_sat_iff (I : CALInstance) :
    I ∈ CALSat ↔ calToGenPowerCard I ∈ GenPowerCardSat := by
  classical
  by_cases hwf : I.wellFormed = true
  · simp only [calToGenPowerCard, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set n := I.numArrays
    set m := I.numIndices
    set e := I.numElems
    set D := I.arrDefs.length
    set R := I.formula.toRPN.length
    set indSetInterps := (List.range m).map fun r => varEqConstQFLIA (n + r) 1
    set defSetInterps := I.arrDefs.flatMap (arrDefSetInterps n m)
    set formSetInterps := I.formula.toRPN.map (calTokenSetInterp n m)
    set setInterps := indSetInterps ++ defSetInterps ++ formSetInterps
    set cardExprs := (List.range m).map SetExpr.var
    set defInclusions := I.arrDefs.zipIdx.flatMap (arrDefInclusions m)
    set formInclusions := I.formula.toRPN.zipIdx.map (calTokenInclusion (m + 2 * D))
    set inclusions := defInclusions ++ formInclusions
    set cardAtoms : List LinearIneq := (List.range m).flatMap fun r =>
      [⟨unitCoeffs r 1, 1⟩, ⟨unitCoeffs r (-1), -1⟩]
    set defAtoms : List LinearIneq :=
      (List.range (2 * D)).map fun k => ⟨unitCoeffs (m + k) (-1), -1⟩
    set P : GenPowerCardInstance :=
      { numArrays := n + m
        numParams := e
        extraVars := 0
        setInterps := setInterps
        cardExprs := cardExprs
        inclusions := inclusions
        baFormula := .and (conjAtoms (cardAtoms ++ defAtoms))
          (translateCALFormula (m + 2 * D) (m + 2 * D + R) I.formula 0) }
    have hindLen : indSetInterps.length = m := by simp [indSetInterps]
    have hdefSLen : defSetInterps.length = 2 * D :=
      length_flatMap_two (arrDefSetInterps n m) (arrDefSetInterps_length n m) I.arrDefs
    have hformSLen : formSetInterps.length = R := by simp [formSetInterps, R]
    have hdefILen : defInclusions.length = 2 * D := by
      simp only [defInclusions, length_flatMap_two (arrDefInclusions m) (arrDefInclusions_length m),
        List.length_zipIdx, D]
    have hformILen : formInclusions.length = R := by simp [formInclusions, R]
    have hwf_defs : ∀ d ∈ I.arrDefs, d.wellFormed n m e = true := by
      simp only [CALInstance.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
      exact hwf.1
    have hwf_form : I.formula.toRPN.all (CALToken.wellFormed n m e) = true := by
      simp only [CALInstance.wellFormed, Bool.and_eq_true] at hwf
      exact hwf.2
    -- Helper describing `S` on `defSetInterps` and `formSetInterps` for any `a, b, v`.
    have hS_helpers : ∀ (a : Fin n → ℕ → ℕ) (b : Fin m → ℕ → ℕ) (v : Fin e → ℕ),
        let ab : Fin (n + m) → ℕ → ℕ :=
          fun j i => appendFin (fun k => a k i) (fun r => b r i) j
        let S : ℕ → Set ℕ := fun r =>
          if hr : r < setInterps.length then
            {i : ℕ | (setInterps[r]).Holds (appendFin (fun j => ab j i) v)}
          else ∅
        (∀ r (hr : r < m), S r = {i : ℕ | b ⟨r, hr⟩ i = 1}) ∧
        (∀ d (hd : d < D),
          S (m + 2 * d) = {i : ℕ | ((arrDefSetInterps n m I.arrDefs[d])[0]'(by
            rw [arrDefSetInterps_length]; omega)).Holds
              (appendFin (appendFin (fun k => a k i) (fun r => b r i)) v)} ∧
          S (m + 2 * d + 1) = {i : ℕ | ((arrDefSetInterps n m I.arrDefs[d])[1]'(by
            rw [arrDefSetInterps_length]; omega)).Holds
              (appendFin (appendFin (fun k => a k i) (fun r => b r i)) v)}) ∧
        (∀ t (ht : t < R),
          S (m + 2 * D + t) = {i : ℕ | (calTokenSetInterp n m I.formula.toRPN[t]).Holds
            (appendFin (appendFin (fun k => a k i) (fun r => b r i)) v)}) := by
      intro a b v ab S
      have hlenS : setInterps.length = m + 2 * D + R := by
        simp only [setInterps, List.length_append, hindLen, hdefSLen, hformSLen]
      have hS_eq : ∀ k (hk : k < setInterps.length) φ, setInterps[k] = φ →
          S k = {i : ℕ | φ.Holds (appendFin (fun j => ab j i) v)} := fun k hk φ hφ => by
        ext i; simp only [S, hk, ↓reduceDIte, Set.mem_ofPred_eq, hφ]
      refine ⟨setInterps_eval_eq_of_ind a b v I, fun d hd => ?_, fun t ht => ?_⟩
      · obtain ⟨h0, h1⟩ := getElem_flatMap_two (arrDefSetInterps n m)
          (arrDefSetInterps_length n m) I.arrDefs d hd
        refine ⟨hS_eq (m + 2 * d) (by omega) _ ?_, hS_eq (m + 2 * d + 1) (by omega) _ ?_⟩
        · simp only [setInterps]
          rw [List.getElem_append_left (by simp [hindLen, hdefSLen]; omega),
            List.getElem_append_right (by omega)]
          simpa [hindLen] using h0
        · simp only [setInterps]
          rw [List.getElem_append_left (by simp [hindLen, hdefSLen]; omega),
            List.getElem_append_right (by omega)]
          simpa [hindLen, show m + 2 * d + 1 - m = 2 * d + 1 by omega] using h1
      · refine hS_eq (m + 2 * D + t) (by omega) _ ?_
        simp only [setInterps]
        rw [List.getElem_append_right (by simp [hindLen, hdefSLen])]
        simp [hindLen, hdefSLen, formSetInterps]
    constructor
    · -- Forward direction: CALSat → GenPowerCardSat
      rintro ⟨_, a, p, v, hdefs, hform⟩
      let b : Fin m → ℕ → ℕ := fun r i => if i = p r then 1 else 0
      let ab : Fin (n + m) → ℕ → ℕ :=
        fun j i => appendFin (fun k => a k i) (fun r => b r i) j
      refine ⟨ab, v, Fin.elim0, ?_, ?_⟩
      · intro T hT
        simp only [P, cardExprs, List.mem_map, List.mem_range] at hT
        obtain ⟨r, hr, rfl⟩ := hT
        rw [SetExpr.evalSet_var]
        have hSr : (if hr : r < setInterps.length then
            {i : ℕ | (setInterps[r]).Holds (appendFin (fun j => ab j i) v)} else ∅) =
            {p ⟨r, hr⟩} := by
          simpa [b] using (hS_helpers a b v).1 r hr
        change (if hr : r < setInterps.length then
            {i : ℕ | (setInterps[r]).Holds (appendFin (fun j => ab j i) v)} else ∅).Finite
        rw [hSr]
        exact Set.finite_singleton _
      · set S : ℕ → Set ℕ := fun r =>
          if hr : r < setInterps.length then
            {i : ℕ | (setInterps[r]).Holds (appendFin (fun j => ab j i) v)}
          else ∅
        obtain ⟨hS_ind_raw, hS_def, hS_form⟩ := hS_helpers a b v
        have hS_ind : ∀ r (hr : r < m), S r = {p ⟨r, hr⟩} := fun r hr => by
          simpa [b] using hS_ind_raw r hr
        set cardVals := cardExprs.map fun T => (T.evalSet S).ncard
        set incVals := inclusions.map fun ef =>
          by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
        have hcardLen : cardVals.length = m := by simp [cardVals, cardExprs]
        have hincLen : incVals.length = 2 * D + R := by
          simp [incVals, inclusions, hdefILen, hformILen]
        have hxs : cardVals ++ incVals ++ List.ofFn v ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ) =
            cardVals ++ incVals ++ List.ofFn v := by simp
        change (P.baFormula).eval
          (cardVals ++ incVals ++ List.ofFn v ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ)) = true
        rw [hxs]
        simp only [P, QFLIAFormula.eval_and, Bool.and_eq_true, conjAtoms_eval, List.mem_append]
        refine ⟨fun ineq hineq => ?_, ?_⟩
        · rcases hineq with hca | hda
          · simp only [cardAtoms, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hca
            obtain ⟨r, hr, hcase⟩ := hca
            have hcr : (cardVals ++ incVals ++ List.ofFn v)[r]'(by simp [hcardLen]; omega) =
                1 := by
              rw [List.getElem_append_left (by simp [hcardLen]; omega),
                List.getElem_append_left (by omega)]
              simp [cardVals, cardExprs, hS_ind r hr]
            rcases hcase with rfl | rfl
            · rw [linearIneq_unitCoeffs_eval r 1 1 _ (by simp [hcardLen]; omega), hcr]; decide
            · rw [linearIneq_unitCoeffs_eval r (-1) (-1) _ (by simp [hcardLen]; omega), hcr]
              decide
          · simp only [defAtoms, List.mem_map, List.mem_range] at hda
            obtain ⟨k, hk, rfl⟩ := hda
            rw [linearIneq_unitCoeffs_eval (m + k) (-1) (-1) _
              (by simp [hcardLen, hincLen]; omega)]
            have hget : (cardVals ++ incVals ++ List.ofFn v)[m + k]'(by
                simp [hcardLen, hincLen]; omega) = incVals[k]'(by omega) := by
              rw [List.getElem_append_left (by simp [hcardLen, hincLen]; omega),
                List.getElem_append_right (by omega)]
              congr 1; omega
            rw [hget]
            have hinc_one : incVals[k]'(by omega) = 1 := by
              have hk_lt : k < defInclusions.length := by omega
              have hd_lt : k / 2 < D := by omega
              obtain ⟨hi0, hi1⟩ := getElem_flatMap_two (arrDefInclusions m)
                (arrDefInclusions_length m) I.arrDefs.zipIdx (k / 2) (by simpa [D] using hd_lt)
              have hdef_holds := hdefs I.arrDefs[k / 2] (List.getElem_mem hd_lt)
              obtain ⟨hSd0, hSd1⟩ := hS_def (k / 2) hd_lt
              have hzip : I.arrDefs.zipIdx[k / 2]'(by simp; omega) =
                  (I.arrDefs[k / 2], k / 2) := by simp
              have hinc_eq : incVals[k]'(by omega) =
                  by classical exact
                    if (defInclusions[k]'hk_lt).1.evalSet S ⊆
                       (defInclusions[k]'hk_lt).2.evalSet S then 1 else 0 := by
                simp only [incVals, List.getElem_map, inclusions, List.getElem_append_left hk_lt]
              rw [hinc_eq]
              have hsub : (defInclusions[k]'hk_lt).1.evalSet S ⊆
                  (defInclusions[k]'hk_lt).2.evalSet S := by
                rcases Nat.even_or_odd' k with ⟨d, rfl | rfl⟩
                · have hdiv : 2 * d / 2 = d := by omega
                  simp only [hdiv] at hi0 hdef_holds hSd0 hzip
                  have hd_eq : defInclusions[2 * d]'hk_lt =
                      (arrDefInclusions m (I.arrDefs[d], d))[0]'(by
                        rw [arrDefInclusions_length]; omega) := by
                    simpa [defInclusions, hzip] using hi0
                  rw [hd_eq]
                  cases hcur : I.arrDefs[d] with
                  | constArr res val =>
                    simp only [hcur] at hdef_holds hSd0
                    obtain ⟨hres, hval, hall⟩ := hdef_holds
                    simp only [arrDefInclusions, arrDefSetInterps, List.getElem_cons_zero,
                      SetExpr.evalSet_compl, SetExpr.evalSet_empty, SetExpr.evalSet_var,
                      Set.compl_empty] at hSd0 ⊢
                    dsimp only [S]; rw [hSd0]
                    intro i _
                    rw [Set.mem_ofPred_eq,
                      eqVarsQFLIA_holds res (n + m + val) (by omega) (by omega),
                      appendFin_of_lt _ _ _ (by simp; omega),
                      appendFin_of_lt _ _ _ (by simp; omega),
                      appendFin_of_ge _ _ _ (by simp)]
                    simpa using hall i
                  | writeArr res src idx val =>
                    simp only [hcur] at hdef_holds hSd0
                    obtain ⟨hres, hsrc, hidx, hval, hall⟩ := hdef_holds
                    simp only [arrDefInclusions, arrDefSetInterps, List.getElem_cons_zero,
                      SetExpr.evalSet_var] at hSd0 ⊢
                    rw [hS_ind idx hidx, show S (m + 2 * d) = _ from hSd0, Set.singleton_subset_iff]
                    rw [Set.mem_ofPred_eq,
                      eqVarsQFLIA_holds res (n + m + val) (by omega) (by omega),
                      appendFin_of_lt _ _ _ (by simp; omega),
                      appendFin_of_lt _ _ _ (by simp; omega),
                      appendFin_of_ge _ _ _ (by simp)]
                    simpa using hall (p ⟨idx, hidx⟩)
                  | mapPointwise spec =>
                    simp only [hcur] at hdef_holds hSd0
                    simp only [arrDefInclusions, arrDefSetInterps, List.getElem_cons_zero,
                      SetExpr.evalSet_compl, SetExpr.evalSet_empty, SetExpr.evalSet_var,
                      Set.compl_empty] at hSd0 ⊢
                    dsimp only [S]; rw [hSd0]
                    intro i _
                    simp only [Set.mem_ofPred_eq, shiftQFLIA_holds]
                    exact hdef_holds i
                · have hdiv : (2 * d + 1) / 2 = d := by omega
                  simp only [hdiv] at hi1 hdef_holds hSd1 hzip
                  have hd_eq : defInclusions[2 * d + 1]'hk_lt =
                      (arrDefInclusions m (I.arrDefs[d], d))[1]'(by
                        rw [arrDefInclusions_length]; omega) := by
                    simpa [defInclusions, hzip] using hi1
                  rw [hd_eq]
                  cases hcur : I.arrDefs[d] with
                  | constArr res val =>
                    simp [arrDefInclusions]
                  | writeArr res src idx val =>
                    simp only [hcur] at hdef_holds hSd1
                    obtain ⟨hres, hsrc, hidx, hval, hall⟩ := hdef_holds
                    simp only [arrDefInclusions, arrDefSetInterps, List.getElem_cons_succ,
                      List.getElem_cons_zero, SetExpr.evalSet_compl,
                      SetExpr.evalSet_var] at hSd1 ⊢
                    rw [hS_ind idx hidx, show S (m + 2 * d + 1) = _ from hSd1]
                    intro i hi
                    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hi
                    rw [Set.mem_ofPred_eq, eqVarsQFLIA_holds res src (by omega) (by omega),
                      appendFin_of_lt _ _ _ (by simp; omega),
                      appendFin_of_lt _ _ _ (by simp; omega),
                      appendFin_of_lt _ _ _ (by simp; omega),
                      appendFin_of_lt _ _ _ (by simp; omega)]
                    simpa [hi] using hall i
                  | mapPointwise spec =>
                    simp [arrDefInclusions]
              simp [hsub]
            simp [hinc_one]
        · refine (translateCALFormula_eval_iff a b p v D R I.formula.toRPN rfl S hS_ind hS_form
            cardVals incVals hcardLen hincLen ?_ I.formula 0
            (fun k hk => ⟨by omega, by simp⟩) hwf_form).mpr hform
          intro t ht
          dsimp only [incVals, inclusions]
          rw [List.getElem_map, List.getElem_append_right (by rw [hdefILen]; omega)]
          simp only [hdefILen, Nat.add_sub_cancel_left, formInclusions, List.getElem_map,
            List.getElem_zipIdx, Nat.zero_add]
    · -- Reverse direction: GenPowerCardSat → CALSat
      rintro ⟨ab, v, _, hfin, hba⟩
      let a : Fin n → ℕ → ℕ := fun k i => ab ⟨k.1, show k.1 < n + m by omega⟩ i
      let b : Fin m → ℕ → ℕ := fun r i => ab ⟨n + r.1, show n + r.1 < n + m by omega⟩ i
      have hab_eq : ∀ i, (fun j => ab j i) =
          (fun j => appendFin (fun k => a k i) (fun r => b r i) j) := by
        intro i; funext j
        by_cases hj : j.1 < n
        · simp only [appendFin_of_lt, hj, a]
        · simp only [appendFin_of_ge, hj, not_false_eq_true, b]
          congr 1; apply Fin.ext; dsimp; omega
      set S : ℕ → Set ℕ := fun r =>
        if hr : r < setInterps.length then
          {i : ℕ | (setInterps[r]).Holds (appendFin (fun j => ab j i) v)}
        else ∅
      obtain ⟨_, hS_def, hS_form⟩ := hS_helpers a b v
      have hS_def_eq : ∀ d (hd : d < D),
          S (m + 2 * d) = {i : ℕ | ((arrDefSetInterps n m I.arrDefs[d])[0]'(by
            rw [arrDefSetInterps_length]; omega)).Holds
              (appendFin (appendFin (fun k => a k i) (fun r => b r i)) v)} ∧
          S (m + 2 * d + 1) = {i : ℕ | ((arrDefSetInterps n m I.arrDefs[d])[1]'(by
            rw [arrDefSetInterps_length]; omega)).Holds
              (appendFin (appendFin (fun k => a k i) (fun r => b r i)) v)} := fun d hd => by
        simpa only [S, hab_eq] using hS_def d hd
      have hS_form_eq : ∀ t (ht : t < R),
          S (m + 2 * D + t) = {i : ℕ | (calTokenSetInterp n m I.formula.toRPN[t]).Holds
            (appendFin (appendFin (fun k => a k i) (fun r => b r i)) v)} := fun t ht => by
        simpa only [S, hab_eq] using hS_form t ht
      set cardVals := cardExprs.map fun T => (T.evalSet S).ncard
      set incVals := inclusions.map fun ef =>
        by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
      have hcardLen : cardVals.length = m := by simp [cardVals, cardExprs]
      have hincLen : incVals.length = 2 * D + R := by
        simp [incVals, inclusions, hdefILen, hformILen]
      have hba' : (conjAtoms (cardAtoms ++ defAtoms)).eval
            (cardVals ++ incVals ++ List.ofFn v) = true ∧
          (translateCALFormula (m + 2 * D) (m + 2 * D + R) I.formula 0).eval
            (cardVals ++ incVals ++ List.ofFn v) = true := by
        have hxs : cardVals ++ incVals ++ List.ofFn v ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ) =
            cardVals ++ incVals ++ List.ofFn v := by simp
        change (P.baFormula).eval
          (cardVals ++ incVals ++ List.ofFn v ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ)) = true at hba
        rw [hxs] at hba
        simpa only [P, QFLIAFormula.eval_and, Bool.and_eq_true] using hba
      have hatoms := (conjAtoms_eval _ _).mp hba'.1
      -- Extract unique index `p r` for each `r : Fin m` from `|S r| = 1`.
      have hcard_one : ∀ r : Fin m, (S r.1).ncard = 1 := by
        intro r
        have hce : ∀ (c b : ℤ), (c, b) ∈ ([(1 : ℤ), (-1 : ℤ)].zip [1, -1]) →
            c * ((S r.1).ncard : ℤ) ≤ b := by
          rintro c b hcb
          have hmem : LinearIneq.mk (unitCoeffs r.1 c) b ∈ cardAtoms ++ defAtoms := by
            refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨r.1, List.mem_range.mpr r.2, ?_⟩)
            rcases List.mem_cons.mp hcb with h | h
            · cases h; simp
            · cases List.mem_cons.mp h with | inl h' => cases h'; simp | inr h' => cases h'
          have he := hatoms _ hmem
          have hlt : r.1 < (cardVals ++ incVals ++ List.ofFn v).length := by simp [hcardLen]; omega
          rw [linearIneq_unitCoeffs_eval r.1 c b _ hlt, decide_eq_true_eq] at he
          have hget : (cardVals ++ incVals ++ List.ofFn v)[r.1]'hlt = (S r.1).ncard := by
            rw [List.getElem_append_left (by simp [hcardLen]; omega),
              List.getElem_append_left (by omega)]
            simp [cardVals, cardExprs]
          rwa [hget] at he
        have h1 := hce 1 1 (by simp)
        have h2 := hce (-1) (-1) (by simp)
        omega
      have hex_p : ∀ r : Fin m, ∃ x : ℕ, S r.1 = {x} := fun r =>
        Set.ncard_eq_one.mp (hcard_one r)
      choose p hS_ind_fin using hex_p
      have hS_ind : ∀ r (hr : r < m), S r = {p ⟨r, hr⟩} := fun r hr => hS_ind_fin ⟨r, hr⟩
      -- Extract that every `defInclusion` holds.
      have hdef_inc_holds : ∀ k (hk : k < 2 * D),
          (defInclusions[k]'(by omega)).1.evalSet S ⊆
            (defInclusions[k]'(by omega)).2.evalSet S := by
        intro k hk
        have hmem : LinearIneq.mk (unitCoeffs (m + k) (-1)) (-1) ∈ cardAtoms ++ defAtoms := by
          refine List.mem_append_right _ ?_
          simp only [defAtoms, List.mem_map, List.mem_range]
          exact ⟨k, hk, rfl⟩
        have he := hatoms _ hmem
        have hlt : m + k < (cardVals ++ incVals ++ List.ofFn v).length := by
          simp [hcardLen, hincLen]; omega
        rw [linearIneq_unitCoeffs_eval (m + k) (-1) (-1) _ hlt, decide_eq_true_eq] at he
        have hget : (cardVals ++ incVals ++ List.ofFn v)[m + k]'hlt = incVals[k]'(by omega) := by
          rw [List.getElem_append_left (by simp [hcardLen, hincLen]; omega),
            List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hget] at he
        have hinc_eq : incVals[k]'(by omega) =
            by classical exact
              if (defInclusions[k]'(by omega)).1.evalSet S ⊆
                 (defInclusions[k]'(by omega)).2.evalSet S then 1 else 0 := by
          simp only [incVals, List.getElem_map, inclusions,
            List.getElem_append_left (by rw [hdefILen]; omega)]
        rw [hinc_eq] at he
        by_contra hc
        simp [hc] at he
      refine ⟨hwf, a, p, v, ?_, ?_⟩
      · intro def0 hdef0
        obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hdef0
        have hwf_d := hwf_defs _ (List.getElem_mem hd)
        obtain ⟨hSd0, hSd1⟩ := hS_def_eq d hd
        obtain ⟨hi0, hi1⟩ := getElem_flatMap_two (arrDefInclusions m)
          (arrDefInclusions_length m) I.arrDefs.zipIdx d (by simpa [D] using hd)
        have hsub0 := hdef_inc_holds (2 * d) (by omega)
        have hsub1 := hdef_inc_holds (2 * d + 1) (by omega)
        rw [show defInclusions[2 * d]'(by omega) =
            (arrDefInclusions m (I.arrDefs[d], d))[0]'(by rw [arrDefInclusions_length]; omega)
            from by simpa [defInclusions] using hi0] at hsub0
        rw [show defInclusions[2 * d + 1]'(by omega) =
            (arrDefInclusions m (I.arrDefs[d], d))[1]'(by rw [arrDefInclusions_length]; omega)
            from by simpa [defInclusions] using hi1] at hsub1
        cases hcur : I.arrDefs[d] with
        | constArr res val =>
          simp only [hcur, CALArrDef.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf_d
          simp only [hcur] at hSd0 hsub0
          refine ⟨hwf_d.1, hwf_d.2, fun i => ?_⟩
          have hi : i ∈ S (m + 2 * d) := hsub0 (by simp [arrDefInclusions])
          rw [hSd0] at hi
          simp only [arrDefSetInterps, List.getElem_cons_zero, Set.mem_ofPred_eq] at hi
          rw [eqVarsQFLIA_holds res (n + m + val) (by dsimp only [P]; omega)
            (by dsimp only [P]; omega), appendFin_of_lt _ _ _ (by simp; omega),
            appendFin_of_lt _ _ _ (by simp; omega), appendFin_of_ge _ _ _ (by simp)] at hi
          simpa using hi
        | writeArr res src idx val =>
          simp only [hcur, CALArrDef.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf_d
          simp only [hcur] at hSd0 hSd1 hsub0 hsub1
          obtain ⟨⟨⟨hres, hsrc⟩, hidx⟩, hval⟩ := hwf_d
          refine ⟨hres, hsrc, hidx, hval, fun i => ?_⟩
          by_cases hip : i = p ⟨idx, hidx⟩
          · subst hip
            simp only [↓reduceIte]
            have hi : p ⟨idx, hidx⟩ ∈ S (m + 2 * d) :=
              hsub0 (by simp [arrDefInclusions, hS_ind idx hidx])
            rw [hSd0] at hi
            simp only [arrDefSetInterps, List.getElem_cons_zero, Set.mem_ofPred_eq] at hi
            rw [eqVarsQFLIA_holds res (n + m + val) (by dsimp only [P]; omega)
              (by dsimp only [P]; omega), appendFin_of_lt _ _ _ (by simp; omega),
              appendFin_of_lt _ _ _ (by simp; omega), appendFin_of_ge _ _ _ (by simp)] at hi
            simpa using hi
          · simp only [hip, ↓reduceIte]
            have hi : i ∈ S (m + 2 * d + 1) :=
              hsub1 (by simp [arrDefInclusions, hS_ind idx hidx, hip])
            rw [hSd1] at hi
            simp only [arrDefSetInterps, List.getElem_cons_succ, List.getElem_cons_zero,
              Set.mem_ofPred_eq] at hi
            rw [eqVarsQFLIA_holds res src (by dsimp only [P]; omega)
              (by dsimp only [P]; omega)] at hi
            simp only [appendFin_of_lt, show res < n + m by omega, show src < n + m by omega,
              hres, hsrc] at hi
            exact hi
        | mapPointwise spec =>
          simp only [hcur] at hSd0 hsub0
          intro i
          have hi : i ∈ S (m + 2 * d) := hsub0 (by simp [arrDefInclusions])
          rw [hSd0] at hi
          simpa only [arrDefSetInterps, List.getElem_cons_zero, Set.mem_ofPred_eq,
            shiftQFLIA_holds] using hi
      · refine (translateCALFormula_eval_iff a b p v D R I.formula.toRPN rfl S hS_ind hS_form_eq
          cardVals incVals hcardLen hincLen ?_ I.formula 0
          (fun k hk => ⟨by omega, by simp⟩) hwf_form).mp hba'.2
        intro t ht
        dsimp only [incVals, inclusions]
        rw [List.getElem_map, List.getElem_append_right (by rw [hdefILen]; omega)]
        simp only [hdefILen, Nat.add_sub_cancel_left, formInclusions, List.getElem_map,
          List.getElem_zipIdx, Nat.zero_add]
  · simp only [calToGenPowerCard, Bool.eq_false_iff.mpr hwf, Bool.not_false, ↓reduceIte]
    exact ⟨fun h => absurd h.1 hwf, fun h => absurd h unsatGenPowerCard_not_mem⟩

end

end Papers.arxiv_2311_06582
