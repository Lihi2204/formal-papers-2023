module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

/-!
# Binary Encodings and Polynomial-Time Formula Combinators

This module defines injective bitstring encodings (`↪ List Bool`) for all formula and input
structures from `Defs.lean` and proves reusable `ComputableInPolyTime` lemmas for formula
evaluation, atom mapping, negation normal form (`toNNF`), indexed atom replacement (`mapAtomsIdx`),
and linear expression evaluation.

## Main definitions

* `BoolTok`, `BoolFormula.tokens`, `encBoolFormula`: preorder token-stream encoding of
  `BoolFormula`.
* `encLinExpr`, `encLinAtom`, `encExLinFormula`, `encRamseyLinInput`: encodings for LIA/LRA.
* `LIRATok`, `LIRATerm.tokens`, `encLIRATerm`, `encLIRAAtom`, `encExLIRAFormula`,
  `encRamseyLIRAInput`: encodings for LIRA.
* `encDecompAtom`, `encExDecompFormula`: encodings for separated LIRA decompositions.

## Main results

* `computableInPolyTime_boolFormula_evalBool`: bottom-up stack evaluation in polynomial time.
* `computableInPolyTime_boolFormula_toNNF`: negation normal form in polynomial time.
* `computableInPolyTime_boolFormula_mapAtomsIdx`: indexed atom replacement in polynomial time.
* `computableInPolyTime_linExpr_evalInt`, `computableInPolyTime_linExpr_evalScaled`: polynomial-time
  evaluation of linear expressions on integer and common-denominator rational witnesses.
-/

public section

namespace Papers.arxiv_2311_04031

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Token-Stream Encoding of `BoolFormula` -/

/-- A preorder token for `BoolFormula α`: either an atom (`inl a`) or a connective tag
(`0 = tt`, `1 = ff`, `2 = not`, `3 = and`, `4 = or`). -/
abbrev BoolTok (α : Type) : Type := α ⊕ Fin 5

/-- Encoding of `BoolTok α`. -/
@[expose] def encBoolTok {α : Type} (e : α ↪ List Bool) : BoolTok α ↪ List Bool :=
  encSum e (encFinEnum (Fin 5))

/-- Value of `encBoolTok` on an atom token. -/
@[simp] theorem encBoolTok_inl {α : Type} (e : α ↪ List Bool) (a : α) :
    encBoolTok e (.inl a) = encSum e (encFinEnum (Fin 5)) (.inl a) := rfl

/-- Value of `encBoolTok` on a connective token. -/
@[simp] theorem encBoolTok_inr {α : Type} (e : α ↪ List Bool) (k : Fin 5) :
    encBoolTok e (.inr k) = encSum e (encFinEnum (Fin 5)) (.inr k) := rfl

namespace BoolFormula

/-- Preorder token stream of a `BoolFormula`. -/
@[expose] def tokens {α : Type} : BoolFormula α → List (BoolTok α)
  | .atom a => [.inl a]
  | .tt => [.inr 0]
  | .ff => [.inr 1]
  | .not φ => .inr 2 :: φ.tokens
  | .and φ ψ => .inr 3 :: (φ.tokens ++ ψ.tokens)
  | .or φ ψ => .inr 4 :: (φ.tokens ++ ψ.tokens)

@[simp] theorem tokens_atom {α : Type} (a : α) : (atom a).tokens = [.inl a] := rfl
@[simp] theorem tokens_tt {α : Type} : (tt : BoolFormula α).tokens = [.inr 0] := rfl
@[simp] theorem tokens_ff {α : Type} : (ff : BoolFormula α).tokens = [.inr 1] := rfl
@[simp] theorem tokens_not {α : Type} (φ : BoolFormula α) :
    (not φ).tokens = .inr 2 :: φ.tokens := rfl
@[simp] theorem tokens_and {α : Type} (φ ψ : BoolFormula α) :
    (and φ ψ).tokens = .inr 3 :: (φ.tokens ++ ψ.tokens) := rfl
@[simp] theorem tokens_or {α : Type} (φ ψ : BoolFormula α) :
    (or φ ψ).tokens = .inr 4 :: (φ.tokens ++ ψ.tokens) := rfl

/-- Prefix-free injectivity of `BoolFormula.tokens`. -/
theorem tokens_append_injective {α : Type} (φ₁ φ₂ : BoolFormula α) (r₁ r₂ : List (BoolTok α))
    (h : φ₁.tokens ++ r₁ = φ₂.tokens ++ r₂) : φ₁ = φ₂ ∧ r₁ = r₂ := by
  induction φ₁ generalizing φ₂ r₁ r₂ with
  | atom a₁ =>
    cases φ₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg atom h.1, h.2⟩
  | tt =>
    cases φ₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and] at h
    exact ⟨rfl, h.2⟩
  | ff =>
    cases φ₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and] at h
    exact ⟨rfl, h.2⟩
  | not φ₁ ih =>
    cases φ₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, rfl⟩ := ih _ _ _ h
    exact ⟨rfl, rfl⟩
  | and φ₁ ψ₁ ih₁ ih₂ =>
    cases φ₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and, true_and] at h
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := ih₁ _ _ _ h
    obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ hr
    exact ⟨rfl, rfl⟩
  | or φ₁ ψ₁ ih₁ ih₂ =>
    cases φ₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and, true_and] at h
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := ih₁ _ _ _ h
    obtain ⟨rfl, rfl⟩ := ih₂ _ _ _ hr
    exact ⟨rfl, rfl⟩

/-- `BoolFormula.tokens` is injective. -/
theorem tokens_injective {α : Type} : Function.Injective (tokens (α := α)) := by
  intro φ₁ φ₂ h
  have h' : φ₁.tokens ++ [] = φ₂.tokens ++ [] := by simpa using h
  exact (tokens_append_injective φ₁ φ₂ [] [] h').1

/-- `tokens` commutes with `BoolFormula.map`. -/
theorem tokens_map {α β : Type} (f : α → β) (φ : BoolFormula α) :
    (φ.map f).tokens = φ.tokens.map (Sum.map f id) := by
  induction φ with
  | atom a => rfl
  | tt => rfl
  | ff => rfl
  | not φ ih => simp [map, tokens, ih]
  | and φ ψ ih₁ ih₂ => simp [map, tokens, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [map, tokens, ih₁, ih₂]

/-- `atoms` equals extracting `Sum.inl` payloads from `tokens`. -/
theorem atoms_eq_filterMap_tokens {α : Type} (φ : BoolFormula α) :
    φ.atoms = φ.tokens.filterMap Sum.getLeft? := by
  induction φ with
  | atom a => rfl
  | tt => rfl
  | ff => rfl
  | not φ ih => simp [tokens, ih, List.filterMap_cons]
  | and φ ψ ih₁ ih₂ => simp [tokens, ih₁, ih₂, List.filterMap_cons, List.filterMap_append]
  | or φ ψ ih₁ ih₂ => simp [tokens, ih₁, ih₂, List.filterMap_cons, List.filterMap_append]

/-- `atoms.length ≤ tokens.length`. -/
theorem length_atoms_le_length_tokens {α : Type} (φ : BoolFormula α) :
    φ.atoms.length ≤ φ.tokens.length := by
  rw [atoms_eq_filterMap_tokens]
  exact List.length_filterMap_le _ _

end BoolFormula

/-- Injective bitstring encoding of `BoolFormula α` via its preorder token stream. -/
@[expose] def encBoolFormula {α : Type} (e : α ↪ List Bool) : BoolFormula α ↪ List Bool :=
  ⟨fun φ => encList (encBoolTok e) φ.tokens,
    fun _ _ h => BoolFormula.tokens_injective ((encList (encBoolTok e)).injective h)⟩

/-- Token count is bounded by encoded bitstring length. -/
theorem length_tokens_le_encBoolFormula {α : Type} (e : α ↪ List Bool) (φ : BoolFormula α) :
    φ.tokens.length ≤ (encBoolFormula e φ).length :=
  length_le_length_encList (encBoolTok e) φ.tokens

/-- Atom count is bounded by encoded bitstring length. -/
theorem length_atoms_le_encBoolFormula {α : Type} (e : α ↪ List Bool) (φ : BoolFormula α) :
    φ.atoms.length ≤ (encBoolFormula e φ).length :=
  (BoolFormula.length_atoms_le_length_tokens φ).trans (length_tokens_le_encBoolFormula e φ)

/-- Every atom appearing in `φ.atoms` has encoded length bounded by
`(encBoolFormula e φ).length`. -/
theorem length_encAtom_le_of_mem_atoms {α : Type} (e : α ↪ List Bool) {φ : BoolFormula α}
    {a : α} (ha : a ∈ φ.atoms) : (e a).length ≤ (encBoolFormula e φ).length := by
  rw [BoolFormula.atoms_eq_filterMap_tokens, List.mem_filterMap] at ha
  obtain ⟨t, ht, hleft⟩ := ha
  cases t with
  | inl a' =>
    simp only [Sum.getLeft?_inl, Option.some.injEq] at hleft
    subst hleft
    have h1 : (encBoolTok e (.inl a')).length ≤ (encBoolFormula e φ).length :=
      length_le_encList_of_mem (encBoolTok e) ht
    simp only [encBoolTok, length_encSum, Sum.elim_inl] at h1
    omega
  | inr _ => simp at hleft

/-! ### Encodings of LIA, LRA, LIRA, and Decomposition Types -/

/-- Encoding of `LinExpr` as `(const, terms)` with signed-binary coefficients and binary variable
indices. -/
@[expose] def encLinExpr : LinExpr ↪ List Bool :=
  ⟨fun e => encPair encIntBin (encList (encPair encIntBin encNat)) (e.const, e.terms), by
    intro e₁ e₂ h
    have hp := (encPair encIntBin (encList (encPair encIntBin encNat))).injective h
    exact LinExpr.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Helper encoding for `LinAtom` via a sum of `LinExpr`. -/
@[expose] def LinAtom.toSum : LinAtom → LinExpr ⊕ LinExpr
  | .lt e => .inl e
  | .eq e => .inr e

/-- Encoding of `LinAtom`. -/
@[expose] def encLinAtom : LinAtom ↪ List Bool :=
  ⟨fun a => encSum encLinExpr encLinExpr a.toSum, by
    intro a₁ a₂ h
    have hs := (encSum encLinExpr encLinExpr).injective h
    cases a₁ <;> cases a₂ <;> simp_all [LinAtom.toSum]⟩

/-- Encoding of `ExLinFormula` with unary `numFree` and `numBound`. -/
@[expose] def encExLinFormula : ExLinFormula ↪ List Bool :=
  ⟨fun φ => encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))
      (φ.numFree, φ.numBound, φ.body), by
    intro φ₁ φ₂ h
    have hp := (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))).injective h
    exact ExLinFormula.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd) hp)⟩

/-- Encoding of `RamseyLinInput` with unary `dim`, `numFree`, and `numBound`. -/
@[expose] def encRamseyLinInput : RamseyLinInput ↪ List Bool :=
  ⟨fun inp => encPair encUnary (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom)))
      (inp.dim, inp.numFree, inp.numBound, inp.body), by
    intro a b h
    have hp := (encPair encUnary (encPair encUnary
      (encPair encUnary (encBoolFormula encLinAtom)))).injective h
    exact RamseyLinInput.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hp)⟩

/-- Preorder token for `LIRATerm`: constant `ℤ`, variable `ℕ`, or operator tag
(`0 = add`, `1 = neg`, `2 = floor`). -/
abbrev LIRATok : Type := ℤ ⊕ ℕ ⊕ Fin 3

/-- Encoding of `LIRATok`. -/
@[expose] def encLIRATok : LIRATok ↪ List Bool :=
  encSum encIntBin (encSum encNat (encFinEnum (Fin 3)))

@[simp] theorem encLIRATok_inl (c : ℤ) :
    encLIRATok (.inl c) = encSum encIntBin (encSum encNat (encFinEnum (Fin 3))) (.inl c) := rfl
@[simp] theorem encLIRATok_inr (x : ℕ ⊕ Fin 3) :
    encLIRATok (.inr x) = encSum encIntBin (encSum encNat (encFinEnum (Fin 3))) (.inr x) := rfl

namespace LIRATerm

/-- Preorder token stream of a `LIRATerm`. -/
@[expose] def tokens : LIRATerm → List LIRATok
  | .const c => [.inl c]
  | .var v => [.inr (.inl v)]
  | .add t₁ t₂ => .inr (.inr 0) :: (t₁.tokens ++ t₂.tokens)
  | .neg t => .inr (.inr 1) :: t.tokens
  | .floor t => .inr (.inr 2) :: t.tokens

@[simp] theorem tokens_const (c : ℤ) : (const c).tokens = [.inl c] := rfl
@[simp] theorem tokens_var (v : ℕ) : (var v).tokens = [.inr (.inl v)] := rfl
@[simp] theorem tokens_add (t₁ t₂ : LIRATerm) :
    (add t₁ t₂).tokens = .inr (.inr 0) :: (t₁.tokens ++ t₂.tokens) := rfl
@[simp] theorem tokens_neg (t : LIRATerm) : (neg t).tokens = .inr (.inr 1) :: t.tokens := rfl
@[simp] theorem tokens_floor (t : LIRATerm) : (floor t).tokens = .inr (.inr 2) :: t.tokens := rfl

/-- Prefix-free injectivity of `LIRATerm.tokens`. -/
theorem tokens_append_injective (t₁ t₂ : LIRATerm) (r₁ r₂ : List LIRATok)
    (h : t₁.tokens ++ r₁ = t₂.tokens ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  induction t₁ generalizing t₂ r₁ r₂ with
  | const c =>
    cases t₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg const h.1, h.2⟩
  | var v =>
    cases t₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg var h.1, h.2⟩
  | add a b iha ihb =>
    cases t₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and, true_and] at h
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := iha _ _ _ h
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ hr
    exact ⟨rfl, rfl⟩
  | neg a iha =>
    cases t₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, rfl⟩ := iha _ _ _ h
    exact ⟨rfl, rfl⟩
  | floor a iha =>
    cases t₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Sum.inr.injEq, Fin.reduceEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, rfl⟩ := iha _ _ _ h
    exact ⟨rfl, rfl⟩

/-- `LIRATerm.tokens` is injective. -/
theorem tokens_injective : Function.Injective tokens := by
  intro t₁ t₂ h
  exact (tokens_append_injective t₁ t₂ [] [] (by simpa using h)).1

end LIRATerm

/-- Encoding of `LIRATerm` via its preorder token stream. -/
@[expose] def encLIRATerm : LIRATerm ↪ List Bool :=
  ⟨fun t => encList encLIRATok t.tokens,
    fun _ _ h => LIRATerm.tokens_injective ((encList encLIRATok).injective h)⟩

/-- Helper encoding for `LIRAAtom`. -/
@[expose] def LIRAAtom.toSum : LIRAAtom → (LIRATerm × LIRATerm) ⊕ (LIRATerm × LIRATerm)
  | .lt t₁ t₂ => .inl (t₁, t₂)
  | .eq t₁ t₂ => .inr (t₁, t₂)

/-- Encoding of `LIRAAtom`. -/
@[expose] def encLIRAAtom : LIRAAtom ↪ List Bool :=
  ⟨fun a => encSum (encPair encLIRATerm encLIRATerm) (encPair encLIRATerm encLIRATerm) a.toSum, by
    intro a₁ a₂ h
    have hs := (encSum (encPair encLIRATerm encLIRATerm)
      (encPair encLIRATerm encLIRATerm)).injective h
    cases a₁ <;> cases a₂ <;> simp_all [LIRAAtom.toSum]⟩

/-- Encoding of `ExLIRAFormula`. -/
@[expose] def encExLIRAFormula : ExLIRAFormula ↪ List Bool :=
  ⟨fun φ => encPair (encList encBool)
      (encPair (encList encBool) (encBoolFormula encLIRAAtom))
      (φ.freeSorts, φ.boundSorts, φ.body), by
    intro a b h
    have hp := (encPair (encList encBool)
      (encPair (encList encBool) (encBoolFormula encLIRAAtom))).injective h
    exact ExLIRAFormula.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd) hp)⟩

/-- Encoding of `RamseyLIRAInput`. -/
@[expose] def encRamseyLIRAInput : RamseyLIRAInput ↪ List Bool :=
  ⟨fun inp => encPair (encList encBool)
      (encPair (encList encBool) (encPair (encList encBool) (encBoolFormula encLIRAAtom)))
      (inp.dimSorts, inp.freeSorts, inp.boundSorts, inp.body), by
    intro a b h
    have hp := (encPair (encList encBool) (encPair (encList encBool)
      (encPair (encList encBool) (encBoolFormula encLIRAAtom)))).injective h
    exact RamseyLIRAInput.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hp)⟩

/-- Helper sum view of `DecompAtom`. -/
@[expose] def DecompAtom.toSum : DecompAtom → LinAtom ⊕ LinAtom
  | .lia a => .inl a
  | .lra a => .inr a

@[simp] theorem DecompAtom.toSum_lia (a : LinAtom) : (DecompAtom.lia a).toSum = .inl a := rfl
@[simp] theorem DecompAtom.toSum_lra (a : LinAtom) : (DecompAtom.lra a).toSum = .inr a := rfl

/-- Encoding of `DecompAtom`. -/
@[expose] def encDecompAtom : DecompAtom ↪ List Bool :=
  ⟨fun a => encSum encLinAtom encLinAtom a.toSum, by
    intro a₁ a₂ h
    have hs := (encSum encLinAtom encLinAtom).injective h
    cases a₁ <;> cases a₂ <;> simp_all [DecompAtom.toSum]⟩

/-- Encoding of `ExDecompFormula`. -/
@[expose] def encExDecompFormula : ExDecompFormula ↪ List Bool :=
  ⟨fun φ => encPair encUnary (encPair encUnary (encPair encUnary (encBoolFormula encDecompAtom)))
      (φ.numFree, φ.numBoundInt, φ.numBoundReal, φ.body), by
    intro a b h
    have hp := (encPair encUnary (encPair encUnary
      (encPair encUnary (encBoolFormula encDecompAtom)))).injective h
    exact ExDecompFormula.ext (congrArg Prod.fst hp) (congrArg (Prod.fst ∘ Prod.snd) hp)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hp)
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hp)⟩

/-! ### Encoding Length Bounds -/

/-- `numFree` is bounded by the encoded length of `ExLinFormula`. -/
theorem numFree_le_length_encExLinFormula (φ : ExLinFormula) :
    φ.numFree ≤ (encExLinFormula φ).length := by
  change φ.numFree ≤ (encPair encUnary _ (φ.numFree, φ.numBound, φ.body)).length
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- `numBound` is bounded by the encoded length of `ExLinFormula`. -/
theorem numBound_le_length_encExLinFormula (φ : ExLinFormula) :
    φ.numBound ≤ (encExLinFormula φ).length := by
  change φ.numBound ≤ (encPair encUnary (encPair encUnary _)
    (φ.numFree, φ.numBound, φ.body)).length
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- `body` encoded length is bounded by the encoded length of `ExLinFormula`. -/
theorem length_body_le_encExLinFormula (φ : ExLinFormula) :
    (encBoolFormula encLinAtom φ.body).length ≤ (encExLinFormula φ).length := by
  change (encBoolFormula encLinAtom φ.body).length ≤
    (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))
      (φ.numFree, φ.numBound, φ.body)).length
  simp only [length_encPair]
  omega

/-- Constant and every term coefficient in `e : LinExpr` have `natAbs < 2 ^ (encLinExpr e).length`.
-/
theorem abs_const_le_two_pow_encLinExpr (e : LinExpr) :
    |e.const| ≤ (2 ^ (encLinExpr e).length : ℕ) := by
  have hlen : (encIntBin e.const).length ≤ (encLinExpr e).length := by
    change (encIntBin e.const).length ≤ (encPair encIntBin _ (e.const, e.terms)).length
    simp only [length_encPair]
    omega
  rw [length_encIntBin] at hlen
  rw [Int.abs_eq_natAbs]
  exact_mod_cast ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))).le

/-- Every coefficient appearing in `e.terms` is bounded by `2 ^ (encLinExpr e).length`. -/
theorem abs_term_le_two_pow_encLinExpr {e : LinExpr} {p : ℤ × ℕ} (hp : p ∈ e.terms) :
    |p.1| ≤ (2 ^ (encLinExpr e).length : ℕ) := by
  have h1 : (encPair encIntBin encNat p).length ≤
      (encList (encPair encIntBin encNat) e.terms).length :=
    length_le_encList_of_mem _ hp
  have h2 : (encIntBin p.1).length ≤ (encPair encIntBin encNat p).length := by
    simp only [length_encPair]; omega
  have h3 : (encList (encPair encIntBin encNat) e.terms).length ≤ (encLinExpr e).length := by
    change _ ≤ (encPair encIntBin (encList (encPair encIntBin encNat)) (e.const, e.terms)).length
    simp only [length_encPair]; omega
  have hlen : (encIntBin p.1).length ≤ (encLinExpr e).length := h2.trans (h1.trans h3)
  rw [length_encIntBin] at hlen
  rw [Int.abs_eq_natAbs]
  exact_mod_cast ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))).le

/-- Every grouped coefficient `e.coeff v` has `|e.coeff v| ≤ e.terms.length * 2 ^ L`. -/
theorem abs_coeff_le_of_encLinExpr (e : LinExpr) (v : ℕ) :
    |e.coeff v| ≤ ((encLinExpr e).length * 2 ^ (encLinExpr e).length : ℕ) := by
  have hlen_terms : e.terms.length ≤ (encLinExpr e).length := by
    have h1 := length_le_length_encList (encPair encIntBin encNat) e.terms
    have h2 : (encList (encPair encIntBin encNat) e.terms).length ≤ (encLinExpr e).length := by
      change _ ≤ (encPair encIntBin (encList (encPair encIntBin encNat)) (e.const, e.terms)).length
      simp only [length_encPair]; omega
    exact h1.trans h2
  have hsum_le : ∀ l : List (ℤ × ℕ),
      (∀ p ∈ l, |p.1| ≤ (2 ^ (encLinExpr e).length : ℕ)) →
      |((l.filter (fun p => p.2 == v)).map Prod.fst).sum| ≤
        (l.length * 2 ^ (encLinExpr e).length : ℕ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons p rest ih =>
      have hp := hl p (by simp)
      have hrest := ih fun q hq => hl q (by simp [hq])
      by_cases hpv : (p.2 == v) = true
      · simp only [List.filter_cons, hpv, ↓reduceIte, List.map_cons, List.sum_cons,
          List.length_cons]
        have htri := abs_add_le p.1 (((rest.filter (fun q => q.2 == v)).map Prod.fst).sum)
        have hmul : (((rest.length + 1) * 2 ^ (encLinExpr e).length : ℕ) : ℤ) =
            ((2 ^ (encLinExpr e).length : ℕ) : ℤ) +
              ((rest.length * 2 ^ (encLinExpr e).length : ℕ) : ℤ) := by
          push_cast; ring
        linarith
      · have hpvf : (p.2 == v) = false := Bool.eq_false_iff.mpr hpv
        simp only [List.filter_cons, hpvf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hle : (rest.length * 2 ^ (encLinExpr e).length : ℕ) ≤
            ((rest.length + 1) * 2 ^ (encLinExpr e).length : ℕ) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        exact hrest.trans (by exact_mod_cast hle)
  have h1 := hsum_le e.terms fun p hp => abs_term_le_two_pow_encLinExpr hp
  have h2 : (e.terms.length * 2 ^ (encLinExpr e).length : ℕ) ≤
      ((encLinExpr e).length * 2 ^ (encLinExpr e).length : ℕ) :=
    Nat.mul_le_mul_right _ hlen_terms
  exact h1.trans (by exact_mod_cast h2)

/-! ### Polynomial-Time Combinators for `BoolFormula` and `LinExpr` -/

/-- Reading the token stream of a `BoolFormula` is trivially polynomial time. -/
theorem computableInPolyTime_boolFormula_tokens {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (BoolFormula.tokens (α := α))
      (encBoolFormula e) (encList (encBoolTok e)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Constructing a `BoolFormula` from a polynomial-time token stream is polynomial time. -/
theorem computableInPolyTime_boolFormula_of_tokens {γ α : Type}
    {encIn : γ ↪ List Bool} {e : α ↪ List Bool} {f : γ → BoolFormula α}
    (hf : ComputableInPolyTime (fun x => (f x).tokens) encIn (encList (encBoolTok e))) :
    ComputableInPolyTime f encIn (encBoolFormula e) :=
  hf.of_enc_eq fun _ => rfl

/-- `BoolFormula.atom` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_atom {γ α : Type}
    {encIn : γ ↪ List Bool} {e : α ↪ List Bool} {f : γ → α}
    (hf : ComputableInPolyTime f encIn e) :
    ComputableInPolyTime (fun x => BoolFormula.atom (f x)) encIn (encBoolFormula e) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have htok : ComputableInPolyTime (fun x => (Sum.inl (f x) : BoolTok α)) encIn (encBoolTok e) :=
    (ComputableInPolyTime.sumInl e (encFinEnum (Fin 5))).comp' hf
  exact (ComputableInPolyTime.cons (encBoolTok e)).comp'
    (ComputableInPolyTime.prod htok (ComputableInPolyTime.const []))

/-- `BoolFormula.not` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_not {γ α : Type}
    {encIn : γ ↪ List Bool} {e : α ↪ List Bool} {f : γ → BoolFormula α}
    (hf : ComputableInPolyTime f encIn (encBoolFormula e)) :
    ComputableInPolyTime (fun x => BoolFormula.not (f x)) encIn (encBoolFormula e) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have ht : ComputableInPolyTime (fun x => (f x).tokens) encIn (encList (encBoolTok e)) :=
    (computableInPolyTime_boolFormula_tokens e).comp' hf
  exact (ComputableInPolyTime.cons (encBoolTok e)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr 2)) ht)

/-- `BoolFormula.and` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_and {γ α : Type}
    {encIn : γ ↪ List Bool} {e : α ↪ List Bool} {f g : γ → BoolFormula α}
    (hf : ComputableInPolyTime f encIn (encBoolFormula e))
    (hg : ComputableInPolyTime g encIn (encBoolFormula e)) :
    ComputableInPolyTime (fun x => BoolFormula.and (f x) (g x)) encIn (encBoolFormula e) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have hft := (computableInPolyTime_boolFormula_tokens e).comp' hf
  have hgt := (computableInPolyTime_boolFormula_tokens e).comp' hg
  have happ := (ComputableInPolyTime.listAppend (encBoolTok e)).comp'
    (ComputableInPolyTime.prod hft hgt)
  exact (ComputableInPolyTime.cons (encBoolTok e)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr 3)) happ)

/-- `BoolFormula.or` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_or {γ α : Type}
    {encIn : γ ↪ List Bool} {e : α ↪ List Bool} {f g : γ → BoolFormula α}
    (hf : ComputableInPolyTime f encIn (encBoolFormula e))
    (hg : ComputableInPolyTime g encIn (encBoolFormula e)) :
    ComputableInPolyTime (fun x => BoolFormula.or (f x) (g x)) encIn (encBoolFormula e) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have hft := (computableInPolyTime_boolFormula_tokens e).comp' hf
  have hgt := (computableInPolyTime_boolFormula_tokens e).comp' hg
  have happ := (ComputableInPolyTime.listAppend (encBoolTok e)).comp'
    (ComputableInPolyTime.prod hft hgt)
  exact (ComputableInPolyTime.cons (encBoolTok e)).comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (.inr 4)) happ)

/-- `BoolFormula.imp` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_imp {γ α : Type}
    {encIn : γ ↪ List Bool} {e : α ↪ List Bool} {f g : γ → BoolFormula α}
    (hf : ComputableInPolyTime f encIn (encBoolFormula e))
    (hg : ComputableInPolyTime g encIn (encBoolFormula e)) :
    ComputableInPolyTime (fun x => BoolFormula.imp (f x) (g x)) encIn (encBoolFormula e) :=
  computableInPolyTime_boolFormula_or (computableInPolyTime_boolFormula_not hf) hg

/-- `BoolFormula.iff` is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_iff {γ α : Type}
    {encIn : γ ↪ List Bool} {e : α ↪ List Bool} {f g : γ → BoolFormula α}
    (hf : ComputableInPolyTime f encIn (encBoolFormula e))
    (hg : ComputableInPolyTime g encIn (encBoolFormula e)) :
    ComputableInPolyTime (fun x => BoolFormula.iff (f x) (g x)) encIn (encBoolFormula e) :=
  computableInPolyTime_boolFormula_and
    (computableInPolyTime_boolFormula_imp hf hg)
    (computableInPolyTime_boolFormula_imp hg hf)

/-- `BoolFormula.map` with a parameter is computable in polynomial time. -/
theorem computableInPolyTime_boolFormula_mapWith {γ π α β : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : π × α → β} {par : γ → π} {φ : γ → BoolFormula α}
    (hf : ComputableInPolyTime f (encPair encP eA) eB)
    (hpar : ComputableInPolyTime par encIn encP)
    (hφ : ComputableInPolyTime φ encIn (encBoolFormula eA)) :
    ComputableInPolyTime (fun x => (φ x).map (fun a => f (par x, a)))
      encIn (encBoolFormula eB) := by
  apply computableInPolyTime_boolFormula_of_tokens
  have heq : (fun x => ((φ x).map (fun a => f (par x, a))).tokens) =
      fun x => (φ x).tokens.map (fun t => Sum.map (fun a => f (par x, a)) id t) := by
    funext x; exact BoolFormula.tokens_map _ _
  rw [heq]
  have hstep : ComputableInPolyTime
      (fun q : π × BoolTok α => Sum.map (fun a => f (q.1, a)) id q.2)
      (encPair encP (encBoolTok eA)) (encBoolTok eB) := by
    have hsum := ComputableInPolyTime.sumElimSnd
      (ea := eA) (eb := encFinEnum (Fin 5)) (eg := encP) (ed := encBoolTok eB)
      (left := fun p a => Sum.inl (f (p, a)))
      (right := fun _ tag => Sum.inr tag)
      ((ComputableInPolyTime.sumInl eB (encFinEnum (Fin 5))).comp' hf)
      ((ComputableInPolyTime.sumInr eB (encFinEnum (Fin 5))).comp'
        (ComputableInPolyTime.snd encP (encFinEnum (Fin 5))))
    refine hsum.of_enc_eq fun q => ?_
    cases q.2 <;> rfl
  exact ComputableInPolyTime.mapWith hstep hpar
    ((computableInPolyTime_boolFormula_tokens eA).comp' hφ)

/-- Helper step for bottom-up stack evaluation of `BoolFormula.evalBool`. -/
private def evalBoolStep {α : Type} (v : α → Bool) (stk : List Bool) : BoolTok α → List Bool
  | .inl a => v a :: stk
  | .inr 0 => true :: stk
  | .inr 1 => false :: stk
  | .inr 2 => (!stk.headD false) :: stk.tail
  | .inr 3 => (stk.headD false && stk.tail.headD false) :: stk.tail.tail
  | .inr 4 => (stk.headD false || stk.tail.headD false) :: stk.tail.tail

private theorem foldl_evalBoolStep {α : Type} (v : α → Bool) (φ : BoolFormula α)
    (stk : List Bool) :
    φ.tokens.reverse.foldl (evalBoolStep v) stk = φ.evalBool v :: stk := by
  induction φ generalizing stk with
  | atom a => rfl
  | tt => rfl
  | ff => rfl
  | not φ ih =>
    simp only [BoolFormula.tokens, List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, evalBoolStep, List.headD_cons, List.tail_cons, BoolFormula.evalBool_not]
  | and φ ψ ih₁ ih₂ =>
    simp only [BoolFormula.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      ih₂, ih₁, List.foldl_cons, List.foldl_nil, evalBoolStep, List.headD_cons, List.tail_cons,
      BoolFormula.evalBool_and]
  | or φ ψ ih₁ ih₂ =>
    simp only [BoolFormula.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      ih₂, ih₁, List.foldl_cons, List.foldl_nil, evalBoolStep, List.headD_cons, List.tail_cons,
      BoolFormula.evalBool_or]

private theorem length_evalBoolStep_le {α : Type} (v : α → Bool) (stk : List Bool)
    (t : BoolTok α) : (evalBoolStep v stk t).length ≤ stk.length + 1 := by
  rcases t with a | tag
  · simp [evalBoolStep]
  · fin_cases tag <;> simp [evalBoolStep] <;> omega

private theorem length_foldl_evalBoolStep_le {α : Type} (v : α → Bool) (l : List (BoolTok α))
    (stk : List Bool) : (l.foldl (evalBoolStep v) stk).length ≤ stk.length + l.length := by
  induction l generalizing stk with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (evalBoolStep v stk t)
    have h2 := length_evalBoolStep_le v stk t
    omega

/-- Evaluating `BoolFormula.evalBool` with a polynomial-time atom oracle is polynomial time. -/
theorem computableInPolyTime_boolFormula_evalBool {γ α : Type}
    {encIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {φ : γ → BoolFormula α} {v : γ → α → Bool}
    (hφ : ComputableInPolyTime φ encIn (encBoolFormula eA))
    (hv : ComputableInPolyTime (fun p : γ × α => v p.1 p.2) (encPair encIn eA) encBool) :
    ComputableInPolyTime (fun x => (φ x).evalBool (v x)) encIn encBool := by
  have heq : (fun x => (φ x).evalBool (v x)) =
      fun x => (((φ x).tokens.reverse.foldl (evalBoolStep (v x)) []).headD false) := by
    funext x
    rw [foldl_evalBoolStep]
    rfl
  rw [heq]
  have hrev : ComputableInPolyTime (fun x => (φ x).tokens.reverse) encIn
      (encList (encBoolTok eA)) :=
    (ComputableInPolyTime.listReverse (encBoolTok eA)).comp'
      ((computableInPolyTime_boolFormula_tokens eA).comp' hφ)
  have hstep : ComputableInPolyTime
      (fun q : (γ × List Bool) × BoolTok α => evalBoolStep (v q.1.1) q.1.2 q.2)
      (encPair (encPair encIn (encList encBool)) (encBoolTok eA)) (encList encBool) := by
    have hleft : ComputableInPolyTime
        (fun q : (γ × List Bool) × α => v q.1.1 q.2 :: q.1.2)
        (encPair (encPair encIn (encList encBool)) eA) (encList encBool) := by
      have harg : ComputableInPolyTime (fun q : (γ × List Bool) × α => (q.1.1, q.2))
          (encPair (encPair encIn (encList encBool)) eA) (encPair encIn eA) :=
        ComputableInPolyTime.prod
          ((ComputableInPolyTime.fst encIn (encList encBool)).comp'
            (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      have hstk : ComputableInPolyTime (fun q : (γ × List Bool) × α => q.1.2)
          (encPair (encPair encIn (encList encBool)) eA) (encList encBool) :=
        (ComputableInPolyTime.snd encIn (encList encBool)).comp'
          (ComputableInPolyTime.fst _ _)
      exact (ComputableInPolyTime.cons encBool).comp'
        (ComputableInPolyTime.prod (hv.comp' harg) hstk)
    have hright : ComputableInPolyTime
        (fun q : (γ × List Bool) × Fin 5 => evalBoolStep (v q.1.1) q.1.2 (.inr q.2))
        (encPair (encPair encIn (encList encBool)) (encFinEnum (Fin 5))) (encList encBool) := by
      have hstk : ComputableInPolyTime (fun q : (γ × List Bool) × Fin 5 => q.1.2)
          (encPair (encPair encIn (encList encBool)) (encFinEnum (Fin 5))) (encList encBool) :=
        (ComputableInPolyTime.snd encIn (encList encBool)).comp'
          (ComputableInPolyTime.fst _ _)
      have htail := (ComputableInPolyTime.listTail encBool).comp' hstk
      have htail2 := (ComputableInPolyTime.listTail encBool).comp' htail
      have hhd := (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool)
        false).comp' hstk
      have hhd2 := (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool)
        false).comp' htail
      refine ComputableInPolyTime.finite_cases (Tag := Fin 5)
        (branch := fun tag (q : (γ × List Bool) × Fin 5) => evalBoolStep (v q.1.1) q.1.2 (.inr tag))
        (ComputableInPolyTime.snd _ _) fun tag => ?_
      fin_cases tag
      · exact (ComputableInPolyTime.cons encBool).comp'
          (ComputableInPolyTime.prod (ComputableInPolyTime.const true) hstk)
      · exact (ComputableInPolyTime.cons encBool).comp'
          (ComputableInPolyTime.prod (ComputableInPolyTime.const false) hstk)
      · exact (ComputableInPolyTime.cons encBool).comp'
          (ComputableInPolyTime.prod (ComputableInPolyTime.bool_not.comp' hhd) htail)
      · exact (ComputableInPolyTime.cons encBool).comp'
          (ComputableInPolyTime.prod (ComputableInPolyTime.bool_and' hhd hhd2) htail2)
      · exact (ComputableInPolyTime.cons encBool).comp'
          (ComputableInPolyTime.prod (ComputableInPolyTime.bool_or' hhd hhd2) htail2)
    have hsum := ComputableInPolyTime.sumElimSnd
      (ea := eA) (eb := encFinEnum (Fin 5)) (eg := encPair encIn (encList encBool))
      (ed := encList encBool)
      (left := fun p a => v p.1 a :: p.2)
      (right := fun p tag => evalBoolStep (v p.1) p.2 (.inr tag))
      hleft hright
    refine hsum.of_enc_eq fun q => ?_
    cases q.2 <;> rfl
  have hbound : PolyBounded (fun x => (encIn x).length)
      (fun x => 3 * (encBoolFormula eA (φ x)).length) :=
    (PolyBounded.const 3).mul hφ.polyBounded_length
  have hfold : ComputableInPolyTime
      (fun x => (φ x).tokens.reverse.foldl (evalBoolStep (v x)) []) encIn (encList encBool) := by
    refine ComputableInPolyTime.foldlWith (encP := encIn)
      (par := fun x => x) (step := fun x stk tok => evalBoolStep (v x) stk tok)
      ComputableInPolyTime.id' hrev
      (ComputableInPolyTime.const []) hstep hbound fun x i hi => ?_
    have hlen : (((φ x).tokens.reverse.take i).foldl (evalBoolStep (v x)) []).length ≤
        (encBoolFormula eA (φ x)).length := by
      have h1 := length_foldl_evalBoolStep_le (v x) ((φ x).tokens.reverse.take i) []
      simp only [List.length_nil, zero_add, List.length_take, List.length_reverse] at h1
      have h2 := length_tokens_le_encBoolFormula eA (φ x)
      omega
    have henc := length_encList_le encBool
      (((φ x).tokens.reverse.take i).foldl (evalBoolStep (v x)) [])
      (b := 1) (fun b _ => by cases b <;> decide)
    exact henc.trans (by omega)
  exact (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool) false).comp' hfold

/-! ### Polynomial-Time Linear Expression Helpers -/

/-- Direct integer evaluation of a `LinExpr` on a witness list `w : List ℤ` (padded with `0`). -/
@[expose] def LinExpr.evalInt (w : List ℤ) (e : LinExpr) : ℤ :=
  e.const + (e.terms.map fun p => p.1 * w.getD p.2 0).sum

/-- Scaled integer evaluation `e.const * d + ∑ c_j * w_j` representing `d * e.eval (w / d)`
without rational arithmetic. -/
@[expose] def LinExpr.evalScaled (d : ℤ) (w : List ℤ) (e : LinExpr) : ℤ :=
  e.const * d + (e.terms.map fun p => p.1 * w.getD p.2 0).sum

/-- Explicit formula for `LinExpr.evalScaled`. -/
theorem LinExpr.evalScaled_eq (d : ℤ) (w : List ℤ) (e : LinExpr) :
    e.evalScaled d w = e.const * d + (e.terms.map fun p => p.1 * w.getD p.2 0).sum := rfl

/-- `LinExpr.evalInt` agrees with `LinExpr.eval` on `fun i => w.getD i 0`. -/
theorem LinExpr.evalInt_eq_eval (w : List ℤ) (e : LinExpr) :
    e.evalInt w = e.eval (fun i => w.getD i 0) := by
  simp [evalInt, eval]

/-- `LinExpr.evalScaled` agrees with `(d : R) * e.eval (fun i => (w.getD i 0 : R) / d)` for `d ≠ 0`
in any field `K` of characteristic zero. -/
theorem LinExpr.evalScaled_eq_mul_eval {K : Type*} [Field K] [CharZero K]
    {d : ℤ} (hd : d ≠ 0) (w : List ℤ) (e : LinExpr) :
    (e.evalScaled d w : K) = (d : K) * e.eval (fun i => (w.getD i 0 : K) / (d : K)) := by
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  simp only [evalScaled, eval, Int.cast_add, Int.cast_mul, mul_add]
  congr 1
  · ring
  · induction e.terms with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, mul_add, ih]
      congr 1
      field_simp [hdK]

/-- Reading `LinExpr.const` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_const :
    ComputableInPolyTime LinExpr.const encLinExpr encIntBin :=
  (ComputableInPolyTime.fst encIntBin (encList (encPair encIntBin encNat))).comp'
    (ComputableInPolyTime.of_eq (f := fun e : LinExpr => (e.const, e.terms)) fun _ => rfl)

/-- Reading `LinExpr.terms` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_terms :
    ComputableInPolyTime LinExpr.terms encLinExpr (encList (encPair encIntBin encNat)) :=
  (ComputableInPolyTime.snd encIntBin (encList (encPair encIntBin encNat))).comp'
    (ComputableInPolyTime.of_eq (f := fun e : LinExpr => (e.const, e.terms)) fun _ => rfl)

/-- Constructing a `LinExpr` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_mk {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → ℤ} {ts : γ → List (ℤ × ℕ)}
    (hc : ComputableInPolyTime c encIn encIntBin)
    (hts : ComputableInPolyTime ts encIn (encList (encPair encIntBin encNat))) :
    ComputableInPolyTime (fun x => LinExpr.mk (c x) (ts x)) encIn encLinExpr :=
  (ComputableInPolyTime.prod hc hts).of_enc_eq fun _ => rfl

/-- `LinExpr.evalInt` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_evalInt :
    ComputableInPolyTime (fun p : List ℤ × LinExpr => p.2.evalInt p.1)
      (encPair (encList encIntBin) encLinExpr) encIntBin := by
  have hconst : ComputableInPolyTime (fun p : List ℤ × LinExpr => p.2.const)
      (encPair (encList encIntBin) encLinExpr) encIntBin :=
    computableInPolyTime_linExpr_const.comp' (ComputableInPolyTime.snd _ _)
  have hterms : ComputableInPolyTime (fun p : List ℤ × LinExpr => p.2.terms)
      (encPair (encList encIntBin) encLinExpr) (encList (encPair encIntBin encNat)) :=
    computableInPolyTime_linExpr_terms.comp' (ComputableInPolyTime.snd _ _)
  have hmap : ComputableInPolyTime
      (fun p : List ℤ × LinExpr => p.2.terms.map fun q => q.1 * p.1.getD q.2 0)
      (encPair (encList encIntBin) encLinExpr) (encList encIntBin) := by
    have hf : ComputableInPolyTime
        (fun x : List ℤ × (ℤ × ℕ) => x.2.1 * x.1.getD x.2.2 0)
        (encPair (encList encIntBin) (encPair encIntBin encNat)) encIntBin := by
      have hc : ComputableInPolyTime (fun x : List ℤ × (ℤ × ℕ) => x.2.1)
          (encPair (encList encIntBin) (encPair encIntBin encNat)) encIntBin :=
        (ComputableInPolyTime.fst encIntBin encNat).comp' (ComputableInPolyTime.snd _ _)
      have hv : ComputableInPolyTime (fun x : List ℤ × (ℤ × ℕ) => x.1.getD x.2.2 0)
          (encPair (encList encIntBin) (encPair encIntBin encNat)) encIntBin :=
        ComputableInPolyTime.listGetD_binary (0 : ℤ)
          (ComputableInPolyTime.fst _ _)
          ((ComputableInPolyTime.snd encIntBin encNat).comp' (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.intBin_mul.comp' (ComputableInPolyTime.prod hc hv)
    exact ComputableInPolyTime.mapWith hf (ComputableInPolyTime.fst _ _) hterms
  exact ComputableInPolyTime.intBin_add' hconst
    (ComputableInPolyTime.intBin_sum.comp' hmap)

/-- `LinExpr.evalScaled` is computable in polynomial time. -/
theorem computableInPolyTime_linExpr_evalScaled :
    ComputableInPolyTime (fun p : (ℤ × List ℤ) × LinExpr => p.2.evalScaled p.1.1 p.1.2)
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr) encIntBin := by
  have hd : ComputableInPolyTime (fun p : (ℤ × List ℤ) × LinExpr => p.1.1)
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr) encIntBin :=
    (ComputableInPolyTime.fst encIntBin (encList encIntBin)).comp'
      (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun p : (ℤ × List ℤ) × LinExpr => p.1.2)
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr) (encList encIntBin) :=
    (ComputableInPolyTime.snd encIntBin (encList encIntBin)).comp'
      (ComputableInPolyTime.fst _ _)
  have hconst : ComputableInPolyTime (fun p : (ℤ × List ℤ) × LinExpr => p.2.const)
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr) encIntBin :=
    computableInPolyTime_linExpr_const.comp' (ComputableInPolyTime.snd _ _)
  have hterms : ComputableInPolyTime (fun p : (ℤ × List ℤ) × LinExpr => p.2.terms)
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr)
      (encList (encPair encIntBin encNat)) :=
    computableInPolyTime_linExpr_terms.comp' (ComputableInPolyTime.snd _ _)
  have hmap : ComputableInPolyTime
      (fun p : (ℤ × List ℤ) × LinExpr => p.2.terms.map fun q => q.1 * p.1.2.getD q.2 0)
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr) (encList encIntBin) := by
    have hf : ComputableInPolyTime
        (fun x : List ℤ × (ℤ × ℕ) => x.2.1 * x.1.getD x.2.2 0)
        (encPair (encList encIntBin) (encPair encIntBin encNat)) encIntBin := by
      have hc : ComputableInPolyTime (fun x : List ℤ × (ℤ × ℕ) => x.2.1)
          (encPair (encList encIntBin) (encPair encIntBin encNat)) encIntBin :=
        (ComputableInPolyTime.fst encIntBin encNat).comp' (ComputableInPolyTime.snd _ _)
      have hv : ComputableInPolyTime (fun x : List ℤ × (ℤ × ℕ) => x.1.getD x.2.2 0)
          (encPair (encList encIntBin) (encPair encIntBin encNat)) encIntBin :=
        ComputableInPolyTime.listGetD_binary (0 : ℤ)
          (ComputableInPolyTime.fst _ _)
          ((ComputableInPolyTime.snd encIntBin encNat).comp' (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.intBin_mul.comp' (ComputableInPolyTime.prod hc hv)
    exact ComputableInPolyTime.mapWith hf hw hterms
  exact ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul.comp' (ComputableInPolyTime.prod hconst hd))
    (ComputableInPolyTime.intBin_sum.comp' hmap)

/-- Evaluating `LinAtom` on an integer witness `w : List ℤ` as a `Bool`. -/
@[expose] def LinAtom.evalIntBool (w : List ℤ) : LinAtom → Bool
  | .lt e => decide (e.evalInt w < 0)
  | .eq e => decide (e.evalInt w = 0)

@[simp] theorem LinAtom.evalIntBool_lt (w : List ℤ) (e : LinExpr) :
    (LinAtom.lt e).evalIntBool w = decide (e.evalInt w < 0) := rfl
@[simp] theorem LinAtom.evalIntBool_eq (w : List ℤ) (e : LinExpr) :
    (LinAtom.eq e).evalIntBool w = decide (e.evalInt w = 0) := rfl

/-- Evaluating `LinAtom` on a scaled integer witness `(d, w)` (with `d > 0`) as a `Bool`. -/
@[expose] def LinAtom.evalScaledBool (d : ℤ) (w : List ℤ) : LinAtom → Bool
  | .lt e => decide (e.evalScaled d w < 0)
  | .eq e => decide (e.evalScaled d w = 0)

@[simp] theorem LinAtom.evalScaledBool_lt (d : ℤ) (w : List ℤ) (e : LinExpr) :
    (LinAtom.lt e).evalScaledBool d w = decide (e.evalScaled d w < 0) := rfl
@[simp] theorem LinAtom.evalScaledBool_eq (d : ℤ) (w : List ℤ) (e : LinExpr) :
    (LinAtom.eq e).evalScaledBool d w = decide (e.evalScaled d w = 0) := rfl

/-- `LinAtom.evalIntBool` is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_evalIntBool :
    ComputableInPolyTime (fun p : List ℤ × LinAtom => p.2.evalIntBool p.1)
      (encPair (encList encIntBin) encLinAtom) encBool := by
  have hlt : ComputableInPolyTime (fun p : List ℤ × LinExpr => decide (p.2.evalInt p.1 < 0))
      (encPair (encList encIntBin) encLinExpr) encBool :=
    ComputableInPolyTime.intBin_isNeg.comp' computableInPolyTime_linExpr_evalInt
  have heq : ComputableInPolyTime (fun p : List ℤ × LinExpr => decide (p.2.evalInt p.1 = 0))
      (encPair (encList encIntBin) encLinExpr) encBool :=
    ComputableInPolyTime.intBin_isZero.comp' computableInPolyTime_linExpr_evalInt
  have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinExpr) (eb := encLinExpr)
    (eg := encList encIntBin) (ed := encBool)
    (left := fun w e => decide (e.evalInt w < 0))
    (right := fun w e => decide (e.evalInt w = 0))
    hlt heq
  have hto : ComputableInPolyTime (fun p : List ℤ × LinAtom => (p.1, p.2.toSum))
      (encPair (encList encIntBin) encLinAtom)
      (encPair (encList encIntBin) (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hsum.comp' hto).of_enc_eq fun p => ?_
  cases p.2 <;> rfl

/-- `LinAtom.evalScaledBool` is computable in polynomial time. -/
theorem computableInPolyTime_linAtom_evalScaledBool :
    ComputableInPolyTime (fun p : (ℤ × List ℤ) × LinAtom => p.2.evalScaledBool p.1.1 p.1.2)
      (encPair (encPair encIntBin (encList encIntBin)) encLinAtom) encBool := by
  have hlt : ComputableInPolyTime
      (fun p : (ℤ × List ℤ) × LinExpr => decide (p.2.evalScaled p.1.1 p.1.2 < 0))
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr) encBool :=
    ComputableInPolyTime.intBin_isNeg.comp' computableInPolyTime_linExpr_evalScaled
  have heq : ComputableInPolyTime
      (fun p : (ℤ × List ℤ) × LinExpr => decide (p.2.evalScaled p.1.1 p.1.2 = 0))
      (encPair (encPair encIntBin (encList encIntBin)) encLinExpr) encBool :=
    ComputableInPolyTime.intBin_isZero.comp' computableInPolyTime_linExpr_evalScaled
  have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinExpr) (eb := encLinExpr)
    (eg := encPair encIntBin (encList encIntBin)) (ed := encBool)
    (left := fun p e => decide (e.evalScaled p.1 p.2 < 0))
    (right := fun p e => decide (e.evalScaled p.1 p.2 = 0))
    hlt heq
  have hto : ComputableInPolyTime (fun p : (ℤ × List ℤ) × LinAtom => (p.1, p.2.toSum))
      (encPair (encPair encIntBin (encList encIntBin)) encLinAtom)
      (encPair (encPair encIntBin (encList encIntBin)) (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hsum.comp' hto).of_enc_eq fun p => ?_
  cases p.2 <;> rfl

end Papers.arxiv_2311_04031
