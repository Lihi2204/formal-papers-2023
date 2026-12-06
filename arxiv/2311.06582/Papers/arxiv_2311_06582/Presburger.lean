module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.List.DotProduct
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_06582.IntegerBounds

/-!
# Quantifier-free linear integer arithmetic, semilinear normal form, and star elimination

This module defines the syntax, semantics, and binary RPN encoding of quantifier-free linear
integer arithmetic (`QFLIAFormula`) over `ℕ^d`, proves polynomial-time evaluation, and establishes
the three semilinear lemmas in Appendix C of Rodrigo Raya, *Combinatory Array Logic with Sums*
(`arXiv:2311.06582`):

* `semilinear_normal_form` (Lemma `lem:semnf`, `main.tex:576-581`)
* `star_elim_pow` (Lemma `lem:starelim`, `main.tex:585-591`)
* `poly_generators_for_sums` (Lemma `lem:polsum`, `main.tex:595-601`)

## Main definitions

* `Papers.arxiv_2311_06582.LinearIneq`: an integer linear inequality `∑ c_j x_j ≤ rhs`.
* `Papers.arxiv_2311_06582.QFLIAFormula`: quantifier-free linear integer arithmetic formulas.
* `Papers.arxiv_2311_06582.encQFLIA`: canonical binary RPN encoding of `QFLIAFormula`.
* `Papers.arxiv_2311_06582.sumPow`, `Papers.arxiv_2311_06582.sumStar`: finite-sum power `A^x`
  and Kleene star `A*` operators on `Set (Fin d → ℕ)`.

## Main results

* `Papers.arxiv_2311_06582.computableInPolyTime_evalQFLIA`: polynomial-time formula evaluation.
* `Papers.arxiv_2311_06582.semilinear_normal_form`: Lemma `lem:semnf` (`main.tex:576-581`).
* `Papers.arxiv_2311_06582.star_elim_pow`: Lemma `lem:starelim` (`main.tex:585-591`).
* `Papers.arxiv_2311_06582.poly_generators_for_sums`: Lemma `lem:polsum` (`main.tex:595-601`).
-/

namespace Papers.arxiv_2311_06582

public section

open Finset Turing.MultiTapeTM ComputableInPolyTime Mathlib.Tactic.Matrix

/-! ### 1. Linear inequalities -/

/-- A linear integer inequality `∑ j, coeffs[j] * x[j] ≤ rhs` over nonnegative integer variables. -/
@[ext]
structure LinearIneq where
  /-- Integer coefficients of variables `0, 1, …`. -/
  coeffs : List ℤ
  /-- Integer upper bound. -/
  rhs : ℤ
  deriving DecidableEq, Repr

/-- Canonical signed-binary encoding of a `LinearIneq`. -/
@[expose] def encLinearIneq : LinearIneq ↪ List Bool :=
  ⟨fun a => encPair (encList encIntBin) encIntBin (a.coeffs, a.rhs), fun a b h => by
    have hp := (encPair (encList encIntBin) encIntBin).injective h
    exact LinearIneq.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

theorem encLinearIneq_apply (a : LinearIneq) :
    encLinearIneq a = encPair (encList encIntBin) encIntBin (a.coeffs, a.rhs) := rfl

/-- Computable evaluation of a linear inequality on a list of natural-number values
(missing coordinates default to `0`). -/
@[expose] def LinearIneq.eval (a : LinearIneq) (v : List ℕ) : Bool :=
  decide (ListMatrix.dotProduct a.coeffs.length a.coeffs (v.map Int.ofNat) ≤ a.rhs)

/-- Mathematical semantics of a linear inequality on `x : Fin d → ℕ`. -/
@[expose] def LinearIneq.Holds {d : ℕ} (a : LinearIneq) (x : Fin d → ℕ) : Prop :=
  (∑ j : Fin d, a.coeffs.getD j.1 0 * (x j : ℤ)) ≤ a.rhs

theorem LinearIneq.holds_iff_sum_le {d : ℕ} (a : LinearIneq) (x : Fin d → ℕ) :
    a.Holds x ↔ (∑ j : Fin d, a.coeffs.getD j.1 0 * (x j : ℤ)) ≤ a.rhs := by
  cases a; exact Iff.rfl

/-- Exact integer negation of a linear inequality: `¬ (c · x ≤ b)` iff `(-c) · x ≤ -b - 1`. -/
@[expose] def LinearIneq.neg (a : LinearIneq) : LinearIneq :=
  ⟨a.coeffs.map (- ·), -a.rhs - 1⟩

@[simp] theorem LinearIneq.neg_coeffs (a : LinearIneq) : a.neg.coeffs = a.coeffs.map (- ·) := rfl
@[simp] theorem LinearIneq.neg_rhs (a : LinearIneq) : a.neg.rhs = -a.rhs - 1 := rfl

private lemma dotProduct_ofFn_eq_sum {d : ℕ} (c : List ℤ) (x : Fin d → ℕ) :
    ListMatrix.dotProduct c.length c ((List.ofFn x).map Int.ofNat) =
      ∑ j : Fin d, c.getD j.1 0 * (x j : ℤ) := by
  rw [ListMatrix.dotProduct_eq]
  simp only [_root_.dotProduct, ofList_apply]
  have hget : ∀ k : ℕ, ((List.ofFn x).map Int.ofNat).getD k 0 =
      if hk : k < d then (x ⟨k, hk⟩ : ℤ) else 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
    split_ifs <;> simp
  rw [Fin.sum_univ_eq_sum_range (fun k => c.getD k 0 * ((List.ofFn x).map Int.ofNat).getD k 0)]
  have hrhs : ∑ j : Fin d, c.getD j.1 0 * (x j : ℤ) =
      ∑ k ∈ Finset.range d, if hk : k < d then c.getD k 0 * (x ⟨k, hk⟩ : ℤ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  rw [hrhs]
  have hle : ∀ m n : ℕ, m ≤ n →
      ∀ f : ℕ → ℤ, (∀ k, m ≤ k → f k = 0) →
      ∑ k ∈ Finset.range m, f k = ∑ k ∈ Finset.range n, f k := by
    intro m n hmn f hf
    apply Finset.sum_subset (Finset.range_mono hmn)
    intro k hk hnot
    exact hf k (Nat.not_lt.mp (by simpa [Finset.mem_range] using hnot))
  let f (k : ℕ) : ℤ := c.getD k 0 * ((List.ofFn x).map Int.ofNat).getD k 0
  have hf_eq : ∀ k, f k = if hk : k < d then c.getD k 0 * (x ⟨k, hk⟩ : ℤ) else 0 := by
    intro k; simp only [f, hget k]; split_ifs <;> simp
  have h1 : ∑ k ∈ Finset.range c.length, f k = ∑ k ∈ Finset.range (max c.length d), f k := by
    apply hle c.length (max c.length d) (le_max_left _ _) f
    intro k hk
    have hc : c.getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl
    simp only [f, hc, zero_mul]
  have h2 : ∑ k ∈ Finset.range d, f k = ∑ k ∈ Finset.range (max c.length d), f k := by
    apply hle d (max c.length d) (le_max_right _ _) f
    intro k hk
    have hnot : ¬ k < d := Nat.not_lt.mpr hk
    simp [hf_eq k, hnot]
  rw [show (∑ k ∈ Finset.range c.length, c.getD k 0 * ((List.ofFn x).map Int.ofNat).getD k 0) =
      ∑ k ∈ Finset.range c.length, f k from rfl, h1, ← h2]
  exact Finset.sum_congr rfl fun k _ => hf_eq k

theorem LinearIneq.eval_ofFn_iff {d : ℕ} (a : LinearIneq) (x : Fin d → ℕ) :
    a.eval (List.ofFn x) = true ↔ a.Holds x := by
  simp only [LinearIneq.eval, LinearIneq.Holds, decide_eq_true_eq,
    dotProduct_ofFn_eq_sum a.coeffs x]

theorem LinearIneq.neg_holds_iff {d : ℕ} (a : LinearIneq) (x : Fin d → ℕ) :
    a.neg.Holds x ↔ ¬ a.Holds x := by
  simp only [LinearIneq.Holds, LinearIneq.neg]
  have hsum : ∑ j : Fin d, (a.coeffs.map (- ·)).getD j.1 0 * (x j : ℤ) =
      -(∑ j : Fin d, a.coeffs.getD j.1 0 * (x j : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases a.coeffs[j.1]? <;> simp
  rw [hsum]
  omega

theorem computableInPolyTime_linearIneq_coeffs :
    ComputableInPolyTime LinearIneq.coeffs encLinearIneq (encList encIntBin) :=
  (ComputableInPolyTime.fst (encList encIntBin) encIntBin).comp
    (ComputableInPolyTime.of_eq (f := fun a : LinearIneq => (a.coeffs, a.rhs)) fun _ => rfl)

theorem computableInPolyTime_linearIneq_rhs :
    ComputableInPolyTime LinearIneq.rhs encLinearIneq encIntBin :=
  (ComputableInPolyTime.snd (encList encIntBin) encIntBin).comp
    (ComputableInPolyTime.of_eq (f := fun a : LinearIneq => (a.coeffs, a.rhs)) fun _ => rfl)

theorem computableInPolyTime_evalIneq :
    ComputableInPolyTime (fun p : LinearIneq × List ℕ => p.1.eval p.2)
      (encPair encLinearIneq (encList encNat)) encBool := by
  have hcoeffs : ComputableInPolyTime (fun p : LinearIneq × List ℕ => p.1.coeffs)
      (encPair encLinearIneq (encList encNat)) (encList encIntBin) :=
    computableInPolyTime_linearIneq_coeffs.comp (fst _ _)
  have hrhs : ComputableInPolyTime (fun p : LinearIneq × List ℕ => p.1.rhs)
      (encPair encLinearIneq (encList encNat)) encIntBin :=
    computableInPolyTime_linearIneq_rhs.comp (fst _ _)
  have hlen : ComputableInPolyTime (fun p : LinearIneq × List ℕ => p.1.coeffs.length)
      (encPair encLinearIneq (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list encIntBin).comp hcoeffs
  have hcast : ComputableInPolyTime (fun p : LinearIneq × List ℕ => p.2.map Int.ofNat)
      (encPair encLinearIneq (encList encNat)) (encList encIntBin) :=
    (ComputableInPolyTime.map (encA := encNat) (encB := encIntBin)
      (f := Int.ofNat) intBin_natCast).comp (snd _ _)
  have hdot : ComputableInPolyTime
      (fun p : LinearIneq × List ℕ =>
        ListMatrix.dotProduct p.1.coeffs.length p.1.coeffs (p.2.map Int.ofNat))
      (encPair encLinearIneq (encList encNat)) encIntBin :=
    listDotProduct.comp (hlen.prod (hcoeffs.prod hcast))
  exact (intBin_le' hdot hrhs).of_enc_eq fun _ => rfl

/-! ### 2. Quantifier-free LIA formulas and binary RPN encoding -/

/-- Quantifier-free linear integer arithmetic formulas over nonnegative integer variables. -/
inductive QFLIAFormula where
  | tt
  | ff
  | atom (ineq : LinearIneq)
  | not (φ : QFLIAFormula)
  | and (φ ψ : QFLIAFormula)
  | or (φ ψ : QFLIAFormula)
  deriving DecidableEq, Repr

/-- Computable Boolean evaluation of a `QFLIAFormula` on a list of natural numbers. -/
@[expose] def QFLIAFormula.eval (φ : QFLIAFormula) (v : List ℕ) : Bool :=
  match φ with
  | .tt => true
  | .ff => false
  | .atom a => a.eval v
  | .not ψ => !(ψ.eval v)
  | .and ψ₁ ψ₂ => ψ₁.eval v && ψ₂.eval v
  | .or ψ₁ ψ₂ => ψ₁.eval v || ψ₂.eval v

@[simp] theorem QFLIAFormula.eval_tt (v : List ℕ) : QFLIAFormula.tt.eval v = true := rfl
@[simp] theorem QFLIAFormula.eval_ff (v : List ℕ) : QFLIAFormula.ff.eval v = false := rfl
@[simp] theorem QFLIAFormula.eval_atom (a : LinearIneq) (v : List ℕ) :
    (QFLIAFormula.atom a).eval v = a.eval v := rfl
@[simp] theorem QFLIAFormula.eval_not (ψ : QFLIAFormula) (v : List ℕ) :
    (QFLIAFormula.not ψ).eval v = !(ψ.eval v) := rfl
@[simp] theorem QFLIAFormula.eval_and (ψ₁ ψ₂ : QFLIAFormula) (v : List ℕ) :
    (QFLIAFormula.and ψ₁ ψ₂).eval v = (ψ₁.eval v && ψ₂.eval v) := rfl
@[simp] theorem QFLIAFormula.eval_or (ψ₁ ψ₂ : QFLIAFormula) (v : List ℕ) :
    (QFLIAFormula.or ψ₁ ψ₂).eval v = (ψ₁.eval v || ψ₂.eval v) := rfl

/-- Mathematical semantics of a `QFLIAFormula` on `x : Fin d → ℕ`. -/
@[expose] def QFLIAFormula.Holds {d : ℕ} (φ : QFLIAFormula) (x : Fin d → ℕ) : Prop :=
  match φ with
  | .tt => True
  | .ff => False
  | .atom a => a.Holds x
  | .not ψ => ¬ ψ.Holds x
  | .and ψ₁ ψ₂ => ψ₁.Holds x ∧ ψ₂.Holds x
  | .or ψ₁ ψ₂ => ψ₁.Holds x ∨ ψ₂.Holds x

@[simp] theorem QFLIAFormula.holds_tt {d : ℕ} (x : Fin d → ℕ) : QFLIAFormula.tt.Holds x := trivial
@[simp] theorem QFLIAFormula.holds_ff {d : ℕ} (x : Fin d → ℕ) : ¬ QFLIAFormula.ff.Holds x := id
@[simp] theorem QFLIAFormula.holds_atom {d : ℕ} (a : LinearIneq) (x : Fin d → ℕ) :
    (QFLIAFormula.atom a).Holds x ↔ a.Holds x := by cases a; exact Iff.rfl
@[simp] theorem QFLIAFormula.holds_not {d : ℕ} (ψ : QFLIAFormula) (x : Fin d → ℕ) :
    (QFLIAFormula.not ψ).Holds x ↔ ¬ ψ.Holds x := Iff.rfl
theorem QFLIAFormula.holds_and {d : ℕ} (ψ₁ ψ₂ : QFLIAFormula) (x : Fin d → ℕ) :
    (QFLIAFormula.and ψ₁ ψ₂).Holds x ↔ ψ₁.Holds x ∧ ψ₂.Holds x := Iff.rfl
theorem QFLIAFormula.holds_or {d : ℕ} (ψ₁ ψ₂ : QFLIAFormula) (x : Fin d → ℕ) :
    (QFLIAFormula.or ψ₁ ψ₂).Holds x ↔ ψ₁.Holds x ∨ ψ₂.Holds x := Iff.rfl

theorem QFLIAFormula.eval_ofFn_iff {d : ℕ} (φ : QFLIAFormula) (x : Fin d → ℕ) :
    φ.eval (List.ofFn x) = true ↔ φ.Holds x := by
  induction φ with
  | tt => simp
  | ff => simp
  | atom a => exact a.eval_ofFn_iff x
  | not ψ ih => rw [QFLIAFormula.eval_not, Bool.not_eq_true', Bool.eq_false_iff,
      QFLIAFormula.holds_not, ← ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [QFLIAFormula.holds_and, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [QFLIAFormula.holds_or, ih₁, ih₂]

/-- Tokens for Polish / reverse-Polish serialization of `QFLIAFormula`. -/
inductive QFLIAToken where
  | tt
  | ff
  | not
  | and
  | or
  | atom (ineq : LinearIneq)
  deriving DecidableEq, Repr

/-- Pair representation of a `QFLIAToken` for canonical binary encoding. -/
@[expose] def tokenToPair : QFLIAToken → ℕ × LinearIneq
  | .tt => (0, ⟨[], 0⟩)
  | .ff => (1, ⟨[], 0⟩)
  | .not => (2, ⟨[], 0⟩)
  | .and => (3, ⟨[], 0⟩)
  | .or => (4, ⟨[], 0⟩)
  | .atom a => (5, a)

theorem tokenToPair_atom (a : LinearIneq) : tokenToPair (.atom a) = (5, a) := rfl

theorem tokenToPair_injective : Function.Injective tokenToPair := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> simp only [tokenToPair, Prod.mk.injEq] at h <;>
    first | rfl | exact congrArg QFLIAToken.atom h.2 | exact absurd h.1 (by decide)

/-- Canonical encoding of a `QFLIAToken`. -/
@[expose] def encQFLIAToken : QFLIAToken ↪ List Bool :=
  ⟨fun t => encPair encUnary encLinearIneq (tokenToPair t), fun _ _ h =>
    tokenToPair_injective ((encPair encUnary encLinearIneq).injective h)⟩

theorem encQFLIAToken_apply (t : QFLIAToken) :
    encQFLIAToken t = encPair encUnary encLinearIneq (tokenToPair t) := rfl

/-- Prefix (Polish) token serialization of a `QFLIAFormula`. -/
@[expose] def QFLIAFormula.toPN : QFLIAFormula → List QFLIAToken
  | .tt => [.tt]
  | .ff => [.ff]
  | .atom a => [.atom a]
  | .not ψ => .not :: ψ.toPN
  | .and ψ₁ ψ₂ => .and :: (ψ₁.toPN ++ ψ₂.toPN)
  | .or ψ₁ ψ₂ => .or :: (ψ₁.toPN ++ ψ₂.toPN)

/-- Postfix (RPN) token serialization of a `QFLIAFormula` (the reverse of `toPN`). -/
@[expose] def QFLIAFormula.toRPN (φ : QFLIAFormula) : List QFLIAToken :=
  φ.toPN.reverse

@[simp] theorem QFLIAFormula.toRPN_tt : QFLIAFormula.tt.toRPN = [.tt] := rfl
@[simp] theorem QFLIAFormula.toRPN_ff : QFLIAFormula.ff.toRPN = [.ff] := rfl
@[simp] theorem QFLIAFormula.toRPN_atom (a : LinearIneq) :
    (QFLIAFormula.atom a).toRPN = [.atom a] := rfl
@[simp] theorem QFLIAFormula.toRPN_not (ψ : QFLIAFormula) :
    (QFLIAFormula.not ψ).toRPN = ψ.toRPN ++ [.not] := by
  simp [QFLIAFormula.toRPN, QFLIAFormula.toPN]
@[simp] theorem QFLIAFormula.toRPN_and (ψ₁ ψ₂ : QFLIAFormula) :
    (QFLIAFormula.and ψ₁ ψ₂).toRPN = ψ₂.toRPN ++ ψ₁.toRPN ++ [.and] := by
  simp [QFLIAFormula.toRPN, QFLIAFormula.toPN]
@[simp] theorem QFLIAFormula.toRPN_or (ψ₁ ψ₂ : QFLIAFormula) :
    (QFLIAFormula.or ψ₁ ψ₂).toRPN = ψ₂.toRPN ++ ψ₁.toRPN ++ [.or] := by
  simp [QFLIAFormula.toRPN, QFLIAFormula.toPN]

private lemma toPN_append_inj :
    ∀ (φ ψ : QFLIAFormula) (s t : List QFLIAToken),
      φ.toPN ++ s = ψ.toPN ++ t → φ = ψ ∧ s = t := by
  intro φ
  induction φ with
  | tt =>
    intro ψ s t h
    cases ψ <;> simp only [QFLIAFormula.toPN, List.cons_append, List.nil_append,
      List.cons.injEq, reduceCtorEq, false_and] at h
    exact ⟨rfl, h.2⟩
  | ff =>
    intro ψ s t h
    cases ψ <;> simp only [QFLIAFormula.toPN, List.cons_append, List.nil_append,
      List.cons.injEq, reduceCtorEq, false_and] at h
    exact ⟨rfl, h.2⟩
  | atom a =>
    intro ψ s t h
    cases ψ <;> simp only [QFLIAFormula.toPN, List.cons_append, List.nil_append,
      List.cons.injEq, QFLIAToken.atom.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg QFLIAFormula.atom h.1, h.2⟩
  | not φ₁ ih =>
    intro ψ s t h
    cases ψ <;> simp only [QFLIAFormula.toPN, List.cons_append, List.nil_append,
      List.cons.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, rfl⟩ := ih _ s t h
    exact ⟨rfl, rfl⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ s t h
    cases ψ <;> simp only [QFLIAFormula.toPN, List.cons_append, List.nil_append,
      List.append_assoc, List.cons.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, h2⟩ := ih₁ _ (φ₂.toPN ++ s) _ h
    obtain ⟨rfl, rfl⟩ := ih₂ _ s t h2
    exact ⟨rfl, rfl⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ψ s t h
    cases ψ <;> simp only [QFLIAFormula.toPN, List.cons_append, List.nil_append,
      List.append_assoc, List.cons.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨rfl, h2⟩ := ih₁ _ (φ₂.toPN ++ s) _ h
    obtain ⟨rfl, rfl⟩ := ih₂ _ s t h2
    exact ⟨rfl, rfl⟩

theorem QFLIAFormula.toRPN_injective : Function.Injective QFLIAFormula.toRPN := by
  intro φ ψ h
  have hpn : φ.toPN = ψ.toPN := List.reverse_injective h
  have h' : φ.toPN ++ [] = ψ.toPN ++ [] := by simpa using hpn
  exact (toPN_append_inj φ ψ [] [] h').1

/-- Canonical binary encoding of a `QFLIAFormula` as its framed RPN token list. -/
@[expose] def encQFLIA : QFLIAFormula ↪ List Bool :=
  ⟨fun φ => encList encQFLIAToken φ.toRPN, fun _ _ h =>
    QFLIAFormula.toRPN_injective ((encList encQFLIAToken).injective h)⟩

theorem encQFLIA_apply (φ : QFLIAFormula) :
    encQFLIA φ = encList encQFLIAToken φ.toRPN := rfl

private def evalRPNStep (v : List ℕ) (stk : List Bool) (tok : QFLIAToken) : List Bool :=
  match tok with
  | .tt => true :: stk
  | .ff => false :: stk
  | .atom a => a.eval v :: stk
  | .not => (!stk.headD false) :: stk.tail
  | .and => (stk.headD false && stk.tail.headD false) :: stk.tail.tail
  | .or => (stk.headD false || stk.tail.headD false) :: stk.tail.tail

private lemma evalRPN_toRPN (φ : QFLIAFormula) (v : List ℕ) (stk : List Bool) :
    φ.toRPN.foldl (evalRPNStep v) stk = φ.eval v :: stk := by
  induction φ generalizing stk with
  | tt => rfl
  | ff => rfl
  | atom a => rfl
  | not ψ ih =>
    simp only [QFLIAFormula.toRPN_not, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih stk]
    rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFLIAFormula.toRPN_and, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ stk, ih₁ (ψ₂.eval v :: stk)]
    rfl
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFLIAFormula.toRPN_or, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih₂ stk, ih₁ (ψ₂.eval v :: stk)]
    rfl

private lemma evalRPNStep_length_le (v : List ℕ) (stk : List Bool) (tok : QFLIAToken) :
    (evalRPNStep v stk tok).length ≤ stk.length + 1 := by
  cases tok <;> simp [evalRPNStep] <;> omega

private lemma computableInPolyTime_evalRPNStep :
    ComputableInPolyTime (fun p : (List ℕ × List Bool) × QFLIAToken => evalRPNStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBits := by
  -- Express `evalRPNStep` via tag and inequality extracted from `tokenToPair`.
  have hpair : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => tokenToPair p.2)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken)
      (encPair encUnary encLinearIneq) :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp (snd _ _)
  have htag : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => (tokenToPair p.2).1)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encUnary :=
    (fst encUnary encLinearIneq).comp hpair
  have hineq : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => (tokenToPair p.2).2)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encLinearIneq :=
    (snd encUnary encLinearIneq).comp hpair
  have hv : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => p.1.1)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) (encList encNat) :=
    (fst (encList encNat) encBits).comp (fst _ _)
  have hstk : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => p.1.2)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBits :=
    (snd (encList encNat) encBits).comp (fst _ _)
  have htail : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => p.1.2.tail)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBits :=
    bitsTail.comp hstk
  have htail2 : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => p.1.2.tail.tail)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBits :=
    bitsTail.comp htail
  have hb1 : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => p.1.2.headD false)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBool :=
    (headD (encA := encBool) (encL := encBits) false).comp hstk
  have hb2 : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => p.1.2.tail.headD false)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBool :=
    (headD (encA := encBool) (encL := encBits) false).comp htail
  have hatom : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => (tokenToPair p.2).2.eval p.1.1)
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBool :=
    computableInPolyTime_evalIneq.comp (hineq.prod hv)
  let stepFn (p : (List ℕ × List Bool) × QFLIAToken) : List Bool :=
    let t := (tokenToPair p.2).1
    if decide (t = 0) then true :: p.1.2
    else if decide (t = 1) then false :: p.1.2
    else if decide (t = 2) then (!(p.1.2.headD false)) :: p.1.2.tail
    else if decide (t = 3) then (p.1.2.headD false && p.1.2.tail.headD false) :: p.1.2.tail.tail
    else if decide (t = 4) then (p.1.2.headD false || p.1.2.tail.headD false) :: p.1.2.tail.tail
    else ((tokenToPair p.2).2.eval p.1.1) :: p.1.2
  have hstep_eq : (fun p : (List ℕ × List Bool) × QFLIAToken => evalRPNStep p.1.1 p.1.2 p.2) =
      stepFn := by
    funext ⟨⟨v, stk⟩, tok⟩
    cases tok <;> rfl
  rw [hstep_eq]
  have hcond : ∀ k : ℕ, ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × QFLIAToken => decide ((tokenToPair p.2).1 = k))
      (encPair (encPair (encList encNat) encBits) encQFLIAToken) encBool := fun k =>
    unary_eq' htag (const k)
  refine ite' (hcond 0) (bitsCons (const true) hstk) ?_
  refine ite' (hcond 1) (bitsCons (const false) hstk) ?_
  refine ite' (hcond 2) (bitsCons (bool_not.comp hb1) htail) ?_
  refine ite' (hcond 3) (bitsCons (bool_and' hb1 hb2) htail2) ?_
  refine ite' (hcond 4) (bitsCons (bool_or' hb1 hb2) htail2) ?_
  exact bitsCons hatom hstk

/-- Evaluating an arbitrary quantifier-free LIA formula on a list of binary natural numbers is
computable in polynomial time. -/
theorem computableInPolyTime_evalQFLIA :
    ComputableInPolyTime (fun p : QFLIAFormula × List ℕ => p.1.eval p.2)
      (encPair encQFLIA (encList encNat)) encBool := by
  have htoks : ComputableInPolyTime (fun p : QFLIAFormula × List ℕ => p.1.toRPN)
      (encPair encQFLIA (encList encNat)) (encList encQFLIAToken) :=
    (ComputableInPolyTime.of_eq (f := QFLIAFormula.toRPN) fun _ => rfl).comp (fst _ _)
  have hfold : ComputableInPolyTime
      (fun p : QFLIAFormula × List ℕ => p.1.toRPN.foldl (evalRPNStep p.2) [])
      (encPair encQFLIA (encList encNat)) encBits :=
    foldlWith_of_bounded_growth (encA := encQFLIAToken) (encL := encList encQFLIAToken)
      (encB := encBits) (encP := encList encNat)
      (par := Prod.snd) (list := fun p : QFLIAFormula × List ℕ => p.1.toRPN) (init := fun _ => [])
      (step := evalRPNStep) (snd _ _) htoks (const []) computableInPolyTime_evalRPNStep
      (growth := fun _ => 1) (.const 1)
      (fun p stk tok _ => by simpa [encBits_apply] using evalRPNStep_length_le p.2 stk tok)
  refine ((headD (encA := encBool) (encL := encBits) false).comp hfold).of_enc_eq fun p => ?_
  dsimp only [Function.comp_def]
  rw [evalRPN_toRPN]
  rfl

/-! ### 3. DNF branches and entry bounds -/

/-- Number of atomic inequalities in a `QFLIAFormula`. -/
@[expose] def QFLIAFormula.atomCount : QFLIAFormula → ℕ
  | .tt => 0
  | .ff => 0
  | .atom _ => 1
  | .not ψ => ψ.atomCount
  | .and ψ₁ ψ₂ => ψ₁.atomCount + ψ₂.atomCount
  | .or ψ₁ ψ₂ => ψ₁.atomCount + ψ₂.atomCount

/-- List of DNF branches (each a conjunction of signed `LinearIneq`s) equivalent to `φ`
(for `pol = true`) or `¬ φ` (for `pol = false`). -/
@[expose] def QFLIAFormula.dnfAux : Bool → QFLIAFormula → List (List LinearIneq)
  | true, .tt => [[]]
  | false, .tt => []
  | true, .ff => []
  | false, .ff => [[]]
  | true, .atom a => [[a]]
  | false, .atom a => [[a.neg]]
  | pol, .not ψ => ψ.dnfAux (!pol)
  | true, .and ψ₁ ψ₂ =>
      (ψ₁.dnfAux true).flatMap fun c₁ => (ψ₂.dnfAux true).map fun c₂ => c₁ ++ c₂
  | false, .and ψ₁ ψ₂ => ψ₁.dnfAux false ++ ψ₂.dnfAux false
  | true, .or ψ₁ ψ₂ => ψ₁.dnfAux true ++ ψ₂.dnfAux true
  | false, .or ψ₁ ψ₂ =>
      (ψ₁.dnfAux false).flatMap fun c₁ => (ψ₂.dnfAux false).map fun c₂ => c₁ ++ c₂

/-- DNF branches of a `QFLIAFormula`. -/
@[expose] def QFLIAFormula.dnfBranches (φ : QFLIAFormula) : List (List LinearIneq) :=
  φ.dnfAux true

theorem dnfAux_holds_iff {d : ℕ} (pol : Bool) (φ : QFLIAFormula) (x : Fin d → ℕ) :
    (∃ C ∈ φ.dnfAux pol, ∀ a ∈ C, a.Holds x) ↔ (if pol then φ.Holds x else ¬ φ.Holds x) := by
  induction φ generalizing pol with
  | tt => cases pol <;> simp [QFLIAFormula.dnfAux, QFLIAFormula.Holds]
  | ff => cases pol <;> simp [QFLIAFormula.dnfAux, QFLIAFormula.Holds]
  | atom a =>
    cases pol <;> simp [QFLIAFormula.dnfAux, QFLIAFormula.Holds, LinearIneq.neg_holds_iff]
  | not ψ ih =>
    cases pol
    · simp only [QFLIAFormula.dnfAux, Bool.not_false, QFLIAFormula.Holds, Bool.false_eq_true,
        ↓reduceIte, not_not]
      simpa using ih true
    · simp only [QFLIAFormula.dnfAux, Bool.not_true, QFLIAFormula.Holds, ↓reduceIte]
      simpa using ih false
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · simp only [QFLIAFormula.dnfAux, List.mem_append, QFLIAFormula.Holds,
        Bool.false_eq_true, ↓reduceIte, not_and_or]
      have h1 : (∃ C ∈ ψ₁.dnfAux false, ∀ a ∈ C, a.Holds x) ↔ ¬ ψ₁.Holds x := by
        simpa using ih₁ false
      have h2 : (∃ C ∈ ψ₂.dnfAux false, ∀ a ∈ C, a.Holds x) ↔ ¬ ψ₂.Holds x := by
        simpa using ih₂ false
      rw [← h1, ← h2]
      exact ⟨fun ⟨C, hC, ha⟩ => hC.elim (fun ha1 => Or.inl ⟨C, ha1, ha⟩)
          (fun ha2 => Or.inr ⟨C, ha2, ha⟩),
        fun h => h.elim (fun ⟨C, ha1, ha⟩ => ⟨C, Or.inl ha1, ha⟩)
          (fun ⟨C, ha2, ha⟩ => ⟨C, Or.inr ha2, ha⟩)⟩
    · simp only [QFLIAFormula.dnfAux, List.mem_flatMap, List.mem_map, QFLIAFormula.Holds,
      ↓reduceIte]
      constructor
      · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
        refine ⟨(ih₁ true).mp ⟨c₁, hc₁, fun a ha => hall a (List.mem_append_left _ ha)⟩,
          (ih₂ true).mp ⟨c₂, hc₂, fun a ha => hall a (List.mem_append_right _ ha)⟩⟩
      · rintro ⟨h₁, h₂⟩
        obtain ⟨c₁, hc₁, h1⟩ := (ih₁ true).mpr h₁
        obtain ⟨c₂, hc₂, h2⟩ := (ih₂ true).mpr h₂
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact h1 a ha
        · exact h2 a ha
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · simp only [QFLIAFormula.dnfAux, List.mem_flatMap, List.mem_map, QFLIAFormula.Holds,
        Bool.false_eq_true, ↓reduceIte, not_or]
      constructor
      · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
        refine ⟨(ih₁ false).mp ⟨c₁, hc₁, fun a ha => hall a (List.mem_append_left _ ha)⟩,
          (ih₂ false).mp ⟨c₂, hc₂, fun a ha => hall a (List.mem_append_right _ ha)⟩⟩
      · rintro ⟨h₁, h₂⟩
        obtain ⟨c₁, hc₁, h1⟩ := (ih₁ false).mpr h₁
        obtain ⟨c₂, hc₂, h2⟩ := (ih₂ false).mpr h₂
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact h1 a ha
        · exact h2 a ha
    · simp only [QFLIAFormula.dnfAux, List.mem_append, QFLIAFormula.Holds, ↓reduceIte]
      have h1 : (∃ C ∈ ψ₁.dnfAux true, ∀ a ∈ C, a.Holds x) ↔ ψ₁.Holds x := by
        simpa using ih₁ true
      have h2 : (∃ C ∈ ψ₂.dnfAux true, ∀ a ∈ C, a.Holds x) ↔ ψ₂.Holds x := by
        simpa using ih₂ true
      rw [← h1, ← h2]
      exact ⟨fun ⟨C, hC, ha⟩ => hC.elim (fun ha1 => Or.inl ⟨C, ha1, ha⟩)
          (fun ha2 => Or.inr ⟨C, ha2, ha⟩),
        fun h => h.elim (fun ⟨C, ha1, ha⟩ => ⟨C, Or.inl ha1, ha⟩)
          (fun ⟨C, ha2, ha⟩ => ⟨C, Or.inr ha2, ha⟩)⟩

theorem QFLIAFormula.holds_iff_exists_dnfBranch {d : ℕ} (φ : QFLIAFormula) (x : Fin d → ℕ) :
    φ.Holds x ↔ ∃ C ∈ φ.dnfBranches, ∀ a ∈ C, a.Holds x :=
  (dnfAux_holds_iff true φ x).symm

theorem dnfAux_length_le (pol : Bool) (φ : QFLIAFormula) :
    ∀ C ∈ φ.dnfAux pol, C.length ≤ φ.atomCount := by
  induction φ generalizing pol with
  | tt => cases pol <;> simp [QFLIAFormula.dnfAux, QFLIAFormula.atomCount]
  | ff => cases pol <;> simp [QFLIAFormula.dnfAux, QFLIAFormula.atomCount]
  | atom a => cases pol <;> simp [QFLIAFormula.dnfAux, QFLIAFormula.atomCount]
  | not ψ ih => intro C hC; exact ih (!pol) C (by simpa [QFLIAFormula.dnfAux] using hC)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · intro C hC
      simp only [QFLIAFormula.dnfAux, List.mem_append] at hC
      simp only [QFLIAFormula.atomCount]
      rcases hC with hC | hC
      · exact (ih₁ false C hC).trans (Nat.le_add_right _ _)
      · exact (ih₂ false C hC).trans (Nat.le_add_left _ _)
    · intro C hC
      simp only [QFLIAFormula.dnfAux, List.mem_flatMap, List.mem_map] at hC
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hC
      simp only [List.length_append, QFLIAFormula.atomCount]
      exact Nat.add_le_add (ih₁ true c₁ hc₁) (ih₂ true c₂ hc₂)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · intro C hC
      simp only [QFLIAFormula.dnfAux, List.mem_flatMap, List.mem_map] at hC
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hC
      simp only [List.length_append, QFLIAFormula.atomCount]
      exact Nat.add_le_add (ih₁ false c₁ hc₁) (ih₂ false c₂ hc₂)
    · intro C hC
      simp only [QFLIAFormula.dnfAux, List.mem_append] at hC
      simp only [QFLIAFormula.atomCount]
      rcases hC with hC | hC
      · exact (ih₁ true C hC).trans (Nat.le_add_right _ _)
      · exact (ih₂ true C hC).trans (Nat.le_add_left _ _)

theorem dnfAux_atoms_from_toPN (pol : Bool) (φ : QFLIAFormula) :
    ∀ C ∈ φ.dnfAux pol, ∀ a ∈ C,
      ∃ a₀ : LinearIneq, QFLIAToken.atom a₀ ∈ φ.toPN ∧ (a = a₀ ∨ a = a₀.neg) := by
  induction φ generalizing pol with
  | tt => cases pol <;> simp [QFLIAFormula.dnfAux]
  | ff => cases pol <;> simp [QFLIAFormula.dnfAux]
  | atom a₀ =>
    cases pol <;>
      (intro C hC a ha
       simp only [QFLIAFormula.dnfAux, List.mem_singleton] at hC
       subst hC
       simp only [List.mem_singleton] at ha
       exact ⟨a₀, by simp [QFLIAFormula.toPN], by simp [ha]⟩)
  | not ψ ih =>
    intro C hC a ha
    obtain ⟨a₀, ha₀, heq⟩ := ih (!pol) C (by simpa [QFLIAFormula.dnfAux] using hC) a ha
    exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · intro C hC a ha
      simp only [QFLIAFormula.dnfAux, List.mem_append] at hC
      rcases hC with hC | hC
      · obtain ⟨a₀, ha₀, heq⟩ := ih₁ false C hC a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
      · obtain ⟨a₀, ha₀, heq⟩ := ih₂ false C hC a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
    · intro C hC a ha
      simp only [QFLIAFormula.dnfAux, List.mem_flatMap, List.mem_map] at hC
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hC
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨a₀, ha₀, heq⟩ := ih₁ true c₁ hc₁ a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
      · obtain ⟨a₀, ha₀, heq⟩ := ih₂ true c₂ hc₂ a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · intro C hC a ha
      simp only [QFLIAFormula.dnfAux, List.mem_flatMap, List.mem_map] at hC
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hC
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨a₀, ha₀, heq⟩ := ih₁ false c₁ hc₁ a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
      · obtain ⟨a₀, ha₀, heq⟩ := ih₂ false c₂ hc₂ a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
    · intro C hC a ha
      simp only [QFLIAFormula.dnfAux, List.mem_append] at hC
      rcases hC with hC | hC
      · obtain ⟨a₀, ha₀, heq⟩ := ih₁ true C hC a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩
      · obtain ⟨a₀, ha₀, heq⟩ := ih₂ true C hC a ha
        exact ⟨a₀, by simp [QFLIAFormula.toPN, ha₀], heq⟩

theorem QFLIAFormula.atomCount_le_enc_length (φ : QFLIAFormula) :
    φ.atomCount ≤ (encQFLIA φ).length := by
  have h1 : φ.atomCount ≤ φ.toPN.length := by
    induction φ with
    | tt => simp [QFLIAFormula.atomCount, QFLIAFormula.toPN]
    | ff => simp [QFLIAFormula.atomCount, QFLIAFormula.toPN]
    | atom _ => simp [QFLIAFormula.atomCount, QFLIAFormula.toPN]
    | not ψ ih => simp only [QFLIAFormula.atomCount, QFLIAFormula.toPN, List.length_cons]; omega
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [QFLIAFormula.atomCount, QFLIAFormula.toPN, List.length_cons, List.length_append]
      omega
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [QFLIAFormula.atomCount, QFLIAFormula.toPN, List.length_cons, List.length_append]
      omega
  have h2 : φ.toPN.length ≤ (encQFLIA φ).length := by
    have hr : φ.toPN.length = φ.toRPN.length := by simp [QFLIAFormula.toRPN]
    rw [hr]
    exact length_le_length_encList encQFLIAToken φ.toRPN
  exact h1.trans h2

private lemma abs_le_two_pow_of_encIntBin_le {z : ℤ} {L : ℕ} (h : (encIntBin z).length ≤ L) :
    |z| ≤ (2 ^ L : ℕ) := by
  rw [length_encIntBin] at h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))).le

theorem QFLIAFormula.dnfBranches_entry_bound (φ : QFLIAFormula) :
    ∀ C ∈ φ.dnfBranches, ∀ a ∈ C,
      (∀ c ∈ a.coeffs, |c| ≤ ((2 ^ (encQFLIA φ).length + 1 : ℕ) : ℤ)) ∧
      |a.rhs| ≤ ((2 ^ (encQFLIA φ).length + 1 : ℕ) : ℤ) := by
  intro C hC a ha
  obtain ⟨a₀, ha₀, heq⟩ := dnfAux_atoms_from_toPN true φ C hC a ha
  have htok_mem : QFLIAToken.atom a₀ ∈ φ.toRPN := List.mem_reverse.mpr ha₀
  have htok_len : (encQFLIAToken (.atom a₀)).length ≤ (encQFLIA φ).length :=
    length_le_encList_of_mem encQFLIAToken htok_mem
  have hineq_len : (encLinearIneq a₀).length ≤ (encQFLIA φ).length :=
    (length_le_encPair_right encUnary encLinearIneq (5, a₀)).trans htok_len
  have hcoeffs_len : ∀ c ∈ a₀.coeffs, (encIntBin c).length ≤ (encQFLIA φ).length := fun c hc =>
    (length_le_encList_of_mem encIntBin hc).trans
      ((length_le_encPair_left (encList encIntBin) encIntBin (a₀.coeffs, a₀.rhs)).trans hineq_len)
  have hrhs_len : (encIntBin a₀.rhs).length ≤ (encQFLIA φ).length :=
    (length_le_encPair_right (encList encIntBin) encIntBin (a₀.coeffs, a₀.rhs)).trans hineq_len
  rcases heq with rfl | rfl
  · refine ⟨fun c hc => (abs_le_two_pow_of_encIntBin_le (hcoeffs_len c hc)).trans (by omega),
      (abs_le_two_pow_of_encIntBin_le hrhs_len).trans (by omega)⟩
  · refine ⟨fun c hc => ?_, ?_⟩
    · simp only [LinearIneq.neg, List.mem_map] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := hc
      rw [abs_neg]
      exact (abs_le_two_pow_of_encIntBin_le (hcoeffs_len c₀ hc₀)).trans (by omega)
    · simp only [LinearIneq.neg]
      have h1 := abs_le_two_pow_of_encIntBin_le hrhs_len
      have h2 : |-a₀.rhs - 1| ≤ |-a₀.rhs| + |(-1 : ℤ)| := abs_add_le (-a₀.rhs) (-1)
      rw [abs_neg] at h2
      norm_num at h2
      push_cast at h1 ⊢
      omega

theorem QFLIAFormula.dnfBranches_length_le (φ : QFLIAFormula) :
    ∀ C ∈ φ.dnfBranches, C.length ≤ (encQFLIA φ).length := fun C hC =>
  (dnfAux_length_le true φ C hC).trans φ.atomCount_le_enc_length

/-! ### 4. Semilinear Normal Form (Lemma `lem:semnf`, `main.tex:576-581`) -/

/-- Explicit polynomial exponent `p(s) = 2 s^2 + 4 s + 2` for the semilinear normal form
generator bound `‖a_i‖₁, ‖b_{ij}‖₁ ≤ 2^{p(s)}` in Lemma `lem:semnf` (`main.tex:576-581`). -/
@[expose] noncomputable def semilinearExpPoly : Polynomial ℕ :=
  2 * Polynomial.X ^ 2 + 4 * Polynomial.X + 2

theorem semilinearExpPoly_eval (s : ℕ) :
    semilinearExpPoly.eval s = 2 * s ^ 2 + 4 * s + 2 := by
  simp [semilinearExpPoly]

private lemma semilinear_l1_bound {d r s : ℕ} (hd : d ≤ s) (hr : r ≤ s) :
    d * hilbertBasisCoordBound r d (2 ^ s + 1) ≤ 2 ^ (semilinearExpPoly.eval s) := by
  have heval : semilinearExpPoly.eval s = 2 * s ^ 2 + 4 * s + 2 := by
    simp [semilinearExpPoly]
  rw [heval]
  rcases eq_or_ne s 0 with rfl | hs0
  · have hd0 : d = 0 := Nat.le_zero.mp hd
    simp [hd0]
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have h1 : d ≤ 2 ^ s := hd.trans (Nat.lt_two_pow_self.le)
  have h2 : d + r + 1 ≤ 2 ^ (s + 2) := by
    have hpow : s < 2 ^ s := Nat.lt_two_pow_self
    have hpow2 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
    omega
  have hbase : r * (2 ^ s + 1 + 1) ≤ 2 ^ (2 * s + 2) := by
    have hr2 : r ≤ 2 ^ s := hr.trans (Nat.lt_two_pow_self.le)
    have hB : 2 ^ s + 1 + 1 ≤ 2 ^ (s + 2) := by
      have hpow2 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
      have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
      omega
    calc r * (2 ^ s + 1 + 1) ≤ 2 ^ s * 2 ^ (s + 2) := Nat.mul_le_mul hr2 hB
      _ = 2 ^ (s + (s + 2)) := (pow_add 2 s (s + 2)).symm
      _ = 2 ^ (2 * s + 2) := by congr 1; omega
  have h3 : (r * (2 ^ s + 1 + 1)) ^ r ≤ 2 ^ ((2 * s + 2) * s) := by
    calc (r * (2 ^ s + 1 + 1)) ^ r ≤ (2 ^ (2 * s + 2)) ^ r := Nat.pow_le_pow_left hbase r
      _ = 2 ^ ((2 * s + 2) * r) := (pow_mul 2 _ r).symm
      _ ≤ 2 ^ ((2 * s + 2) * s) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hr)
  calc d * hilbertBasisCoordBound r d (2 ^ s + 1)
      = d * ((d + r + 1) * (r * (2 ^ s + 1 + 1)) ^ r) := rfl
    _ ≤ 2 ^ s * (2 ^ (s + 2) * 2 ^ ((2 * s + 2) * s)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 2 ^ (s + (s + 2) + (2 * s + 2) * s) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ = 2 ^ (2 * s ^ 2 + 4 * s + 2) := by congr 1; ring

/-- **Lemma `lem:semnf`** (`main.tex:576-581`, Piskac–Wies Theorem 2.13):
Let `F` be a quantifier-free linear arithmetic formula over `ℕ^d` of total size
`s = d + (encQFLIA F).length`. Then there exist `m ∈ ℕ`, `q : Fin m → ℕ`, base vectors
`a : Fin m → Fin d → ℕ`, and period vectors `b : ∀ i : Fin m, Fin (q i) → Fin d → ℕ` with
`‖a i‖₁, ‖b i j‖₁ ≤ 2 ^ (semilinearExpPoly.eval s)` such that `F(x)` is equivalent to
`∃ i : Fin m, ∃ α : Fin (q i) → ℕ, ∀ k, x k = a i k + ∑ j, α j * b i j k`. -/
theorem semilinear_normal_form (d : ℕ) (F : QFLIAFormula) :
    ∃ (m : ℕ) (q : Fin m → ℕ)
      (a : Fin m → Fin d → ℕ)
      (b : ∀ i : Fin m, Fin (q i) → Fin d → ℕ),
      (∀ i, ∑ k : Fin d, a i k ≤ 2 ^ (semilinearExpPoly.eval (d + (encQFLIA F).length))) ∧
      (∀ i j, ∑ k : Fin d, b i j k ≤ 2 ^ (semilinearExpPoly.eval (d + (encQFLIA F).length))) ∧
      ∀ x : Fin d → ℕ, F.Holds x ↔
        ∃ (i : Fin m) (α : Fin (q i) → ℕ),
          ∀ k : Fin d, x k = a i k + ∑ j : Fin (q i), α j * b i j k := by
  classical
  set L := (encQFLIA F).length
  set s := d + L
  -- For each DNF branch `C ∈ F.dnfBranches`, extract its finite sets of bases and periods.
  have hbranch : ∀ C ∈ F.dnfBranches,
      ∃ (bases periods : Finset (Fin d → ℕ)),
        (∀ v ∈ bases, ∑ k : Fin d, v k ≤ 2 ^ (semilinearExpPoly.eval s)) ∧
        (∀ p ∈ periods, ∑ k : Fin d, p k ≤ 2 ^ (semilinearExpPoly.eval s)) ∧
        ∀ x : Fin d → ℕ, (∀ ineq ∈ C, ineq.Holds x) ↔
          ∃ v ∈ bases, ∃ α : (Fin d → ℕ) → ℕ,
            ∀ k : Fin d, x k = v k + ∑ p ∈ periods, α p * p k := by
    intro C hC
    let r := C.length
    let A : Matrix (Fin r) (Fin d) ℤ := fun i j => (C[i.1]).coeffs.getD j.1 0
    let rhsVec : Fin r → ℤ := fun i => (C[i.1]).rhs
    have hA_bd : ∀ i j, |A i j| ≤ ((2 ^ s + 1 : ℕ) : ℤ) := by
      intro i j
      have hmem := List.getElem_mem i.2
      have hbd := (F.dnfBranches_entry_bound C hC C[i.1] hmem).1
      simp only [A]
      by_cases hj : j.1 < (C[i.1]).coeffs.length
      · rw [List.getD_eq_getElem _ _ hj]
        have h1 : |(C[i.1]).coeffs[j.1]| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := hbd _ (List.getElem_mem hj)
        have hpow : ((2 ^ L : ℕ) : ℤ) ≤ ((2 ^ s : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_add_left L d)
        push_cast at h1 hpow ⊢; omega
      · rw [List.getD_eq_default _ _ (by omega), abs_zero]; positivity
    have hb_bd : ∀ i, |rhsVec i| ≤ ((2 ^ s + 1 : ℕ) : ℤ) := by
      intro i
      have hmem := List.getElem_mem i.2
      have hbd : |(C[i.1]).rhs| ≤ ((2 ^ L + 1 : ℕ) : ℤ) :=
        (F.dnfBranches_entry_bound C hC C[i.1] hmem).2
      have hpow : ((2 ^ L : ℕ) : ℤ) ≤ ((2 ^ s : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_add_left L d)
      simp only [rhsVec]
      push_cast at hbd hpow ⊢; omega
    obtain ⟨bases, periods, hbases, hperiods, heq⟩ :=
      polyhedron_semilinear_decomp A rhsVec hA_bd hb_bd
    have hr_le : r ≤ s := (F.dnfBranches_length_le C hC).trans (Nat.le_add_left L d)
    have hcoord_to_l1 : ∀ v : Fin d → ℕ, (∀ k, v k ≤ hilbertBasisCoordBound r d (2 ^ s + 1)) →
        ∑ k : Fin d, v k ≤ 2 ^ (semilinearExpPoly.eval s) := fun v hv => by
      calc ∑ k : Fin d, v k ≤ ∑ _k : Fin d, hilbertBasisCoordBound r d (2 ^ s + 1) :=
            Finset.sum_le_sum fun k _ => hv k
        _ = d * hilbertBasisCoordBound r d (2 ^ s + 1) := by simp
        _ ≤ 2 ^ (semilinearExpPoly.eval s) := semilinear_l1_bound (Nat.le_add_right d L) hr_le
    refine ⟨bases, periods,
      fun v hv => hcoord_to_l1 v (hbases v hv).2,
      fun p hp => hcoord_to_l1 p (hperiods p hp).2, fun x => ?_⟩
    rw [← heq x]
    constructor
    · intro h i
      exact h C[i.1] (List.getElem_mem i.2)
    · intro h ineq hineq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hineq
      exact h ⟨i, hi⟩
  -- Collect all `(base, periods.toList)` pairs across all DNF branches.
  let branchPairs (C : List LinearIneq) : List ((Fin d → ℕ) × List (Fin d → ℕ)) :=
    if hC : C ∈ F.dnfBranches then
      let bases := (hbranch C hC).choose
      let periods := (hbranch C hC).choose_spec.choose
      bases.toList.map fun v => (v, periods.toList)
    else []
  let rep : List ((Fin d → ℕ) × List (Fin d → ℕ)) := F.dnfBranches.flatMap branchPairs
  refine ⟨rep.length, fun i => (rep[i.1]).2.length, fun i => (rep[i.1]).1,
    fun i j => (rep[i.1]).2[j.1], ?_, ?_, ?_⟩
  · intro i
    have hmem : rep[i.1] ∈ rep := List.getElem_mem i.2
    simp only [rep, List.mem_flatMap] at hmem
    obtain ⟨C, hC, hp⟩ := hmem
    simp only [branchPairs, hC, ↓reduceDIte, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨v, hv, hveq⟩ := hp
    have hv_bd := (hbranch C hC).choose_spec.choose_spec.1 v hv
    have h1 : (rep[i.1]).1 = v := congrArg Prod.fst hveq.symm
    dsimp only
    rw [h1]
    exact hv_bd
  · intro i j
    have hmem : rep[i.1] ∈ rep := List.getElem_mem i.2
    simp only [rep, List.mem_flatMap] at hmem
    obtain ⟨C, hC, hp⟩ := hmem
    simp only [branchPairs, hC, ↓reduceDIte, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨v, _, hveq⟩ := hp
    have h2 : (rep[i.1]).2 = (hbranch C hC).choose_spec.choose.toList := congrArg Prod.snd hveq.symm
    have hp_mem : (rep[i.1]).2[j.1] ∈ (hbranch C hC).choose_spec.choose.toList := by
      rw [← h2]; exact List.getElem_mem j.2
    rw [Finset.mem_toList] at hp_mem
    exact (hbranch C hC).choose_spec.choose_spec.2.1 _ hp_mem
  · intro x
    rw [F.holds_iff_exists_dnfBranch x]
    constructor
    · rintro ⟨C, hC, hCx⟩
      obtain ⟨v, hv, α, hx⟩ := (hbranch C hC).choose_spec.choose_spec.2.2 x |>.mp hCx
      let bases := (hbranch C hC).choose
      let periods := (hbranch C hC).choose_spec.choose
      have hpair_mem : (v, periods.toList) ∈ rep := by
        simp only [rep, List.mem_flatMap]
        exact ⟨C, hC, by simp only [branchPairs, hC, ↓reduceDIte, List.mem_map,
          Finset.mem_toList]; exact ⟨v, hv, rfl⟩⟩
      obtain ⟨idx, hidx, hrep_eq⟩ := List.getElem_of_mem hpair_mem
      refine ⟨⟨idx, hidx⟩, fun j => α ((rep[idx]).2[j.1]), fun k => ?_⟩
      rw [hx k]
      dsimp only
      congr 1
      · exact congrFun (congrArg Prod.fst hrep_eq).symm k
      · -- Match the sum over `periods` with the sum over `Fin (rep[idx]).2.length`.
        have h2 : (rep[idx]).2 = periods.toList := congrArg Prod.snd hrep_eq
        have hnodup : (rep[idx]).2.Nodup := by rw [h2]; exact periods.nodup_toList
        have htoFinset : (rep[idx]).2.toFinset = periods := by ext p; simp [h2]
        have hlist_sum_fin : ∀ (l : List (Fin d → ℕ)) (g : (Fin d → ℕ) → ℕ),
            (l.map g).sum = ∑ j : Fin l.length, g l[j.1] := by
          intro l g
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
              Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
        calc ∑ p ∈ periods, α p * p k
            = ∑ p ∈ (rep[idx]).2.toFinset, α p * p k := by rw [htoFinset]
          _ = ((rep[idx]).2.map fun p => α p * p k).sum := by
              rw [List.sum_toFinset _ hnodup]
          _ = ∑ j : Fin (rep[idx]).2.length, α ((rep[idx]).2[j.1]) * (rep[idx]).2[j.1] k :=
              hlist_sum_fin (rep[idx]).2 (fun p => α p * p k)
    · rintro ⟨i, α, hx⟩
      have hmem : rep[i.1] ∈ rep := List.getElem_mem i.2
      simp only [rep, List.mem_flatMap] at hmem
      obtain ⟨C, hC, hp⟩ := hmem
      simp only [branchPairs, hC, ↓reduceDIte, List.mem_map, Finset.mem_toList] at hp
      obtain ⟨v, hv, hveq⟩ := hp
      refine ⟨C, hC, ((hbranch C hC).choose_spec.choose_spec.2.2 x).mpr ?_⟩
      let periods := (hbranch C hC).choose_spec.choose
      let Lper := (rep[i.1]).2
      let fper : Fin Lper.length → (Fin d → ℕ) := fun j => Lper[j.1]
      refine ⟨v, hv, fun p => ∑ j ∈ Finset.univ.filter (fun j : Fin Lper.length =>
          fper j = p), α j, fun k => ?_⟩
      rw [hx k]
      dsimp only
      have h1 : (rep[i.1]).1 = v := congrArg Prod.fst hveq.symm
      have h2 : Lper = periods.toList := congrArg Prod.snd hveq.symm
      rw [h1]
      congr 1
      have hmaps : ∀ j : Fin Lper.length, j ∈ Finset.univ → fper j ∈ periods := fun j _ => by
        have hm : fper j ∈ periods.toList := by rw [← h2]; exact List.getElem_mem j.2
        exact Finset.mem_toList.mp hm
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin Lper.length)))
        (t := periods) (g := fper) hmaps (fun j => α j * fper j k)
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]

/-! ### 5. Sum-power `A^x`, Kleene star `A*`, Lemma `lem:starelim` & Lemma `lem:polsum` -/

/-- Exact `x`-fold sum power `A^x = { u | ∃ y_1, …, y_x ∈ A, u = ∑ y_i }` (`main.tex:247`). -/
@[expose] def sumPow {d : ℕ} (A : Set (Fin d → ℕ)) (x : ℕ) : Set (Fin d → ℕ) :=
  {u | ∃ f : Fin x → (Fin d → ℕ), (∀ r, f r ∈ A) ∧ ∀ k, u k = ∑ r : Fin x, f r k}

/-- Kleene star `A* = ⋃_{x ≥ 0} A^x` (`main.tex:229`). -/
@[expose] def sumStar {d : ℕ} (A : Set (Fin d → ℕ)) : Set (Fin d → ℕ) :=
  {u | ∃ x : ℕ, u ∈ sumPow A x}

/-- **Lemma `lem:starelim`** (`main.tex:585-591`, Lugiez–Dal Zilio Prop. 2, Piskac–Wies Thm. 2.14):
Given a semilinear normal form `a_i, b_{ij}` for `S ⊆ ℕ^d`, `u ∈ S^x` holds iff there exist
`μ_i, λ_{ij} ∈ ℕ` with `u = ∑_i (μ_i a_i + ∑_j λ_{ij} b_{ij})`,
`μ_i = 0 → ∑_j λ_{ij} = 0`, and `x = ∑_i μ_i`. -/
theorem star_elim_pow {d m : ℕ} {q : Fin m → ℕ}
    {a : Fin m → Fin d → ℕ} {b : ∀ i : Fin m, Fin (q i) → Fin d → ℕ}
    {S : Set (Fin d → ℕ)}
    (hS : ∀ y : Fin d → ℕ, y ∈ S ↔
      ∃ (i : Fin m) (α : Fin (q i) → ℕ),
        ∀ k : Fin d, y k = a i k + ∑ j : Fin (q i), α j * b i j k)
    (u : Fin d → ℕ) (x : ℕ) :
    u ∈ sumPow S x ↔
      ∃ (μ : Fin m → ℕ) (lam : ∀ i : Fin m, Fin (q i) → ℕ),
        (∀ k : Fin d,
          u k = ∑ i : Fin m, (μ i * a i k + ∑ j : Fin (q i), lam i j * b i j k)) ∧
        (∀ i : Fin m, μ i = 0 → ∑ j : Fin (q i), lam i j = 0) ∧
        x = ∑ i : Fin m, μ i := by
  classical
  constructor
  · rintro ⟨f, hfS, hfu⟩
    have hchoose : ∀ r : Fin x, ∃ (i : Fin m) (α : Fin (q i) → ℕ),
        ∀ k, f r k = a i k + ∑ j : Fin (q i), α j * b i j k :=
      fun r => (hS (f r)).mp (hfS r)
    let idx : Fin x → Fin m := fun r => (hchoose r).choose
    let alpha : ∀ r : Fin x, Fin (q (idx r)) → ℕ := fun r => (hchoose r).choose_spec.choose
    have hf_eq : ∀ r k, f r k = a (idx r) k + ∑ j : Fin (q (idx r)), alpha r j * b (idx r) j k :=
      fun r => (hchoose r).choose_spec.choose_spec
    let μ : Fin m → ℕ := fun i => (Finset.univ.filter fun r : Fin x => idx r = i).card
    let lam : ∀ i : Fin m, Fin (q i) → ℕ := fun i j =>
      ∑ r ∈ Finset.univ.filter (fun r : Fin x => idx r = i),
        if h : idx r = i then alpha r (h ▸ j) else 0
    refine ⟨μ, lam, ?_, ?_, ?_⟩
    · intro k
      rw [hfu k]
      rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := (Finset.univ : Finset (Fin m)))
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro i _
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin x => idx r = i),
          f r k = a i k + ∑ j : Fin (q i),
            (if h : idx r = i then alpha r (h ▸ j) else 0) * b i j k := by
        intro r hr
        have hri : idx r = i := (Finset.mem_filter.mp hr).2
        rw [hf_eq r k]
        subst hri
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    · intro i hi0
      have hemp : Finset.univ.filter (fun r : Fin x => idx r = i) = ∅ :=
        Finset.card_eq_zero.mp hi0
      simp [lam, hemp]
    · have hcard := Finset.card_eq_sum_card_fiberwise (f := idx) (s :=
      (Finset.univ : Finset (Fin x)))
        (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_univ _)
      simpa [μ] using hcard
  · rintro ⟨μ, lam, hu, hzero, hx⟩
    -- Build an explicit list of `∑ i, μ i` elements of `S`: for each `i` with `μ i > 0`,
    -- include one element `a i + ∑ j, lam i j * b i j` and `μ i - 1` copies of `a i`.
    let elemList (i : Fin m) : List (Fin d → ℕ) :=
      match μ i with
      | 0 => []
      | c + 1 =>
          (fun k => a i k + ∑ j : Fin (q i), lam i j * b i j k) :: List.replicate c (a i)
    have helem_len : ∀ i : Fin m, (elemList i).length = μ i := fun i => by
      cases h : μ i <;> simp [elemList, h]
    have helem_mem : ∀ (i : Fin m) (y : Fin d → ℕ), y ∈ elemList i → y ∈ S := by
      intro i y hy
      cases h : μ i with
      | zero => simp [elemList, h] at hy
      | succ c =>
        simp only [elemList, h, List.mem_cons, List.mem_replicate] at hy
        rcases hy with rfl | ⟨_, rfl⟩
        · exact (hS _).mpr ⟨i, lam i, fun _ => rfl⟩
        · exact (hS _).mpr ⟨i, 0, fun _ => by simp⟩
    have helem_sum : ∀ (i : Fin m) (k : Fin d),
        ((elemList i).map fun y => y k).sum =
          μ i * a i k + ∑ j : Fin (q i), lam i j * b i j k := by
      intro i k
      cases h : μ i with
      | zero =>
        have hlam0 : ∀ j : Fin (q i), lam i j = 0 := by
          have hs := hzero i h
          intro j
          exact (Finset.sum_eq_zero_iff.mp hs) j (Finset.mem_univ j)
        simp [elemList, h, hlam0]
      | succ c =>
        simp only [elemList, h, List.map_cons, List.sum_cons, List.map_replicate,
          List.sum_replicate, smul_eq_mul]
        ring
    let allElems : List (Fin d → ℕ) := (List.finRange m).flatMap elemList
    have hall_len : allElems.length = x := by
      rw [hx, List.length_flatMap, ← Fin.sum_univ_def]
      simp [helem_len]
    refine ⟨fun r => allElems[r.1]'(by omega), fun r => ?_, fun k => ?_⟩
    · have hm : allElems[r.1]'(by omega) ∈ allElems := List.getElem_mem (by omega)
      simp only [allElems, List.mem_flatMap, List.mem_finRange, true_and] at hm
      obtain ⟨i, hi⟩ := hm
      exact helem_mem i _ hi
    · rw [hu k]
      have hlist_sum_fin : ∀ (l : List (Fin d → ℕ)) (g : (Fin d → ℕ) → ℕ),
          (l.map g).sum = ∑ j : Fin l.length, g l[j.1] := by
        intro l g
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
            Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
      have h1 : ∑ r : Fin x, (allElems[r.1]'(by omega)) k = (allElems.map fun y => y k).sum := by
        subst hall_len
        exact (hlist_sum_fin allElems (fun y => y k)).symm
      rw [h1]
      have hflat : ∀ (l : List (Fin m)) (g : Fin m → List ℕ),
          (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
        intro l g
        induction l with
        | nil => simp
        | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]
      have h2 : (allElems.map fun y => y k).sum =
          ∑ i : Fin m, ((elemList i).map fun y => y k).sum := by
        simp only [allElems, List.map_flatMap, Fin.sum_univ_def]
        exact hflat (List.finRange m) (fun a => (elemList a).map fun y => y k)
      rw [h2]
      exact Finset.sum_congr rfl fun i _ => (helem_sum i k).symm

/-- Explicit polynomial generator count bound `q(s) = 2 (s + 1) (2 s^2 + 5 s + 7)` for
Lemma `lem:polsum` (`main.tex:595-601`). -/
@[expose] noncomputable def polyGenBound : Polynomial ℕ :=
  2 * (Polynomial.X + 1) * (2 * Polynomial.X ^ 2 + 5 * Polynomial.X + 7)

theorem polyGenBound_eval (s : ℕ) :
    polyGenBound.eval s = 2 * (s + 1) * (2 * s ^ 2 + 5 * s + 7) := by
  simp [polyGenBound]

private lemma caratheodoryBound_le_polyGenBound {d s : ℕ} (hd : d ≤ s) :
    caratheodoryBound (d + 1) (2 ^ (semilinearExpPoly.eval s)) ≤ polyGenBound.eval s := by
  set E := semilinearExpPoly.eval s
  have hE : E = 2 * s ^ 2 + 4 * s + 2 := semilinearExpPoly_eval s
  have hlt : 4 * (d + 1) * (2 ^ E + 1) < 2 ^ (E + s + 5) := by
    have h1 : 4 * (d + 1) ≤ 2 ^ (s + 3) := by
      have hpow : s < 2 ^ s := Nat.lt_two_pow_self
      have h8 : 2 ^ (s + 3) = 8 * 2 ^ s := by rw [pow_add]; ring
      omega
    have h2 : 2 ^ E + 1 < 2 ^ (E + 2) := by
      have h4 : 2 ^ (E + 2) = 4 * 2 ^ E := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
      omega
    calc 4 * (d + 1) * (2 ^ E + 1) < 2 ^ (s + 3) * 2 ^ (E + 2) :=
          Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)
      _ = 2 ^ ((s + 3) + (E + 2)) := (pow_add 2 _ _).symm
      _ = 2 ^ (E + s + 5) := by congr 1; omega
  have hsize : (4 * (d + 1) * (2 ^ E + 1)).size ≤ E + s + 5 := Nat.size_le.mpr hlt
  rw [polyGenBound_eval, caratheodoryBound_eq]
  have hE2 : E + s + 5 = 2 * s ^ 2 + 5 * s + 7 := by omega
  rw [hE2] at hsize
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hd 1)) hsize

private lemma caratheodoryBound_d_le_polyGenBound {d s : ℕ} (hd : d ≤ s) :
    caratheodoryBound d (2 ^ (semilinearExpPoly.eval s)) ≤ polyGenBound.eval s := by
  refine le_trans ?_ (caratheodoryBound_le_polyGenBound hd)
  rw [caratheodoryBound_eq, caratheodoryBound_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_succ d))
    (Nat.size_le_size (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ d))))

/-- **Lemma `lem:polsum` (Polynomially many generators for sums)** (`main.tex:595-601`,
Piskac–Wies Theorem 2.20):
Given a quantifier-free LIA formula `F` over `ℕ^d` of size `s = d + (encQFLIA F).length` with
semilinear normal form `(a_i, b_{ij})` satisfying `‖a_i‖₁, ‖b_{ij}‖₁ ≤ 2^{p(s)}`, membership
`u ∈ {y | F(y)}^x` holds if and only if there exist subsets `I₀, I₁ ⊆ Fin m` and
`J ⊆ Σ i : Fin m, Fin (q i)` with `|I₀| ≤ |J| ≤ polyGenBound.eval s`,
`|I₁| ≤ polyGenBound.eval s`, `∀ p ∈ J, p.1 ∈ I₀`, and `λ, μ : … → ℕ` such that
`u = ∑_{i ∈ I₀} (a_i + ∑_{(i,j) ∈ J} λ_{ij} b_{ij}) + ∑_{i ∈ I₁} μ_i a_i` and
`x = |I₀| + ∑_{i ∈ I₁} μ_i`. -/
theorem poly_generators_for_sums {d m : ℕ} (F : QFLIAFormula)
    {q : Fin m → ℕ}
    {a : Fin m → Fin d → ℕ} {b : ∀ i : Fin m, Fin (q i) → Fin d → ℕ}
    (ha_bd : ∀ i, ∑ k : Fin d, a i k ≤ 2 ^ (semilinearExpPoly.eval (d + (encQFLIA F).length)))
    (hb_bd : ∀ i j, ∑ k : Fin d, b i j k ≤ 2 ^ (semilinearExpPoly.eval (d + (encQFLIA F).length)))
    (hNF : ∀ y : Fin d → ℕ, F.Holds y ↔
      ∃ (i : Fin m) (α : Fin (q i) → ℕ),
        ∀ k : Fin d, y k = a i k + ∑ j : Fin (q i), α j * b i j k)
    (u : Fin d → ℕ) (x : ℕ) :
    u ∈ sumPow {y | F.Holds y} x ↔
      ∃ (I₀ I₁ : Finset (Fin m)) (J : Finset (Σ i : Fin m, Fin (q i)))
        (lam : (Σ i : Fin m, Fin (q i)) → ℕ) (μ : Fin m → ℕ),
        I₀.card ≤ J.card ∧
        J.card ≤ polyGenBound.eval (d + (encQFLIA F).length) ∧
        I₁.card ≤ polyGenBound.eval (d + (encQFLIA F).length) ∧
        (∀ p ∈ J, p.1 ∈ I₀) ∧
        (∀ k : Fin d,
          u k = (∑ i ∈ I₀, (a i k +
            ∑ p ∈ J.filter (fun p => p.1 = i), lam p * b p.1 p.2 k)) +
            ∑ i ∈ I₁, μ i * a i k) ∧
        x = I₀.card + ∑ i ∈ I₁, μ i := by
  classical
  set s := d + (encQFLIA F).length
  set M := 2 ^ (semilinearExpPoly.eval s)
  rw [star_elim_pow hNF u x]
  constructor
  · rintro ⟨μ₀, lam₀, hu, hzero, hx⟩
    -- Active period index set `S₀ = {i | μ₀ i > 0}` and all pairs `P₀ = {(i, j) | i ∈ S₀}`.
    let S₀ : Finset (Fin m) := Finset.univ.filter fun i => 0 < μ₀ i
    let P₀ : Finset (Σ i : Fin m, Fin (q i)) := Finset.univ.filter fun p => p.1 ∈ S₀
    have hlam₀_zero : ∀ (i : Fin m) (j : Fin (q i)), i ∉ S₀ → lam₀ i j = 0 := by
      intro i j hi
      have hμ0 : μ₀ i = 0 := by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
      exact (Finset.sum_eq_zero_iff.mp (hzero i hμ0)) j (Finset.mem_univ j)
    -- Apply Eisenbrand–Shmonin integer Carathéodory to the period sum `∑_{p ∈ P₀} lam₀ p * b p`.
    have hb_coord : ∀ p ∈ P₀, ∀ k : Fin d, b p.1 p.2 k ≤ M := fun p _ k =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (hb_bd p.1 p.2)
    obtain ⟨J, lam, hJ_sub, hJ_card, hJ_sum⟩ :=
      integer_caratheodory P₀ (fun p => b p.1 p.2) hb_coord (fun p => lam₀ p.1 p.2)
    let I₀ : Finset (Fin m) := J.image Sigma.fst
    have hI₀_le_J : I₀.card ≤ J.card := Finset.card_image_le
    have hI₀_sub_S₀ : I₀ ⊆ S₀ := by
      intro i hi
      obtain ⟨p, hpJ, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp (hJ_sub hpJ)).2
    have hJ_in_I₀ : ∀ p ∈ J, p.1 ∈ I₀ := fun p hp => Finset.mem_image_of_mem Sigma.fst hp
    -- Remaining base multiplicities `μ_rem i = μ₀ i - (if i ∈ I₀ then 1 else 0)`.
    let μ_rem : Fin m → ℕ := fun i => if i ∈ I₀ then μ₀ i - 1 else μ₀ i
    have hμ_split : ∀ i : Fin m, μ₀ i = (if i ∈ I₀ then 1 else 0) + μ_rem i := by
      intro i
      by_cases hi : i ∈ I₀
      · have hiS : 0 < μ₀ i := (Finset.mem_filter.mp (hI₀_sub_S₀ hi)).2
        simp only [μ_rem, hi, ↓reduceIte]; omega
      · simp [μ_rem, hi]
    -- Apply Eisenbrand–Shmonin integer Carathéodory in dimension `d + 1` to `(a i, 1)`.
    let gBase : Fin m → Fin (d + 1) → ℕ := fun i k =>
      if hk : k.1 < d then a i ⟨k.1, hk⟩ else 1
    have hgBase_bd : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ k : Fin (d + 1), gBase i k ≤ M := by
      intro i _ k
      simp only [gBase]
      split_ifs with hk
      · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨k.1, hk⟩ : Fin d))).trans (ha_bd i)
      · exact Nat.one_le_pow _ 2 (by omega)
    obtain ⟨I₁, μ, _, hI₁_card, hI₁_sum⟩ :=
      integer_caratheodory (Finset.univ : Finset (Fin m)) gBase hgBase_bd μ_rem
    refine ⟨I₀, I₁, J, lam, μ, hI₀_le_J,
      hJ_card.trans (caratheodoryBound_d_le_polyGenBound (Nat.le_add_right d _)),
      hI₁_card.trans (caratheodoryBound_le_polyGenBound (Nat.le_add_right d _)),
      hJ_in_I₀, ?_, ?_⟩
    · intro k
      rw [hu k, Finset.sum_add_distrib]
      have hbase_sum : ∑ i : Fin m, μ₀ i * a i k =
          (∑ i ∈ I₀, a i k) + ∑ i ∈ I₁, μ i * a i k := by
        have h1 : ∑ i : Fin m, μ₀ i * a i k =
            (∑ i : Fin m, (if i ∈ I₀ then 1 else 0) * a i k) +
              ∑ i : Fin m, μ_rem i * a i k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [← add_mul, ← hμ_split i]
        rw [h1]
        congr 1
        · simp
        · have hcoord := hI₁_sum ⟨k.1, Nat.lt_succ_of_lt k.2⟩
          simpa [gBase, k.2] using hcoord.symm
      have hper_sum : ∑ i : Fin m, ∑ j : Fin (q i), lam₀ i j * b i j k =
          ∑ i ∈ I₀, ∑ p ∈ J.filter (fun p => p.1 = i), lam p * b p.1 p.2 k := by
        have hP₀_eq : ∑ i : Fin m, ∑ j : Fin (q i), lam₀ i j * b i j k =
            ∑ p ∈ P₀, lam₀ p.1 p.2 * b p.1 p.2 k := by
          rw [← Fintype.sum_sigma (fun p : Σ i : Fin m, Fin (q i) => lam₀ p.1 p.2 * b p.1 p.2 k)]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro p _ hp
          have hnot : p.1 ∉ S₀ := by simpa [P₀] using hp
          simp [hlam₀_zero p.1 p.2 hnot]
        rw [hP₀_eq, ← hJ_sum k]
        exact (Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) hJ_in_I₀ _).symm
      rw [hbase_sum, hper_sum, Finset.sum_add_distrib]
      ring
    · rw [hx]
      have h1 : ∑ i : Fin m, μ₀ i =
          (∑ i : Fin m, (if i ∈ I₀ then 1 else 0)) + ∑ i : Fin m, μ_rem i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hμ_split i
      rw [h1]
      congr 1
      · simp
      · have hlast := hI₁_sum ⟨d, Nat.lt_succ_self d⟩
        simpa [gBase] using hlast.symm
  · rintro ⟨I₀, I₁, J, lam, μ, _, _, _, hJ_in_I₀, hu, hx⟩
    let μ' : Fin m → ℕ := fun i => (if i ∈ I₀ then 1 else 0) + (if i ∈ I₁ then μ i else 0)
    let lam' : ∀ i : Fin m, Fin (q i) → ℕ := fun i j =>
      if ⟨i, j⟩ ∈ J then lam ⟨i, j⟩ else 0
    refine ⟨μ', lam', ?_, ?_, ?_⟩
    · intro k
      rw [hu k, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin m, μ' i * a i k = (∑ i ∈ I₀, a i k) + ∑ i ∈ I₁, μ i * a i k := by
        simp only [μ', add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : ∑ i : Fin m, ∑ j : Fin (q i), lam' i j * b i j k =
          ∑ i ∈ I₀, ∑ p ∈ J.filter (fun p => p.1 = i), lam p * b p.1 p.2 k := by
        have hfib := (Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) hJ_in_I₀
          (fun p => lam p * b p.1 p.2 k)).symm
        rw [← hfib]
        rw [← Fintype.sum_sigma (fun p : Σ i : Fin m, Fin (q i) => lam' p.1 p.2 * b p.1 p.2 k)]
        have hsub : ∑ p ∈ (Finset.univ : Finset (Σ i : Fin m, Fin (q i))),
            lam' p.1 p.2 * b p.1 p.2 k = ∑ p ∈ J, lam p * b p.1 p.2 k := by
          symm
          calc ∑ p ∈ J, lam p * b p.1 p.2 k
              = ∑ p ∈ J, lam' p.1 p.2 * b p.1 p.2 k :=
                Finset.sum_congr rfl fun p hp => by simp [lam', hp]
            _ = ∑ p ∈ (Finset.univ : Finset (Σ i : Fin m, Fin (q i))),
                lam' p.1 p.2 * b p.1 p.2 k := by
                apply Finset.sum_subset (Finset.subset_univ J)
                intro p _ hp
                simp [lam', hp]
        simpa using hsub
      rw [Finset.sum_add_distrib, h1, h2]
      ring
    · intro i hi0
      have hiI₀ : i ∉ I₀ := fun h => by simp [μ', h] at hi0
      apply Finset.sum_eq_zero
      intro j _
      have hnotJ : (⟨i, j⟩ : Σ i : Fin m, Fin (q i)) ∉ J := fun hJ => hiI₀ (hJ_in_I₀ _ hJ)
      simp [lam', hnotJ]
    · rw [hx]
      simp [μ', Finset.sum_add_distrib]

end

end Papers.arxiv_2311_06582
