module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan,
   "Minimal Posets with Prescribed Maximal Chain Cardinalities",
   arXiv:2305.17541 (v1), https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 Todd Bichoupan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Polynomial.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import PaperLib.Computability.Complexity.Partition
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat

/-!
# Polynomial-Time Witness Verifier for the Minimal Poset Cardinality Problem

This module defines the compressed poset + sparse polynomial matrix witness representation
(`ValidationWitness`, `encValidationWitness`), its total polynomial-time decoder
(`decoderValidationWitness`), the witness verification function `verifyValidation`, the proof that
`verifyValidation` runs in deterministic polynomial time (`computableInPolyTime_verifyValidation`),
and the exact Boolean-to-`Prop` characterization `verifyValidation_eq_true_iff`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_17541

open Turing.MultiTapeTM
open scoped Polynomial

/-! ### 1. Witness Representation, Decoder, and Verifier -/

/-- Witness data for compressed poset validation:
`(k, adjBits, spine, weights, polyTable)`, where `k` is the vertex count of `P'`, `adjBits` is
the `k × k` Boolean matrix of `≤_{P'}`, `spine` is the strictly increasing list of spine vertex
indices `[m₀, ..., m_r]`, `weights` is `[w₀, ..., w_{r-1}]`, and `polyTable` is the flat `k × k`
table of sparse polynomials `(L₀ u v)` stored as lists of `(degree, coeff)` pairs. -/
@[nolint defsWithUnderscore]
abbrev ValidationWitness : Type :=
  ℕ × List Bool × List ℕ × List ℕ × List (List (ℕ × ℕ))

/-- Canonical injective binary encoding of `ValidationWitness`:
`k`, `spine` indices, and polynomial coefficients are unary (`≤ 3 * n`), while `weights` and
polynomial degrees are binary (`≤ m`). -/
@[nolint defsWithUnderscore, expose] def encValidationWitness : ValidationWitness ↪ List Bool :=
  encPair encUnary
    (encPair encBits
      (encPair (encList encUnary)
        (encPair (encList encNat)
          (encList (encList (encPair encNat encUnary))))))

/-- Total polynomial-time decoder for `encValidationWitness`. -/
@[nolint defsWithUnderscore]
def decoderValidationWitness : Decoder encValidationWitness :=
  Decoder.pair Decoder.unary
    (Decoder.pair Decoder.bits
      (Decoder.pair (Decoder.list Decoder.unary)
        (Decoder.pair (Decoder.list Decoder.nat)
          (Decoder.list (Decoder.list (Decoder.pair Decoder.nat Decoder.unary))))))

/-- Exact bit-length decomposition of `encValidationWitness`. -/
theorem length_encValidationWitness (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ)
    (polyTable : List (List (ℕ × ℕ))) :
    (encValidationWitness (k, adjBits, spine, weights, polyTable)).length =
      2 * k + 1 + (2 * adjBits.length + 1 + (2 * (encList encUnary spine).length + 1 +
        (2 * (encList encNat weights).length + 1 +
          (encList (encList (encPair encNat encUnary)) polyTable).length))) := by
  simp [encValidationWitness]

private def maxNatPair (a b : ℕ) : ℕ := if decide (a ≤ b) then b else a

private def maxNatList (as : List ℕ) : ℕ := as.foldl maxNatPair 0

private def sumNatList (ws : List ℕ) : ℕ := ws.foldl (· + ·) 0

private def sumUnaryList (cs : List ℕ) : ℕ := cs.foldl (· + ·) 0

private def boolOne (b : Bool) : ℕ := if b then 1 else 0

private def leRel (k : ℕ) (adjBits : List Bool) (u v : ℕ) : Bool :=
  adjBits.getD (u * k + v) false

private def ltRel (k : ℕ) (adjBits : List Bool) (u v : ℕ) : Bool :=
  leRel k adjBits u v && !(u == v)

private def covRel (k : ℕ) (adjBits : List Bool) (u v : ℕ) : Bool :=
  ltRel k adjBits u v &&
    !((List.range k).any fun z ↦ ltRel k adjBits u z && ltRel k adjBits z v)

private def isMinVert (k : ℕ) (adjBits : List Bool) (u : ℕ) : Bool :=
  !((List.range k).any fun z ↦ ltRel k adjBits z u)

private def isMaxVert (k : ℕ) (adjBits : List Bool) (u : ℕ) : Bool :=
  !((List.range k).any fun z ↦ ltRel k adjBits u z)

private def findSpineStep (spine : List ℕ) (u v : ℕ) : Option ℕ :=
  (List.range (spine.length - 1)).find? fun i ↦
    (spine.getD i 0 == u) && (spine.getD (i + 1) 0 == v)

private def hasEdgeWit (k : ℕ) (adjBits : List Bool) (spine : List ℕ) (u v : ℕ) : Bool :=
  (findSpineStep spine u v).isSome || covRel k adjBits u v

private def edgeWeightWit (spine weights : List ℕ) (u v : ℕ) : ℕ :=
  (findSpineStep spine u v).elim 1 fun i ↦ weights.getD i 0

private def sparsePolyCoeff (p : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  sumUnaryList ((p.filter fun dc ↦ decide (dc.1 = d)).map Prod.snd)

private def rhsEntryCoeff (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ)
    (polyTable : List (List (ℕ × ℕ))) (u v d : ℕ) : ℕ :=
  boolOne (u == v && decide (d = 0)) +
    sumUnaryList ((List.range k).map fun w ↦
      if hasEdgeWit k adjBits spine u w then
        let ew := edgeWeightWit spine weights u w
        let q := polyTable.getD (w * k + v) []
        sumUnaryList ((q.filter fun dc ↦ decide (dc.1 + ew = d)).map Prod.snd)
      else 0)

private def totalMinMaxCoeff (k : ℕ) (adjBits : List Bool)
    (polyTable : List (List (ℕ × ℕ))) (a : ℕ) : ℕ :=
  sumUnaryList ((List.range k).map fun u ↦
    if isMinVert k adjBits u then
      sumUnaryList ((List.range k).map fun v ↦
        if isMaxVert k adjBits v then
          let p := polyTable.getD (u * k + v) []
          sumUnaryList ((p.filter fun dc ↦ decide (dc.1 + 1 = a)).map Prod.snd)
        else 0)
    else 0)

private def checkPosetAxioms (k : ℕ) (adjBits : List Bool) : Bool :=
  (List.range k).all (fun u ↦ leRel k adjBits u u) &&
  (List.range k).all (fun u ↦ (List.range k).all fun v ↦
    !(leRel k adjBits u v && leRel k adjBits v u) || (u == v)) &&
  (List.range k).all (fun u ↦ (List.range k).all fun v ↦ (List.range k).all fun w ↦
    !(leRel k adjBits u v && leRel k adjBits v w) || leRel k adjBits u w)

private def checkSpineAndWeights (k m t : ℕ) (adjBits : List Bool)
    (spine weights : List ℕ) : Bool :=
  decide (1 ≤ spine.length) && decide (spine.length ≤ k) &&
  spine.all (fun u ↦ decide (u < k)) &&
  (weights.length == spine.length - 1) &&
  weights.all (fun w ↦ decide (1 ≤ w) && decide (w ≤ m)) &&
  decide (k + sumNatList weights ≤ t + weights.length) &&
  isMinVert k adjBits (spine.getD 0 0) &&
  isMaxVert k adjBits (spine.getD (spine.length - 1) 0) &&
  (List.range (spine.length - 1)).all fun i ↦
    let u := spine.getD i 0
    let v := spine.getD (i + 1) 0
    let wt := weights.getD i 0
    ltRel k adjBits u v && (decide (2 ≤ wt) || covRel k adjBits u v)

private def checkPolyTableWellFormed (k n m : ℕ) (polyTable : List (List (ℕ × ℕ))) : Bool :=
  (polyTable.length == k * k) &&
  polyTable.all fun p ↦
    decide (p.length ≤ n) &&
    p.all (fun dc ↦ decide (dc.1 < m) && decide (1 ≤ dc.2) && decide (dc.2 ≤ n)) &&
    (List.range (p.length - 1)).all fun i ↦
      decide ((p.getD i (0, 0)).1 < (p.getD (i + 1) (0, 0)).1)

private def checkPolyFixedPoint (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ)
    (polyTable : List (List (ℕ × ℕ))) : Bool :=
  (List.range k).all fun u ↦ (List.range k).all fun v ↦
    let p := polyTable.getD (u * k + v) []
    p.all (fun dc ↦ dc.2 == rhsEntryCoeff k adjBits spine weights polyTable u v dc.1) &&
    (!(u == v) ||
      sparsePolyCoeff p 0 == rhsEntryCoeff k adjBits spine weights polyTable u v 0) &&
    (List.range k).all fun w ↦
      !hasEdgeWit k adjBits spine u w ||
        let ew := edgeWeightWit spine weights u w
        let q := polyTable.getD (w * k + v) []
        q.all fun dc ↦
          sparsePolyCoeff p (dc.1 + ew) ==
            rhsEntryCoeff k adjBits spine weights polyTable u v (dc.1 + ew)

private def checkCountsMatch (k : ℕ) (adjBits : List Bool) (as : List ℕ)
    (polyTable : List (List (ℕ × ℕ))) : Bool :=
  as.all (fun a ↦ totalMinMaxCoeff k adjBits polyTable a == as.count a) &&
  (List.range k).all fun u ↦
    !isMinVert k adjBits u ||
      (List.range k).all fun v ↦
        !isMaxVert k adjBits v ||
          (polyTable.getD (u * k + v) []).all fun dc ↦
            as.any fun a ↦ decide (dc.1 + 1 = a)

/-- Polynomial-time verifier checking that `xs = t :: as` is a valid instance and either
`t ≥ max(as) + |as| - 1` (trivial upper bound) or `(k, adjBits, spine, weights, polyTable)` is a
valid compressed poset certificate matching `Multiset.ofList as`. -/
@[nolint defsWithUnderscore]
def verifyValidation (x : List ℕ × ValidationWitness) : Bool :=
  let xs := x.1
  let k := x.2.1
  let adjBits := x.2.2.1
  let spine := x.2.2.2.1
  let weights := x.2.2.2.2.1
  let polyTable := x.2.2.2.2.2
  let t := xs.getD 0 0
  let as := xs.drop 1
  let n := as.length
  let m := maxNatList as
  decide (2 ≤ xs.length) && decide (1 ≤ t) && as.all (fun a ↦ decide (1 ≤ a)) &&
    (decide (m + n ≤ t + 1) ||
      (decide (1 ≤ k) && decide (k ≤ 3 * n - 1) &&
        checkPosetAxioms k adjBits &&
        checkSpineAndWeights k m t adjBits spine weights &&
        checkPolyTableWellFormed k n m polyTable &&
        checkPolyFixedPoint k adjBits spine weights polyTable &&
        checkCountsMatch k adjBits as polyTable))

/-- Interpret a list of `(degree, coeff)` pairs as a `Polynomial ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def sparseListToPoly (p : List (ℕ × ℕ)) : Polynomial ℕ :=
  (p.map fun dc ↦ Polynomial.monomial dc.1 dc.2).sum

/-- Sum-of-monomials characterization of `sparseListToPoly`. -/
theorem sparseListToPoly_eq_sum (p : List (ℕ × ℕ)) :
    sparseListToPoly p = (p.map fun dc ↦ Polynomial.monomial dc.1 dc.2).sum := by
  unfold sparseListToPoly; rfl

/-- Witness poset relation `≤` from `adjBits`. -/
@[nolint defsWithUnderscore, expose]
def witLe (k : ℕ) (adjBits : List Bool) (u v : ℕ) : Bool :=
  adjBits.getD (u * k + v) false

/-- Adjacency bit lookup characterization for `witLe`. -/
@[simp]
lemma witLe_eq (k : ℕ) (adjBits : List Bool) (u v : ℕ) :
    witLe k adjBits u v = adjBits.getD (u * k + v) false := rfl

/-- Witness digraph edge relation `hasEdgeWit`. -/
@[nolint defsWithUnderscore]
def witHasEdge (k : ℕ) (adjBits : List Bool) (spine : List ℕ) (u v : ℕ) : Bool :=
  hasEdgeWit k adjBits spine u v

/-- Witness digraph edge weight `edgeWeightWit`. -/
@[nolint defsWithUnderscore]
def witEdgeWeight (spine weights : List ℕ) (u v : ℕ) : ℕ :=
  edgeWeightWit spine weights u v

/-- Witness minimal-vertex test. -/
@[nolint defsWithUnderscore]
def witIsMin (k : ℕ) (adjBits : List Bool) (u : ℕ) : Bool :=
  isMinVert k adjBits u

/-- Witness maximal-vertex test. -/
@[nolint defsWithUnderscore]
def witIsMax (k : ℕ) (adjBits : List Bool) (u : ℕ) : Bool :=
  isMaxVert k adjBits u

/-! ### 2. Polynomial-Time Computability of `verifyValidation` -/

private lemma encNat_eq_encodeBinaryNat (n : ℕ) :
    encNat n = Computability.encodeBinaryNat n := by
  rw [encNat_apply, Computability.encodeBinaryNat_def]

private lemma encNat_length_le_encList {x : ℕ} :
    ∀ {l : List ℕ}, x ∈ l → (encNat x).length ≤ (encList encNat l).length
  | [], h => by simp at h
  | y :: ys, h => by
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := encNat_length_le_encList hmem; omega

private lemma sum_lt_two_pow_encList : ∀ l : List ℕ, l.sum < 2 ^ (encList encNat l).length
  | [] => by simp
  | x :: xs => by
    rw [List.sum_cons, encList_cons, List.length_append, length_frame]
    have hx : x < 2 ^ (encNat x).length := by
      rw [encNat_eq_encodeBinaryNat]; exact Computability.lt_two_pow_length_encodeBinaryNat x
    have hxs := sum_lt_two_pow_encList xs
    have h1 : x + xs.sum < 2 ^ (encNat x).length + 2 ^ (encList encNat xs).length := by omega
    have h2 : 2 ^ (encNat x).length + 2 ^ (encList encNat xs).length ≤
        2 ^ (max (encNat x).length (encList encNat xs).length + 1) := by
      have _ := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
        (le_max_left (encNat x).length (encList encNat xs).length)
      have _ := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
        (le_max_right (encNat x).length (encList encNat xs).length)
      rw [pow_succ']; omega
    have h3 : max (encNat x).length (encList encNat xs).length + 1 ≤
        2 * (encNat x).length + 1 + (encList encNat xs).length := by omega
    exact h1.trans_le (h2.trans (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h3))

private lemma sum_le_encList_unary : ∀ l : List ℕ, l.sum ≤ (encList encUnary l).length
  | [] => by simp
  | x :: xs => by
    rw [List.sum_cons, encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    have ih := sum_le_encList_unary xs
    omega

private lemma computableInPolyTime_maxNatList :
    ComputableInPolyTime maxNatList (encList encNat) encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ maxNatPair p.1 p.2)
      (encPair encNat encNat) encNat := by
    unfold maxNatPair
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le)
      (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.fst encNat encNat)
  refine ComputableInPolyTime.foldl'
    (encIn := encList encNat) (encA := encNat) (encB := encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
    (B := fun l ↦ (encList encNat l).length)
    (PolyBounded.of_forall_le 1 1 fun l ↦ by simp) fun l i hi ↦ ?_
  have hmem : ∀ (xs : List ℕ) (init : ℕ),
      xs.foldl maxNatPair init = init ∨ xs.foldl maxNatPair init ∈ xs := by
    intro xs
    induction xs with
    | nil => intro init; exact .inl rfl
    | cons y ys ih =>
      intro init
      rw [List.foldl_cons]
      rcases ih (maxNatPair init y) with h | h
      · rw [h]; unfold maxNatPair; split_ifs
        · exact .inr List.mem_cons_self
        · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem y h)
  rcases hmem (l.take i) 0 with h | h
  · simp [h]
  · exact encNat_length_le_encList (List.mem_of_mem_take h)

private lemma computableInPolyTime_sumNatList :
    ComputableInPolyTime sumNatList (encList encNat) encNat := by
  refine ComputableInPolyTime.foldl'
    (encIn := encList encNat) (encA := encNat) (encB := encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    ComputableInPolyTime.binary_add
    (B := fun l ↦ (encList encNat l).length)
    (PolyBounded.of_forall_le 1 1 fun l ↦ by simp) fun l i hi ↦ ?_
  have hfold : ((l.take i).foldl (· + ·) 0) = (l.take i).sum := by
    simp [List.sum_eq_foldl]
  rw [encNat_eq_encodeBinaryNat, hfold]
  refine Computability.length_encodeBinaryNat_le_of_lt_two_pow _ _ ?_
  have htake : (l.take i).sum ≤ l.sum := by
    conv_rhs => rw [← List.take_append_drop i l, List.sum_append]
    exact Nat.le_add_right _ _
  exact htake.trans_lt (sum_lt_two_pow_encList l)

private lemma computableInPolyTime_sumUnaryList :
    ComputableInPolyTime sumUnaryList (encList encUnary) encUnary := by
  refine ComputableInPolyTime.foldl'
    (encIn := encList encUnary) (encA := encUnary) (encB := encUnary)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    ComputableInPolyTime.unary_add
    (B := fun l ↦ (encList encUnary l).length)
    (PolyBounded.of_forall_le 1 1 fun l ↦ by simp) fun l i hi ↦ ?_
  have hfold : ((l.take i).foldl (· + ·) 0) = (l.take i).sum := by
    simp [List.sum_eq_foldl]
  rw [encUnary_apply, List.length_replicate, hfold]
  have htake : (l.take i).sum ≤ l.sum := by
    conv_rhs => rw [← List.take_append_drop i l, List.sum_append]
    exact Nat.le_add_right _ _
  exact htake.trans (sum_le_encList_unary l)

private lemma binAdd_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a ↦ f a + g a) encIn encNat :=
  ComputableInPolyTime.binary_add.comp (hf.prod hg)

private lemma binEq_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a ↦ decide (f a = g a)) encIn encBool :=
  ComputableInPolyTime.decide_eq' hf hg

private lemma boolAnd_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun a ↦ f a && g a) encIn encBool :=
  ComputableInPolyTime.bool_and' hf hg

private lemma boolOr_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun a ↦ f a || g a) encIn encBool :=
  ComputableInPolyTime.bool_or' hf hg

private lemma boolNot_poly {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun a ↦ !(f a)) encIn encBool :=
  ComputableInPolyTime.bool_not.comp hf

private lemma binLt_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a ↦ decide (f a < g a)) encIn encBool := by
  have h : (fun a ↦ decide (f a < g a)) = fun a ↦ decide (f a ≤ g a) && !decide (f a = g a) :=
    funext fun a ↦ Bool.eq_iff_iff.2 (by simp; omega)
  exact h ▸ boolAnd_poly (ComputableInPolyTime.binary_le' hf hg) (boolNot_poly (binEq_poly hf hg))

private lemma maxNatList_poly {α : Type} {encIn : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun a ↦ maxNatList (f a)) encIn encNat :=
  computableInPolyTime_maxNatList.comp hf

private lemma sumNatList_poly {α : Type} {encIn : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun a ↦ sumNatList (f a)) encIn encNat :=
  computableInPolyTime_sumNatList.comp hf

private lemma sumUnaryList_poly {α : Type} {encIn : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ sumUnaryList (f a)) encIn encUnary :=
  computableInPolyTime_sumUnaryList.comp hf

private lemma computableInPolyTime_leRel {γ : Type} {encIn : γ ↪ List Bool}
    {k u v : γ → ℕ} {adjBits : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ leRel (k a) (adjBits a) (u a) (v a)) encIn encBool := by
  unfold leRel; polytime

private lemma computableInPolyTime_ltRel {γ : Type} {encIn : γ ↪ List Bool}
    {k u v : γ → ℕ} {adjBits : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ ltRel (k a) (adjBits a) (u a) (v a)) encIn encBool := by
  unfold ltRel leRel; polytime

private lemma computableInPolyTime_covRel {γ : Type} {encIn : γ ↪ List Bool}
    {k u v : γ → ℕ} {adjBits : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ covRel (k a) (adjBits a) (u a) (v a)) encIn encBool := by
  unfold covRel ltRel leRel; polytime

private lemma computableInPolyTime_isMinVert {γ : Type} {encIn : γ ↪ List Bool}
    {k u : γ → ℕ} {adjBits : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a ↦ isMinVert (k a) (adjBits a) (u a)) encIn encBool := by
  unfold isMinVert ltRel leRel; polytime

private lemma computableInPolyTime_isMaxVert {γ : Type} {encIn : γ ↪ List Bool}
    {k u : γ → ℕ} {adjBits : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a ↦ isMaxVert (k a) (adjBits a) (u a)) encIn encBool := by
  unfold isMaxVert ltRel leRel; polytime

private lemma computableInPolyTime_findSpineStep {γ : Type} {encIn : γ ↪ List Bool}
    {spine : γ → List ℕ} {u v : γ → ℕ}
    (hsp : ComputableInPolyTime spine encIn (encList encUnary))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ findSpineStep (spine a) (u a) (v a))
      encIn (encOption encUnary) := by
  unfold findSpineStep; polytime

private lemma computableInPolyTime_hasEdgeWit {γ : Type} {encIn : γ ↪ List Bool}
    {k u v : γ → ℕ} {adjBits : γ → List Bool} {spine : γ → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hsp : ComputableInPolyTime spine encIn (encList encUnary))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ hasEdgeWit (k a) (adjBits a) (spine a) (u a) (v a))
      encIn encBool := by
  unfold hasEdgeWit findSpineStep covRel ltRel leRel; polytime

private lemma computableInPolyTime_edgeWeightWit {γ : Type} {encIn : γ ↪ List Bool}
    {spine weights : γ → List ℕ} {u v : γ → ℕ}
    (hsp : ComputableInPolyTime spine encIn (encList encUnary))
    (hwt : ComputableInPolyTime weights encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun a ↦ edgeWeightWit (spine a) (weights a) (u a) (v a))
      encIn encNat := by
  unfold edgeWeightWit findSpineStep; polytime

private lemma computableInPolyTime_sparsePolyCoeff {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → List (ℕ × ℕ)} {d : γ → ℕ}
    (hp : ComputableInPolyTime p encIn (encList (encPair encNat encUnary)))
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun a ↦ sparsePolyCoeff (p a) (d a)) encIn encUnary := by
  unfold sparsePolyCoeff
  refine sumUnaryList_poly
    (ComputableInPolyTime.mapWithInput (encA := encPair encNat encUnary)
      (ComputableInPolyTime.filterWithInput hp ?_) ?_)
  · exact binEq_poly
      ((ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encUnary)))
      (hd.comp (ComputableInPolyTime.fst encIn (encPair encNat encUnary)))
  · exact (ComputableInPolyTime.snd encNat encUnary).comp
      (ComputableInPolyTime.snd encIn (encPair encNat encUnary))

private lemma computableInPolyTime_rhsEntryCoeff {γ : Type} {encIn : γ ↪ List Bool}
    {k u v d : γ → ℕ} {adjBits : γ → List Bool} {spine weights : γ → List ℕ}
    {polyTable : γ → List (List (ℕ × ℕ))}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hsp : ComputableInPolyTime spine encIn (encList encUnary))
    (hwt : ComputableInPolyTime weights encIn (encList encNat))
    (hpt : ComputableInPolyTime polyTable encIn (encList (encList (encPair encNat encUnary))))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun a ↦ rhsEntryCoeff (k a) (adjBits a) (spine a) (weights a)
      (polyTable a) (u a) (v a) (d a)) encIn encUnary := by
  unfold rhsEntryCoeff
  refine ComputableInPolyTime.unary_add' ?_ (sumUnaryList_poly ?_)
  · refine (ComputableInPolyTime.of_finite boolOne).comp (boolAnd_poly ?_ ?_)
    · exact ComputableInPolyTime.beq hu hv
    · exact binEq_poly hd (ComputableInPolyTime.const 0)
  · refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_
    refine ComputableInPolyTime.ite' (encC := encBool) ?_
      (sumUnaryList_poly (ComputableInPolyTime.mapWithInput (encA := encPair encNat encUnary)
        ?_ ?_))
      (ComputableInPolyTime.const 0)
    · exact computableInPolyTime_hasEdgeWit
        (hk.comp (ComputableInPolyTime.fst encIn encUnary))
        (hadj.comp (ComputableInPolyTime.fst encIn encUnary))
        (hsp.comp (ComputableInPolyTime.fst encIn encUnary))
        (hu.comp (ComputableInPolyTime.fst encIn encUnary))
        (ComputableInPolyTime.snd encIn encUnary)
    · refine ComputableInPolyTime.filterWithInput ?_ ?_
      · exact ComputableInPolyTime.listGetDWithInput
          (hpt.comp (ComputableInPolyTime.fst encIn encUnary))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.snd encIn encUnary)
              (hk.comp (ComputableInPolyTime.fst encIn encUnary)))
            (hv.comp (ComputableInPolyTime.fst encIn encUnary)))
          []
      · have hew := computableInPolyTime_edgeWeightWit
          (hsp.comp ((ComputableInPolyTime.fst encIn encUnary).comp
            (ComputableInPolyTime.fst (encPair encIn encUnary) (encPair encNat encUnary))))
          (hwt.comp ((ComputableInPolyTime.fst encIn encUnary).comp
            (ComputableInPolyTime.fst (encPair encIn encUnary) (encPair encNat encUnary))))
          (hu.comp ((ComputableInPolyTime.fst encIn encUnary).comp
            (ComputableInPolyTime.fst (encPair encIn encUnary) (encPair encNat encUnary))))
          ((ComputableInPolyTime.snd encIn encUnary).comp
            (ComputableInPolyTime.fst (encPair encIn encUnary) (encPair encNat encUnary)))
        have hdc1 := (ComputableInPolyTime.fst encNat encUnary).comp
          (ComputableInPolyTime.snd (encPair encIn encUnary) (encPair encNat encUnary))
        have hd' := hd.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          (ComputableInPolyTime.fst (encPair encIn encUnary) (encPair encNat encUnary)))
        exact binEq_poly (binAdd_poly hdc1 hew) hd'
    · exact (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd (encPair encIn encUnary) (encPair encNat encUnary))

private lemma computableInPolyTime_totalMinMaxCoeff {γ : Type} {encIn : γ ↪ List Bool}
    {k a_val : γ → ℕ} {adjBits : γ → List Bool} {polyTable : γ → List (List (ℕ × ℕ))}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hpt : ComputableInPolyTime polyTable encIn (encList (encList (encPair encNat encUnary))))
    (ha : ComputableInPolyTime a_val encIn encNat) :
    ComputableInPolyTime (fun a ↦ totalMinMaxCoeff (k a) (adjBits a) (polyTable a) (a_val a))
      encIn encUnary := by
  unfold totalMinMaxCoeff
  refine sumUnaryList_poly
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_)
  refine ComputableInPolyTime.ite' (encC := encBool) ?_ (sumUnaryList_poly ?_)
    (ComputableInPolyTime.const 0)
  · exact computableInPolyTime_isMinVert
      (hk.comp (ComputableInPolyTime.fst encIn encUnary))
      (hadj.comp (ComputableInPolyTime.fst encIn encUnary))
      (ComputableInPolyTime.snd encIn encUnary)
  · refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hk.comp (ComputableInPolyTime.fst encIn encUnary))) ?_
    refine ComputableInPolyTime.ite' (encC := encBool) ?_
      (sumUnaryList_poly (ComputableInPolyTime.mapWithInput (encA := encPair encNat encUnary)
        ?_ ?_))
      (ComputableInPolyTime.const 0)
    · exact computableInPolyTime_isMaxVert
        (hk.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)))
        (hadj.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)))
        (ComputableInPolyTime.snd (encPair encIn encUnary) encUnary)
    · refine ComputableInPolyTime.filterWithInput ?_ ?_
      · exact ComputableInPolyTime.listGetDWithInput
          (hpt.comp ((ComputableInPolyTime.fst encIn encUnary).comp
            (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)))
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul'
              ((ComputableInPolyTime.snd encIn encUnary).comp
                (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
              (hk.comp ((ComputableInPolyTime.fst encIn encUnary).comp
                (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))))
            (ComputableInPolyTime.snd (encPair encIn encUnary) encUnary))
          []
      · have hdc1 := (ComputableInPolyTime.fst encNat encUnary).comp
          (ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary)
            (encPair encNat encUnary))
        have ha' := ha.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          ((ComputableInPolyTime.fst (encPair encIn encUnary) encUnary).comp
            (ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary)
              (encPair encNat encUnary))))
        exact binEq_poly (binAdd_poly hdc1 (ComputableInPolyTime.const 1)) ha'
    · exact (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary)
          (encPair encNat encUnary))

private lemma computableInPolyTime_checkPosetAxioms {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {adjBits : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits) :
    ComputableInPolyTime (fun a ↦ checkPosetAxioms (k a) (adjBits a)) encIn encBool := by
  unfold checkPosetAxioms leRel
  polytime

private lemma computableInPolyTime_checkSpineAndWeights {γ : Type} {encIn : γ ↪ List Bool}
    {k m t : γ → ℕ} {adjBits : γ → List Bool} {spine weights : γ → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hm : ComputableInPolyTime m encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hsp : ComputableInPolyTime spine encIn (encList encUnary))
    (hwt : ComputableInPolyTime weights encIn (encList encNat)) :
    ComputableInPolyTime (fun a ↦ checkSpineAndWeights (k a) (m a) (t a) (adjBits a)
      (spine a) (weights a)) encIn encBool := by
  unfold checkSpineAndWeights
  refine boolAnd_poly (boolAnd_poly (boolAnd_poly (boolAnd_poly (boolAnd_poly (boolAnd_poly
    (boolAnd_poly (boolAnd_poly ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
      ((ComputableInPolyTime.length_list encUnary).comp hsp)
  · exact ComputableInPolyTime.unary_le' ((ComputableInPolyTime.length_list encUnary).comp hsp) hk
  · exact ComputableInPolyTime.allWithInput hsp
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd encIn encUnary)
        (hk.comp (ComputableInPolyTime.fst encIn encUnary)))
  · exact ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp hwt)
      (ComputableInPolyTime.unary_sub' ((ComputableInPolyTime.length_list encUnary).comp hsp)
        (ComputableInPolyTime.const 1))
  · exact ComputableInPolyTime.allWithInput hwt
      (boolAnd_poly
        (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.snd encIn encNat))
        (ComputableInPolyTime.binary_le' (ComputableInPolyTime.snd encIn encNat)
          (hm.comp (ComputableInPolyTime.fst encIn encNat))))
  · exact ComputableInPolyTime.binary_le'
      (binAdd_poly (ComputableInPolyTime.unary_to_binary.comp hk) (sumNatList_poly hwt))
      (binAdd_poly ht
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp hwt)))
  · exact computableInPolyTime_isMinVert hk hadj
      (ComputableInPolyTime.listGetDWithInput hsp (ComputableInPolyTime.const 0) 0)
  · exact computableInPolyTime_isMaxVert hk hadj
      (ComputableInPolyTime.listGetDWithInput hsp
        (ComputableInPolyTime.unary_sub' ((ComputableInPolyTime.length_list encUnary).comp hsp)
          (ComputableInPolyTime.const 1))
        0)
  · refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub' ((ComputableInPolyTime.length_list encUnary).comp hsp)
          (ComputableInPolyTime.const 1))) ?_
    have hk' := hk.comp (ComputableInPolyTime.fst encIn encUnary)
    have hadj' := hadj.comp (ComputableInPolyTime.fst encIn encUnary)
    have hsp' := hsp.comp (ComputableInPolyTime.fst encIn encUnary)
    have hwt' := hwt.comp (ComputableInPolyTime.fst encIn encUnary)
    have hu := ComputableInPolyTime.listGetDWithInput hsp'
      (ComputableInPolyTime.snd encIn encUnary) 0
    have hv := ComputableInPolyTime.listGetDWithInput hsp'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encIn encUnary)
        (ComputableInPolyTime.const 1)) 0
    have hwt_i := ComputableInPolyTime.listGetDWithInput hwt'
      (ComputableInPolyTime.snd encIn encUnary) 0
    exact boolAnd_poly (computableInPolyTime_ltRel hk' hadj' hu hv)
      (boolOr_poly (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 2) hwt_i)
        (computableInPolyTime_covRel hk' hadj' hu hv))

private lemma computableInPolyTime_checkPolyTableWellFormed {γ : Type} {encIn : γ ↪ List Bool}
    {k n m : γ → ℕ} {polyTable : γ → List (List (ℕ × ℕ))}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encNat)
    (hpt : ComputableInPolyTime polyTable encIn (encList (encList (encPair encNat encUnary)))) :
    ComputableInPolyTime (fun a ↦ checkPolyTableWellFormed (k a) (n a) (m a) (polyTable a))
      encIn encBool := by
  unfold checkPolyTableWellFormed
  refine boolAnd_poly ?_ (ComputableInPolyTime.allWithInput hpt ?_)
  · exact ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list (encList (encPair encNat encUnary))).comp hpt)
      (ComputableInPolyTime.unary_mul' hk hk)
  · have hn' := hn.comp (ComputableInPolyTime.fst encIn (encList (encPair encNat encUnary)))
    have hm' := hm.comp (ComputableInPolyTime.fst encIn (encList (encPair encNat encUnary)))
    have hp := ComputableInPolyTime.snd encIn (encList (encPair encNat encUnary))
    refine boolAnd_poly (boolAnd_poly ?_ ?_) ?_
    · exact ComputableInPolyTime.unary_le'
        ((ComputableInPolyTime.length_list (encPair encNat encUnary)).comp hp) hn'
    · refine ComputableInPolyTime.allWithInput hp ?_
      have hdc := ComputableInPolyTime.snd (encPair encIn (encList (encPair encNat encUnary)))
        (encPair encNat encUnary)
      have hdc1 := (ComputableInPolyTime.fst encNat encUnary).comp hdc
      have hdc2 := (ComputableInPolyTime.snd encNat encUnary).comp hdc
      have hm'' := hm'.comp
        (ComputableInPolyTime.fst (encPair encIn (encList (encPair encNat encUnary)))
          (encPair encNat encUnary))
      have hn'' := hn'.comp
        (ComputableInPolyTime.fst (encPair encIn (encList (encPair encNat encUnary)))
          (encPair encNat encUnary))
      exact boolAnd_poly (boolAnd_poly (binLt_poly hdc1 hm'')
        (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hdc2))
        (ComputableInPolyTime.unary_le' hdc2 hn'')
    · refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list (encPair encNat encUnary)).comp hp)
          (ComputableInPolyTime.const 1))) ?_
      have hp' := hp.comp
        (ComputableInPolyTime.fst (encPair encIn (encList (encPair encNat encUnary))) encUnary)
      have hi :=
        ComputableInPolyTime.snd (encPair encIn (encList (encPair encNat encUnary))) encUnary
      have hfst0 := (ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.listGetDWithInput hp' hi (0, 0))
      have hfst1 := (ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.listGetDWithInput hp'
          (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)) (0, 0))
      exact binLt_poly hfst0 hfst1

private lemma computableInPolyTime_checkPolyFixedPoint {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {adjBits : γ → List Bool} {spine weights : γ → List ℕ}
    {polyTable : γ → List (List (ℕ × ℕ))}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (hsp : ComputableInPolyTime spine encIn (encList encUnary))
    (hwt : ComputableInPolyTime weights encIn (encList encNat))
    (hpt : ComputableInPolyTime polyTable encIn (encList (encList (encPair encNat encUnary)))) :
    ComputableInPolyTime (fun a ↦ checkPolyFixedPoint (k a) (adjBits a) (spine a) (weights a)
      (polyTable a)) encIn encBool := by
  unfold checkPolyFixedPoint
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hk) ?_
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range.comp (hk.comp (ComputableInPolyTime.fst encIn encUnary))) ?_
  have hk2 := hk.comp ((ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have hadj2 := hadj.comp ((ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have hsp2 := hsp.comp ((ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have hwt2 := hwt.comp ((ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have hpt2 := hpt.comp ((ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have hu2 := (ComputableInPolyTime.snd encIn encUnary).comp
    (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
  have hv2 := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
  have hp2 := ComputableInPolyTime.listGetDWithInput hpt2
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu2 hk2) hv2) []
  refine boolAnd_poly (boolAnd_poly ?_ ?_) ?_
  · refine ComputableInPolyTime.allWithInput hp2 ?_
    have hfst3 := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary)
      (encPair encNat encUnary)
    have hdc3 := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary)
      (encPair encNat encUnary)
    exact ComputableInPolyTime.unary_beq ((ComputableInPolyTime.snd encNat encUnary).comp hdc3)
      (computableInPolyTime_rhsEntryCoeff (hk2.comp hfst3) (hadj2.comp hfst3) (hsp2.comp hfst3)
        (hwt2.comp hfst3) (hpt2.comp hfst3) (hu2.comp hfst3) (hv2.comp hfst3)
        ((ComputableInPolyTime.fst encNat encUnary).comp hdc3))
  · exact boolOr_poly (boolNot_poly (ComputableInPolyTime.unary_beq hu2 hv2))
      (ComputableInPolyTime.unary_beq
        (computableInPolyTime_sparsePolyCoeff hp2 (ComputableInPolyTime.const 0))
        (computableInPolyTime_rhsEntryCoeff hk2 hadj2 hsp2 hwt2 hpt2 hu2 hv2
          (ComputableInPolyTime.const 0)))
  · refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hk2) ?_
    have hfst3 := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have hw3 := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary) encUnary
    refine boolOr_poly
      (boolNot_poly (computableInPolyTime_hasEdgeWit (hk2.comp hfst3) (hadj2.comp hfst3)
        (hsp2.comp hfst3) (hu2.comp hfst3) hw3))
      (ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.listGetDWithInput (hpt2.comp hfst3)
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hw3 (hk2.comp hfst3))
            (hv2.comp hfst3)) [])
        ?_)
    have hfst4 := ComputableInPolyTime.fst
      (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) (encPair encNat encUnary)
    have hdc4 := ComputableInPolyTime.snd
      (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) (encPair encNat encUnary)
    have hew4 := computableInPolyTime_edgeWeightWit
      ((hsp2.comp hfst3).comp hfst4) ((hwt2.comp hfst3).comp hfst4)
      ((hu2.comp hfst3).comp hfst4) (hw3.comp hfst4)
    have hdsum4 := binAdd_poly ((ComputableInPolyTime.fst encNat encUnary).comp hdc4) hew4
    exact ComputableInPolyTime.unary_beq
      (computableInPolyTime_sparsePolyCoeff ((hp2.comp hfst3).comp hfst4) hdsum4)
      (computableInPolyTime_rhsEntryCoeff ((hk2.comp hfst3).comp hfst4)
        ((hadj2.comp hfst3).comp hfst4) ((hsp2.comp hfst3).comp hfst4)
        ((hwt2.comp hfst3).comp hfst4) ((hpt2.comp hfst3).comp hfst4)
        ((hu2.comp hfst3).comp hfst4) ((hv2.comp hfst3).comp hfst4) hdsum4)

private lemma computableInPolyTime_checkCountsMatch {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {adjBits : γ → List Bool} {as : γ → List ℕ}
    {polyTable : γ → List (List (ℕ × ℕ))}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hadj : ComputableInPolyTime adjBits encIn encBits)
    (has : ComputableInPolyTime as encIn (encList encNat))
    (hpt : ComputableInPolyTime polyTable encIn (encList (encList (encPair encNat encUnary)))) :
    ComputableInPolyTime (fun a ↦ checkCountsMatch (k a) (adjBits a) (as a) (polyTable a))
      encIn encBool := by
  unfold checkCountsMatch
  refine boolAnd_poly (ComputableInPolyTime.allWithInput has ?_)
    (ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hk) ?_)
  · have hfst := ComputableInPolyTime.fst encIn encNat
    have ha := ComputableInPolyTime.snd encIn encNat
    exact ComputableInPolyTime.unary_beq
      (computableInPolyTime_totalMinMaxCoeff (hk.comp hfst) (hadj.comp hfst) (hpt.comp hfst) ha)
      (ComputableInPolyTime.countWithInput (has.comp hfst) ha)
  · have hfst1 := ComputableInPolyTime.fst encIn encUnary
    have hu1 := ComputableInPolyTime.snd encIn encUnary
    refine boolOr_poly
      (boolNot_poly (computableInPolyTime_isMinVert (hk.comp hfst1) (hadj.comp hfst1) hu1))
      (ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp (hk.comp hfst1)) ?_)
    have hfst2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
    have hv2 := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    refine boolOr_poly
      (boolNot_poly (computableInPolyTime_isMaxVert ((hk.comp hfst1).comp hfst2)
        ((hadj.comp hfst1).comp hfst2) hv2))
      (ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.listGetDWithInput ((hpt.comp hfst1).comp hfst2)
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (hu1.comp hfst2) ((hk.comp hfst1).comp hfst2)) hv2)
          [])
        ?_)
    have hfst3 := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary)
      (encPair encNat encUnary)
    have hdc3 := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary)
      (encPair encNat encUnary)
    refine ComputableInPolyTime.anyWithInput (((has.comp hfst1).comp hfst2).comp hfst3) ?_
    have hfst4 := ComputableInPolyTime.fst
      (encPair (encPair (encPair encIn encUnary) encUnary) (encPair encNat encUnary)) encNat
    have ha4 := ComputableInPolyTime.snd
      (encPair (encPair (encPair encIn encUnary) encUnary) (encPair encNat encUnary)) encNat
    exact binEq_poly
      (binAdd_poly (((ComputableInPolyTime.fst encNat encUnary).comp hdc3).comp hfst4)
        (ComputableInPolyTime.const 1))
      ha4

private lemma projWit_k :
    ComputableInPolyTime (fun w : ValidationWitness ↦ w.1) encValidationWitness encUnary :=
  ComputableInPolyTime.fst _ _

private lemma projWit_adjBits :
    ComputableInPolyTime (fun w : ValidationWitness ↦ w.2.1) encValidationWitness encBits :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)

private lemma projWit_spine :
    ComputableInPolyTime (fun w : ValidationWitness ↦ w.2.2.1)
      encValidationWitness (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))

private lemma projWit_weights :
    ComputableInPolyTime (fun w : ValidationWitness ↦ w.2.2.2.1)
      encValidationWitness (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))

private lemma projWit_polyTable :
    ComputableInPolyTime (fun w : ValidationWitness ↦ w.2.2.2.2)
      encValidationWitness (encList (encList (encPair encNat encUnary))) :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))

/-- The verifier `verifyValidation` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_verifyValidation :
    ComputableInPolyTime verifyValidation
      (encPair (encList encNat) encValidationWitness) encBool := by
  unfold verifyValidation
  have hxs : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.1)
      (encPair (encList encNat) encValidationWitness) (encList encNat) :=
    ComputableInPolyTime.fst _ _
  have hwit : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.2)
      (encPair (encList encNat) encValidationWitness) encValidationWitness :=
    ComputableInPolyTime.snd _ _
  have hk : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.2.1)
      (encPair (encList encNat) encValidationWitness) encUnary :=
    projWit_k.comp hwit
  have hadj : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.2.2.1)
      (encPair (encList encNat) encValidationWitness) encBits :=
    projWit_adjBits.comp hwit
  have hsp : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.2.2.2.1)
      (encPair (encList encNat) encValidationWitness) (encList encUnary) :=
    projWit_spine.comp hwit
  have hwt : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.2.2.2.2.1)
      (encPair (encList encNat) encValidationWitness) (encList encNat) :=
    projWit_weights.comp hwit
  have hpt : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.2.2.2.2.2)
      (encPair (encList encNat) encValidationWitness)
      (encList (encList (encPair encNat encUnary))) :=
    projWit_polyTable.comp hwit
  have ht : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.1.getD 0 0)
      (encPair (encList encNat) encValidationWitness) encNat :=
    ComputableInPolyTime.listGetDWithInput hxs (ComputableInPolyTime.const 0) 0
  have has : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ x.1.drop 1)
      (encPair (encList encNat) encValidationWitness) (encList encNat) :=
    ComputableInPolyTime.listDropWithInput hxs (ComputableInPolyTime.const 1)
  have hn : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ (x.1.drop 1).length)
      (encPair (encList encNat) encValidationWitness) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp has
  have hm : ComputableInPolyTime (fun x : List ℕ × ValidationWitness ↦ maxNatList (x.1.drop 1))
      (encPair (encList encNat) encValidationWitness) encNat :=
    maxNatList_poly has
  refine boolAnd_poly (boolAnd_poly (boolAnd_poly ?_ ?_) ?_) (boolOr_poly ?_ ?_)
  · exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encNat).comp hxs)
  · exact ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) ht
  · exact ComputableInPolyTime.allWithInput has
      (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.snd (encPair (encList encNat) encValidationWitness) encNat))
  · exact ComputableInPolyTime.binary_le'
      (binAdd_poly hm (ComputableInPolyTime.unary_to_binary.comp hn))
      (binAdd_poly ht (ComputableInPolyTime.const 1))
  · refine boolAnd_poly (boolAnd_poly (boolAnd_poly (boolAnd_poly (boolAnd_poly
      (boolAnd_poly ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hk
    · exact ComputableInPolyTime.unary_le' hk
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn)
          (ComputableInPolyTime.const 1))
    · exact computableInPolyTime_checkPosetAxioms hk hadj
    · exact computableInPolyTime_checkSpineAndWeights hk hm ht hadj hsp hwt
    · exact computableInPolyTime_checkPolyTableWellFormed hk hn hm hpt
    · exact computableInPolyTime_checkPolyFixedPoint hk hadj hsp hwt hpt
    · exact computableInPolyTime_checkCountsMatch hk hadj has hpt

/-! ### 3. Exact Mathematical Specification of `verifyValidation` -/

private lemma maxNatPair_eq_max (a b : ℕ) : maxNatPair a b = max a b := by
  unfold maxNatPair; simp only [decide_eq_true_eq]; rw [Nat.max_def]

private lemma foldl_maxNatPair_eq_max : ∀ (l : List ℕ) (init : ℕ),
    l.foldl maxNatPair init = max init (Multiset.ofList l).sup
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_maxNatPair_eq_max, maxNatPair_eq_max]
    change max (max init x) (Multiset.ofList xs).sup = max init (x ::ₘ Multiset.ofList xs).sup
    rw [Multiset.sup_cons]; ac_rfl

private lemma maxNatList_eq_sup (as : List ℕ) : maxNatList as = (Multiset.ofList as).sup := by
  simp [maxNatList, foldl_maxNatPair_eq_max]

private lemma foldl_add_eq_add_sum : ∀ (l : List ℕ) (init : ℕ),
    l.foldl (· + ·) init = init + l.sum
  | [], init => by simp
  | x :: xs, init => by rw [List.foldl_cons, foldl_add_eq_add_sum, List.sum_cons]; omega

private lemma sumNatList_eq_sum (l : List ℕ) : sumNatList l = l.sum := by
  simp [sumNatList, foldl_add_eq_add_sum]

private lemma sumUnaryList_eq_sum (l : List ℕ) : sumUnaryList l = l.sum := by
  simp [sumUnaryList, foldl_add_eq_add_sum]

private lemma list_range_map_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- Characterization of `witIsMin k adjBits u = true`. -/
theorem witIsMin_iff (k : ℕ) (adjBits : List Bool) (u : ℕ) :
    witIsMin k adjBits u = true ↔ ∀ z < k, ¬ (witLe k adjBits z u = true ∧ z ≠ u) := by
  simp [witIsMin, isMinVert, ltRel, leRel, witLe]

/-- Characterization of `witIsMax k adjBits u = true`. -/
theorem witIsMax_iff (k : ℕ) (adjBits : List Bool) (u : ℕ) :
    witIsMax k adjBits u = true ↔ ∀ z < k, ¬ (witLe k adjBits u z = true ∧ u ≠ z) := by
  simp [witIsMax, isMaxVert, ltRel, leRel, witLe]

/-- Characterization of `witHasEdge k adjBits spine u v = true`. -/
theorem witHasEdge_iff (k : ℕ) (adjBits : List Bool) (spine : List ℕ) (u v : ℕ) :
    witHasEdge k adjBits spine u v = true ↔
      (∃ i < spine.length - 1, spine.getD i 0 = u ∧ spine.getD (i + 1) 0 = v) ∨
        (witLe k adjBits u v = true ∧ u ≠ v ∧
          ∀ z < k, ¬ (witLe k adjBits u z = true ∧ u ≠ z ∧
            witLe k adjBits z v = true ∧ z ≠ v)) := by
  have hsp : (findSpineStep spine u v).isSome ↔
      ∃ i < spine.length - 1, spine.getD i 0 = u ∧ spine.getD (i + 1) 0 = v := by
    rw [findSpineStep, Option.isSome_iff_exists]
    constructor
    · rintro ⟨i, hi⟩
      have hm := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      have hp := List.find?_some hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨i, hm, hp⟩
    · rintro ⟨i, hi, hu, hv⟩
      exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr
        ⟨i, List.mem_range.mpr hi, by rw [hu, hv]; simp⟩)
  have hcov : covRel k adjBits u v = true ↔
      witLe k adjBits u v = true ∧ u ≠ v ∧
        ∀ z < k, ¬ (witLe k adjBits u z = true ∧ u ≠ z ∧
          witLe k adjBits z v = true ∧ z ≠ v) := by
    simp only [covRel, ltRel, leRel, witLe, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, List.any_eq_false, List.mem_range]
    constructor
    · rintro ⟨⟨huv, hne⟩, hc⟩
      refine ⟨huv, hne, fun z hz ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
      have hc' := hc z hz; rw [h1, h3] at hc'; simp [h2, h4] at hc'
    · rintro ⟨huv, hne, hc⟩
      refine ⟨⟨huv, hne⟩, fun z hz ↦ ?_⟩
      by_contra h
      exact hc z hz ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  rw [witHasEdge, hasEdgeWit, Bool.or_eq_true, hsp, hcov]

/-- When spine indices are injective, `witEdgeWeight` on `(spine[i], spine[i+1])` equals
`weights[i]`. -/
theorem witEdgeWeight_of_spine {spine weights : List ℕ}
    (hinj : ∀ i < spine.length - 1, ∀ j < spine.length - 1,
      spine.getD i 0 = spine.getD j 0 → i = j)
    {i : ℕ} (hi : i < spine.length - 1) :
    witEdgeWeight spine weights (spine.getD i 0) (spine.getD (i + 1) 0) = weights.getD i 0 := by
  unfold witEdgeWeight edgeWeightWit findSpineStep
  have hsome : ((List.range (spine.length - 1)).find? fun j ↦
      (spine.getD j 0 == spine.getD i 0) &&
        (spine.getD (j + 1) 0 == spine.getD (i + 1) 0)).isSome :=
    List.find?_isSome.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  have hpred := List.find?_some hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  have hji : j = i := hinj j hmem i hi hpred.1
  subst j
  change Option.elim ((List.range (spine.length - 1)).find? fun m ↦
      (spine.getD m 0 == spine.getD i 0) &&
        (spine.getD (m + 1) 0 == spine.getD (i + 1) 0)) 1 (fun m ↦ weights.getD m 0) = _
  rw [hj]; rfl

/-- Away from spine steps, `witEdgeWeight` defaults to `1`. -/
theorem witEdgeWeight_of_not_spine (spine weights : List ℕ) (u v : ℕ)
    (h : ¬ ∃ i < spine.length - 1, spine.getD i 0 = u ∧ spine.getD (i + 1) 0 = v) :
    witEdgeWeight spine weights u v = 1 := by
  unfold witEdgeWeight edgeWeightWit findSpineStep
  have hnone : ((List.range (spine.length - 1)).find? fun i ↦
      (spine.getD i 0 == u) && (spine.getD (i + 1) 0 == v)) = none := by
    rw [List.find?_eq_none]
    intro i hi
    simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq] at hi ⊢
    exact fun ⟨hu, hv⟩ ↦ h ⟨i, hi, hu, hv⟩
  change Option.elim ((List.range (spine.length - 1)).find? fun i ↦
      (spine.getD i 0 == u) && (spine.getD (i + 1) 0 == v)) 1 (fun m ↦ weights.getD m 0) = 1
  rw [hnone]; rfl

private lemma coeff_sparseListToPoly (p : List (ℕ × ℕ)) (d : ℕ) :
    (sparseListToPoly p).coeff d = sparsePolyCoeff p d := by
  induction p with
  | nil => simp [sparseListToPoly, sparsePolyCoeff, sumUnaryList_eq_sum]
  | cons dc p ih =>
    simp only [sparseListToPoly, List.map_cons, List.sum_cons, Polynomial.coeff_add,
      Polynomial.coeff_monomial, sparsePolyCoeff, List.filter_cons, sumUnaryList_eq_sum] at ih ⊢
    by_cases h : dc.1 = d <;> simp [h, ih]

private lemma coeff_sparseListToPoly_of_strict_sorted :
    ∀ (p : List (ℕ × ℕ)),
      (∀ i < p.length - 1, (p.getD i (0, 0)).1 < (p.getD (i + 1) (0, 0)).1) →
      ∀ dc ∈ p, (sparseListToPoly p).coeff dc.1 = dc.2 := by
  intro p hsort
  induction p with
  | nil => intro dc hdc; simp at hdc
  | cons hd tl ih =>
    have htl_sort : ∀ i < tl.length - 1,
        (tl.getD i (0, 0)).1 < (tl.getD (i + 1) (0, 0)).1 := fun i hi ↦ by
      simpa [List.getD_cons_succ] using hsort (i + 1) (by simp at hi ⊢; omega)
    have hhead_lt : ∀ dc' ∈ tl, hd.1 < dc'.1 := by
      intro dc' hdc'
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hdc'
      have hmono : ∀ m ≤ j, hd.1 < (tl.getD m (0, 0)).1 := by
        intro m hm
        induction m with
        | zero => simpa using hsort 0 (by simp; omega)
        | succ m' ihm => exact (ihm (by omega)).trans (htl_sort m' (by omega))
      have hlt := hmono j le_rfl
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        hj_eq] at hlt
    intro dc hdc
    rw [coeff_sparseListToPoly, sparsePolyCoeff, sumUnaryList_eq_sum]
    rcases List.mem_cons.mp hdc with rfl | hdc'
    · have hflt : tl.filter (fun x ↦ decide (x.1 = dc.1)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx hdec ↦ (hhead_lt x hx).ne' (of_decide_eq_true hdec)
      simp [hflt]
    · have hne : hd.1 ≠ dc.1 := (hhead_lt dc hdc').ne
      have hih := ih htl_sort dc hdc'
      rw [coeff_sparseListToPoly, sparsePolyCoeff, sumUnaryList_eq_sum] at hih
      simp [hne, hih]

private lemma exists_mem_of_coeff_sparseListToPoly_ne_zero {p : List (ℕ × ℕ)} {d : ℕ}
    (h : (sparseListToPoly p).coeff d ≠ 0) : ∃ c, (d, c) ∈ p := by
  rw [coeff_sparseListToPoly, sparsePolyCoeff, sumUnaryList_eq_sum] at h
  have hne : (p.filter fun dc ↦ decide (dc.1 = d)) ≠ [] := fun heq ↦ by simp [heq] at h
  obtain ⟨dc, hdc⟩ := List.exists_mem_of_ne_nil _ hne
  simp only [List.mem_filter, decide_eq_true_eq] at hdc
  exact ⟨dc.2, by rcases hdc with ⟨hmem, rfl⟩; exact hmem⟩

private lemma coeff_rhsEntry_eq (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ)
    (polyTable : List (List (ℕ × ℕ))) (u v d : ℕ) :
    ((if u = v then (1 : Polynomial ℕ) else 0) +
      ∑ w ∈ Finset.range k,
        if witHasEdge k adjBits spine u w = true then
          Polynomial.monomial (witEdgeWeight spine weights u w) 1 *
            sparseListToPoly (polyTable.getD (w * k + v) [])
        else 0).coeff d =
      rhsEntryCoeff k adjBits spine weights polyTable u v d := by
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℕ),
      (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := fun s f ↦ by
    induction s using Finset.cons_induction <;> simp [*]
  have hmul : ∀ (ew : ℕ) (q : List (ℕ × ℕ)),
      (Polynomial.monomial ew 1 * sparseListToPoly q).coeff d =
        ((q.filter fun dc ↦ decide (dc.1 + ew = d)).map Prod.snd).sum := by
    intro ew q
    induction q with
    | nil => simp [sparseListToPoly]
    | cons dc q ih =>
      simp only [sparseListToPoly, List.map_cons, List.sum_cons, mul_add,
        Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_monomial, List.filter_cons] at ih ⊢
      by_cases h : dc.1 + ew = d <;> simp [add_comm ew dc.1, h, ih]
  rw [Polynomial.coeff_add, hsum_coeff, rhsEntryCoeff, sumUnaryList_eq_sum, list_range_map_sum]
  congr 1
  · by_cases huv : u = v <;> by_cases hd : d = 0 <;>
      simp [huv, hd, boolOne, Polynomial.coeff_one]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases he : hasEdgeWit k adjBits spine u w = true
    · simp [witHasEdge, witEdgeWeight, he, hmul, sumUnaryList_eq_sum]
    · simp [witHasEdge, he]

private lemma totalMinMaxCoeff_eq_sum (k : ℕ) (adjBits : List Bool)
    (polyTable : List (List (ℕ × ℕ))) {a : ℕ} (ha : 1 ≤ a) :
    totalMinMaxCoeff k adjBits polyTable a =
      ∑ u ∈ Finset.range k, if witIsMin k adjBits u = true then
        ∑ v ∈ Finset.range k, if witIsMax k adjBits v = true then
          (sparseListToPoly (polyTable.getD (u * k + v) [])).coeff (a - 1)
        else 0
      else 0 := by
  rw [totalMinMaxCoeff, sumUnaryList_eq_sum, list_range_map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hmin : isMinVert k adjBits u = true
  · simp only [witIsMin, hmin, ↓reduceIte, sumUnaryList_eq_sum, list_range_map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hmax : isMaxVert k adjBits v = true
    · simp only [witIsMax, hmax, ↓reduceIte]
      have hflt : (polyTable.getD (u * k + v) []).filter (fun dc ↦ decide (dc.1 + 1 = a)) =
          (polyTable.getD (u * k + v) []).filter (fun dc ↦ decide (dc.1 = a - 1)) :=
        List.filter_congr fun _ _ ↦ by simp only [decide_eq_decide]; omega
      have hsp := coeff_sparseListToPoly (polyTable.getD (u * k + v) []) (a - 1)
      rw [sparsePolyCoeff, sumUnaryList_eq_sum] at hsp
      rw [hflt, ← hsp]
    · simp [witIsMax, hmax]
  · simp [witIsMin, hmin]

private lemma checkPosetAxioms_eq_true_iff (k : ℕ) (adjBits : List Bool) :
    checkPosetAxioms k adjBits = true ↔
      (∀ u < k, witLe k adjBits u u = true) ∧
      (∀ u < k, ∀ v < k,
        witLe k adjBits u v = true → witLe k adjBits v u = true → u = v) ∧
      (∀ u < k, ∀ v < k, ∀ z < k,
        witLe k adjBits u v = true → witLe k adjBits v z = true →
          witLe k adjBits u z = true) := by
  simp only [checkPosetAxioms, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq, leRel, witLe]
  constructor
  · rintro ⟨⟨hr, ha⟩, ht⟩
    refine ⟨hr, fun u hu v hv huv hvu ↦ ?_, fun u hu v hv z hz huv hvz ↦ ?_⟩
    · rcases ha u hu v hv with (h | h) | h
      · rw [h] at huv; cases huv
      · rw [h] at hvu; cases hvu
      · exact h
    · rcases ht u hu v hv z hz with (h | h) | h
      · rw [h] at huv; cases huv
      · rw [h] at hvz; cases hvz
      · exact h
  · rintro ⟨hr, ha, ht⟩
    refine ⟨⟨hr, fun u hu v hv ↦ ?_⟩, fun u hu v hv z hz ↦ ?_⟩
    · cases h1 : adjBits.getD (u * k + v) false <;>
        cases h2 : adjBits.getD (v * k + u) false <;>
        first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl) |
          exact Or.inr (ha u hu v hv h1 h2)
    · cases h1 : adjBits.getD (u * k + v) false <;>
        cases h2 : adjBits.getD (v * k + z) false <;>
        first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl) |
          exact Or.inr (ht u hu v hv z hz h1 h2)

private lemma checkPolyTableWellFormed_eq_true_iff (k n m : ℕ)
    (polyTable : List (List (ℕ × ℕ))) :
    checkPolyTableWellFormed k n m polyTable = true ↔
      polyTable.length = k * k ∧
      (∀ p ∈ polyTable, p.length ≤ n ∧
        (∀ dc ∈ p, dc.1 < m ∧ 1 ≤ dc.2 ∧ dc.2 ≤ n) ∧
        ∀ i < p.length - 1, (p.getD i (0, 0)).1 < (p.getD (i + 1) (0, 0)).1) := by
  simp only [checkPolyTableWellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, and_assoc]

private lemma checkPolyFixedPoint_eq_true_iff (k : ℕ) (adjBits : List Bool)
    (spine weights : List ℕ) (polyTable : List (List (ℕ × ℕ)))
    (hsort : ∀ p ∈ polyTable,
      ∀ i < p.length - 1, (p.getD i (0, 0)).1 < (p.getD (i + 1) (0, 0)).1)
    (hlen : polyTable.length = k * k) :
    checkPolyFixedPoint k adjBits spine weights polyTable = true ↔
      ∀ u < k, ∀ v < k,
        sparseListToPoly (polyTable.getD (u * k + v) []) =
          (if u = v then 1 else 0) +
            ∑ w ∈ Finset.range k,
              if witHasEdge k adjBits spine u w = true then
                Polynomial.monomial (witEdgeWeight spine weights u w) 1 *
                  sparseListToPoly (polyTable.getD (w * k + v) [])
              else 0 := by
  have hsort_uv : ∀ u < k, ∀ v < k,
      ∀ i < (polyTable.getD (u * k + v) []).length - 1,
        ((polyTable.getD (u * k + v) []).getD i (0, 0)).1 <
          ((polyTable.getD (u * k + v) []).getD (i + 1) (0, 0)).1 := fun u hu v hv ↦
    hsort _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; nlinarith)]
                simp)
  constructor
  · intro hchk u hu v hv
    simp only [checkPolyFixedPoint, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
    obtain ⟨⟨hsupp, hdiag⟩, hnbr⟩ := hchk u hu v hv
    ext d; rw [coeff_rhsEntry_eq]
    by_cases hmem : ∃ c, (d, c) ∈ polyTable.getD (u * k + v) []
    · obtain ⟨c, hc⟩ := hmem
      rw [coeff_sparseListToPoly_of_strict_sorted _ (hsort_uv u hu v hv) (d, c) hc]
      exact hsupp (d, c) hc
    · have hzero : (sparseListToPoly (polyTable.getD (u * k + v) [])).coeff d = 0 :=
        by_contra fun hnz ↦ hmem (exists_mem_of_coeff_sparseListToPoly_ne_zero hnz)
      rw [hzero]; symm; rw [rhsEntryCoeff, sumUnaryList_eq_sum]
      have h1 : boolOne (u == v && decide (d = 0)) = 0 := by
        by_cases huv : u = v
        · by_cases hd0 : d = 0
          · subst hd0
            rcases hdiag with hne | heq0
            · exact absurd huv (by simp_all)
            · have hsp0 := hzero; rw [coeff_sparseListToPoly] at hsp0
              rw [hsp0, rhsEntryCoeff] at heq0; omega
          · simp [hd0, boolOne]
        · simp [huv, boolOne]
      have h2 : ((List.range k).map fun w ↦
          if hasEdgeWit k adjBits spine u w = true then
            let ew := edgeWeightWit spine weights u w
            let q := polyTable.getD (w * k + v) []
            sumUnaryList ((q.filter fun dc ↦ decide (dc.1 + ew = d)).map Prod.snd)
          else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        rintro val hval
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hval
        rw [List.mem_range] at hw
        by_cases hed : hasEdgeWit k adjBits spine u w = true
        · simp only [hed, ↓reduceIte, sumUnaryList_eq_sum, List.sum_eq_zero_iff, List.mem_map,
            List.mem_filter, decide_eq_true_eq]
          rintro c ⟨dc, ⟨hdc1, hdc2⟩, rfl⟩
          rcases hnbr w hw with hno | hchk_w
          · rw [hno] at hed; cases hed
          · have hsum_eq := hchk_w dc hdc1
            have hz_sp : sparsePolyCoeff (polyTable.getD (u * k + v) []) d = 0 := by
              rwa [← coeff_sparseListToPoly]
            have hrhs_le : dc.2 ≤ rhsEntryCoeff k adjBits spine weights polyTable u v
                (dc.1 + edgeWeightWit spine weights u w) := by
              rw [rhsEntryCoeff, sumUnaryList_eq_sum]; dsimp only
              have hc1 : dc.2 ≤ List.sum (List.map Prod.snd ((polyTable.getD (w * k + v) []).filter
                  fun dc' ↦ decide (dc'.1 + edgeWeightWit spine weights u w =
                    dc.1 + edgeWeightWit spine weights u w))) :=
                List.le_sum_of_mem (List.mem_map.mpr ⟨dc, List.mem_filter.mpr ⟨hdc1, by simp⟩, rfl⟩)
              have hc2 : sumUnaryList (((polyTable.getD (w * k + v) []).filter
                  fun dc' ↦ decide (dc'.1 + edgeWeightWit spine weights u w =
                    dc.1 + edgeWeightWit spine weights u w)).map Prod.snd) ≤
                  List.sum ((List.range k).map fun w' ↦
                    if hasEdgeWit k adjBits spine u w' = true then
                      sumUnaryList (((polyTable.getD (w' * k + v) []).filter
                        fun dc' ↦ decide (dc'.1 + edgeWeightWit spine weights u w' =
                          dc.1 + edgeWeightWit spine weights u w)).map Prod.snd)
                    else 0) :=
                List.le_sum_of_mem (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, by simp [hed]⟩)
              rw [sumUnaryList_eq_sum] at hc2; omega
            rw [hdc2] at hsum_eq hrhs_le; omega
        · simp [Bool.eq_false_iff.mpr hed]
      omega
  · intro heq
    simp only [checkPolyFixedPoint, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    intro u hu v hv
    refine ⟨⟨fun dc hdc ↦ ?_, ?_⟩, fun w hw ↦ ?_⟩
    · have h1 := congrArg (fun p ↦ p.coeff dc.1) (heq u hu v hv)
      rwa [coeff_sparseListToPoly_of_strict_sorted _ (hsort_uv u hu v hv) dc hdc,
        coeff_rhsEntry_eq] at h1
    · by_cases hduv : u = v
      · refine Or.inr ?_
        have h1 := congrArg (fun p ↦ p.coeff 0) (heq u hu v hv)
        rwa [coeff_sparseListToPoly, coeff_rhsEntry_eq] at h1
      · exact Or.inl (by simp [hduv])
    · by_cases hed : hasEdgeWit k adjBits spine u w = true
      · refine Or.inr fun dc _ ↦ ?_
        have h1 := congrArg (fun p ↦ p.coeff (dc.1 + edgeWeightWit spine weights u w))
          (heq u hu v hv)
        rwa [coeff_sparseListToPoly, coeff_rhsEntry_eq] at h1
      · exact Or.inl (Bool.eq_false_iff.mpr hed)

private lemma checkCountsMatch_eq_true_iff (k : ℕ) (adjBits : List Bool) (as : List ℕ)
    (polyTable : List (List (ℕ × ℕ))) (has_pos : ∀ a ∈ as, 1 ≤ a)
    (hpos_pt : ∀ p ∈ polyTable, ∀ dc ∈ p, 1 ≤ dc.2)
    (hlen_pt : polyTable.length = k * k) :
    checkCountsMatch k adjBits as polyTable = true ↔
      ∀ a : ℕ, 1 ≤ a →
        (∑ u ∈ Finset.range k, if witIsMin k adjBits u = true then
          ∑ v ∈ Finset.range k, if witIsMax k adjBits v = true then
            (sparseListToPoly (polyTable.getD (u * k + v) [])).coeff (a - 1)
          else 0
        else 0) = as.count a := by
  simp only [checkCountsMatch, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hsupp⟩ a ha
    rw [← totalMinMaxCoeff_eq_sum k adjBits polyTable ha]
    by_cases hmem : a ∈ as
    · exact hm a hmem
    · rw [List.count_eq_zero.mpr hmem, totalMinMaxCoeff_eq_sum k adjBits polyTable ha]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      by_cases hmin : witIsMin k adjBits u = true
      · simp only [hmin, ↓reduceIte]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        by_cases hmax : witIsMax k adjBits v = true
        · simp only [hmax, ↓reduceIte]
          by_contra hnz
          obtain ⟨c, hc⟩ := exists_mem_of_coeff_sparseListToPoly_ne_zero hnz
          rcases hsupp u (Finset.mem_range.mp hu) with hno | hv_supp
          · rw [show isMinVert k adjBits u = witIsMin k adjBits u from rfl, hmin] at hno
            cases hno
          · rcases hv_supp v (Finset.mem_range.mp hv) with hno | hdc_supp
            · rw [show isMaxVert k adjBits v = witIsMax k adjBits v from rfl, hmax] at hno
              cases hno
            · obtain ⟨b, hb_mem, hb_eq⟩ := hdc_supp (a - 1, c) hc
              have hba : b = a := by omega
              subst hba; exact hmem hb_mem
        · simp [hmax]
      · simp [hmin]
  · intro hall
    refine ⟨fun a ha ↦ ?_, fun u hu ↦ ?_⟩
    · have h1 := has_pos a ha
      rw [totalMinMaxCoeff_eq_sum k adjBits polyTable h1]; exact hall a h1
    · by_cases hmin : isMinVert k adjBits u = true
      · refine Or.inr fun v hv ↦ ?_
        by_cases hmax : isMaxVert k adjBits v = true
        · refine Or.inr fun dc hdc ↦ ?_
          have hidx : u * k + v < polyTable.length := by rw [hlen_pt]; nlinarith
          have hp_mem : polyTable.getD (u * k + v) [] ∈ polyTable := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; simp
          have hdc_pos : 1 ≤ dc.2 := hpos_pt _ hp_mem dc hdc
          have hterm : 0 < (sparseListToPoly (polyTable.getD (u * k + v) [])).coeff dc.1 := by
            rw [coeff_sparseListToPoly, sparsePolyCoeff, sumUnaryList_eq_sum]
            have hle : dc.2 ≤ List.sum (List.map Prod.snd ((polyTable.getD (u * k + v) []).filter
                (fun x : ℕ × ℕ ↦ decide (x.1 = dc.1)))) :=
              List.le_sum_of_mem (List.mem_map.mpr ⟨dc, List.mem_filter.mpr ⟨hdc, by simp⟩, rfl⟩)
            omega
          let f : ℕ → ℕ → ℕ := fun u' v' ↦ if witIsMax k adjBits v' = true then
            (sparseListToPoly (polyTable.getD (u' * k + v') [])).coeff dc.1 else 0
          let g : ℕ → ℕ := fun u' ↦
            if witIsMin k adjBits u' = true then ∑ v' ∈ Finset.range k, f u' v' else 0
          have hle_v : f u v ≤ ∑ v' ∈ Finset.range k, f u v' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hv)
          have hle_u : ∑ v' ∈ Finset.range k, f u v' ≤ ∑ u' ∈ Finset.range k, g u' := by
            simpa [g, witIsMin, hmin] using
              Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hu)
          have hpos_sum : 0 < ∑ u' ∈ Finset.range k, g u' := by
            have : f u v = (sparseListToPoly (polyTable.getD (u * k + v) [])).coeff dc.1 := by
              simp [f, witIsMax, hmax]
            omega
          have hc := hall (dc.1 + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hc; rw [hc] at hpos_sum
          exact ⟨dc.1 + 1, List.count_pos_iff.mp hpos_sum, rfl⟩
        · exact Or.inl (Bool.eq_false_iff.mpr hmax)
      · exact Or.inl (Bool.eq_false_iff.mpr hmin)

/-- Exact characterization of `verifyValidation (xs, w) = true`. -/
theorem verifyValidation_eq_true_iff (xs : List ℕ) (w : ValidationWitness) :
    verifyValidation (xs, w) = true ↔
      ∃ (t : ℕ) (as : List ℕ), xs = t :: as ∧ 1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ t ∧
        ((Multiset.ofList as).sup + as.length ≤ t + 1 ∨
          (1 ≤ w.1 ∧ w.1 ≤ 3 * as.length - 1 ∧
          (∀ u < w.1, witLe w.1 w.2.1 u u = true) ∧
          (∀ u < w.1, ∀ v < w.1,
            witLe w.1 w.2.1 u v = true → witLe w.1 w.2.1 v u = true → u = v) ∧
          (∀ u < w.1, ∀ v < w.1, ∀ z < w.1,
            witLe w.1 w.2.1 u v = true → witLe w.1 w.2.1 v z = true →
              witLe w.1 w.2.1 u z = true) ∧
          1 ≤ w.2.2.1.length ∧ w.2.2.1.length ≤ w.1 ∧ (∀ u ∈ w.2.2.1, u < w.1) ∧
          w.2.2.2.1.length = w.2.2.1.length - 1 ∧
          (∀ wt ∈ w.2.2.2.1, 1 ≤ wt ∧ wt ≤ (Multiset.ofList as).sup) ∧
          w.1 + w.2.2.2.1.sum ≤ t + w.2.2.2.1.length ∧
          witIsMin w.1 w.2.1 (w.2.2.1.getD 0 0) = true ∧
          witIsMax w.1 w.2.1 (w.2.2.1.getD (w.2.2.1.length - 1) 0) = true ∧
          (∀ i < w.2.2.1.length - 1,
            let u := w.2.2.1.getD i 0
            let v := w.2.2.1.getD (i + 1) 0
            let wt := w.2.2.2.1.getD i 0
            witLe w.1 w.2.1 u v = true ∧ u ≠ v ∧
              (2 ≤ wt ∨ ∀ z < w.1, ¬ (witLe w.1 w.2.1 u z = true ∧ u ≠ z ∧
                witLe w.1 w.2.1 z v = true ∧ z ≠ v))) ∧
          w.2.2.2.2.length = w.1 * w.1 ∧
          (∀ p ∈ w.2.2.2.2, p.length ≤ as.length ∧
            (∀ dc ∈ p, dc.1 < (Multiset.ofList as).sup ∧ 1 ≤ dc.2 ∧ dc.2 ≤ as.length) ∧
            ∀ i < p.length - 1, (p.getD i (0, 0)).1 < (p.getD (i + 1) (0, 0)).1) ∧
          (∀ u < w.1, ∀ v < w.1,
            sparseListToPoly (w.2.2.2.2.getD (u * w.1 + v) []) =
              (if u = v then 1 else 0) +
                ∑ x ∈ Finset.range w.1,
                  if witHasEdge w.1 w.2.1 w.2.2.1 u x = true then
                    Polynomial.monomial (witEdgeWeight w.2.2.1 w.2.2.2.1 u x) 1 *
                      sparseListToPoly (w.2.2.2.2.getD (x * w.1 + v) [])
                  else 0) ∧
          ∀ a : ℕ, 1 ≤ a →
            (∑ u ∈ Finset.range w.1, if witIsMin w.1 w.2.1 u = true then
              ∑ v ∈ Finset.range w.1, if witIsMax w.1 w.2.1 v = true then
                (sparseListToPoly (w.2.2.2.2.getD (u * w.1 + v) [])).coeff (a - 1)
              else 0
            else 0) = as.count a)) := by
  constructor
  · intro h
    unfold verifyValidation at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨hlen, ht⟩, has⟩, hbranch⟩
    cases xs with
    | nil => simp at hlen
    | cons t as =>
      simp only [List.length_cons, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
        maxNatList_eq_sup] at hlen ht has hbranch
      refine ⟨t, as, rfl, by omega, has, ht, ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbranch
      rcases hbranch with htriv | hcomp
      · exact Or.inl htriv
      · refine Or.inr ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomp
        obtain ⟨⟨⟨⟨⟨⟨hk1, hk3⟩, hpos_ax⟩, hsp_wt⟩, hpt_wf⟩, hfp⟩, hcnt⟩ := hcomp
        obtain ⟨hr, ha, htr⟩ := (checkPosetAxioms_eq_true_iff w.1 w.2.1).mp hpos_ax
        obtain ⟨hpt_len, hpt_prop⟩ :=
          (checkPolyTableWellFormed_eq_true_iff w.1 as.length (Multiset.ofList as).sup
            w.2.2.2.2).mp hpt_wf
        simp only [checkSpineAndWeights, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          beq_iff_eq, sumNatList_eq_sum, List.mem_range] at hsp_wt
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp1, hspk⟩, hsp_lt⟩, hwt_len⟩, hwt_b⟩, hcard_b⟩, hmin⟩, hmax⟩, hsteps⟩ :=
          hsp_wt
        have hfp' := (checkPolyFixedPoint_eq_true_iff w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
          (fun p hp ↦ (hpt_prop p hp).2.2) hpt_len).mp hfp
        have hcnt' := (checkCountsMatch_eq_true_iff w.1 w.2.1 as w.2.2.2.2 has
          (fun p hp dc hdc ↦ (hpt_prop p hp).2.1 dc hdc |>.2.1) hpt_len).mp hcnt
        refine ⟨hk1, hk3, hr, ha, htr, hsp1, hspk, hsp_lt, hwt_len, hwt_b, hcard_b, hmin, hmax,
          fun i hi ↦ ?_, hpt_len, hpt_prop, hfp', hcnt'⟩
        have hst := hsteps i hi
        simp only [ltRel, covRel, leRel, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_false,
          List.mem_range] at hst
        exact ⟨hst.1.1, hst.1.2, hst.2.imp id fun hcov z hz ⟨h1, h2, h3, h4⟩ ↦
          hcov.2 z hz ⟨⟨h1, h2⟩, h3, h4⟩⟩
  · rintro ⟨t, as, rfl, has_len, has_pos, ht, hbranch⟩
    unfold verifyValidation
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_cons,
      List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, maxNatList_eq_sup,
      Bool.or_eq_true]
    refine ⟨⟨⟨by omega, ht⟩, has_pos⟩, ?_⟩
    rcases hbranch with htriv | ⟨hk1, hk3, hr, ha, htr, hsp1, hspk, hsp_lt, hwt_len, hwt_b,
        hcard_b, hmin, hmax, hsteps, hpt_len, hpt_prop, hfp', hcnt'⟩
    · exact Or.inl htriv
    · refine Or.inr ?_
      have hpos_ax := (checkPosetAxioms_eq_true_iff w.1 w.2.1).mpr ⟨hr, ha, htr⟩
      have hpt_wf := (checkPolyTableWellFormed_eq_true_iff w.1 as.length
        (Multiset.ofList as).sup w.2.2.2.2).mpr ⟨hpt_len, hpt_prop⟩
      have hsp_wt : checkSpineAndWeights w.1 (Multiset.ofList as).sup t w.2.1 w.2.2.1 w.2.2.2.1 =
          true := by
        simp only [checkSpineAndWeights, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          beq_iff_eq, sumNatList_eq_sum, List.mem_range]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨hsp1, hspk⟩, hsp_lt⟩, hwt_len⟩, hwt_b⟩, hcard_b⟩, hmin⟩, hmax⟩,
          fun i hi ↦ ?_⟩
        obtain ⟨h1, h2, h3⟩ := hsteps i hi
        simp only [ltRel, covRel, leRel, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_false,
          List.mem_range] at h1 h2 h3 ⊢
        exact ⟨⟨h1, h2⟩, h3.imp id fun hcov ↦ ⟨⟨h1, h2⟩, fun z hz ⟨⟨h1', h2'⟩, h3', h4'⟩ ↦
          hcov z hz ⟨h1', h2', h3', h4'⟩⟩⟩
      have hfp := (checkPolyFixedPoint_eq_true_iff w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
        (fun p hp ↦ (hpt_prop p hp).2.2) hpt_len).mpr hfp'
      have hcnt := (checkCountsMatch_eq_true_iff w.1 w.2.1 as w.2.2.2.2 has_pos
        (fun p hp dc hdc ↦ (hpt_prop p hp).2.1 dc hdc |>.2.1) hpt_len).mpr hcnt'
      exact ⟨⟨⟨⟨⟨⟨hk1, hk3⟩, hpos_ax⟩, hsp_wt⟩, hpt_wf⟩, hfp⟩, hcnt⟩

end Papers.arxiv_2305_17541
