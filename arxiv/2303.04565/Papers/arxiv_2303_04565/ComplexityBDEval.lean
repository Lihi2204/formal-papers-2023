module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import Papers.arxiv_2303_04565.ComplexityEncoding
public import Papers.arxiv_2303_04565.ComplexityScanners

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2303_04565.ComplexityBinaryArith
import Papers.arxiv_2303_04565.ComplexityTranslations

/-!
# Right-to-Left Polish Evaluator for Belnap–Dunn Subformulas in Witness Strings

This module defines a polynomial-time stack evaluator `evalBDInWitness` that evaluates any
Polish-encoded Belnap–Dunn subformula inside a unary token stream against a candidate truth-table
world slice of a witness bit-string, and proves its exact agreement with `bdEvalPair`.

## Main declarations

- `Papers.«arxiv-2303.04565».wsOfWit`: world truth-table valuation extracted from a witness string.
- `Papers.«arxiv-2303.04565».evalBDInWitness`: polynomial-time right-to-left Polish evaluator.
- `Papers.«arxiv-2303.04565».evalBDInWitness_spec`: exact semantic equivalence with `bdEvalPair`.
- `Papers.«arxiv-2303.04565».computableInPolyTime_evalBDInWitness`: polynomial-time computability.

## Source correspondence

Supports the $\mathrm{NP}$-membership witness verification of Theorem 5
(`\label{theorem:npcompleteness}`, `main.tex` lines 486–492).

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

open Computability

/-- Truth-table valuation `(v⁺(p), v⁻(p))` of world `k` encoded in witness bit-string `w`. -/
def wsOfWit (L w : List Bool) (k : ℕ) (i : Fin L.length) : Bool × Bool :=
  (w.getD (k * (2 * L.length) + 2 * i.1) false,
   w.getD (k * (2 * L.length) + 2 * i.1 + 1) false)

lemma wsOfWit_def (L w : List Bool) (k : ℕ) (i : Fin L.length) :
    wsOfWit L w k i =
      (w.getD (k * (2 * L.length) + 2 * i.1) false,
       w.getD (k * (2 * L.length) + 2 * i.1 + 1) false) := rfl

/-- Parity predicate testing whether token index `m` is the variable operand of `[0, p]` inside
the `BDForm ℕ` subformula starting at `bdStart`. -/
def bdIsOperand (L : List Bool) (bdStart : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => if bdStart ≤ m ∧ nthUnaryToken L m = 0 then !bdIsOperand L bdStart m else false

private lemma bdIsOperand_self (L : List Bool) (bdStart : ℕ) :
    bdIsOperand L bdStart bdStart = false := by
  cases bdStart with
  | zero => rfl
  | succ m =>
      dsimp only [bdIsOperand]; rw [ite_eq_right_iff.mpr (by omega)]

private lemma bdIsOperand_append_bdFormTokens (L : List Bool) (bdStart : ℕ) :
    ∀ (φ : BDForm ℕ) (pre rest : List ℕ),
      L = (pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat →
      bdStart ≤ pre.length →
      bdIsOperand L bdStart pre.length = false →
      bdIsOperand L bdStart (pre ++ bdFormTokens φ).length = false
  | .var p, pre, rest, hL, hle, hz => by
      have hlen : (pre ++ bdFormTokens (.var p)).length = pre.length + 1 + 1 := by simp
      rw [hlen]; dsimp only [bdIsOperand]
      have h0 : nthUnaryToken L pre.length = 0 := by
        rw [hL, nthUnaryToken_flatMap_encodeUnaryNat]; simp [List.getD_eq_getElem?_getD]
      have hp : nthUnaryToken L (pre.length + 1) = p := by
        rw [hL, nthUnaryToken_flatMap_encodeUnaryNat]; simp [List.getD_eq_getElem?_getD]
      by_cases hp0 : p = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hp.trans hp0⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hle, h0⟩ h), hz]; rfl
      · rw [ite_eq_right_iff.mpr (fun (h : bdStart ≤ pre.length + 1 ∧
          nthUnaryToken L (pre.length + 1) = 0) ↦ absurd (hp.symm.trans h.2) hp0)]
  | .neg φ, pre, rest, hL, hle, _ => by
      have hstep1 : bdIsOperand L bdStart (pre ++ [1]).length = false := by
        have hlen : (pre ++ [1]).length = pre.length + 1 := by simp
        rw [hlen]; dsimp only [bdIsOperand]
        have h1 : nthUnaryToken L pre.length = 1 := by
          rw [hL, nthUnaryToken_flatMap_encodeUnaryNat]; simp [List.getD_eq_getElem?_getD]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hsub := bdIsOperand_append_bdFormTokens L bdStart φ (pre ++ [1]) rest
        (by simpa [List.append_assoc] using hL) (by simp; omega) hstep1
      simpa [List.append_assoc] using hsub
  | .conj φ ψ, pre, rest, hL, hle, _ => by
      have hstep2 : bdIsOperand L bdStart (pre ++ [2]).length = false := by
        have hlen : (pre ++ [2]).length = pre.length + 1 := by simp
        rw [hlen]; dsimp only [bdIsOperand]
        have h2 : nthUnaryToken L pre.length = 2 := by
          rw [hL, nthUnaryToken_flatMap_encodeUnaryNat]; simp [List.getD_eq_getElem?_getD]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hsub1 := bdIsOperand_append_bdFormTokens L bdStart φ (pre ++ [2])
        (bdFormTokens ψ ++ rest) (by simpa [List.append_assoc] using hL) (by simp; omega) hstep2
      have hsub2 := bdIsOperand_append_bdFormTokens L bdStart ψ (pre ++ [2] ++ bdFormTokens φ)
        rest (by simpa [List.append_assoc] using hL) (by simp; omega) hsub1
      simpa [List.append_assoc] using hsub2
  | .disj φ ψ, pre, rest, hL, hle, _ => by
      have hstep3 : bdIsOperand L bdStart (pre ++ [3]).length = false := by
        have hlen : (pre ++ [3]).length = pre.length + 1 := by simp
        rw [hlen]; dsimp only [bdIsOperand]
        have h3 : nthUnaryToken L pre.length = 3 := by
          rw [hL, nthUnaryToken_flatMap_encodeUnaryNat]; simp [List.getD_eq_getElem?_getD]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hsub1 := bdIsOperand_append_bdFormTokens L bdStart φ (pre ++ [3])
        (bdFormTokens ψ ++ rest) (by simpa [List.append_assoc] using hL) (by simp; omega) hstep3
      have hsub2 := bdIsOperand_append_bdFormTokens L bdStart ψ (pre ++ [3] ++ bdFormTokens φ)
        rest (by simpa [List.append_assoc] using hL) (by simp; omega) hsub1
      simpa [List.append_assoc] using hsub2

private lemma computableInPolyTime_bdIsOperand :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ bdIsOperand q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have h1 : ComputableInPolyTime encStep (encodeProdList enc unaryUnit) Prod.fst := pfst
  have h2 : ComputableInPolyTime (encodeProdList enc unaryUnit) enc Prod.fst := pfst
  have h3 : ComputableInPolyTime enc (encodeProdList (id : List Bool → List Bool) unaryUnit)
      Prod.fst := pfst
  have hL : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun p ↦ p.1.1.1.1) :=
    h1.comp (h2.comp (h3.comp pfst))
  have hbd : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.1.1.2) :=
    h1.comp (h2.comp (h3.comp psnd))
  have hi : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.2) := h1.comp psnd
  have hacc : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.1.1.1.2 ≤ p.1.2 ∧ nthUnaryToken p.1.1.1.1 p.1.2 = 0 then [!(p.2.headD false)]
      else [false]
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    (pite (pand (ple hbd hi) (peq (ptok hL hi) (pconst 0)))
      (pcons (pnot (hacc.comp computableInPolyTime_list_headD)) (pconst []))
      (pconst [false])).of_eq fun p ↦ by
      simp [step, decide_eq_true_eq]
  have hbound : ∀ (q : (List Bool × ℕ) × ℕ) (j : ℕ), j ≤ q.2 →
      (iterUnary step (fun _ ↦ [false]) q j).length ≤
        (Polynomial.C 1 * Polynomial.X + Polynomial.C 1).eval (enc q).length := by
    intro q j _
    have h1 : (iterUnary step (fun _ ↦ [false]) q j).length = 1 := by
      cases j with
      | zero => simp [iterUnary_zero]
      | succ j => rw [iterUnary_succ]; dsimp only [step]; split_ifs <;> rfl
    dsimp only [enc]
    simp only [h1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_encodeProdList, id_eq, length_unaryUnit]
    omega
  refine ((psnd.iterate_unary (pconst [false]) hstep _ hbound).comp
    computableInPolyTime_list_headD).of_eq fun q ↦ ?_
  suffices h : ∀ m : ℕ, iterUnary step (fun _ ↦ [false]) q m = [bdIsOperand q.1.1 q.1.2 m] by
    simp [h q.2]
  intro m
  induction m with
  | zero => simp [iterUnary_zero, bdIsOperand]
  | succ m ih =>
      rw [iterUnary_succ]; dsimp only [step, bdIsOperand]; rw [ih]; split_ifs <;> rfl

/-- Single right-to-left stack step of the Polish evaluator for `BDForm ℕ` subformulas. -/
def bdEvalStep (p : (((List Bool × List Bool) × (ℕ × ℕ)) × ℕ) × List Bool) :
    List Bool :=
  let L := p.1.1.1.1; let w := p.1.1.1.2; let k := p.1.1.2.1
  let bdStart := p.1.1.2.2; let j := p.1.2; let s := p.2
  let d := bdTokenLen L bdStart
  let idx := bdStart + d - 1 - j
  let u := nthUnaryToken L idx
  if bdIsOperand L bdStart idx then
    let pos := if u < L.length then w.getD (k * (2 * L.length) + 2 * u) false else false
    let neg := if u < L.length then w.getD (k * (2 * L.length) + 2 * u + 1) false else false
    pos :: neg :: s
  else if u = 1 then
    s.getD 1 false :: s.headD false ::
      (List.range (s.length - 2)).map (fun i ↦ s.getD (2 + i) false)
  else if u = 2 then
    (s.headD false && s.getD 2 false) :: (s.getD 1 false || s.getD 3 false) ::
      (List.range (s.length - 4)).map (fun i ↦ s.getD (4 + i) false)
  else if u = 3 then
    (s.headD false || s.getD 2 false) :: (s.getD 1 false && s.getD 3 false) ::
      (List.range (s.length - 4)).map (fun i ↦ s.getD (4 + i) false)
  else s

/-- Right-to-left Polish evaluator for the `BDForm ℕ` subformula starting at token `bdStart` of
`L` under world `k` of witness `w`. -/
def evalBDInWitness (L w : List Bool) (k bdStart : ℕ) : Bool :=
  (iterUnary bdEvalStep (fun _ ↦ []) ((L, w), (k, bdStart)) (bdTokenLen L bdStart)).headD false

/-- Dropping `m` elements of a list equals indexing at `m + i` over `List.range (s.length - m)`. -/
lemma drop_eq_range_map (s : List Bool) (m : ℕ) :
    (List.range (s.length - m)).map (fun i ↦ s.getD (m + i) false) = s.drop m := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m + i < s.length)]

private lemma iterUnary_bdEvalStep_exact (L w : List Bool) (k bdStart d : ℕ)
    (hd : bdTokenLen L bdStart = d) :
    ∀ (φ : BDForm ℕ) (pre rest : List ℕ) (j : ℕ) (stk : List Bool)
      (initFn : (List Bool × List Bool) × (ℕ × ℕ) → List Bool),
      L = (pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat →
      bdStart ≤ pre.length →
      bdIsOperand L bdStart pre.length = false →
      bdStart + d = pre.length + (bdFormTokens φ).length + j →
      initFn ((L, w), (k, bdStart)) = stk →
      iterUnary (fun q ↦ bdEvalStep ((q.1.1, j + q.1.2), q.2)) initFn
        ((L, w), (k, bdStart)) (bdFormTokens φ).length =
        (bdEvalPair L.length (wsOfWit L w k) φ).1 ::
          (bdEvalPair L.length (wsOfWit L w k) φ).2 :: stk
  | .var v, pre, rest, j, stk, initFn, hL, hle, hz, hpos, hinit => by
      rw [bdFormTokens_var, List.length_cons, List.length_singleton,
        show 1 + 1 = 1 + 1 from rfl, iterUnary_add]
      have hget0 : (pre ++ bdFormTokens (.var v) ++ rest).getD pre.length 0 = 0 := by
        simp [List.getD_eq_getElem?_getD]
      have hget1 : (pre ++ bdFormTokens (.var v) ++ rest).getD (pre.length + 1) 0 = v := by
        simp [List.getD_eq_getElem?_getD]
      have hu0 : nthUnaryToken L pre.length = 0 := by
        rw [hL, nthUnaryToken_flatMap_encodeUnaryNat, hget0]
      have hu1 : nthUnaryToken L (pre.length + 1) = v := by
        rw [hL, nthUnaryToken_flatMap_encodeUnaryNat, hget1]
      have hs1 : iterUnary (fun q ↦ bdEvalStep ((q.1.1, j + q.1.2), q.2)) initFn
          ((L, w), (k, bdStart)) 1 =
          (bdEvalPair L.length (wsOfWit L w k) (.var v)).1 ::
            (bdEvalPair L.length (wsOfWit L w k) (.var v)).2 :: stk := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [bdEvalStep]
        have hidx : bdStart + bdTokenLen L bdStart - 1 - (j + 0) = pre.length + 1 := by
          rw [hd]; simp at hpos; omega
        have hz1 : bdIsOperand L bdStart (pre.length + 1) = true := by
          dsimp only [bdIsOperand]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hle, hu0⟩ h), hz]; rfl
        rw [hidx, hz1, hu1]
        simp only [↓reduceIte, bdEvalPair_var, wsOfWit]
        by_cases hvlt : v < L.length <;> simp [hvlt]
      rw [iterUnary_succ, iterUnary_zero, hs1]; dsimp only [bdEvalStep]
      have hidx : bdStart + bdTokenLen L bdStart - 1 - (j + 1) = pre.length := by
        rw [hd]; simp at hpos; omega
      rw [hidx, hz, hu0]
      rfl
  | .neg φ, pre, rest, j, stk, initFn, hL, hle, hz, hpos, hinit => by
      rw [bdFormTokens_neg, List.length_cons, iterUnary_add]
      have hget : (pre ++ bdFormTokens φ.neg ++ rest).getD pre.length 0 = 1 := by
        simp [List.getD_eq_getElem?_getD]
      have hu : nthUnaryToken L pre.length = 1 := by
        rw [hL, nthUnaryToken_flatMap_encodeUnaryNat, hget]
      have hz1 : bdIsOperand L bdStart (pre ++ [1]).length = false := by
        have hlen : (pre ++ [1]).length = pre.length + 1 := by simp
        rw [hlen]; dsimp only [bdIsOperand]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hrec := iterUnary_bdEvalStep_exact L w k bdStart d hd φ (pre ++ [1]) rest j stk initFn
        (by simpa [List.append_assoc] using hL) (by simp; omega) hz1
        (by simp at hpos ⊢; omega) hinit
      rw [iterUnary_succ, iterUnary_zero, Nat.add_zero, hrec]; dsimp only [bdEvalStep]
      have hidx : bdStart + bdTokenLen L bdStart - 1 - (j + (bdFormTokens φ).length) =
          pre.length := by rw [hd]; simp at hpos; omega
      rw [hidx, hz, hu, drop_eq_range_map]
      simp [bdEvalPair_neg]
  | .conj φ ψ, pre, rest, j, stk, initFn, hL, hle, hz, hpos, hinit => by
      rw [bdFormTokens_conj, List.length_cons, List.length_append,
        show (bdFormTokens φ).length + (bdFormTokens ψ).length + 1 =
          (bdFormTokens ψ).length + ((bdFormTokens φ).length + 1) by omega,
        iterUnary_add, iterUnary_add]
      have hstepEq : (fun r : (((List Bool × List Bool) × ℕ × ℕ) × ℕ) × List Bool ↦
          bdEvalStep ((r.1.1, j + ((bdFormTokens ψ).length + r.1.2)), r.2)) =
          (fun r ↦ bdEvalStep ((r.1.1, (j + (bdFormTokens ψ).length) + r.1.2), r.2)) :=
        funext fun r ↦ by simp [Nat.add_assoc]
      rw [hstepEq]
      have hget : (pre ++ bdFormTokens (φ.conj ψ) ++ rest).getD pre.length 0 = 2 := by
        simp [List.getD_eq_getElem?_getD]
      have hu : nthUnaryToken L pre.length = 2 := by
        rw [hL, nthUnaryToken_flatMap_encodeUnaryNat, hget]
      have hz1 : bdIsOperand L bdStart (pre ++ [2]).length = false := by
        have hlen : (pre ++ [2]).length = pre.length + 1 := by simp
        rw [hlen]; dsimp only [bdIsOperand]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hz2 := bdIsOperand_append_bdFormTokens L bdStart φ (pre ++ [2])
        (bdFormTokens ψ ++ rest) (by simpa [List.append_assoc] using hL) (by simp; omega) hz1
      have hrec2 := iterUnary_bdEvalStep_exact L w k bdStart d hd ψ
        (pre ++ [2] ++ bdFormTokens φ) rest j stk initFn
        (by simpa [List.append_assoc] using hL) (by simp; omega) hz2
        (by simp at hpos ⊢; omega) hinit
      have hrec1 := iterUnary_bdEvalStep_exact L w k bdStart d hd φ
        (pre ++ [2]) (bdFormTokens ψ ++ rest) (j + (bdFormTokens ψ).length)
        ((bdEvalPair L.length (wsOfWit L w k) ψ).1 ::
          (bdEvalPair L.length (wsOfWit L w k) ψ).2 :: stk)
        (fun y ↦ iterUnary (fun q ↦ bdEvalStep ((q.1.1, j + q.1.2), q.2)) initFn y
          (bdFormTokens ψ).length)
        (by simpa [List.append_assoc] using hL) (by simp; omega) hz1
        (by simp at hpos ⊢; omega) hrec2
      rw [iterUnary_succ, iterUnary_zero, Nat.add_zero, hrec1]; dsimp only [bdEvalStep]
      have hidx : bdStart + bdTokenLen L bdStart - 1 -
          (j + ((bdFormTokens ψ).length + (bdFormTokens φ).length)) = pre.length := by
        rw [hd]; simp at hpos; omega
      rw [hidx, hz, hu]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      rw [drop_eq_range_map (_ :: _ :: _ :: _ :: stk) 4]
      simp [bdEvalPair_conj]
  | .disj φ ψ, pre, rest, j, stk, initFn, hL, hle, hz, hpos, hinit => by
      rw [bdFormTokens_disj, List.length_cons, List.length_append,
        show (bdFormTokens φ).length + (bdFormTokens ψ).length + 1 =
          (bdFormTokens ψ).length + ((bdFormTokens φ).length + 1) by omega,
        iterUnary_add, iterUnary_add]
      have hstepEq : (fun r : (((List Bool × List Bool) × ℕ × ℕ) × ℕ) × List Bool ↦
          bdEvalStep ((r.1.1, j + ((bdFormTokens ψ).length + r.1.2)), r.2)) =
          (fun r ↦ bdEvalStep ((r.1.1, (j + (bdFormTokens ψ).length) + r.1.2), r.2)) :=
        funext fun r ↦ by simp [Nat.add_assoc]
      rw [hstepEq]
      have hget : (pre ++ bdFormTokens (φ.disj ψ) ++ rest).getD pre.length 0 = 3 := by
        simp [List.getD_eq_getElem?_getD]
      have hu : nthUnaryToken L pre.length = 3 := by
        rw [hL, nthUnaryToken_flatMap_encodeUnaryNat, hget]
      have hz1 : bdIsOperand L bdStart (pre ++ [3]).length = false := by
        have hlen : (pre ++ [3]).length = pre.length + 1 := by simp
        rw [hlen]; dsimp only [bdIsOperand]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hz2 := bdIsOperand_append_bdFormTokens L bdStart φ (pre ++ [3])
        (bdFormTokens ψ ++ rest) (by simpa [List.append_assoc] using hL) (by simp; omega) hz1
      have hrec2 := iterUnary_bdEvalStep_exact L w k bdStart d hd ψ
        (pre ++ [3] ++ bdFormTokens φ) rest j stk initFn
        (by simpa [List.append_assoc] using hL) (by simp; omega) hz2
        (by simp at hpos ⊢; omega) hinit
      have hrec1 := iterUnary_bdEvalStep_exact L w k bdStart d hd φ
        (pre ++ [3]) (bdFormTokens ψ ++ rest) (j + (bdFormTokens ψ).length)
        ((bdEvalPair L.length (wsOfWit L w k) ψ).1 ::
          (bdEvalPair L.length (wsOfWit L w k) ψ).2 :: stk)
        (fun y ↦ iterUnary (fun q ↦ bdEvalStep ((q.1.1, j + q.1.2), q.2)) initFn y
          (bdFormTokens ψ).length)
        (by simpa [List.append_assoc] using hL) (by simp; omega) hz1
        (by simp at hpos ⊢; omega) hrec2
      rw [iterUnary_succ, iterUnary_zero, Nat.add_zero, hrec1]; dsimp only [bdEvalStep]
      have hidx : bdStart + bdTokenLen L bdStart - 1 -
          (j + ((bdFormTokens ψ).length + (bdFormTokens φ).length)) = pre.length := by
        rw [hd]; simp at hpos; omega
      rw [hidx, hz, hu]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      rw [drop_eq_range_map (_ :: _ :: _ :: _ :: stk) 4]
      simp [bdEvalPair_disj]

/-- Evaluating the `BDForm ℕ` subformula at `pre.length` in `L` under world `k` of `w` agrees
with `bdEvalPair L.length (wsOfWit L w k) φ`. -/
lemma evalBDInWitness_spec (φ : BDForm ℕ) (pre rest : List ℕ) (w : List Bool) (k : ℕ) :
    let L := (pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat
    evalBDInWitness L w k pre.length = (bdEvalPair L.length (wsOfWit L w k) φ).1 := by
  dsimp only [evalBDInWitness]
  have hd := bdTokenLen_spec φ pre rest; rw [hd]
  have h1 := iterUnary_bdEvalStep_exact
    ((pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat) w k pre.length (bdFormTokens φ).length
    hd φ pre rest 0 [] (fun _ ↦ []) rfl (le_refl _) (bdIsOperand_self _ _) (by omega) rfl
  simp only [Nat.zero_add] at h1; rw [h1]; rfl

lemma pstepFst4 {α β γ : Type} (ea : α → List Bool) {ebΓ : Type} [Finite ebΓ]
    (eb : β → List ebΓ) (ec : γ → List Unit) : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1) := by
  have h1 : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec) (id : List Bool → List Bool))
      (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec) Prod.fst := pfst
  have h2 : ComputableInPolyTime
      (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec)
      (encodeProdList (encodeProdList (id : List Bool → List Bool) ea) eb) Prod.fst := pfst
  have h3 : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) ea) eb)
      (encodeProdList (id : List Bool → List Bool) ea) Prod.fst := pfst
  exact h1.comp (h2.comp (h3.comp pfst))

lemma pstepSnd4 {α β γ : Type} (ea : α → List Bool) {ebΓ : Type} [Finite ebΓ]
    (eb : β → List ebΓ) (ec : γ → List Unit) : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec) (id : List Bool → List Bool))
      ea (fun q ↦ q.1.1.1.2) := by
  have h1 : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec) (id : List Bool → List Bool))
      (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec) Prod.fst := pfst
  have h2 : ComputableInPolyTime
      (encodeProdList (encodeProdList
        (encodeProdList (id : List Bool → List Bool) ea) eb) ec)
      (encodeProdList (encodeProdList (id : List Bool → List Bool) ea) eb) Prod.fst := pfst
  have h3 : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) ea) eb)
      (encodeProdList (id : List Bool → List Bool) ea) Prod.fst := pfst
  exact h1.comp (h2.comp (h3.comp psnd))

/-- Polynomial-time computability of `evalBDInWitness`. -/
lemma computableInPolyTime_evalBDInWitness :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q ↦ evalBDInWitness q.1.1 q.1.2 q.2.1 q.2.2) := by
  let enc := encodeProdList
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    (encodeProdList unaryUnit unaryUnit)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have h1 : ComputableInPolyTime encStep (encodeProdList enc unaryUnit) Prod.fst := pfst
  have h2 : ComputableInPolyTime (encodeProdList enc unaryUnit) enc Prod.fst := pfst
  have h3 : ComputableInPolyTime enc (encodeProdList unaryUnit unaryUnit) Prod.snd := psnd
  have hL := pstepFst4 (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hw := pstepSnd4 (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hk : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.1.2.1) :=
    h1.comp (h2.comp (h3.comp pfst))
  have hbdStart : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.1.2.2) :=
    h1.comp (h2.comp (h3.comp psnd))
  have hj : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := h1.comp psnd
  have hd : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ bdTokenLen q.1.1.1.1 q.1.1.2.2) :=
    (hL.prodMk hbdStart).comp computableInPolyTime_bdTokenLen
  have hidx : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ q.1.1.2.2 + bdTokenLen q.1.1.1.1 q.1.1.2.2 - 1 - q.1.2) :=
    psub (psub (padd hbdStart hd) (pconst 1)) hj
  have hz : ComputableInPolyTime encStep encodeBool
      (fun q ↦ bdIsOperand q.1.1.1.1 q.1.1.2.2
        (q.1.1.2.2 + bdTokenLen q.1.1.1.1 q.1.1.2.2 - 1 - q.1.2)) :=
    ((hL.prodMk hbdStart).prodMk hidx).comp computableInPolyTime_bdIsOperand
  have hu : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ nthUnaryToken q.1.1.1.1 (q.1.1.2.2 + bdTokenLen q.1.1.1.1 q.1.1.2.2 - 1 - q.1.2)) :=
    ptok hL hidx
  have hoff : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ q.1.1.2.1 * (2 * q.1.1.1.1.length) +
        2 * nthUnaryToken q.1.1.1.1
          (q.1.1.2.2 + bdTokenLen q.1.1.1.1 q.1.1.2.2 - 1 - q.1.2)) :=
    padd (pmul hk (pmul (pconst 2) (plen hL))) (pmul (pconst 2) hu)
  have hpos := pite (plt hu (plen hL)) (pgetD hw hoff) (pconst false)
  have hneg := pite (plt hu (plen hL)) (pgetD hw (padd hoff (pconst 1))) (pconst false)
  have hStk : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.2) := psnd
  have hs0 : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.headD false) :=
    hStk.comp computableInPolyTime_list_headD
  have hs1 : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.getD 1 false) :=
    pgetD hStk (pconst 1)
  have hs2 : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.getD 2 false) :=
    pgetD hStk (pconst 2)
  have hs3 : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.getD 3 false) :=
    pgetD hStk (pconst 3)
  have hdrop2 := pslice _ _ _ hStk (pconst 2) (psub (plen hStk) (pconst 2))
  have hdrop4 := pslice _ _ _ hStk (pconst 4) (psub (plen hStk) (pconst 4))
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) bdEvalStep :=
    (pite hz (pcons hpos (pcons hneg hStk))
      (pite (peq hu (pconst 1)) (pcons hs1 (pcons hs0 hdrop2))
        (pite (peq hu (pconst 2)) (pcons (pand hs0 hs2) (pcons (por hs1 hs3) hdrop4))
          (pite (peq hu (pconst 3)) (pcons (por hs0 hs2) (pcons (pand hs1 hs3) hdrop4))
            hStk)))).of_eq fun q ↦ by
      simp [bdEvalStep, decide_eq_true_eq]
  have hlenBound : ∀ (q : (List Bool × List Bool) × (ℕ × ℕ)) (j : ℕ),
      j ≤ bdTokenLen q.1.1 q.2.2 →
      (iterUnary bdEvalStep (fun _ ↦ []) q j).length ≤
        (Polynomial.C 4 * Polynomial.X + Polynomial.C 2).eval (enc q).length := by
    intro q j hj
    have h1 : (iterUnary bdEvalStep (fun _ ↦ []) q j).length ≤ 2 * j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [bdEvalStep]; split_ifs <;> (try simp) <;> omega
    have hbd : bdTokenLen q.1.1 q.2.2 ≤ 1 + 2 * q.1.1.length :=
      (bdTokenLen_le _ _).trans (by have := numTokens_le_length q.1.1; omega)
    dsimp only [enc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_encodeProdList, id_eq, length_unaryUnit]
    omega
  have hdTop : ComputableInPolyTime enc unaryUnit (fun q ↦ bdTokenLen q.1.1 q.2.2) :=
    ((pfst.comp pfst).prodMk (psnd.comp psnd)).comp computableInPolyTime_bdTokenLen
  exact (hdTop.iterate_unary (pconst []) hstep _ hlenBound).comp computableInPolyTime_list_headD

end Papers.arxiv_2303_04565
