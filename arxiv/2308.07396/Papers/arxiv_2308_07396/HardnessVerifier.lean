module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessDefs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Verifier for Degenerate Alpha-Tree Existence

Defines the polynomial-time verifier `alphaTreeNonExtremalVerifier` for
`degenerateAlphaTreeLanguage` and proves `computableInPolyTime_alphaTreeNonExtremalVerifier`
(unconditional membership in polynomial time under `encodeProdList encodeRatNetworkInput id`).

## Main declarations

- `Papers.arxiv_2308_07396.SignedBits`, `Papers.arxiv_2308_07396.evalSigned`:
  signed binary integer representation `(pos, neg)` with exact integer arithmetic.
- `Papers.arxiv_2308_07396.alphaTreeNonExtremalVerifier`: certificate verifier checking the
  alpha-forest shape, spanning-tree BFS distance witness, distinct normalized potentials
  `q₁ ≠ q₂`, and exact cross-multiplied edge/vertex feasibility and tight conformance.
- `Papers.arxiv_2308_07396.computableInPolyTime_alphaTreeNonExtremalVerifier`: unconditional
  polynomial-time computability of the verifier.

## Source correspondence

Computational verifier supporting the `NP`-membership part of `thm:rep_prop_hard` in Section 4.2
of `Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability

/-! ### 1. Signed Binary Arithmetic and Verifier Definition -/

section VerifierDef

/-- Signed binary integer `(pos, neg)` representing `(evalBits pos : ℤ) - (evalBits neg : ℤ)`. -/
abbrev SignedBits : Type := List Bool × List Bool

/-- Integer value of `x : SignedBits`. -/
def evalSigned (x : SignedBits) : ℤ :=
  (evalBits x.1 : ℤ) - (evalBits x.2 : ℤ)

lemma evalSigned_def (x : SignedBits) :
    evalSigned x = (evalBits x.1 : ℤ) - (evalBits x.2 : ℤ) := rfl

/-- Constructs `SignedBits` from sign bit `sgn` (`true` = negative) and magnitude bits `mag`. -/
def sFromBit (sgn : Bool) (mag : List Bool) : SignedBits :=
  if sgn then ([], mag) else (mag, [])

/-- Addition on `SignedBits`. -/
def sAdd (a b : SignedBits) : SignedBits :=
  (addBits a.1 b.1, addBits a.2 b.2)

/-- Subtraction on `SignedBits`. -/
def sSub (a b : SignedBits) : SignedBits :=
  (addBits a.1 b.2, addBits a.2 b.1)

/-- Multiplication on `SignedBits`. -/
def sMul (a b : SignedBits) : SignedBits :=
  (addBits (mulBits a.1 b.1) (mulBits a.2 b.2), addBits (mulBits a.1 b.2) (mulBits a.2 b.1))

/-- Equality test on `SignedBits`. -/
def sEq (a b : SignedBits) : Bool :=
  eqBits (addBits a.1 b.2) (addBits b.1 a.2)

/-- Order test `≤` on `SignedBits`. -/
def sLe (a b : SignedBits) : Bool :=
  cmpBits (addBits a.1 b.2) (addBits b.1 a.2)

lemma sFromBit_def (sgn : Bool) (mag : List Bool) :
    sFromBit sgn mag = if sgn then ([], mag) else (mag, []) := rfl

lemma sAdd_def (a b : SignedBits) :
    sAdd a b = (addBits a.1 b.1, addBits a.2 b.2) := rfl

lemma sSub_def (a b : SignedBits) :
    sSub a b = (addBits a.1 b.2, addBits a.2 b.1) := rfl

lemma sMul_def (a b : SignedBits) :
    sMul a b =
      (addBits (mulBits a.1 b.1) (mulBits a.2 b.2),
       addBits (mulBits a.1 b.2) (mulBits a.2 b.1)) := rfl

lemma sEq_def (a b : SignedBits) :
    sEq a b = eqBits (addBits a.1 b.2) (addBits b.1 a.2) := rfl

lemma sLe_def (a b : SignedBits) :
    sLe a b = cmpBits (addBits a.1 b.2) (addBits b.1 a.2) := rfl

lemma evalSigned_sFromBit (sgn : Bool) (mag : List Bool) :
    evalSigned (sFromBit sgn mag) = if sgn then -(evalBits mag : ℤ) else (evalBits mag : ℤ) := by
  cases sgn <;> simp [sFromBit, evalSigned]

lemma evalSigned_sAdd (a b : SignedBits) :
    evalSigned (sAdd a b) = evalSigned a + evalSigned b := by
  simp only [evalSigned, sAdd, evalBits_addBits, Nat.cast_add]; ring

lemma evalSigned_sSub (a b : SignedBits) :
    evalSigned (sSub a b) = evalSigned a - evalSigned b := by
  simp only [evalSigned, sSub, evalBits_addBits, Nat.cast_add]; ring

lemma evalSigned_sMul (a b : SignedBits) :
    evalSigned (sMul a b) = evalSigned a * evalSigned b := by
  simp only [evalSigned, sMul, evalBits_addBits, evalBits_mulBits, Nat.cast_add, Nat.cast_mul]
  ring

lemma sEq_eq_decide (a b : SignedBits) :
    sEq a b = decide (evalSigned a = evalSigned b) := by
  rw [sEq, eqBits_eq_decide, decide_eq_decide]
  simp only [evalBits_addBits, evalSigned]
  omega

lemma sLe_eq_decide (a b : SignedBits) :
    sLe a b = decide (evalSigned a ≤ evalSigned b) := by
  rw [sLe, cmpBits_eq_decide, decide_eq_decide]
  simp only [evalBits_addBits, evalSigned]
  omega

/-- Extracts the `k`-th binary token bitstring of `encodeRatNetworkInput G`. -/
def gTokBits (G : RatNetworkInput) (k : ℕ) : List Bool :=
  nthBinTokenBits (encodeRatNetworkInput G) k

lemma gTokBits_def (G : RatNetworkInput) (k : ℕ) :
    gTokBits G k = nthBinTokenBits (encodeRatNetworkInput G) k := rfl

/-- Extracts the `k`-th binary token bitstring of witness `w`. -/
def wTokBits (w : List Bool) (k : ℕ) : List Bool :=
  nthBinTokenBits w k

lemma wTokBits_def (w : List Bool) (k : ℕ) :
    wTokBits w k = nthBinTokenBits w k := rfl

lemma gTokBits_eq_encodeBinaryNat (G : RatNetworkInput) (k : ℕ) :
    gTokBits G k = encodeBinaryNat ((ratNetworkTokens G).getD k 0) :=
  nthBinTokenBits_encodeBinaryNatList _ _

lemma evalBits_gTokBits (G : RatNetworkInput) (k : ℕ) :
    evalBits (gTokBits G k) = (ratNetworkTokens G).getD k 0 := by
  rw [gTokBits_eq_encodeBinaryNat, evalBits_encodeBinaryNat]

/-- Witness token base offset of potential `which` (`false` = `q₁`, `true` = `q₂`). -/
def potBase (nV nE : ℕ) (which : Bool) : ℕ :=
  2 * nE + (if which then 7 else 4) * nV

lemma potBase_def (nV nE : ℕ) (which : Bool) :
    potBase nV nE which = 2 * nE + (if which then 7 else 4) * nV := rfl

/-- Checks `val ≤ bound` given common positive denominator `dTotal`. -/
def checkUpperBoundBits (val : SignedBits) (dTotal bFin bSgn bNum bDen : List Bool) : Bool :=
  !(eqBits bFin [true]) ||
    sLe (sMul val (bDen, [])) (sMul (sFromBit (eqBits bSgn [true]) bNum) (dTotal, []))

/-- Checks `bound ≤ val` given common positive denominator `dTotal`. -/
def checkLowerBoundBits (val : SignedBits) (dTotal bFin bSgn bNum bDen : List Bool) : Bool :=
  !(eqBits bFin [true]) ||
    sLe (sMul (sFromBit (eqBits bSgn [true]) bNum) (dTotal, [])) (sMul val (bDen, []))

/-- Checks `val = bound` (requiring finiteness `bFin = 1`). -/
def checkTightBoundBits (val : SignedBits) (dTotal bFin bSgn bNum bDen : List Bool) : Bool :=
  eqBits bFin [true] &&
    sEq (sMul val (bDen, [])) (sMul (sFromBit (eqBits bSgn [true]) bNum) (dTotal, []))

lemma checkUpperBoundBits_def (val : SignedBits) (dTotal bFin bSgn bNum bDen : List Bool) :
    checkUpperBoundBits val dTotal bFin bSgn bNum bDen =
      (!(eqBits bFin [true]) ||
        sLe (sMul val (bDen, [])) (sMul (sFromBit (eqBits bSgn [true]) bNum) (dTotal, []))) := rfl

lemma checkLowerBoundBits_def (val : SignedBits) (dTotal bFin bSgn bNum bDen : List Bool) :
    checkLowerBoundBits val dTotal bFin bSgn bNum bDen =
      (!(eqBits bFin [true]) ||
        sLe (sMul (sFromBit (eqBits bSgn [true]) bNum) (dTotal, [])) (sMul val (bDen, []))) := rfl

lemma checkTightBoundBits_def (val : SignedBits) (dTotal bFin bSgn bNum bDen : List Bool) :
    checkTightBoundBits val dTotal bFin bSgn bNum bDen =
      (eqBits bFin [true] &&
        sEq (sMul val (bDen, []))
          (sMul (sFromBit (eqBits bSgn [true]) bNum) (dTotal, []))) := rfl

/-- Binary product of all edge elasticity denominators `∏ e, (G.b e).den`. -/
def gDEBits (G : RatNetworkInput) : List Bool :=
  prodBitsRec (fun e ↦ gTokBits G (2 + 13 * e + 4)) G.numE

/-- Binary product of all potential denominators `∏ u, den_u` for potential `which`. -/
def gDVBits (G : RatNetworkInput) (w : List Bool) (which : Bool) : List Bool :=
  prodBitsRec (fun u ↦ wTokBits w (potBase G.numV G.numE which + 3 * u + 2)) G.numV

/-- Common positive scaling factor `D_E * D_V` for potential `which`. -/
def gDTotalBits (G : RatNetworkInput) (w : List Bool) (which : Bool) : List Bool :=
  mulBits (gDEBits G) (gDVBits G w which)

/-- Scaled integer value `D_V * q_u` for potential `which` at vertex `u`. -/
def gQScaledBits (G : RatNetworkInput) (w : List Bool) (which : Bool) (u : ℕ) : SignedBits :=
  let off := potBase G.numV G.numE which
  let denOther := prodBitsRec (fun w' ↦ if decide (w' = u) then [true] else
    wTokBits w (off + 3 * w' + 2)) G.numV
  sFromBit (eqBits (wTokBits w (off + 3 * u)) [true])
    (mulBits (wTokBits w (off + 3 * u + 1)) denOther)

/-- Scaled integer edge flow `(D_E * D_V) * f_e` for potential `which` on edge `e`. -/
def gFScaledBits (G : RatNetworkInput) (w : List Bool) (which : Bool) (e : ℕ) : SignedBits :=
  let bOther := prodBitsRec (fun e' ↦ if decide (e' = e) then [true] else
    gTokBits G (2 + 13 * e' + 4)) G.numE
  let bScaled := mulBits (gTokBits G (2 + 13 * e + 3)) bOther
  let qSrc : SignedBits :=
    (sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat u)
        then (gQScaledBits G w which u).1 else []) G.numV,
     sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat u)
        then (gQScaledBits G w which u).2 else []) G.numV)
  let qDst : SignedBits :=
    (sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat u)
        then (gQScaledBits G w which u).1 else []) G.numV,
     sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat u)
        then (gQScaledBits G w which u).2 else []) G.numV)
  sMul (bScaled, []) (sSub qDst qSrc)

/-- Scaled integer vertex balance `(D_E * D_V) * (-A *ᵥ f)_v` for potential `which` at `v`. -/
def gBalScaledBits (G : RatNetworkInput) (w : List Bool) (which : Bool) (v : ℕ) : SignedBits :=
  (sumBitsRec (fun e ↦
      if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) then (gFScaledBits G w which e).1
      else if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v) then
        (gFScaledBits G w which e).2
      else []) G.numE,
   sumBitsRec (fun e ↦
      if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) then (gFScaledBits G w which e).2
      else if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v) then
        (gFScaledBits G w which e).1
      else []) G.numE)

lemma gDEBits_def (G : RatNetworkInput) :
    gDEBits G = prodBitsRec (fun e ↦ gTokBits G (2 + 13 * e + 4)) G.numE := rfl

lemma gDVBits_def (G : RatNetworkInput) (w : List Bool) (which : Bool) :
    gDVBits G w which =
      prodBitsRec (fun u ↦ wTokBits w (potBase G.numV G.numE which + 3 * u + 2)) G.numV := rfl

lemma gDTotalBits_def (G : RatNetworkInput) (w : List Bool) (which : Bool) :
    gDTotalBits G w which = mulBits (gDEBits G) (gDVBits G w which) := rfl

lemma gQScaledBits_def (G : RatNetworkInput) (w : List Bool) (which : Bool) (u : ℕ) :
    gQScaledBits G w which u =
      sFromBit (eqBits (wTokBits w (potBase G.numV G.numE which + 3 * u)) [true])
        (mulBits (wTokBits w (potBase G.numV G.numE which + 3 * u + 1))
          (prodBitsRec (fun w' ↦ if decide (w' = u) then [true] else
            wTokBits w (potBase G.numV G.numE which + 3 * w' + 2)) G.numV)) := rfl

lemma gFScaledBits_def (G : RatNetworkInput) (w : List Bool) (which : Bool) (e : ℕ) :
    gFScaledBits G w which e =
      sMul
        (mulBits (gTokBits G (2 + 13 * e + 3))
          (prodBitsRec (fun e' ↦ if decide (e' = e) then [true] else
            gTokBits G (2 + 13 * e' + 4)) G.numE), [])
        (sSub
          (sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat u)
              then (gQScaledBits G w which u).1 else []) G.numV,
           sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat u)
              then (gQScaledBits G w which u).2 else []) G.numV)
          (sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat u)
              then (gQScaledBits G w which u).1 else []) G.numV,
           sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat u)
              then (gQScaledBits G w which u).2 else []) G.numV)) := rfl

lemma gBalScaledBits_def (G : RatNetworkInput) (w : List Bool) (which : Bool) (v : ℕ) :
    gBalScaledBits G w which v =
      (sumBitsRec (fun e ↦
          if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) then (gFScaledBits G w which e).1
          else if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v) then
            (gFScaledBits G w which e).2
          else []) G.numE,
       sumBitsRec (fun e ↦
          if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) then (gFScaledBits G w which e).2
          else if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v) then
            (gFScaledBits G w which e).1
          else []) G.numE) := rfl

/-- Edge feasibility and tight conformance check for potential `which` on edge `e`. -/
def checkPotentialEdge (G : RatNetworkInput) (w : List Bool) (which : Bool) (e : ℕ) : Bool :=
  let dTotal := gDTotalBits G w which
  let fv := gFScaledBits G w which e
  let base := 2 + 13 * e
  let loOk := checkLowerBoundBits fv dTotal (gTokBits G (base + 5))
    (gTokBits G (base + 6)) (gTokBits G (base + 7)) (gTokBits G (base + 8))
  let hiOk := checkUpperBoundBits fv dTotal (gTokBits G (base + 9))
    (gTokBits G (base + 10)) (gTokBits G (base + 11)) (gTokBits G (base + 12))
  let tightOk := !(eqBits (wTokBits w e) [true]) ||
    (if !(eqBits (wTokBits w (G.numE + e)) [true]) then
      checkTightBoundBits fv dTotal (gTokBits G (base + 5))
        (gTokBits G (base + 6)) (gTokBits G (base + 7)) (gTokBits G (base + 8))
    else
      checkTightBoundBits fv dTotal (gTokBits G (base + 9))
        (gTokBits G (base + 10)) (gTokBits G (base + 11)) (gTokBits G (base + 12)))
  loOk && hiOk && tightOk

/-- Vertex feasibility and tight conformance check for potential `which` at vertex `v`. -/
def checkPotentialVert (G : RatNetworkInput) (w : List Bool) (which : Bool) (v : ℕ) : Bool :=
  let dTotal := gDTotalBits G w which
  let bv := gBalScaledBits G w which v
  let base := 2 + 13 * G.numE + 8 * v
  let loOk := checkLowerBoundBits bv dTotal (gTokBits G base)
    (gTokBits G (base + 1)) (gTokBits G (base + 2)) (gTokBits G (base + 3))
  let hiOk := checkUpperBoundBits bv dTotal (gTokBits G (base + 4))
    (gTokBits G (base + 5)) (gTokBits G (base + 6)) (gTokBits G (base + 7))
  let tightOk := !(eqBits (wTokBits w (2 * G.numE + v)) [true]) ||
    (if !(eqBits (wTokBits w (2 * G.numE + G.numV + v)) [true]) then
      checkTightBoundBits bv dTotal (gTokBits G base)
        (gTokBits G (base + 1)) (gTokBits G (base + 2)) (gTokBits G (base + 3))
    else
      checkTightBoundBits bv dTotal (gTokBits G (base + 4))
        (gTokBits G (base + 5)) (gTokBits G (base + 6)) (gTokBits G (base + 7)))
  loOk && hiOk && tightOk

/-- Full feasibility and conformance check for potential `which`. -/
def checkPotentialBits (G : RatNetworkInput) (w : List Bool) (which : Bool) : Bool :=
  (List.range G.numE).all (checkPotentialEdge G w which) &&
    (List.range G.numV).all (checkPotentialVert G w which)

/-- Polynomial-time verifier for `degenerateAlphaTreeLanguage`. -/
def alphaTreeNonExtremalVerifier (p : RatNetworkInput × List Bool) : Bool :=
  let G := p.1
  let w := p.2
  let nV := G.numV
  let nE := G.numE
  let b₁ := potBase nV nE false
  let b₂ := potBase nV nE true
  let inEF (e : ℕ) : Bool := eqBits (wTokBits w e) [true]
  let inVF (v : ℕ) : Bool := eqBits (wTokBits w (2 * nE + v)) [true]
  let shapeOk :=
    (List.range nE).all (fun e ↦
      cmpBits (wTokBits w e) [true] && cmpBits (wTokBits w (nE + e)) [true]) &&
    (List.range nV).all (fun v ↦
      cmpBits (wTokBits w (2 * nE + v)) [true] &&
      cmpBits (wTokBits w (2 * nE + nV + v)) [true] &&
      cmpBits (wTokBits w (b₁ + 3 * v)) [true] &&
      cmpBits [true] (wTokBits w (b₁ + 3 * v + 2)) &&
      cmpBits (wTokBits w (b₂ + 3 * v)) [true] &&
      cmpBits [true] (wTokBits w (b₂ + 3 * v + 2)))
  let normOk :=
    eqBits (wTokBits w (b₁ + 1)) [] && eqBits (wTokBits w (b₂ + 1)) []
  let diffOk :=
    (List.range nV).any fun v ↦
      !(sEq
        (sMul (sFromBit (eqBits (wTokBits w (b₁ + 3 * v)) [true])
            (wTokBits w (b₁ + 3 * v + 1))) (wTokBits w (b₂ + 3 * v + 2), []))
        (sMul (sFromBit (eqBits (wTokBits w (b₂ + 3 * v)) [true])
            (wTokBits w (b₂ + 3 * v + 1))) (wTokBits w (b₁ + 3 * v + 2), [])))
  let alphaOk :=
    (List.range nV).all fun v ↦
      !(inVF v) ||
        ((List.range nE).any (fun e ↦
          eqBits (wTokBits w (2 * nE + 2 * nV + v)) (encodeBinaryNat e) &&
          !(inEF e) &&
          (eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) ||
           eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v))) &&
        (List.range nV).all fun v' ↦
          decide (v' = v) || !(inVF v') ||
          !(eqBits (wTokBits w (2 * nE + 2 * nV + v)) (wTokBits w (2 * nE + 2 * nV + v'))))
  let sizeOk :=
    decide (
      ((List.range nE).filter inEF).length +
      ((List.range nV).filter inVF).length + 1 = nV)
  let inS (e : ℕ) : Bool :=
    inEF e || (List.range nV).any fun v ↦
      inVF v && eqBits (wTokBits w (2 * nE + 2 * nV + v)) (encodeBinaryNat e)
  let distOk :=
    eqBits (wTokBits w (2 * nE + 3 * nV)) [] &&
    (List.range nV).all fun v ↦
      decide (v = 0) ||
        (cmpBits [true] (wTokBits w (2 * nE + 3 * nV + v)) &&
         !(cmpBits (encodeBinaryNat nV) (wTokBits w (2 * nE + 3 * nV + v))) &&
         (List.range nE).any fun e ↦
           inS e &&
           (List.range nV).any fun u ↦
             ((eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) &&
               eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat u)) ||
              (eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v) &&
               eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat u))) &&
             eqBits (addBits (wTokBits w (2 * nE + 3 * nV + u)) [true])
               (wTokBits w (2 * nE + 3 * nV + v)))
  shapeOk && normOk && diffOk && alphaOk && sizeOk && distOk &&
    checkPotentialBits G w false && checkPotentialBits G w true

lemma checkPotentialEdge_def (G : RatNetworkInput) (w : List Bool) (which : Bool) (e : ℕ) :
    checkPotentialEdge G w which e =
      (checkLowerBoundBits (gFScaledBits G w which e) (gDTotalBits G w which)
          (gTokBits G (2 + 13 * e + 5)) (gTokBits G (2 + 13 * e + 6))
          (gTokBits G (2 + 13 * e + 7)) (gTokBits G (2 + 13 * e + 8)) &&
        checkUpperBoundBits (gFScaledBits G w which e) (gDTotalBits G w which)
          (gTokBits G (2 + 13 * e + 9)) (gTokBits G (2 + 13 * e + 10))
          (gTokBits G (2 + 13 * e + 11)) (gTokBits G (2 + 13 * e + 12)) &&
        (!(eqBits (wTokBits w e) [true]) ||
          (if !(eqBits (wTokBits w (G.numE + e)) [true]) then
            checkTightBoundBits (gFScaledBits G w which e) (gDTotalBits G w which)
              (gTokBits G (2 + 13 * e + 5)) (gTokBits G (2 + 13 * e + 6))
              (gTokBits G (2 + 13 * e + 7)) (gTokBits G (2 + 13 * e + 8))
          else
            checkTightBoundBits (gFScaledBits G w which e) (gDTotalBits G w which)
              (gTokBits G (2 + 13 * e + 9)) (gTokBits G (2 + 13 * e + 10))
              (gTokBits G (2 + 13 * e + 11)) (gTokBits G (2 + 13 * e + 12))))) := rfl

lemma checkPotentialVert_def (G : RatNetworkInput) (w : List Bool) (which : Bool) (v : ℕ) :
    checkPotentialVert G w which v =
      (checkLowerBoundBits (gBalScaledBits G w which v) (gDTotalBits G w which)
          (gTokBits G (2 + 13 * G.numE + 8 * v)) (gTokBits G (2 + 13 * G.numE + 8 * v + 1))
          (gTokBits G (2 + 13 * G.numE + 8 * v + 2)) (gTokBits G (2 + 13 * G.numE + 8 * v + 3)) &&
        checkUpperBoundBits (gBalScaledBits G w which v) (gDTotalBits G w which)
          (gTokBits G (2 + 13 * G.numE + 8 * v + 4)) (gTokBits G (2 + 13 * G.numE + 8 * v + 5))
          (gTokBits G (2 + 13 * G.numE + 8 * v + 6)) (gTokBits G (2 + 13 * G.numE + 8 * v + 7)) &&
        (!(eqBits (wTokBits w (2 * G.numE + v)) [true]) ||
          (if !(eqBits (wTokBits w (2 * G.numE + G.numV + v)) [true]) then
            checkTightBoundBits (gBalScaledBits G w which v) (gDTotalBits G w which)
              (gTokBits G (2 + 13 * G.numE + 8 * v)) (gTokBits G (2 + 13 * G.numE + 8 * v + 1))
              (gTokBits G (2 + 13 * G.numE + 8 * v + 2)) (gTokBits G (2 + 13 * G.numE + 8 * v + 3))
          else
            checkTightBoundBits (gBalScaledBits G w which v) (gDTotalBits G w which)
              (gTokBits G (2 + 13 * G.numE + 8 * v + 4)) (gTokBits G (2 + 13 * G.numE + 8 * v + 5))
              (gTokBits G (2 + 13 * G.numE + 8 * v + 6))
              (gTokBits G (2 + 13 * G.numE + 8 * v + 7))))) := rfl

lemma checkPotentialBits_def (G : RatNetworkInput) (w : List Bool) (which : Bool) :
    checkPotentialBits G w which =
      ((List.range G.numE).all (checkPotentialEdge G w which) &&
        (List.range G.numV).all (checkPotentialVert G w which)) := rfl

lemma alphaTreeNonExtremalVerifier_def (p : RatNetworkInput × List Bool) :
    alphaTreeNonExtremalVerifier p =
      (let G := p.1
      let w := p.2
      let nV := G.numV
      let nE := G.numE
      let b₁ := potBase nV nE false
      let b₂ := potBase nV nE true
      let inEF (e : ℕ) : Bool := eqBits (wTokBits w e) [true]
      let inVF (v : ℕ) : Bool := eqBits (wTokBits w (2 * nE + v)) [true]
      ((List.range nE).all (fun e ↦
          cmpBits (wTokBits w e) [true] && cmpBits (wTokBits w (nE + e)) [true]) &&
        (List.range nV).all (fun v ↦
          cmpBits (wTokBits w (2 * nE + v)) [true] &&
          cmpBits (wTokBits w (2 * nE + nV + v)) [true] &&
          cmpBits (wTokBits w (b₁ + 3 * v)) [true] &&
          cmpBits [true] (wTokBits w (b₁ + 3 * v + 2)) &&
          cmpBits (wTokBits w (b₂ + 3 * v)) [true] &&
          cmpBits [true] (wTokBits w (b₂ + 3 * v + 2)))) &&
      (eqBits (wTokBits w (b₁ + 1)) [] && eqBits (wTokBits w (b₂ + 1)) []) &&
      ((List.range nV).any fun v ↦
        !(sEq
          (sMul (sFromBit (eqBits (wTokBits w (b₁ + 3 * v)) [true])
              (wTokBits w (b₁ + 3 * v + 1))) (wTokBits w (b₂ + 3 * v + 2), []))
          (sMul (sFromBit (eqBits (wTokBits w (b₂ + 3 * v)) [true])
              (wTokBits w (b₂ + 3 * v + 1))) (wTokBits w (b₁ + 3 * v + 2), [])))) &&
      ((List.range nV).all fun v ↦
        !(inVF v) ||
          ((List.range nE).any (fun e ↦
            eqBits (wTokBits w (2 * nE + 2 * nV + v)) (encodeBinaryNat e) &&
            !(inEF e) &&
            (eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) ||
             eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v))) &&
          (List.range nV).all fun v' ↦
            decide (v' = v) || !(inVF v') ||
            !(eqBits (wTokBits w (2 * nE + 2 * nV + v)) (wTokBits w (2 * nE + 2 * nV + v'))))) &&
      decide (((List.range nE).filter inEF).length +
        ((List.range nV).filter inVF).length + 1 = nV) &&
      (eqBits (wTokBits w (2 * nE + 3 * nV)) [] &&
        (List.range nV).all fun v ↦
          decide (v = 0) ||
            (cmpBits [true] (wTokBits w (2 * nE + 3 * nV + v)) &&
             !(cmpBits (encodeBinaryNat nV) (wTokBits w (2 * nE + 3 * nV + v))) &&
             (List.range nE).any fun e ↦
               (inEF e || (List.range nV).any fun v ↦
                  inVF v && eqBits (wTokBits w (2 * nE + 2 * nV + v)) (encodeBinaryNat e)) &&
               (List.range nV).any fun u ↦
                 ((eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v) &&
                   eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat u)) ||
                  (eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v) &&
                   eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat u))) &&
                 eqBits (addBits (wTokBits w (2 * nE + 3 * nV + u)) [true])
                   (wTokBits w (2 * nE + 3 * nV + v)))) &&
      checkPotentialBits G w false && checkPotentialBits G w true) := rfl

end VerifierDef

/-! ### 2. Polynomial-Time Computability Proofs -/

section PolyTimeProofs

variable {α β αΓ βΓ : Type}

private lemma count_range_lt_loc (m n : ℕ) (hnm : n ≤ m) :
    ((List.range m).filter fun u ↦ decide (u < n)).length = n := by
  induction m with
  | zero => simp [show n = 0 by omega]
  | succ m ih =>
    by_cases h : n ≤ m
    · rw [List.range_succ, List.filter_append, List.length_append]
      have hf : decide (m < n) = false := by simp; omega
      simp [hf, ih h]
    · obtain rfl : n = m + 1 := by omega
      rw [List.filter_eq_self.mpr fun u hu ↦ by simp [List.mem_range.mp hu], List.length_range]

private lemma pconst [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq_u {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pcmp {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ cmpBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_cmpBits

private lemma peqB {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ eqBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eqBits

private lemma paddB {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ addBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_addBits

private lemma pmulB {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ mulBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_mulBits

private lemma pbin {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeBinaryNat_unary

private lemma pgTok {ea : α → List αΓ} {fG : α → RatNetworkInput} {fk : α → ℕ}
    (hG : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeRatNetworkInput (fG x)))
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ gTokBits (fG x) (fk x)) :=
  (hG.prodMk hk).comp computableInPolyTime_nthBinTokenBits

private lemma pwTok {ea : α → List αΓ} {fW : α → List Bool} {fk : α → ℕ}
    (hW : ComputableInPolyTime ea id fW) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ wTokBits (fW x) (fk x)) :=
  (hW.prodMk hk).comp computableInPolyTime_nthBinTokenBits

private lemma psFromBit [Finite αΓ] {ea : α → List αΓ} {fs : α → Bool} {fm : α → List Bool}
    (hfs : ComputableInPolyTime ea encodeBool fs) (hfm : ComputableInPolyTime ea id fm) :
    ComputableInPolyTime ea (encodeProdList (id : List Bool → List Bool) id)
      (fun x ↦ sFromBit (fs x) (fm x)) :=
  ((ComputableInPolyTime.ite hfs (pconst []) hfm).prodMk
    (ComputableInPolyTime.ite hfs hfm (pconst []))).of_eq fun x ↦ by
    cases fs x <;> rfl

private lemma psSub {ea : α → List αΓ} {fa fb : α → SignedBits}
    (hfa : ComputableInPolyTime ea (encodeProdList id id) fa)
    (hfb : ComputableInPolyTime ea (encodeProdList id id) fb) :
    ComputableInPolyTime ea (encodeProdList (id : List Bool → List Bool) id)
      (fun x ↦ sSub (fa x) (fb x)) :=
  (paddB (hfa.comp (computableInPolyTime_fst id id))
      (hfb.comp (computableInPolyTime_snd id id))).prodMk
    (paddB (hfa.comp (computableInPolyTime_snd id id))
      (hfb.comp (computableInPolyTime_fst id id)))

private lemma psMul {ea : α → List αΓ} {fa fb : α → SignedBits}
    (hfa : ComputableInPolyTime ea (encodeProdList id id) fa)
    (hfb : ComputableInPolyTime ea (encodeProdList id id) fb) :
    ComputableInPolyTime ea (encodeProdList (id : List Bool → List Bool) id)
      (fun x ↦ sMul (fa x) (fb x)) :=
  let a1 := hfa.comp (computableInPolyTime_fst id id)
  let a2 := hfa.comp (computableInPolyTime_snd id id)
  let b1 := hfb.comp (computableInPolyTime_fst id id)
  let b2 := hfb.comp (computableInPolyTime_snd id id)
  (paddB (pmulB a1 b1) (pmulB a2 b2)).prodMk (paddB (pmulB a1 b2) (pmulB a2 b1))

private lemma psEq {ea : α → List αΓ} {fa fb : α → SignedBits}
    (hfa : ComputableInPolyTime ea (encodeProdList id id) fa)
    (hfb : ComputableInPolyTime ea (encodeProdList id id) fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ sEq (fa x) (fb x)) :=
  peqB
    (paddB (hfa.comp (computableInPolyTime_fst id id))
      (hfb.comp (computableInPolyTime_snd id id)))
    (paddB (hfb.comp (computableInPolyTime_fst id id))
      (hfa.comp (computableInPolyTime_snd id id)))

private lemma psLe {ea : α → List αΓ} {fa fb : α → SignedBits}
    (hfa : ComputableInPolyTime ea (encodeProdList id id) fa)
    (hfb : ComputableInPolyTime ea (encodeProdList id id) fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ sLe (fa x) (fb x)) :=
  pcmp
    (paddB (hfa.comp (computableInPolyTime_fst id id))
      (hfb.comp (computableInPolyTime_snd id id)))
    (paddB (hfb.comp (computableInPolyTime_fst id id))
      (hfa.comp (computableInPolyTime_snd id id)))

private lemma pCheckUpper [Finite αΓ] {ea : α → List αΓ} {fv : α → SignedBits}
    {hd fFin fSgn fNum fDen : α → List Bool}
    (hv : ComputableInPolyTime ea (encodeProdList id id) fv)
    (hdP : ComputableInPolyTime ea id hd)
    (hFin : ComputableInPolyTime ea id fFin) (hSgn : ComputableInPolyTime ea id fSgn)
    (hNum : ComputableInPolyTime ea id fNum) (hDen : ComputableInPolyTime ea id fDen) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ checkUpperBoundBits (fv x) (hd x) (fFin x) (fSgn x) (fNum x) (fDen x)) :=
  (peqB hFin (pconst [true])).not.or
    (psLe (psMul hv (hDen.prodMk (pconst [])))
      (psMul (psFromBit (peqB hSgn (pconst [true])) hNum) (hdP.prodMk (pconst []))))

private lemma pCheckLower [Finite αΓ] {ea : α → List αΓ} {fv : α → SignedBits}
    {hd fFin fSgn fNum fDen : α → List Bool}
    (hv : ComputableInPolyTime ea (encodeProdList id id) fv)
    (hdP : ComputableInPolyTime ea id hd)
    (hFin : ComputableInPolyTime ea id fFin) (hSgn : ComputableInPolyTime ea id fSgn)
    (hNum : ComputableInPolyTime ea id fNum) (hDen : ComputableInPolyTime ea id fDen) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ checkLowerBoundBits (fv x) (hd x) (fFin x) (fSgn x) (fNum x) (fDen x)) :=
  (peqB hFin (pconst [true])).not.or
    (psLe (psMul (psFromBit (peqB hSgn (pconst [true])) hNum) (hdP.prodMk (pconst [])))
      (psMul hv (hDen.prodMk (pconst []))))

private lemma pCheckTight [Finite αΓ] {ea : α → List αΓ} {fv : α → SignedBits}
    {hd fFin fSgn fNum fDen : α → List Bool}
    (hv : ComputableInPolyTime ea (encodeProdList id id) fv)
    (hdP : ComputableInPolyTime ea id hd)
    (hFin : ComputableInPolyTime ea id fFin) (hSgn : ComputableInPolyTime ea id fSgn)
    (hNum : ComputableInPolyTime ea id fNum) (hDen : ComputableInPolyTime ea id fDen) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ checkTightBoundBits (fv x) (hd x) (fFin x) (fSgn x) (fNum x) (fDen x)) :=
  (peqB hFin (pconst [true])).and
    (psEq (psMul hv (hDen.prodMk (pconst [])))
      (psMul (psFromBit (peqB hSgn (pconst [true])) hNum) (hdP.prodMk (pconst []))))

private lemma poly_encodeRat :
    ComputableInPolyTime encodeRatNetworkInput (id : List Bool → List Bool)
      encodeRatNetworkInput :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma poly_numV :
    ComputableInPolyTime encodeRatNetworkInput unaryUnit RatNetworkInput.numV := by
  have hbd :=
    (poly_encodeRat.comp (computableInPolyTime_length id)).comp computableInPolyTime_succ_unary
  have hP : ComputableInPolyTime (encodeProdList encodeRatNetworkInput unaryUnit) encodeBool
      (fun q : RatNetworkInput × ℕ ↦ !(cmpBits (gTokBits q.1 0) (encodeBinaryNat q.2))) :=
    (pcmp (pgTok ((computableInPolyTime_fst encodeRatNetworkInput unaryUnit).comp poly_encodeRat)
      (pconst 0)) (pbin (computableInPolyTime_snd encodeRatNetworkInput unaryUnit))).not
  refine (hbd.count_lt hP).of_eq fun G ↦ ?_
  have hpred : (fun u ↦ !(cmpBits (gTokBits G 0) (encodeBinaryNat u))) =
      (fun u ↦ decide (u < G.numV)) := funext fun u ↦ by
    rw [gTokBits_eq_encodeBinaryNat, ratNetworkTokens_get_numV, cmpBits_eq_decide,
      evalBits_encodeBinaryNat, evalBits_encodeBinaryNat]
    by_cases hu : u < G.numV
    · simp [hu, show ¬ G.numV ≤ u by omega]
    · simp [hu, show G.numV ≤ u by omega]
  rw [hpred]
  have hle : G.numV ≤ (encodeRatNetworkInput G).length + 1 :=
    Nat.le_succ_of_le (numV_and_numE_le_length_encodeRatNetworkInput G).1
  exact count_range_lt_loc _ _ hle

private lemma poly_numE :
    ComputableInPolyTime encodeRatNetworkInput unaryUnit RatNetworkInput.numE := by
  have hbd :=
    (poly_encodeRat.comp (computableInPolyTime_length id)).comp computableInPolyTime_succ_unary
  have hP : ComputableInPolyTime (encodeProdList encodeRatNetworkInput unaryUnit) encodeBool
      (fun q : RatNetworkInput × ℕ ↦ !(cmpBits (gTokBits q.1 1) (encodeBinaryNat q.2))) :=
    (pcmp (pgTok ((computableInPolyTime_fst encodeRatNetworkInput unaryUnit).comp poly_encodeRat)
      (pconst 1)) (pbin (computableInPolyTime_snd encodeRatNetworkInput unaryUnit))).not
  refine (hbd.count_lt hP).of_eq fun G ↦ ?_
  have hpred : (fun u ↦ !(cmpBits (gTokBits G 1) (encodeBinaryNat u))) =
      (fun u ↦ decide (u < G.numE)) := funext fun u ↦ by
    rw [gTokBits_eq_encodeBinaryNat, ratNetworkTokens_get_numE, cmpBits_eq_decide,
      evalBits_encodeBinaryNat, evalBits_encodeBinaryNat]
    by_cases hu : u < G.numE
    · simp [hu, show ¬ G.numE ≤ u by omega]
    · simp [hu, show G.numE ≤ u by omega]
  rw [hpred]
  have hle : G.numE ≤ (encodeRatNetworkInput G).length + 1 :=
    Nat.le_succ_of_le (numV_and_numE_le_length_encodeRatNetworkInput G).2
  exact count_range_lt_loc _ _ hle

private lemma poly_potBase (which : Bool) {ea : α → List αΓ} [Finite αΓ]
    {fV fE : α → ℕ} (hV : ComputableInPolyTime ea unaryUnit fV)
    (hE : ComputableInPolyTime ea unaryUnit fE) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ potBase (fV x) (fE x) which) :=
  padd (pmul (pconst 2) hE) (pmul (pconst (if which then 7 else 4)) hV)

private lemma poly_fst_numV :
    ComputableInPolyTime (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool))
      unaryUnit (fun p ↦ p.1.numV) :=
  (computableInPolyTime_fst encodeRatNetworkInput (id : List Bool → List Bool)).comp poly_numV

private lemma poly_fst_numE :
    ComputableInPolyTime (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool))
      unaryUnit (fun p ↦ p.1.numE) :=
  (computableInPolyTime_fst encodeRatNetworkInput (id : List Bool → List Bool)).comp poly_numE

private lemma poly_fst_encG :
    ComputableInPolyTime (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ encodeRatNetworkInput p.1) :=
  (computableInPolyTime_fst encodeRatNetworkInput (id : List Bool → List Bool)).comp poly_encodeRat

private lemma poly_gDTotal (which : Bool) :
    ComputableInPolyTime (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ gDTotalBits p.1 p.2 which) := by
  let encGW := encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)
  have hG := poly_fst_encG
  have hW : ComputableInPolyTime encGW id (fun p : RatNetworkInput × List Bool ↦ p.2) :=
    computableInPolyTime_snd _ _
  have hnV := poly_fst_numV
  have hnE := poly_fst_numE
  have hdE : ComputableInPolyTime encGW id (fun p ↦ gDEBits p.1) :=
    prodBits_poly hnE (pgTok ((computableInPolyTime_fst encGW unaryUnit).comp hG)
      (padd (padd (pconst 2) (pmul (pconst 13) (computableInPolyTime_snd encGW unaryUnit)))
        (pconst 4)))
  have hdV : ComputableInPolyTime encGW id (fun p ↦ gDVBits p.1 p.2 which) := by
    have hV1 := (computableInPolyTime_fst encGW unaryUnit).comp hnV
    have hE1 := (computableInPolyTime_fst encGW unaryUnit).comp hnE
    have hW1 := (computableInPolyTime_fst encGW unaryUnit).comp hW
    have hU1 := computableInPolyTime_snd encGW unaryUnit
    exact prodBits_poly hnV (pwTok hW1
      (padd (padd (poly_potBase which hV1 hE1) (pmul (pconst 3) hU1)) (pconst 2)))
  exact pmulB hdE hdV

private lemma poly_gQScaled (which : Bool) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)) unaryUnit)
      (encodeProdList (id : List Bool → List Bool) id)
      (fun q ↦ gQScaledBits q.1.1 q.1.2 which q.2) := by
  let encGW := encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)
  let encGWU := encodeProdList encGW unaryUnit
  have hW : ComputableInPolyTime encGWU id (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst encGW unaryUnit).comp (computableInPolyTime_snd _ _)
  have hnV : ComputableInPolyTime encGWU unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.1.numV) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_numV
  have hnE : ComputableInPolyTime encGWU unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.1.numE) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_numE
  have hU : ComputableInPolyTime encGWU unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encGW unaryUnit
  have hdenOther : ComputableInPolyTime encGWU id
      (fun q ↦ prodBitsRec (fun w' ↦ if decide (w' = q.2) then [true] else
        wTokBits q.1.2 (potBase q.1.1.numV q.1.1.numE which + 3 * w' + 2)) q.1.1.numV) := by
    have hf := ComputableInPolyTime.ite
      (peq_u (computableInPolyTime_snd encGWU unaryUnit)
        ((computableInPolyTime_fst encGWU unaryUnit).comp hU))
      (pconst [true])
      (pwTok ((computableInPolyTime_fst encGWU unaryUnit).comp hW)
        (padd (padd (poly_potBase which
          ((computableInPolyTime_fst encGWU unaryUnit).comp hnV)
          ((computableInPolyTime_fst encGWU unaryUnit).comp hnE))
          (pmul (pconst 3) (computableInPolyTime_snd encGWU unaryUnit))) (pconst 2)))
    exact prodBits_poly hnV hf
  have hOff := poly_potBase which hnV hnE
  have hsgn := peqB (pwTok hW (padd hOff (pmul (pconst 3) hU))) (pconst [true])
  have hnum := pwTok hW (padd (padd hOff (pmul (pconst 3) hU)) (pconst 1))
  exact psFromBit hsgn (pmulB hnum hdenOther)

private lemma poly_gFScaled (which : Bool) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)) unaryUnit)
      (encodeProdList (id : List Bool → List Bool) id)
      (fun q ↦ gFScaledBits q.1.1 q.1.2 which q.2) := by
  let encGW := encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)
  let encGWE := encodeProdList encGW unaryUnit
  have hG : ComputableInPolyTime encGWE id
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ encodeRatNetworkInput q.1.1) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_encG
  have hnV : ComputableInPolyTime encGWE unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.1.numV) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_numV
  have hnE : ComputableInPolyTime encGWE unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.1.numE) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_numE
  have hE : ComputableInPolyTime encGWE unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encGW unaryUnit
  have hbOther : ComputableInPolyTime encGWE id
      (fun q ↦ prodBitsRec (fun e' ↦ if decide (e' = q.2) then [true] else
        gTokBits q.1.1 (2 + 13 * e' + 4)) q.1.1.numE) :=
    prodBits_poly hnE (ComputableInPolyTime.ite
      (peq_u (computableInPolyTime_snd encGWE unaryUnit)
        ((computableInPolyTime_fst encGWE unaryUnit).comp hE))
      (pconst [true])
      (pgTok ((computableInPolyTime_fst encGWE unaryUnit).comp hG)
        (padd (padd (pconst 2) (pmul (pconst 13) (computableInPolyTime_snd encGWE unaryUnit)))
          (pconst 4))))
  have hbScaled :=
    pmulB (pgTok hG (padd (padd (pconst 2) (pmul (pconst 13) hE)) (pconst 3))) hbOther
  have hqLookup (delta : ℕ) : ComputableInPolyTime encGWE (encodeProdList id id)
      (fun q ↦
        (sumBitsRec (fun u ↦ if eqBits (gTokBits q.1.1 (2 + 13 * q.2 + delta)) (encodeBinaryNat u)
            then (gQScaledBits q.1.1 q.1.2 which u).1 else []) q.1.1.numV,
         sumBitsRec (fun u ↦ if eqBits (gTokBits q.1.1 (2 + 13 * q.2 + delta)) (encodeBinaryNat u)
            then (gQScaledBits q.1.1 q.1.2 which u).2 else []) q.1.1.numV)) := by
    let encU := encodeProdList encGWE unaryUnit
    let hE1 := (computableInPolyTime_fst encGWE unaryUnit).comp hE
    have hcond : ComputableInPolyTime encU encodeBool
        (fun r : ((RatNetworkInput × List Bool) × ℕ) × ℕ ↦
          eqBits (gTokBits r.1.1.1 (2 + 13 * r.1.2 + delta)) (encodeBinaryNat r.2)) :=
      peqB (pgTok ((computableInPolyTime_fst encGWE unaryUnit).comp hG)
        (padd (padd (pconst 2) (pmul (pconst 13) hE1)) (pconst delta)))
        (pbin (computableInPolyTime_snd encGWE unaryUnit))
    have hQ : ComputableInPolyTime encU (encodeProdList id id)
        (fun r : ((RatNetworkInput × List Bool) × ℕ) × ℕ ↦
          gQScaledBits r.1.1.1 r.1.1.2 which r.2) :=
      (((computableInPolyTime_fst encGWE unaryUnit).comp
          (computableInPolyTime_fst encGW unaryUnit)).prodMk
        (computableInPolyTime_snd encGWE unaryUnit)).comp (poly_gQScaled which)
    have h1 := sumBits_poly hnV (ComputableInPolyTime.ite hcond
      (hQ.comp (computableInPolyTime_fst id id)) (pconst []))
    have h2 := sumBits_poly hnV (ComputableInPolyTime.ite hcond
      (hQ.comp (computableInPolyTime_snd id id)) (pconst []))
    exact h1.prodMk h2
  have hSrc := hqLookup 0
  have hDst := hqLookup 1
  exact (psMul (hbScaled.prodMk (pconst [])) (psSub hDst hSrc)).of_eq fun q ↦ by simp [gFScaledBits]

private lemma poly_gBalScaled (which : Bool) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)) unaryUnit)
      (encodeProdList (id : List Bool → List Bool) id)
      (fun q ↦ gBalScaledBits q.1.1 q.1.2 which q.2) := by
  let encGW := encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)
  let encGWV := encodeProdList encGW unaryUnit
  let encE := encodeProdList encGWV unaryUnit
  have hG : ComputableInPolyTime encGWV id
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ encodeRatNetworkInput q.1.1) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_encG
  have hnE : ComputableInPolyTime encGWV unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.1.numE) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_numE
  have hV : ComputableInPolyTime encGWV unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encGW unaryUnit
  have hcSrc : ComputableInPolyTime encE encodeBool
      (fun r : ((RatNetworkInput × List Bool) × ℕ) × ℕ ↦
        eqBits (gTokBits r.1.1.1 (2 + 13 * r.2)) (encodeBinaryNat r.1.2)) :=
    peqB (pgTok ((computableInPolyTime_fst encGWV unaryUnit).comp hG)
      (padd (pconst 2) (pmul (pconst 13) (computableInPolyTime_snd encGWV unaryUnit))))
      (pbin ((computableInPolyTime_fst encGWV unaryUnit).comp hV))
  have hcDst : ComputableInPolyTime encE encodeBool
      (fun r : ((RatNetworkInput × List Bool) × ℕ) × ℕ ↦
        eqBits (gTokBits r.1.1.1 (2 + 13 * r.2 + 1)) (encodeBinaryNat r.1.2)) :=
    peqB (pgTok ((computableInPolyTime_fst encGWV unaryUnit).comp hG)
      (padd (padd (pconst 2) (pmul (pconst 13) (computableInPolyTime_snd encGWV unaryUnit)))
        (pconst 1)))
      (pbin ((computableInPolyTime_fst encGWV unaryUnit).comp hV))
  have hF : ComputableInPolyTime encE (encodeProdList id id)
      (fun r : ((RatNetworkInput × List Bool) × ℕ) × ℕ ↦ gFScaledBits r.1.1.1 r.1.1.2 which r.2) :=
    (((computableInPolyTime_fst encGWV unaryUnit).comp
        (computableInPolyTime_fst encGW unaryUnit)).prodMk
      (computableInPolyTime_snd encGWV unaryUnit)).comp (poly_gFScaled which)
  have hF1 := hF.comp (computableInPolyTime_fst id id)
  have hF2 := hF.comp (computableInPolyTime_snd id id)
  have hP := sumBits_poly hnE (ComputableInPolyTime.ite hcSrc hF1
      (ComputableInPolyTime.ite hcDst hF2 (pconst [])))
  have hN := sumBits_poly hnE (ComputableInPolyTime.ite hcSrc hF2
      (ComputableInPolyTime.ite hcDst hF1 (pconst [])))
  exact hP.prodMk hN

private lemma poly_checkPotentialBits (which : Bool) :
    ComputableInPolyTime
      (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool))
      encodeBool (fun p ↦ checkPotentialBits p.1 p.2 which) := by
  let encGW := encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)
  let encGWI := encodeProdList encGW unaryUnit
  have hG : ComputableInPolyTime encGWI id
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ encodeRatNetworkInput q.1.1) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_encG
  have hW : ComputableInPolyTime encGWI id
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst encGW unaryUnit).comp (computableInPolyTime_snd _ _)
  have hnV : ComputableInPolyTime encGWI unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.1.numV) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_numV
  have hnE : ComputableInPolyTime encGWI unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.1.1.numE) :=
    (computableInPolyTime_fst encGW unaryUnit).comp poly_fst_numE
  have hI : ComputableInPolyTime encGWI unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encGW unaryUnit
  have hdTot : ComputableInPolyTime encGWI id
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ gDTotalBits q.1.1 q.1.2 which) :=
    (computableInPolyTime_fst encGW unaryUnit).comp (poly_gDTotal which)
  have hEdge : ComputableInPolyTime encGWI encodeBool
      (fun q ↦ checkPotentialEdge q.1.1 q.1.2 which q.2) := by
    have hbase := padd (pconst 2) (pmul (pconst 13) hI)
    have hlo := pCheckLower (poly_gFScaled which) hdTot
      (pgTok hG (padd hbase (pconst 5))) (pgTok hG (padd hbase (pconst 6)))
      (pgTok hG (padd hbase (pconst 7))) (pgTok hG (padd hbase (pconst 8)))
    have hhi := pCheckUpper (poly_gFScaled which) hdTot
      (pgTok hG (padd hbase (pconst 9))) (pgTok hG (padd hbase (pconst 10)))
      (pgTok hG (padd hbase (pconst 11))) (pgTok hG (padd hbase (pconst 12)))
    have ht0 := pCheckTight (poly_gFScaled which) hdTot
      (pgTok hG (padd hbase (pconst 5))) (pgTok hG (padd hbase (pconst 6)))
      (pgTok hG (padd hbase (pconst 7))) (pgTok hG (padd hbase (pconst 8)))
    have ht1 := pCheckTight (poly_gFScaled which) hdTot
      (pgTok hG (padd hbase (pconst 9))) (pgTok hG (padd hbase (pconst 10)))
      (pgTok hG (padd hbase (pconst 11))) (pgTok hG (padd hbase (pconst 12)))
    have htight := (peqB (pwTok hW hI) (pconst [true])).not.or
      (ComputableInPolyTime.ite (peqB (pwTok hW (padd hnE hI)) (pconst [true])).not ht0 ht1)
    exact ((hlo.and hhi).and htight).of_eq fun q ↦ by simp only [checkPotentialEdge]
  have hVert : ComputableInPolyTime encGWI encodeBool
      (fun q ↦ checkPotentialVert q.1.1 q.1.2 which q.2) := by
    have hbase := padd (padd (pconst 2) (pmul (pconst 13) hnE)) (pmul (pconst 8) hI)
    have hlo := pCheckLower (poly_gBalScaled which) hdTot
      (pgTok hG hbase) (pgTok hG (padd hbase (pconst 1)))
      (pgTok hG (padd hbase (pconst 2))) (pgTok hG (padd hbase (pconst 3)))
    have hhi := pCheckUpper (poly_gBalScaled which) hdTot
      (pgTok hG (padd hbase (pconst 4))) (pgTok hG (padd hbase (pconst 5)))
      (pgTok hG (padd hbase (pconst 6))) (pgTok hG (padd hbase (pconst 7)))
    have ht0 := pCheckTight (poly_gBalScaled which) hdTot
      (pgTok hG hbase) (pgTok hG (padd hbase (pconst 1)))
      (pgTok hG (padd hbase (pconst 2))) (pgTok hG (padd hbase (pconst 3)))
    have ht1 := pCheckTight (poly_gBalScaled which) hdTot
      (pgTok hG (padd hbase (pconst 4))) (pgTok hG (padd hbase (pconst 5)))
      (pgTok hG (padd hbase (pconst 6))) (pgTok hG (padd hbase (pconst 7)))
    have htight := (peqB (pwTok hW (padd (pmul (pconst 2) hnE) hI)) (pconst [true])).not.or
      (ComputableInPolyTime.ite
        (peqB (pwTok hW (padd (padd (pmul (pconst 2) hnE) hnV) hI)) (pconst [true])).not ht0 ht1)
    exact ((hlo.and hhi).and htight).of_eq fun q ↦ by simp only [checkPotentialVert]
  exact (poly_fst_numE.forall_lt hEdge).and (poly_fst_numV.forall_lt hVert)

/-- `alphaTreeNonExtremalVerifier` is computable in polynomial time. -/
theorem computableInPolyTime_alphaTreeNonExtremalVerifier :
    ComputableInPolyTime (encodeProdList encodeRatNetworkInput (id : List Bool → List Bool))
      encodeBool alphaTreeNonExtremalVerifier := by
  let encGW := encodeProdList encodeRatNetworkInput (id : List Bool → List Bool)
  let encGWI := encodeProdList encGW unaryUnit
  have hG0 := poly_fst_encG
  have hW0 : ComputableInPolyTime encGW id (fun p : RatNetworkInput × List Bool ↦ p.2) :=
    computableInPolyTime_snd _ _
  have hnV0 := poly_fst_numV
  have hnE0 := poly_fst_numE
  have hG := (computableInPolyTime_fst encGW unaryUnit).comp hG0
  have hW := (computableInPolyTime_fst encGW unaryUnit).comp hW0
  have hnV := (computableInPolyTime_fst encGW unaryUnit).comp hnV0
  have hnE := (computableInPolyTime_fst encGW unaryUnit).comp hnE0
  have hI : ComputableInPolyTime encGWI unaryUnit
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encGW unaryUnit
  have hb1 := poly_potBase false hnV hnE
  have hb2 := poly_potBase true hnV hnE
  have hshapeE := hnE0.forall_lt
    ((pcmp (pwTok hW hI) (pconst [true])).and (pcmp (pwTok hW (padd hnE hI)) (pconst [true])))
  have hshapeV := hnV0.forall_lt
    (((((pcmp (pwTok hW (padd (pmul (pconst 2) hnE) hI)) (pconst [true])).and
      (pcmp (pwTok hW (padd (padd (pmul (pconst 2) hnE) hnV) hI)) (pconst [true]))).and
      (pcmp (pwTok hW (padd hb1 (pmul (pconst 3) hI))) (pconst [true]))).and
      (pcmp (pconst [true]) (pwTok hW (padd (padd hb1 (pmul (pconst 3) hI)) (pconst 2))))).and
      ((pcmp (pwTok hW (padd hb2 (pmul (pconst 3) hI))) (pconst [true])).and
      (pcmp (pconst [true]) (pwTok hW (padd (padd hb2 (pmul (pconst 3) hI)) (pconst 2))))))
  have hshape := hshapeE.and hshapeV
  have hnorm :=
    (peqB (pwTok hW0 (padd (poly_potBase false hnV0 hnE0) (pconst 1))) (pconst [])).and
    (peqB (pwTok hW0 (padd (poly_potBase true hnV0 hnE0) (pconst 1))) (pconst []))
  have hdiff := hnV0.exists_lt
    (psEq
      (psMul (psFromBit (peqB (pwTok hW (padd hb1 (pmul (pconst 3) hI))) (pconst [true]))
          (pwTok hW (padd (padd hb1 (pmul (pconst 3) hI)) (pconst 1))))
        ((pwTok hW (padd (padd hb2 (pmul (pconst 3) hI)) (pconst 2))).prodMk (pconst [])))
      (psMul (psFromBit (peqB (pwTok hW (padd hb2 (pmul (pconst 3) hI))) (pconst [true]))
          (pwTok hW (padd (padd hb2 (pmul (pconst 3) hI)) (pconst 1))))
        ((pwTok hW (padd (padd hb1 (pmul (pconst 3) hI)) (pconst 2))).prodMk (pconst [])))).not
  let encGWII := encodeProdList encGWI unaryUnit
  have hG2 := (computableInPolyTime_fst encGWI unaryUnit).comp hG
  have hW2 := (computableInPolyTime_fst encGWI unaryUnit).comp hW
  have hnV2 := (computableInPolyTime_fst encGWI unaryUnit).comp hnV
  have hnE2 := (computableInPolyTime_fst encGWI unaryUnit).comp hnE
  have hV1 := (computableInPolyTime_fst encGWI unaryUnit).comp hI
  have hJ := computableInPolyTime_snd encGWI unaryUnit
  have hinEF2 := peqB (pwTok hW2 hJ) (pconst [true])
  have hinVF1 := peqB (pwTok hW (padd (pmul (pconst 2) hnE) hI)) (pconst [true])
  have hinVF2 := peqB (pwTok hW2 (padd (pmul (pconst 2) hnE2) hJ)) (pconst [true])
  have halphaEdge := hnE.exists_lt
    (((peqB (pwTok hW2 (padd (padd (pmul (pconst 2) hnE2) (pmul (pconst 2) hnV2)) hV1))
        (pbin hJ)).and hinEF2.not).and
      ((peqB (pgTok hG2 (padd (pconst 2) (pmul (pconst 13) hJ))) (pbin hV1)).or
       (peqB (pgTok hG2 (padd (padd (pconst 2) (pmul (pconst 13) hJ)) (pconst 1))) (pbin hV1))))
  have halphaInj := hnV.forall_lt
    (((peq_u hJ hV1).or hinVF2.not).or
      (peqB (pwTok hW2 (padd (padd (pmul (pconst 2) hnE2) (pmul (pconst 2) hnV2)) hV1))
        (pwTok hW2 (padd (padd (pmul (pconst 2) hnE2) (pmul (pconst 2) hnV2)) hJ))).not)
  have halpha := hnV0.forall_lt (hinVF1.not.or (halphaEdge.and halphaInj))
  have hcntE := hnE0.count_lt (peqB (pwTok hW hI) (pconst [true]))
  have hcntV := hnV0.count_lt hinVF1
  have hsize := peq_u (padd (padd hcntE hcntV) (pconst 1)) hnV0
  have hinS : ComputableInPolyTime encGWI encodeBool
      (fun q : (RatNetworkInput × List Bool) × ℕ ↦
        eqBits (wTokBits q.1.2 q.2) [true] ||
        (List.range q.1.1.numV).any fun v ↦
          eqBits (wTokBits q.1.2 (2 * q.1.1.numE + v)) [true] &&
          eqBits (wTokBits q.1.2 (2 * q.1.1.numE + 2 * q.1.1.numV + v)) (encodeBinaryNat q.2)) :=
    (peqB (pwTok hW hI) (pconst [true])).or (hnV.exists_lt
      (hinVF2.and (peqB
        (pwTok hW2 (padd (padd (pmul (pconst 2) hnE2) (pmul (pconst 2) hnV2)) hJ)) (pbin hV1))))
  have hG3 := (computableInPolyTime_fst encGWII unaryUnit).comp hG2
  have hW3 := (computableInPolyTime_fst encGWII unaryUnit).comp hW2
  have hnV3 := (computableInPolyTime_fst encGWII unaryUnit).comp hnV2
  have hnE3 := (computableInPolyTime_fst encGWII unaryUnit).comp hnE2
  have hV3 := (computableInPolyTime_fst encGWII unaryUnit).comp hV1
  have hE3 := (computableInPolyTime_fst encGWII unaryUnit).comp hJ
  have hU3 := computableInPolyTime_snd encGWII unaryUnit
  have hstepU := hnV2.exists_lt
    ((((peqB (pgTok hG3 (padd (pconst 2) (pmul (pconst 13) hE3))) (pbin hV3)).and
        (peqB (pgTok hG3 (padd (padd (pconst 2) (pmul (pconst 13) hE3)) (pconst 1)))
          (pbin hU3))).or
       ((peqB (pgTok hG3 (padd (padd (pconst 2) (pmul (pconst 13) hE3)) (pconst 1)))
          (pbin hV3)).and
        (peqB (pgTok hG3 (padd (pconst 2) (pmul (pconst 13) hE3))) (pbin hU3)))).and
      (peqB (paddB (pwTok hW3 (padd (padd (pmul (pconst 2) hnE3) (pmul (pconst 3) hnV3)) hU3))
          (pconst [true]))
        (pwTok hW3 (padd (padd (pmul (pconst 2) hnE3) (pmul (pconst 3) hnV3)) hV3))))
  have hdist :=
    (peqB (pwTok hW0 (padd (pmul (pconst 2) hnE0) (pmul (pconst 3) hnV0))) (pconst [])).and
    (hnV0.forall_lt
      ((peq_u hI (pconst 0)).or
        (((pcmp (pconst [true]) (pwTok hW (padd (padd (pmul (pconst 2) hnE) (pmul (pconst 3) hnV))
            hI))).and
          (pcmp (pbin hnV) (pwTok hW (padd (padd (pmul (pconst 2) hnE) (pmul (pconst 3) hnV))
            hI))).not).and
         (hnE.exists_lt (((((computableInPolyTime_fst encGWI unaryUnit).comp
           (computableInPolyTime_fst encGW unaryUnit)).prodMk hJ).comp hinS).and hstepU)))))
  exact ((((((hshape.and hnorm).and hdiff).and halpha).and hsize).and hdist).and
    ((poly_checkPotentialBits false).and (poly_checkPotentialBits true))).of_eq fun p ↦ by
    simp only [alphaTreeNonExtremalVerifier, Function.comp_apply, Bool.and_assoc]

end PolyTimeProofs

end Papers.arxiv_2308_07396
