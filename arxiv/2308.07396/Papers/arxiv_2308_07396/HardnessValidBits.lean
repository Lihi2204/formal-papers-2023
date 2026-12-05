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

public import Papers.arxiv_2308_07396.HardnessRetractArith

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Canonical Bit-Level Validity Predicate and Decoders for `RatNetworkInput`

Defines the fallback `K₂` rational network, polynomial-time canonical bit-level validity predicate
`isValidRatNetworkBits`, and rational decoders (`decodeRatBits`, `decodeWithBotRatBits`,
`decodeWithTopRatBits`) for Section 4.2 (`thm:rep_prop_hard`) of Brandenberg and Stursberg,
*Extremal solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
Trees* (`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.k2RatNetwork`: concrete non-degenerate single-edge `K₂` fallback
  rational network.
- `Papers.arxiv_2308_07396.listEqBits`, `Papers.arxiv_2308_07396.binReencodeBits`,
  `Papers.arxiv_2308_07396.evalBitsBounded`: polynomial-time list equality, canonical token
  re-encoding, and bounded unary token evaluation.
- `Papers.arxiv_2308_07396.isValidRatBits`, `Papers.arxiv_2308_07396.isValidPosRatBits`,
  `Papers.arxiv_2308_07396.isValidExtRatBits`,
  `Papers.arxiv_2308_07396.checkRatBoundLeBits`: bit-level rational and bound predicates.
- `Papers.arxiv_2308_07396.bfsStep`, `Papers.arxiv_2308_07396.isWeaklyConnectedBits`:
  polynomial-time BFS weak-connectivity check on bit-encoded graphs.
- `Papers.arxiv_2308_07396.isValidRatNetworkBits`,
  `Papers.arxiv_2308_07396.computableInPolyTime_isValidRatNetworkBits`: full polynomial-time
  canonical bitstring validity predicate.
- `Papers.arxiv_2308_07396.decodeRatBits`, `Papers.arxiv_2308_07396.decodeWithBotRatBits`,
  `Papers.arxiv_2308_07396.decodeWithTopRatBits`: canonical bit-level rational decoders.

## Source correspondence

Computational encoding validity and decoding primitives supporting Section 4.2 (`thm:rep_prop_hard`)
of `Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability

/-! ### 1. Polynomial-Time Combinator Helpers -/

section PolyHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq_u {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ple_u {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma papp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcmp {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ cmpBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_cmpBits

private lemma peqB {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ eqBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eqBits

private lemma paddB {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ addBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_addBits

private lemma pmulB {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ mulBits (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_mulBits

private lemma pbin {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeBinaryNat_unary

private lemma ptok {fL : α → List Bool} {fk : α → ℕ}
    (hL : ComputableInPolyTime ea id fL) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ nthBinTokenBits (fL x) (fk x)) :=
  (hL.prodMk hk).comp computableInPolyTime_nthBinTokenBits

private lemma psFromBit [Finite αΓ] {fs : α → Bool} {fm : α → List Bool}
    (hfs : ComputableInPolyTime ea encodeBool fs) (hfm : ComputableInPolyTime ea id fm) :
    ComputableInPolyTime ea (encodeProdList (id : List Bool → List Bool) id)
      (fun x ↦ sFromBit (fs x) (fm x)) :=
  ((ComputableInPolyTime.ite hfs (pconst []) hfm).prodMk
    (ComputableInPolyTime.ite hfs hfm (pconst []))).of_eq fun x ↦ by
    cases fs x <;> rfl

private lemma psMul {fa fb : α → SignedBits}
    (hfa : ComputableInPolyTime ea (encodeProdList id id) fa)
    (hfb : ComputableInPolyTime ea (encodeProdList id id) fb) :
    ComputableInPolyTime ea (encodeProdList (id : List Bool → List Bool) id)
      (fun x ↦ sMul (fa x) (fb x)) :=
  let a1 := hfa.comp (computableInPolyTime_fst id id)
  let a2 := hfa.comp (computableInPolyTime_snd id id)
  let b1 := hfb.comp (computableInPolyTime_fst id id)
  let b2 := hfb.comp (computableInPolyTime_snd id id)
  (paddB (pmulB a1 b1) (pmulB a2 b2)).prodMk (paddB (pmulB a1 b2) (pmulB a2 b1))

private lemma psLe {fa fb : α → SignedBits}
    (hfa : ComputableInPolyTime ea (encodeProdList id id) fa)
    (hfb : ComputableInPolyTime ea (encodeProdList id id) fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ sLe (fa x) (fb x)) :=
  pcmp
    (paddB (hfa.comp (computableInPolyTime_fst id id))
      (hfb.comp (computableInPolyTime_snd id id)))
    (paddB (hfb.comp (computableInPolyTime_fst id id))
      (hfa.comp (computableInPolyTime_snd id id)))

end PolyHelpers

/-! ### 2. Fallback Network, Canonical Checks, and Bit-Level Validity -/

section ValidBits

/-- Concrete non-degenerate fallback `RatNetworkInput` on the single-edge `K₂` graph (`0 → 1`)
with unit elasticity and infinite bounds. -/
def k2RatNetwork : RatNetworkInput where
  numV := 2
  numE := 1
  src := ![0]
  dst := ![1]
  noLoop := fun e ↦ by fin_cases e; decide
  antiSymm := fun e₁ e₂ _ ↦ by fin_cases e₁; fin_cases e₂; rfl
  weaklyConnected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h01 : (underlyingSimpleGraph (![(0 : Fin 2)]) ![1]).Adj 0 1 :=
      underlyingSimpleGraph_adj_of_edge (e := (0 : Fin 1)) (by decide)
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.rfl
  b := ![1]
  hb := fun e ↦ by fin_cases e; norm_num
  pLower := ![⊥, ⊥]
  pUpper := ![⊤, ⊤]
  hp := fun v ↦ by fin_cases v <;> simp
  fLower := ![⊥]
  fUpper := ![⊤]
  hf := fun e ↦ by fin_cases e; simp

lemma k2RatNetwork_numV : k2RatNetwork.numV = 2 := rfl
lemma k2RatNetwork_numE : k2RatNetwork.numE = 1 := rfl
lemma k2RatNetwork_src : k2RatNetwork.src = ![(0 : Fin 2)] := rfl
lemma k2RatNetwork_dst : k2RatNetwork.dst = ![(1 : Fin 2)] := rfl
lemma k2RatNetwork_b : k2RatNetwork.b = ![1] := rfl
lemma k2RatNetwork_pLower : k2RatNetwork.pLower = ![⊥, ⊥] := rfl
lemma k2RatNetwork_pUpper : k2RatNetwork.pUpper = ![⊤, ⊤] := rfl
lemma k2RatNetwork_fLower : k2RatNetwork.fLower = ![⊥] := rfl
lemma k2RatNetwork_fUpper : k2RatNetwork.fUpper = ![⊤] := rfl
lemma k2RatNetwork_toNetwork_src : k2RatNetwork.toNetwork.src = ![(0 : Fin 2)] := rfl
lemma k2RatNetwork_toNetwork_dst : k2RatNetwork.toNetwork.dst = ![(1 : Fin 2)] := rfl
lemma k2RatNetwork_toNetwork_b : k2RatNetwork.toNetwork.b = fun e ↦ (k2RatNetwork.b e : ℝ) := rfl

/-- Exact bitlist equality test on `List Bool`. -/
def listEqBits (a b : List Bool) : Bool :=
  decide (a.length = b.length) &&
    (List.range a.length).all fun i ↦ a.getD i false == b.getD i false

lemma listEqBits_def (a b : List Bool) :
    listEqBits a b =
      (decide (a.length = b.length) &&
        (List.range a.length).all fun i ↦ a.getD i false == b.getD i false) := rfl

lemma listEqBits_eq_decide (a b : List Bool) : listEqBits a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, listEqBits_def, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine List.ext_getElem hlen fun i hi _ ↦ ?_
    have hi' := hall i (List.mem_range.mpr hi)
    simp only [beq_iff_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some] at hi'
    exact hi'
  · rintro rfl
    refine ⟨rfl, fun i _ ↦ by simp⟩

private lemma plistEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ listEqBits (f x) (g x)) :=
  (peq_u (hf.comp (computableInPolyTime_length id)) (hg.comp (computableInPolyTime_length id))).and
    ((hf.comp (computableInPolyTime_length id)).forall_lt
      ((pgetD (pfst.comp hf) psnd).beq_bool (pgetD (pfst.comp hg) psnd)))

private lemma range_flatMap_getD_loc (L : List Bool) (g : Bool → List Bool) :
    (List.range L.length).flatMap (fun i ↦ g (L.getD i false)) = L.flatMap g := by
  have hL : (List.range L.length).map (fun i ↦ L.getD i false) = L := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  conv_rhs => rw [← hL, List.flatMap_map]

/-- Re-encodes the `binTokenCount L` extracted tokens of `L` using the canonical 2-bit-delimited
format. -/
def binReencodeBits (L : List Bool) : List Bool :=
  (List.range (binTokenCount L)).flatMap fun k ↦
    ((nthBinTokenBits L k).flatMap fun b ↦ [true, b]) ++ [false, false]

lemma binReencodeBits_def (L : List Bool) :
    binReencodeBits L =
      (List.range (binTokenCount L)).flatMap fun k ↦
        ((nthBinTokenBits L k).flatMap fun b ↦ [true, b]) ++ [false, false] := rfl

lemma poly_binReencodeBits :
    ComputableInPolyTime (id : List Bool → List Bool) id binReencodeBits := by
  let encL := (id : List Bool → List Bool)
  let enc1 := encodeProdList encL unaryUnit
  have hTok : ComputableInPolyTime enc1 id (fun q : List Bool × ℕ ↦ nthBinTokenBits q.1 q.2) :=
    computableInPolyTime_nthBinTokenBits
  have hTokLen : ComputableInPolyTime enc1 unaryUnit
      (fun q : List Bool × ℕ ↦ (nthBinTokenBits q.1 q.2).length) :=
    hTok.comp (computableInPolyTime_length id)
  have hChunk : ComputableInPolyTime enc1 id
      (fun q : List Bool × ℕ ↦
        (List.range (nthBinTokenBits q.1 q.2).length).flatMap fun i ↦
          if (nthBinTokenBits q.1 q.2).getD i false then [true, true] else [true, false]) :=
    hTokLen.build_flatMap_bool
      (ComputableInPolyTime.ite (pgetD (pfst.comp hTok) psnd)
        (pconst [true, true]) (pconst [true, false]))
  have hBody : ComputableInPolyTime enc1 id
      (fun q : List Bool × ℕ ↦
        ((nthBinTokenBits q.1 q.2).flatMap fun b ↦ [true, b]) ++ [false, false]) :=
    (papp hChunk (pconst [false, false])).of_eq fun ⟨L, k⟩ ↦ by
      dsimp only
      rw [range_flatMap_getD_loc _ fun b ↦ if (b = true) then [true, true] else [true, false]]
      congr 1
      refine List.flatMap_congr fun b _ ↦ ?_
      cases b <;> rfl
  exact computableInPolyTime_binTokenCount.build_flatMap_bool hBody

/-- Bounded unary evaluation of `tok` capped at `B + 1` (exact when `evalBits tok ≤ B`). -/
def evalBitsBounded (B : ℕ) (tok : List Bool) : ℕ :=
  ((List.range (B + 1)).filter fun u ↦ !(cmpBits tok (encodeBinaryNat u))).length

lemma evalBitsBounded_def (B : ℕ) (tok : List Bool) :
    evalBitsBounded B tok =
      ((List.range (B + 1)).filter fun u ↦ !(cmpBits tok (encodeBinaryNat u))).length := rfl

lemma evalBitsBounded_eq (B : ℕ) (tok : List Bool) :
    evalBitsBounded B tok = min (evalBits tok) (B + 1) := by
  have hpred : (fun u ↦ !(cmpBits tok (encodeBinaryNat u))) =
      fun u ↦ decide (u < evalBits tok) := funext fun u ↦ by
    rw [cmpBits_eq_decide, evalBits_encodeBinaryNat]
    by_cases h : u < evalBits tok
    · simp [h, show ¬ evalBits tok ≤ u by omega]
    · simp [h, show evalBits tok ≤ u by omega]
  have hcnt : ∀ n v, ((List.range n).filter fun u ↦ decide (u < v)).length = min v n := by
    intro n v
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases h : n < v
      · simp [h]; omega
      · simp [h]; omega
  rw [evalBitsBounded_def, hpred, hcnt]

lemma poly_evalBitsBounded {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fB : α → ℕ} {ftok : α → List Bool}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (htok : ComputableInPolyTime ea id ftok) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ evalBitsBounded (fB x) (ftok x)) :=
  (hB.comp computableInPolyTime_succ_unary).count_lt
    ((pcmp (pfst.comp htok) (pbin psnd)).not)

/-- Canonical bit-level validity check for `[sgn, num, den]` representing a rational number. -/
def isValidRatBits (sgn num den : List Bool) : Bool :=
  cmpBits sgn [true] && cmpBits [true] den &&
    (!(eqBits sgn [true]) || cmpBits [true] num) && coprimeBits num den

lemma isValidRatBits_def (sgn num den : List Bool) :
    isValidRatBits sgn num den =
      (cmpBits sgn [true] && cmpBits [true] den &&
        (!(eqBits sgn [true]) || cmpBits [true] num) && coprimeBits num den) := rfl

/-- Canonical bit-level validity check for `[sgn, num, den]` representing a strictly positive
rational number. -/
def isValidPosRatBits (sgn num den : List Bool) : Bool :=
  eqBits sgn [] && cmpBits [true] num && cmpBits [true] den && coprimeBits num den

lemma isValidPosRatBits_def (sgn num den : List Bool) :
    isValidPosRatBits sgn num den =
      (eqBits sgn [] && cmpBits [true] num && cmpBits [true] den && coprimeBits num den) := rfl

/-- Canonical bit-level validity check for `[tag, sgn, num, den]` representing `WithBot ℚ` or
`WithTop ℚ`. -/
def isValidExtRatBits (tag sgn num den : List Bool) : Bool :=
  (eqBits tag [] && eqBits sgn [] && eqBits num [] && eqBits den [true]) ||
    (eqBits tag [true] && isValidRatBits sgn num den)

lemma isValidExtRatBits_def (tag sgn num den : List Bool) :
    isValidExtRatBits tag sgn num den =
      ((eqBits tag [] && eqBits sgn [] && eqBits num [] && eqBits den [true]) ||
        (eqBits tag [true] && isValidRatBits sgn num den)) := rfl

/-- Cross-multiplied compatibility check `ratBoundLe l u` on tokenized extended rationals. -/
def checkRatBoundLeBits (lTag lSgn lNum lDen uTag uSgn uNum uDen : List Bool) : Bool :=
  !(eqBits lTag [true]) || !(eqBits uTag [true]) ||
    sLe (sMul (sFromBit (eqBits lSgn [true]) lNum) (uDen, []))
      (sMul (sFromBit (eqBits uSgn [true]) uNum) (lDen, []))

lemma checkRatBoundLeBits_def (lTag lSgn lNum lDen uTag uSgn uNum uDen : List Bool) :
    checkRatBoundLeBits lTag lSgn lNum lDen uTag uSgn uNum uDen =
      (!(eqBits lTag [true]) || !(eqBits uTag [true]) ||
        sLe (sMul (sFromBit (eqBits lSgn [true]) lNum) (uDen, []))
          (sMul (sFromBit (eqBits uSgn [true]) uNum) (lDen, []))) := rfl

/-- One BFS relaxation round over a `numV`-bit reachability mask for `(src, dst)` extracted from
`L`. -/
def bfsStep (q : (List Bool × ℕ) × List Bool) : List Bool :=
  let L := q.1.1
  let R := q.2
  let nV := evalBitsBounded L.length (nthBinTokenBits L 0)
  let nE := evalBitsBounded L.length (nthBinTokenBits L 1)
  (List.range nV).map fun v ↦
    R.getD v false ||
      (List.range nE).any fun e ↦
        let s := nthBinTokenBits L (2 + 13 * e)
        let d := nthBinTokenBits L (2 + 13 * e + 1)
        (List.range nV).any fun u ↦
          R.getD u false &&
            ((eqBits s (encodeBinaryNat u) && eqBits d (encodeBinaryNat v)) ||
             (eqBits s (encodeBinaryNat v) && eqBits d (encodeBinaryNat u)))

lemma bfsStep_def (q : (List Bool × ℕ) × List Bool) :
    bfsStep q =
      let L := q.1.1
      let R := q.2
      let nV := evalBitsBounded L.length (nthBinTokenBits L 0)
      let nE := evalBitsBounded L.length (nthBinTokenBits L 1)
      (List.range nV).map fun v ↦
        R.getD v false ||
          (List.range nE).any fun e ↦
            let s := nthBinTokenBits L (2 + 13 * e)
            let d := nthBinTokenBits L (2 + 13 * e + 1)
            (List.range nV).any fun u ↦
              R.getD u false &&
                ((eqBits s (encodeBinaryNat u) && eqBits d (encodeBinaryNat v)) ||
                 (eqBits s (encodeBinaryNat v) && eqBits d (encodeBinaryNat u))) := rfl

/-- Checks weak connectivity of the graph encoded in `L` via `nV`-round Boolean reachability from
vertex `0`. -/
def isWeaklyConnectedBits (L : List Bool) : Bool :=
  let nV := evalBitsBounded L.length (nthBinTokenBits L 0)
  let R := iterUnary bfsStep (fun L' ↦
    (List.range (evalBitsBounded L'.length (nthBinTokenBits L' 0))).map fun v ↦ decide (v = 0))
    L nV
  (List.range nV).all fun v ↦ R.getD v false

lemma isWeaklyConnectedBits_def (L : List Bool) :
    isWeaklyConnectedBits L =
      let nV := evalBitsBounded L.length (nthBinTokenBits L 0)
      let R := iterUnary bfsStep (fun L' ↦
        (List.range (evalBitsBounded L'.length (nthBinTokenBits L' 0))).map
          fun v ↦ decide (v = 0)) L nV
      (List.range nV).all fun v ↦ R.getD v false := rfl

/-- Full polynomial-time syntactic and semantic validity predicate for canonical
`RatNetworkInput` bitstrings `encodeRatNetworkInput G`. -/
def isValidRatNetworkBits (L : List Bool) : Bool :=
  let nTok := binTokenCount L
  let nV := evalBitsBounded L.length (nthBinTokenBits L 0)
  let nE := evalBitsBounded L.length (nthBinTokenBits L 1)
  let tok := nthBinTokenBits L
  let canonOk :=
    (List.range nTok).all (fun k ↦ listEqBits (stripBits (tok k)) (tok k)) &&
    listEqBits (binReencodeBits L) L &&
    decide (1 ≤ nV) && decide (nTok = 2 + 13 * nE + 8 * nV)
  let graphOk :=
    (List.range nE).all (fun e ↦
      !(cmpBits (encodeBinaryNat nV) (tok (2 + 13 * e))) &&
      !(cmpBits (encodeBinaryNat nV) (tok (2 + 13 * e + 1))) &&
      !(eqBits (tok (2 + 13 * e)) (tok (2 + 13 * e + 1)))) &&
    (List.range nE).all (fun e₁ ↦ (List.range nE).all fun e₂ ↦
      decide (e₁ = e₂) ||
      !((eqBits (tok (2 + 13 * e₁)) (tok (2 + 13 * e₂)) &&
         eqBits (tok (2 + 13 * e₁ + 1)) (tok (2 + 13 * e₂ + 1))) ||
        (eqBits (tok (2 + 13 * e₁)) (tok (2 + 13 * e₂ + 1)) &&
         eqBits (tok (2 + 13 * e₁ + 1)) (tok (2 + 13 * e₂))))) &&
    isWeaklyConnectedBits L
  let edgeOk := (List.range nE).all fun e ↦
    let base := 2 + 13 * e
    isValidPosRatBits (tok (base + 2)) (tok (base + 3)) (tok (base + 4)) &&
    isValidExtRatBits (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) (tok (base + 8)) &&
    isValidExtRatBits (tok (base + 9)) (tok (base + 10)) (tok (base + 11)) (tok (base + 12)) &&
    checkRatBoundLeBits (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) (tok (base + 8))
      (tok (base + 9)) (tok (base + 10)) (tok (base + 11)) (tok (base + 12))
  let vertOk := (List.range nV).all fun v ↦
    let base := 2 + 13 * nE + 8 * v
    isValidExtRatBits (tok base) (tok (base + 1)) (tok (base + 2)) (tok (base + 3)) &&
    isValidExtRatBits (tok (base + 4)) (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) &&
    checkRatBoundLeBits (tok base) (tok (base + 1)) (tok (base + 2)) (tok (base + 3))
      (tok (base + 4)) (tok (base + 5)) (tok (base + 6)) (tok (base + 7))
  canonOk && graphOk && edgeOk && vertOk

lemma isValidRatNetworkBits_def (L : List Bool) :
    isValidRatNetworkBits L =
      (let nTok := binTokenCount L
      let nV := evalBitsBounded L.length (nthBinTokenBits L 0)
      let nE := evalBitsBounded L.length (nthBinTokenBits L 1)
      let tok := nthBinTokenBits L
      ((List.range nTok).all (fun k ↦ listEqBits (stripBits (tok k)) (tok k)) &&
        listEqBits (binReencodeBits L) L &&
        decide (1 ≤ nV) && decide (nTok = 2 + 13 * nE + 8 * nV)) &&
      ((List.range nE).all (fun e ↦
        !(cmpBits (encodeBinaryNat nV) (tok (2 + 13 * e))) &&
        !(cmpBits (encodeBinaryNat nV) (tok (2 + 13 * e + 1))) &&
        !(eqBits (tok (2 + 13 * e)) (tok (2 + 13 * e + 1)))) &&
      (List.range nE).all (fun e₁ ↦ (List.range nE).all fun e₂ ↦
        decide (e₁ = e₂) ||
        !((eqBits (tok (2 + 13 * e₁)) (tok (2 + 13 * e₂)) &&
           eqBits (tok (2 + 13 * e₁ + 1)) (tok (2 + 13 * e₂ + 1))) ||
          (eqBits (tok (2 + 13 * e₁)) (tok (2 + 13 * e₂ + 1)) &&
           eqBits (tok (2 + 13 * e₁ + 1)) (tok (2 + 13 * e₂))))) &&
      isWeaklyConnectedBits L) &&
      ((List.range nE).all fun e ↦
        let base := 2 + 13 * e
        isValidPosRatBits (tok (base + 2)) (tok (base + 3)) (tok (base + 4)) &&
        isValidExtRatBits (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) (tok (base + 8)) &&
        isValidExtRatBits (tok (base + 9)) (tok (base + 10)) (tok (base + 11)) (tok (base + 12)) &&
        checkRatBoundLeBits (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) (tok (base + 8))
          (tok (base + 9)) (tok (base + 10)) (tok (base + 11)) (tok (base + 12))) &&
      ((List.range nV).all fun v ↦
        let base := 2 + 13 * nE + 8 * v
        isValidExtRatBits (tok base) (tok (base + 1)) (tok (base + 2)) (tok (base + 3)) &&
        isValidExtRatBits (tok (base + 4)) (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) &&
        checkRatBoundLeBits (tok base) (tok (base + 1)) (tok (base + 2)) (tok (base + 3))
          (tok (base + 4)) (tok (base + 5)) (tok (base + 6)) (tok (base + 7)))) := rfl

private lemma pValidRat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fs fn fd : α → List Bool}
    (hs : ComputableInPolyTime ea id fs) (hn : ComputableInPolyTime ea id fn)
    (hd : ComputableInPolyTime ea id fd) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isValidRatBits (fs x) (fn x) (fd x)) :=
  (((pcmp hs (pconst [true])).and (pcmp (pconst [true]) hd)).and
    ((peqB hs (pconst [true])).not.or (pcmp (pconst [true]) hn))).and
    ((hn.prodMk hd).comp computableInPolyTime_coprimeBits)

private lemma pValidPosRat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fs fn fd : α → List Bool}
    (hs : ComputableInPolyTime ea id fs) (hn : ComputableInPolyTime ea id fn)
    (hd : ComputableInPolyTime ea id fd) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isValidPosRatBits (fs x) (fn x) (fd x)) :=
  (((peqB hs (pconst [])).and (pcmp (pconst [true]) hn)).and
    (pcmp (pconst [true]) hd)).and ((hn.prodMk hd).comp computableInPolyTime_coprimeBits)

private lemma pValidExtRat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {ft fs fn fd : α → List Bool}
    (ht : ComputableInPolyTime ea id ft) (hs : ComputableInPolyTime ea id fs)
    (hn : ComputableInPolyTime ea id fn) (hd : ComputableInPolyTime ea id fd) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isValidExtRatBits (ft x) (fs x) (fn x) (fd x)) :=
  ((((peqB ht (pconst [])).and (peqB hs (pconst []))).and (peqB hn (pconst []))).and
    (peqB hd (pconst [true]))).or ((peqB ht (pconst [true])).and (pValidRat hs hn hd))

private lemma pCheckRatBoundLe {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {flt fls fln fld fut fus fun_ fud : α → List Bool}
    (hlt : ComputableInPolyTime ea id flt) (hls : ComputableInPolyTime ea id fls)
    (hln : ComputableInPolyTime ea id fln) (hld : ComputableInPolyTime ea id fld)
    (hut : ComputableInPolyTime ea id fut) (hus : ComputableInPolyTime ea id fus)
    (hun : ComputableInPolyTime ea id fun_) (hud : ComputableInPolyTime ea id fud) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ checkRatBoundLeBits (flt x) (fls x) (fln x) (fld x)
        (fut x) (fus x) (fun_ x) (fud x)) :=
  ((peqB hlt (pconst [true])).not.or (peqB hut (pconst [true])).not).or
    (psLe (psMul (psFromBit (peqB hls (pconst [true])) hln) (hud.prodMk (pconst [])))
      (psMul (psFromBit (peqB hus (pconst [true])) hun) (hld.prodMk (pconst []))))

lemma poly_isWeaklyConnectedBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isWeaklyConnectedBits := by
  let enc0 : List Bool → List Bool := id
  let encS := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  let encV := encodeProdList encS unaryUnit
  let encE := encodeProdList encV unaryUnit
  let encU := encodeProdList encE unaryUnit
  have hnV0 : ComputableInPolyTime enc0 unaryUnit
      (fun L ↦ evalBitsBounded L.length (nthBinTokenBits L 0)) :=
    poly_evalBitsBounded (computableInPolyTime_length id)
      (ptok (computableInPolyTime_id id) (pconst 0))
  have hinit : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun L ↦ (List.range (evalBitsBounded L.length (nthBinTokenBits L 0))).map
        fun v ↦ decide (v = 0)) :=
    hnV0.build_bool_list (peq_u psnd (pconst 0))
  have hL_S : ComputableInPolyTime encS id
      (fun q : (List Bool × ℕ) × List Bool ↦ q.1.1) := pfst.comp pfst
  have hnVS := hL_S.comp hnV0
  have hnES : ComputableInPolyTime encS unaryUnit
      (fun q : (List Bool × ℕ) × List Bool ↦
        evalBitsBounded q.1.1.length (nthBinTokenBits q.1.1 1)) :=
    hL_S.comp (poly_evalBitsBounded (computableInPolyTime_length id)
      (ptok (computableInPolyTime_id id) (pconst 1)))
  have hRV : ComputableInPolyTime encV id
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hvV : ComputableInPolyTime encV unaryUnit
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦ q.2) := psnd
  have hnEV : ComputableInPolyTime encV unaryUnit
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦
        evalBitsBounded q.1.1.1.length (nthBinTokenBits q.1.1.1 1)) := pfst.comp hnES
  have hnVV : ComputableInPolyTime encV unaryUnit
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦
        evalBitsBounded q.1.1.1.length (nthBinTokenBits q.1.1.1 0)) := pfst.comp hnVS
  have hLE : ComputableInPolyTime encE id
      (fun q : (((List Bool × ℕ) × List Bool) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    pfst.comp (pfst.comp hL_S)
  have heE : ComputableInPolyTime encE unaryUnit
      (fun q : (((List Bool × ℕ) × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hnVE : ComputableInPolyTime encE unaryUnit
      (fun q : (((List Bool × ℕ) × List Bool) × ℕ) × ℕ ↦
        evalBitsBounded q.1.1.1.1.length (nthBinTokenBits q.1.1.1.1 0)) := pfst.comp hnVV
  have hLU : ComputableInPolyTime encU id
      (fun q : ((((List Bool × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.1) :=
    pfst.comp hLE
  have heU : ComputableInPolyTime encU unaryUnit
      (fun q : ((((List Bool × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp heE
  have hsrcU := ptok hLU (padd (pconst 2) (pmul (pconst 13) heU))
  have hdstU := ptok hLU (padd (padd (pconst 2) (pmul (pconst 13) heU)) (pconst 1))
  have hRE : ComputableInPolyTime encE id
      (fun q : (((List Bool × ℕ) × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp hRV
  have hRU_val : ComputableInPolyTime encU id
      (fun q : ((((List Bool × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) :=
    pfst.comp hRE
  have hRU := pgetD hRU_val psnd
  have hvU : ComputableInPolyTime encU unaryUnit
      (fun q : ((((List Bool × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp (pfst.comp hvV)
  have huU : ComputableInPolyTime encU unaryUnit
      (fun q : ((((List Bool × ℕ) × List Bool) × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hcondU := hRU.and
    (((peqB hsrcU (pbin huU)).and (peqB hdstU (pbin hvU))).or
     ((peqB hsrcU (pbin hvU)).and (peqB hdstU (pbin huU))))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) bfsStep :=
    hnVS.build_bool_list
      ((pgetD hRV hvV).or (hnEV.exists_lt (hnVE.exists_lt hcondU)))
  let init0 : List Bool → List Bool := fun L ↦
    (List.range (evalBitsBounded L.length (nthBinTokenBits L 0))).map fun v ↦ decide (v = 0)
  have hlen : ∀ (L : List Bool) (j : ℕ), j ≤ evalBitsBounded L.length (nthBinTokenBits L 0) →
      (iterUnary bfsStep init0 L j).length ≤
        (Polynomial.X + Polynomial.C 1).eval L.length := fun L j _ ↦ by
    have hinv : ∀ k, (iterUnary bfsStep init0 L k).length =
        evalBitsBounded L.length (nthBinTokenBits L 0) := fun k ↦ by
      induction k with
      | zero => simp [init0]
      | succ k _ => rw [iterUnary_succ]; simp [bfsStep]
    rw [hinv j, evalBitsBounded_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact (min_le_right _ _).trans (by omega)
  have hiter := hnV0.iterate_unary hinit hstep (Polynomial.X + Polynomial.C 1) hlen
  exact hnV0.forall_lt (pgetD (pfst.comp hiter) psnd)

/-- `isValidRatNetworkBits` is computable in polynomial time. -/
theorem computableInPolyTime_isValidRatNetworkBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isValidRatNetworkBits := by
  let enc0 : List Bool → List Bool := id
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hnTok : ComputableInPolyTime enc0 unaryUnit binTokenCount :=
    computableInPolyTime_binTokenCount
  have hnV : ComputableInPolyTime enc0 unaryUnit
      (fun L ↦ evalBitsBounded L.length (nthBinTokenBits L 0)) :=
    poly_evalBitsBounded (computableInPolyTime_length id)
      (ptok (computableInPolyTime_id id) (pconst 0))
  have hnE : ComputableInPolyTime enc0 unaryUnit
      (fun L ↦ evalBitsBounded L.length (nthBinTokenBits L 1)) :=
    poly_evalBitsBounded (computableInPolyTime_length id)
      (ptok (computableInPolyTime_id id) (pconst 1))
  have hL1 : ComputableInPolyTime enc1 id (fun q : List Bool × ℕ ↦ q.1) := pfst
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun q : List Bool × ℕ ↦ q.2) := psnd
  have hnV1 := hL1.comp hnV
  have hnE1 := hL1.comp hnE
  have hcanon :=
    (hnTok.forall_lt (plistEq ((ptok hL1 hi1).comp computableInPolyTime_stripBits)
      (ptok hL1 hi1))).and
    (plistEq poly_binReencodeBits (computableInPolyTime_id id)) |>.and
    ((ple_u (pconst 1) hnV).and (peq_u hnTok (padd (padd (pconst 2) (pmul (pconst 13) hnE))
      (pmul (pconst 8) hnV))))
  have hedgeBounds := hnE.forall_lt
    (((pcmp (pbin hnV1) (ptok hL1 (padd (pconst 2) (pmul (pconst 13) hi1)))).not.and
      (pcmp (pbin hnV1) (ptok hL1 (padd (padd (pconst 2) (pmul (pconst 13) hi1))
        (pconst 1)))).not).and
      (peqB (ptok hL1 (padd (pconst 2) (pmul (pconst 13) hi1)))
        (ptok hL1 (padd (padd (pconst 2) (pmul (pconst 13) hi1)) (pconst 1)))).not)
  have hL2 : ComputableInPolyTime enc2 id (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp hL1
  have he1 : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp hi1
  have he2 : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.2) := psnd
  have hs1 := ptok hL2 (padd (pconst 2) (pmul (pconst 13) he1))
  have hd1 := ptok hL2 (padd (padd (pconst 2) (pmul (pconst 13) he1)) (pconst 1))
  have hs2 := ptok hL2 (padd (pconst 2) (pmul (pconst 13) he2))
  have hd2 := ptok hL2 (padd (padd (pconst 2) (pmul (pconst 13) he2)) (pconst 1))
  have hanti := hnE.forall_lt (hnE1.forall_lt
    ((peq_u he1 he2).or (((peqB hs1 hs2).and (peqB hd1 hd2)).or
      ((peqB hs1 hd2).and (peqB hd1 hs2))).not))
  have hgraph := (hedgeBounds.and hanti).and poly_isWeaklyConnectedBits
  have hbaseE := padd (pconst 2) (pmul (pconst 13) hi1)
  have hEdge := hnE.forall_lt
    (((pValidPosRat (ptok hL1 (padd hbaseE (pconst 2))) (ptok hL1 (padd hbaseE (pconst 3)))
        (ptok hL1 (padd hbaseE (pconst 4)))).and
      (pValidExtRat (ptok hL1 (padd hbaseE (pconst 5))) (ptok hL1 (padd hbaseE (pconst 6)))
        (ptok hL1 (padd hbaseE (pconst 7))) (ptok hL1 (padd hbaseE (pconst 8))))).and
      (pValidExtRat (ptok hL1 (padd hbaseE (pconst 9))) (ptok hL1 (padd hbaseE (pconst 10)))
        (ptok hL1 (padd hbaseE (pconst 11))) (ptok hL1 (padd hbaseE (pconst 12)))) |>.and
      (pCheckRatBoundLe (ptok hL1 (padd hbaseE (pconst 5))) (ptok hL1 (padd hbaseE (pconst 6)))
        (ptok hL1 (padd hbaseE (pconst 7))) (ptok hL1 (padd hbaseE (pconst 8)))
        (ptok hL1 (padd hbaseE (pconst 9))) (ptok hL1 (padd hbaseE (pconst 10)))
        (ptok hL1 (padd hbaseE (pconst 11))) (ptok hL1 (padd hbaseE (pconst 12)))))
  have hbaseV := padd (padd (pconst 2) (pmul (pconst 13) hnE1)) (pmul (pconst 8) hi1)
  have hVert := hnV.forall_lt
    (((pValidExtRat (ptok hL1 hbaseV) (ptok hL1 (padd hbaseV (pconst 1)))
        (ptok hL1 (padd hbaseV (pconst 2))) (ptok hL1 (padd hbaseV (pconst 3)))).and
      (pValidExtRat (ptok hL1 (padd hbaseV (pconst 4))) (ptok hL1 (padd hbaseV (pconst 5)))
        (ptok hL1 (padd hbaseV (pconst 6))) (ptok hL1 (padd hbaseV (pconst 7))))).and
      (pCheckRatBoundLe (ptok hL1 hbaseV) (ptok hL1 (padd hbaseV (pconst 1)))
        (ptok hL1 (padd hbaseV (pconst 2))) (ptok hL1 (padd hbaseV (pconst 3)))
        (ptok hL1 (padd hbaseV (pconst 4))) (ptok hL1 (padd hbaseV (pconst 5)))
        (ptok hL1 (padd hbaseV (pconst 6))) (ptok hL1 (padd hbaseV (pconst 7)))))
  exact (((hcanon.and hgraph).and hEdge).and hVert).of_eq fun L ↦ by
    simp only [isValidRatNetworkBits, Function.comp_apply, Bool.and_assoc, id_eq]

/-- Decodes a canonical triple `(sgn, num, den)` to `ℚ`. -/
def decodeRatBits (sgn num den : List Bool) : ℚ :=
  ((if evalBits sgn = 1 then -(evalBits num : ℤ) else (evalBits num : ℤ)) : ℚ) /
    (evalBits den : ℚ)

/-- Decodes a canonical quadruple `(tag, sgn, num, den)` to `WithBot ℚ`. -/
def decodeWithBotRatBits (tag sgn num den : List Bool) : WithBot ℚ :=
  if evalBits tag = 1 then (decodeRatBits sgn num den : WithBot ℚ) else ⊥

/-- Decodes a canonical quadruple `(tag, sgn, num, den)` to `WithTop ℚ`. -/
def decodeWithTopRatBits (tag sgn num den : List Bool) : WithTop ℚ :=
  if evalBits tag = 1 then (decodeRatBits sgn num den : WithTop ℚ) else ⊤

lemma decodeRatBits_def (sgn num den : List Bool) :
    decodeRatBits sgn num den =
      ((if evalBits sgn = 1 then -(evalBits num : ℤ) else (evalBits num : ℤ)) : ℚ) /
        (evalBits den : ℚ) := rfl

lemma decodeWithBotRatBits_def (tag sgn num den : List Bool) :
    decodeWithBotRatBits tag sgn num den =
      if evalBits tag = 1 then (decodeRatBits sgn num den : WithBot ℚ) else ⊥ := rfl

lemma decodeWithTopRatBits_def (tag sgn num den : List Bool) :
    decodeWithTopRatBits tag sgn num den =
      if evalBits tag = 1 then (decodeRatBits sgn num den : WithTop ℚ) else ⊤ := rfl

end ValidBits

end Papers.arxiv_2308_07396
