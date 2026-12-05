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

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2303_04565.ComplexityEncoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_04565.ComplexityScanners

/-!
# Polynomial-Time Syntactic Translations for Two-Layered Paraconsistent Logics

This module constructs multi-stack Turing machine (`FinTM2` via `ComputableInPolyTime`)
algorithms establishing polynomial-time computability of the syntactic translations
`PrLuk2Form.posNNF`, `PrLuk2Form.toFour`, and `FourLukProbForm.toPrLuk2` over the prefix-free
unary bit-string encodings `encodePrLuk2Form` and `encodeFourLukProbForm`.

## Main declarations

- `Papers.«arxiv-2303.04565».computableInPolyTime_posNNF`: polynomial-time computability of
  positive negation normal form `α ↦ α.posNNF`.
- `Papers.«arxiv-2303.04565».computableInPolyTime_toFour`: polynomial-time computability of the
  embedding `α ↦ α.toFour`.
- `Papers.«arxiv-2303.04565».computableInPolyTime_toPrLuk2`: polynomial-time computability of the
  embedding `β ↦ β.toPrLuk2`.

## Source correspondence

Formalizes the polynomial-time syntactic translations used in the proof of Theorem 5
(`\label{theorem:npcompleteness}`, `main.tex` lines 483–492).

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

open Computability

/-! ### Section 1: Token Slice Extraction and `toFour` / `toPrLuk2` Translations -/

/-- Re-encodes the `len` unary tokens starting at index `start` in `L`. -/
def sliceUnaryTokens (L : List Bool) (start len : ℕ) : List Bool :=
  (List.range len).flatMap fun i ↦ encodeUnaryNat (nthUnaryToken L (start + i))

lemma computableInPolyTime_sliceUnaryTokens :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      (id : List Bool → List Bool) (fun q ↦ sliceUnaryTokens q.1.1 q.1.2 q.2) :=
  psnd.build_flatMap_bool
    (pencNat (ptok (pfst.comp (pfst.comp pfst)) (padd (pfst.comp (pfst.comp psnd)) psnd)))

lemma sliceUnaryTokens_flatMap (ts : List ℕ) (start len : ℕ) :
    sliceUnaryTokens (ts.flatMap encodeUnaryNat) start len =
      ((List.range len).map fun i ↦ ts.getD (start + i) 0).flatMap encodeUnaryNat := by
  simp only [sliceUnaryTokens, nthUnaryToken_flatMap_encodeUnaryNat, List.flatMap_map]

lemma sliceUnaryTokens_bdForm (φ : BDForm ℕ) (pre rest : List ℕ) :
    sliceUnaryTokens ((pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat)
      pre.length (bdFormTokens φ).length = (bdFormTokens φ).flatMap encodeUnaryNat := by
  rw [sliceUnaryTokens_flatMap]; congr 1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi]),
    List.getElem?_append_right (by omega), show pre.length + i - pre.length = i by omega,
    List.getElem?_eq_getElem hi]
  rfl

private lemma mask_getD_head (pre : List ℕ) (rest : List ℕ) (m : List Bool) :
    (List.replicate pre.length false ++ (true :: m) ++ List.replicate rest.length false).getD
      pre.length false = true := by
  simp [List.getD_eq_getElem?_getD]

private lemma mask_getD_atom_inner (pre : List ℕ) (rest : List ℕ) (d i : ℕ) (hi : i < d) :
    (List.replicate pre.length false ++ (true :: List.replicate d false) ++
      List.replicate rest.length false).getD (pre.length + (i + 1)) false = false := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_replicate, show pre.length + (i + 1) - pre.length = i + 1 by omega]
  rw [List.getElem?_append_left (by simp [hi])]; simp [hi]

private lemma mask_getD_shift (n : ℕ) (b : Bool) (m tail : List Bool) (i : ℕ) :
    (List.replicate n false ++ (b :: m) ++ tail).getD (n + 1 + i) false =
    (List.replicate (n + 1) false ++ m ++ tail).getD (n + 1 + i) false := by
  have h1 : List.replicate n false ++ (b :: m) ++ tail =
      List.replicate n false ++ (b :: (m ++ tail)) := by simp [List.append_assoc]
  have h2 : List.replicate (n + 1) false ++ m ++ tail =
      List.replicate n false ++ (false :: (m ++ tail)) := by
    rw [List.replicate_succ']; simp [List.append_assoc]
  rw [h1, h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp only [List.length_replicate]; omega),
    List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
  simp only [List.length_replicate, show n + 1 + i - n = i + 1 by omega, List.getElem?_cons_succ]

private def toFourTokenEmit (L : List Bool) (mask : List Bool) (k : ℕ) : List Bool :=
  if mask.getD k false then
    let t := nthUnaryToken L k
    if t = 0 then
      let d := bdTokenLen L (k + 1)
      let bd := sliceUnaryTokens L (k + 1) d
      [6, 4, 0].flatMap encodeUnaryNat ++ bd ++ encodeUnaryNat 2 ++ bd
    else if t = 1 then encodeUnaryNat 4
    else if t = 3 then encodeUnaryNat 5
    else if t = 4 then encodeUnaryNat 6
    else []
  else []

private lemma length_prLuk2OuterMask :
    ∀ α : PrLuk2NatForm, (prLuk2OuterMask α).length = (prLuk2Tokens α).length
  | .prob _ => by simp [prLuk2OuterMask, prLuk2Tokens]
  | .sim α | .neg α | .tri α => by
      simp [prLuk2OuterMask, prLuk2Tokens, length_prLuk2OuterMask α]
  | .imp α α' => by
      simp [prLuk2OuterMask, prLuk2Tokens, length_prLuk2OuterMask α, length_prLuk2OuterMask α']

private lemma toFour_eq_flatMap_emit (α : PrLuk2NatForm) :
    encodeFourLukProbForm α.toFour =
      let L := encodePrLuk2Form α.posNNF
      (List.range (numTokens L)).flatMap (toFourTokenEmit L (outerMask false L)) := by
  rw [← PrLuk2Form.toFour_posNNF α]
  have haux : ∀ (Φ : PrLuk2NatForm) (pre rest : List ℕ),
      Φ.IsNegFree →
      (List.range (prLuk2Tokens Φ).length).flatMap
        (fun i ↦ toFourTokenEmit ((pre ++ prLuk2Tokens Φ ++ rest).flatMap encodeUnaryNat)
          (List.replicate pre.length false ++ prLuk2OuterMask Φ ++
            List.replicate rest.length false) (pre.length + i)) =
      (fourLukProbTokens Φ.toFour).flatMap encodeUnaryNat := by
    have hunary (tok outTok : ℕ) (htok : 1 ≤ tok)
        (hEq : (if tok = 1 then encodeUnaryNat 4 else if tok = 3 then encodeUnaryNat 5
          else if tok = 4 then encodeUnaryNat 6 else []) = encodeUnaryNat outTok)
        (α : PrLuk2NatForm)
        (ih : ∀ pre rest, α.IsNegFree →
          (List.range (prLuk2Tokens α).length).flatMap
            (fun i ↦ toFourTokenEmit ((pre ++ prLuk2Tokens α ++ rest).flatMap encodeUnaryNat)
              (List.replicate pre.length false ++ prLuk2OuterMask α ++
                List.replicate rest.length false) (pre.length + i)) =
          (fourLukProbTokens α.toFour).flatMap encodeUnaryNat)
        (pre rest : List ℕ) (hnf : α.IsNegFree) :
        (List.range (tok :: prLuk2Tokens α).length).flatMap
          (fun i ↦ toFourTokenEmit ((pre ++ (tok :: prLuk2Tokens α) ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ (true :: prLuk2OuterMask α) ++
              List.replicate rest.length false) (pre.length + i)) =
        encodeUnaryNat outTok ++ (fourLukProbTokens α.toFour).flatMap encodeUnaryNat := by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero,
        List.flatMap_map]
      have h0 : toFourTokenEmit ((pre ++ (tok :: prLuk2Tokens α) ++ rest).flatMap encodeUnaryNat)
          (List.replicate pre.length false ++ (true :: prLuk2OuterMask α) ++
            List.replicate rest.length false) pre.length =
          if tok = 1 then encodeUnaryNat 4
          else if tok = 3 then encodeUnaryNat 5 else if tok = 4 then encodeUnaryNat 6 else [] := by
        dsimp only [toFourTokenEmit]
        rw [mask_getD_head, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ (tok :: prLuk2Tokens α) ++ rest).getD pre.length 0 = tok := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget, ite_eq_right_iff.mpr (by omega)]
      have hrec := ih (pre ++ [tok]) rest hnf
      have heq1 : (pre ++ [tok]) ++ prLuk2Tokens α ++ rest =
          pre ++ (tok :: prLuk2Tokens α) ++ rest := by simp [List.append_assoc]
      rw [heq1] at hrec
      simp only [List.length_append, List.length_singleton] at hrec
      have hc : (List.range (prLuk2Tokens α).length).flatMap
          (fun x ↦ toFourTokenEmit ((pre ++ (tok :: prLuk2Tokens α) ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ (true :: prLuk2OuterMask α) ++
              List.replicate rest.length false) (pre.length + (x + 1))) =
          (List.range (prLuk2Tokens α).length).flatMap
          (fun i ↦ toFourTokenEmit ((pre ++ (tok :: prLuk2Tokens α) ++ rest).flatMap encodeUnaryNat)
            (List.replicate (pre.length + 1) false ++ prLuk2OuterMask α ++
              List.replicate rest.length false) (pre.length + 1 + i)) := by
        refine List.flatMap_congr fun i _ ↦ ?_
        dsimp only [toFourTokenEmit]
        have hidx : pre.length + (i + 1) = pre.length + 1 + i := by omega
        rw [hidx, mask_getD_shift pre.length]
      rw [h0, hEq, hc, hrec]
    intro Φ; induction Φ with
    | prob φ =>
      intro pre rest _
      rw [prLuk2Tokens_prob, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        Nat.add_zero, List.flatMap_map]
      have h0 : toFourTokenEmit ((pre ++ prLuk2Tokens (.prob φ) ++ rest).flatMap encodeUnaryNat)
          (List.replicate pre.length false ++ prLuk2OuterMask (.prob φ) ++
            List.replicate rest.length false) pre.length =
          (fourLukProbTokens (PrLuk2Form.prob φ).toFour).flatMap encodeUnaryNat := by
        dsimp only [toFourTokenEmit]
        rw [prLuk2OuterMask_prob, mask_getD_head, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.prob φ) ++ rest).getD pre.length 0 = 0 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have heq : pre ++ prLuk2Tokens (.prob φ) ++ rest =
            (pre ++ [0]) ++ bdFormTokens φ ++ rest := by simp [List.append_assoc]
        have hbd : bdTokenLen ((pre ++ prLuk2Tokens (.prob φ) ++ rest).flatMap encodeUnaryNat)
            (pre.length + 1) = (bdFormTokens φ).length := by
          rw [heq]; have hsp := bdTokenLen_spec φ (pre ++ [0]) rest
          simp only [List.length_append, List.length_singleton] at hsp; exact hsp
        have hsl : sliceUnaryTokens ((pre ++ prLuk2Tokens (.prob φ) ++ rest).flatMap encodeUnaryNat)
            (pre.length + 1) (bdFormTokens φ).length = (bdFormTokens φ).flatMap encodeUnaryNat := by
          rw [heq]; have hsp := sliceUnaryTokens_bdForm φ (pre ++ [0]) rest
          simp only [List.length_append, List.length_singleton] at hsp; exact hsp
        have hadd : ∀ a b : FourLukProbNatForm, a.add b = .imp (.sim a) b := fun _ _ ↦ rfl
        rw [hbd, hsl, PrLuk2Form.toFour_prob, hadd, fourLukProbTokens_imp,
          fourLukProbTokens_sim, fourLukProbTokens_bl, fourLukProbTokens_cf]
        simp [List.flatMap_append]
      have hrest : (List.range (bdFormTokens φ).length).flatMap
          (fun x ↦ toFourTokenEmit ((pre ++ prLuk2Tokens (.prob φ) ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ prLuk2OuterMask (.prob φ) ++
              List.replicate rest.length false) (pre.length + (x + 1))) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro i hi; rw [List.mem_range] at hi
        dsimp only [toFourTokenEmit]
        rw [prLuk2OuterMask_prob, mask_getD_atom_inner pre rest (bdFormTokens φ).length i hi]; rfl
      rw [← prLuk2Tokens_prob, h0, hrest, List.append_nil]
    | sim α ih =>
      intro pre rest hnf
      rw [prLuk2Tokens_sim, prLuk2OuterMask_sim, PrLuk2Form.toFour_sim, fourLukProbTokens_sim,
        List.flatMap_cons]
      simpa using hunary 1 4 (by decide) rfl α ih pre rest hnf
    | neg α => intro _ _ hnf; exact False.elim hnf
    | tri α ih =>
      intro pre rest hnf
      rw [prLuk2Tokens_tri, prLuk2OuterMask_tri, PrLuk2Form.toFour_tri, fourLukProbTokens_tri,
        List.flatMap_cons]
      simpa using hunary 3 5 (by decide) rfl α ih pre rest hnf
    | imp α α' ih1 ih2 =>
      intro pre rest ⟨hnf1, hnf2⟩
      rw [prLuk2Tokens_imp, List.length_cons, List.length_append, List.range_succ_eq_map,
        List.flatMap_cons, Nat.add_zero, List.flatMap_map, List.range_add]
      have h0 : toFourTokenEmit
          ((pre ++ prLuk2Tokens (.imp α α') ++ rest).flatMap encodeUnaryNat)
          (List.replicate pre.length false ++ prLuk2OuterMask (.imp α α') ++
            List.replicate rest.length false) pre.length = encodeUnaryNat 6 := by
        dsimp only [toFourTokenEmit]
        rw [prLuk2OuterMask_imp, mask_getD_head, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.imp α α') ++ rest).getD pre.length 0 = 4 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have hrec1 := ih1 (pre ++ [4]) (prLuk2Tokens α' ++ rest) hnf1
      have hrec2 := ih2 (pre ++ [4] ++ prLuk2Tokens α) rest hnf2
      have heqL1 : (pre ++ [4]) ++ prLuk2Tokens α ++ (prLuk2Tokens α' ++ rest) =
          pre ++ 4 :: (prLuk2Tokens α ++ prLuk2Tokens α') ++ rest := by
        simp [List.append_assoc]
      have heqL2 : (pre ++ [4] ++ prLuk2Tokens α) ++ prLuk2Tokens α' ++ rest =
          pre ++ 4 :: (prLuk2Tokens α ++ prLuk2Tokens α') ++ rest := by
        simp [List.append_assoc]
      rw [heqL1] at hrec1
      rw [heqL2] at hrec2
      simp only [List.length_append, List.length_singleton, Nat.add_assoc] at hrec1 hrec2
      have hc1 : (List.range (prLuk2Tokens α).length).flatMap
          (fun x ↦ toFourTokenEmit
            ((pre ++ prLuk2Tokens (.imp α α') ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ prLuk2OuterMask (.imp α α') ++
              List.replicate rest.length false) (pre.length + (x + 1))) =
          (List.range (prLuk2Tokens α).length).flatMap
          (fun i ↦ toFourTokenEmit
            ((pre ++ 4 :: (prLuk2Tokens α ++ prLuk2Tokens α') ++ rest).flatMap encodeUnaryNat)
            (List.replicate (pre.length + 1) false ++ prLuk2OuterMask α ++
              List.replicate ((prLuk2Tokens α').length + rest.length) false)
            (pre.length + 1 + i)) := by
        refine List.flatMap_congr fun i hi ↦ ?_
        rw [List.mem_range] at hi; dsimp only [toFourTokenEmit]
        have hidx : pre.length + (i + 1) = pre.length + 1 + i := by omega
        rw [prLuk2Tokens_imp, prLuk2OuterMask_imp, hidx, mask_getD_shift pre.length]
        have hlt : i < (prLuk2OuterMask α).length := by
          rw [length_prLuk2OuterMask]; exact hi
        simp only [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append,
          List.length_replicate, show ¬ pre.length + 1 + i < pre.length + 1 by omega, ↓reduceIte,
          show pre.length + 1 + i - (pre.length + 1) = i by omega, hlt]
      have hc2 : ((List.range (prLuk2Tokens α').length).map
          (fun x ↦ (prLuk2Tokens α).length + x)).flatMap
          (fun x ↦ toFourTokenEmit
            ((pre ++ prLuk2Tokens (.imp α α') ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ prLuk2OuterMask (.imp α α') ++
              List.replicate rest.length false) (pre.length + (x + 1))) =
          (List.range (prLuk2Tokens α').length).flatMap
          (fun i ↦ toFourTokenEmit
            ((pre ++ 4 :: (prLuk2Tokens α ++ prLuk2Tokens α') ++ rest).flatMap encodeUnaryNat)
            (List.replicate (pre.length + 1 + (prLuk2Tokens α).length) false ++
              prLuk2OuterMask α' ++ List.replicate rest.length false)
            (pre.length + 1 + (prLuk2Tokens α).length + i)) := by
        rw [List.flatMap_map]; refine List.flatMap_congr fun i _ ↦ ?_
        dsimp only [toFourTokenEmit]
        have hidx : pre.length + ((prLuk2Tokens α).length + i + 1) =
            pre.length + 1 + ((prLuk2Tokens α).length + i) := by omega
        have hidx2 : pre.length + 1 + ((prLuk2Tokens α).length + i) =
            pre.length + 1 + (prLuk2Tokens α).length + i := by omega
        rw [prLuk2Tokens_imp, prLuk2OuterMask_imp, hidx, mask_getD_shift pre.length, hidx2]
        have hlenA : (prLuk2OuterMask α).length = (prLuk2Tokens α).length :=
          length_prLuk2OuterMask α
        congr 1
        simp only [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append,
          List.length_replicate, hlenA,
          show ¬ pre.length + 1 + (prLuk2Tokens α).length + i < pre.length + 1 by omega,
          show pre.length + 1 + (prLuk2Tokens α).length + i - (pre.length + 1) =
            (prLuk2Tokens α).length + i by omega,
          show ¬ (prLuk2Tokens α).length + i < (prLuk2Tokens α).length by omega,
          show (prLuk2Tokens α).length + i - (prLuk2Tokens α).length = i by omega,
          show ¬ pre.length + 1 + (prLuk2Tokens α).length + i <
            pre.length + 1 + (prLuk2Tokens α).length by omega,
          show pre.length + 1 + (prLuk2Tokens α).length + i -
            (pre.length + 1 + (prLuk2Tokens α).length) = i by omega, ↓reduceIte]
      rw [← prLuk2Tokens_imp, h0, List.flatMap_append]
      simp only [← Nat.add_assoc] at hrec1 hrec2
      rw [hc1, hc2, hrec1, hrec2, PrLuk2Form.toFour_imp, fourLukProbTokens_imp,
        List.flatMap_cons, List.flatMap_append]
  have hmain := haux α.posNNF [] [] (PrLuk2Form.isNegFree_posNNF α)
  simp only [List.length_nil, List.replicate_zero, List.nil_append, List.append_nil,
    Nat.zero_add] at hmain
  dsimp only; rw [outerMask_prLuk2_eq, encodeFourLukProbForm_def, encodePrLuk2Form_def,
    numTokens_flatMap_encodeUnaryNat]
  exact hmain.symm

private lemma computableInPolyTime_toFour_from_posNNF :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ (List.range (numTokens L)).flatMap (toFourTokenEmit L (outerMask false L))) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hm : ComputableInPolyTime enc encodeBool
      (fun q ↦ (outerMask false q.1).getD q.2 false) :=
    pgetD (pfst.comp (computableInPolyTime_outerMask false)) psnd
  have ht : ComputableInPolyTime enc unaryUnit (fun q ↦ nthUnaryToken q.1 q.2) := ptok hL hk
  have hbd : ComputableInPolyTime enc unaryUnit (fun q ↦ bdTokenLen q.1 (q.2 + 1)) :=
    (hL.prodMk (padd hk (pconst 1))).comp computableInPolyTime_bdTokenLen
  have hsl : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ sliceUnaryTokens q.1 (q.2 + 1) (bdTokenLen q.1 (q.2 + 1))) :=
    ((hL.prodMk (padd hk (pconst 1))).prodMk hbd).comp computableInPolyTime_sliceUnaryTokens
  have h0 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ [6, 4, 0].flatMap encodeUnaryNat ++
        sliceUnaryTokens q.1 (q.2 + 1) (bdTokenLen q.1 (q.2 + 1)) ++
        encodeUnaryNat 2 ++ sliceUnaryTokens q.1 (q.2 + 1) (bdTokenLen q.1 (q.2 + 1))) :=
    papp (papp (papp (pconst ([6, 4, 0].flatMap encodeUnaryNat)) hsl)
      (pconst (encodeUnaryNat 2))) hsl
  have hbody : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ toFourTokenEmit q.1 (outerMask false q.1) q.2) :=
    (ComputableInPolyTime.ite hm
      (ComputableInPolyTime.ite (peq ht (pconst 0)) h0
        (ComputableInPolyTime.ite (peq ht (pconst 1)) (pconst (encodeUnaryNat 4))
          (ComputableInPolyTime.ite (peq ht (pconst 3)) (pconst (encodeUnaryNat 5))
            (ComputableInPolyTime.ite (peq ht (pconst 4)) (pconst (encodeUnaryNat 6))
              (pconst [])))))
      (pconst [])).of_eq fun q ↦ by simp only [toFourTokenEmit, decide_eq_true_eq]
  exact computableInPolyTime_numTokens.build_flatMap_bool hbody

private def toPrLuk2TokenEmit (L : List Bool) (mask : List Bool) (k : ℕ) : List Bool :=
  if mask.getD k false then
    let t := nthUnaryToken L k
    if t ≤ 3 then
      let d := bdTokenLen L (k + 1)
      let bd := sliceUnaryTokens L (k + 1) d
      if t = 0 then
        [1, 4, 0].flatMap encodeUnaryNat ++ bd ++ [1, 1, 0, 2].flatMap encodeUnaryNat ++
          bd ++ encodeUnaryNat 1 ++ bd
      else if t = 1 then
        [1, 4, 0, 1].flatMap encodeUnaryNat ++ bd ++ [1, 1, 0, 2].flatMap encodeUnaryNat ++
          bd ++ encodeUnaryNat 1 ++ bd
      else if t = 2 then
        [0, 2].flatMap encodeUnaryNat ++ bd ++ encodeUnaryNat 1 ++ bd
      else
        [1, 0, 3].flatMap encodeUnaryNat ++ bd ++ encodeUnaryNat 1 ++ bd
    else if t = 4 then encodeUnaryNat 1
    else if t = 5 then encodeUnaryNat 3
    else if t = 6 then encodeUnaryNat 4
    else []
  else []

private lemma toPrLuk2_eq_flatMap_emit_atom (tok : ℕ) (htok : tok ≤ 3) (φ : BDForm ℕ)
    (pre rest : List ℕ) (β₀ : FourLukProbNatForm)
    (htokens : fourLukProbTokens β₀ = tok :: bdFormTokens φ)
    (hmask0 : fourLukProbOuterMask β₀ = true :: List.replicate (bdFormTokens φ).length false)
    (hhead : toPrLuk2TokenEmit ((pre ++ (tok :: bdFormTokens φ) ++ rest).flatMap encodeUnaryNat)
      (List.replicate pre.length false ++ fourLukProbOuterMask β₀ ++
        List.replicate rest.length false) pre.length =
      (prLuk2Tokens β₀.toPrLuk2).flatMap encodeUnaryNat) :
    (List.range (fourLukProbTokens β₀).length).flatMap
      (fun i ↦ toPrLuk2TokenEmit ((pre ++ fourLukProbTokens β₀ ++ rest).flatMap encodeUnaryNat)
        (List.replicate pre.length false ++ fourLukProbOuterMask β₀ ++
          List.replicate rest.length false) (pre.length + i)) =
      (prLuk2Tokens β₀.toPrLuk2).flatMap encodeUnaryNat := by
  have _ := htok
  rw [htokens, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero,
    List.flatMap_map, hhead]
  have hrest : (List.range (bdFormTokens φ).length).flatMap
      (fun x ↦ toPrLuk2TokenEmit ((pre ++ (tok :: bdFormTokens φ) ++ rest).flatMap encodeUnaryNat)
        (List.replicate pre.length false ++ fourLukProbOuterMask β₀ ++
          List.replicate rest.length false) (pre.length + (x + 1))) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro i hi; rw [List.mem_range] at hi
    dsimp only [toPrLuk2TokenEmit]
    rw [hmask0, mask_getD_atom_inner pre rest (bdFormTokens φ).length i hi]; rfl
  rw [hrest, List.append_nil]

private lemma length_fourLukProbOuterMask :
    ∀ β : FourLukProbNatForm, (fourLukProbOuterMask β).length = (fourLukProbTokens β).length
  | .bl _ | .db _ | .cf _ | .uc _ => by simp [fourLukProbOuterMask, fourLukProbTokens]
  | .sim β | .tri β => by
      simp [fourLukProbOuterMask, fourLukProbTokens, length_fourLukProbOuterMask β]
  | .imp β β' => by
      simp [fourLukProbOuterMask, fourLukProbTokens, length_fourLukProbOuterMask β,
        length_fourLukProbOuterMask β']

private lemma toPrLuk2_eq_flatMap_emit (β : FourLukProbNatForm) :
    encodePrLuk2Form β.toPrLuk2 =
      (List.range (numTokens (encodeFourLukProbForm β))).flatMap
        (toPrLuk2TokenEmit (encodeFourLukProbForm β)
          (outerMask true (encodeFourLukProbForm β))) := by
  have haux : ∀ (β : FourLukProbNatForm) (pre rest : List ℕ),
      (List.range (fourLukProbTokens β).length).flatMap
        (fun i ↦ toPrLuk2TokenEmit ((pre ++ fourLukProbTokens β ++ rest).flatMap encodeUnaryNat)
          (List.replicate pre.length false ++ fourLukProbOuterMask β ++
            List.replicate rest.length false) (pre.length + i)) =
      (prLuk2Tokens β.toPrLuk2).flatMap encodeUnaryNat := by
    have hunary4 (tok outTok : ℕ) (htok : 4 ≤ tok)
        (hEq : (if tok = 4 then encodeUnaryNat 1 else if tok = 5 then encodeUnaryNat 3
          else if tok = 6 then encodeUnaryNat 4 else []) = encodeUnaryNat outTok)
        (β : FourLukProbNatForm)
        (ih : ∀ pre rest,
          (List.range (fourLukProbTokens β).length).flatMap
            (fun i ↦ toPrLuk2TokenEmit ((pre ++ fourLukProbTokens β ++ rest).flatMap encodeUnaryNat)
              (List.replicate pre.length false ++ fourLukProbOuterMask β ++
                List.replicate rest.length false) (pre.length + i)) =
          (prLuk2Tokens β.toPrLuk2).flatMap encodeUnaryNat)
        (pre rest : List ℕ) :
        (List.range (tok :: fourLukProbTokens β).length).flatMap
          (fun i ↦ toPrLuk2TokenEmit
            ((pre ++ (tok :: fourLukProbTokens β) ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ (true :: fourLukProbOuterMask β) ++
              List.replicate rest.length false) (pre.length + i)) =
        encodeUnaryNat outTok ++ (prLuk2Tokens β.toPrLuk2).flatMap encodeUnaryNat := by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero,
        List.flatMap_map]
      have h0 : toPrLuk2TokenEmit
          ((pre ++ (tok :: fourLukProbTokens β) ++ rest).flatMap encodeUnaryNat)
          (List.replicate pre.length false ++ (true :: fourLukProbOuterMask β) ++
            List.replicate rest.length false) pre.length =
          if tok = 4 then encodeUnaryNat 1
          else if tok = 5 then encodeUnaryNat 3 else if tok = 6 then encodeUnaryNat 4 else [] := by
        dsimp only [toPrLuk2TokenEmit]
        rw [mask_getD_head, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ (tok :: fourLukProbTokens β) ++ rest).getD pre.length 0 = tok := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget, ite_eq_right_iff.mpr (by omega)]
      have hrec := ih (pre ++ [tok]) rest
      have heq1 : (pre ++ [tok]) ++ fourLukProbTokens β ++ rest =
          pre ++ (tok :: fourLukProbTokens β) ++ rest := by simp [List.append_assoc]
      rw [heq1] at hrec
      simp only [List.length_append, List.length_singleton] at hrec
      have hc : (List.range (fourLukProbTokens β).length).flatMap
          (fun x ↦ toPrLuk2TokenEmit
            ((pre ++ (tok :: fourLukProbTokens β) ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ (true :: fourLukProbOuterMask β) ++
              List.replicate rest.length false) (pre.length + (x + 1))) =
          (List.range (fourLukProbTokens β).length).flatMap
          (fun i ↦ toPrLuk2TokenEmit
            ((pre ++ (tok :: fourLukProbTokens β) ++ rest).flatMap encodeUnaryNat)
            (List.replicate (pre.length + 1) false ++ fourLukProbOuterMask β ++
              List.replicate rest.length false) (pre.length + 1 + i)) := by
        refine List.flatMap_congr fun i _ ↦ ?_
        dsimp only [toPrLuk2TokenEmit]
        have hidx : pre.length + (i + 1) = pre.length + 1 + i := by omega
        rw [hidx, mask_getD_shift pre.length]
      rw [h0, hEq, hc, hrec]
    intro β; induction β with
    | bl φ | db φ | cf φ | uc φ =>
      intro pre rest
      have hstep (tok : ℕ) (htok : tok ≤ 3) (β₀ : FourLukProbNatForm)
          (hmask0 : fourLukProbOuterMask β₀ =
            true :: List.replicate (bdFormTokens φ).length false) :
          toPrLuk2TokenEmit ((pre ++ (tok :: bdFormTokens φ) ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ fourLukProbOuterMask β₀ ++
              List.replicate rest.length false) pre.length =
            let bd := (bdFormTokens φ).flatMap encodeUnaryNat
            if tok = 0 then [1, 4, 0].flatMap encodeUnaryNat ++ bd ++
              [1, 1, 0, 2].flatMap encodeUnaryNat ++ bd ++ encodeUnaryNat 1 ++ bd
            else if tok = 1 then [1, 4, 0, 1].flatMap encodeUnaryNat ++ bd ++
              [1, 1, 0, 2].flatMap encodeUnaryNat ++ bd ++ encodeUnaryNat 1 ++ bd
            else if tok = 2 then [0, 2].flatMap encodeUnaryNat ++ bd ++ encodeUnaryNat 1 ++ bd
            else [1, 0, 3].flatMap encodeUnaryNat ++ bd ++ encodeUnaryNat 1 ++ bd := by
        dsimp only [toPrLuk2TokenEmit]
        rw [hmask0, mask_getD_head, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ (tok :: bdFormTokens φ) ++ rest).getD pre.length 0 = tok := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget, ite_eq_left_iff.mpr (fun h ↦ absurd htok h)]
        have heq : pre ++ (tok :: bdFormTokens φ) ++ rest =
            (pre ++ [tok]) ++ bdFormTokens φ ++ rest := by simp [List.append_assoc]
        have hbd : bdTokenLen ((pre ++ (tok :: bdFormTokens φ) ++ rest).flatMap encodeUnaryNat)
            (pre.length + 1) = (bdFormTokens φ).length := by
          rw [heq]; have hsp := bdTokenLen_spec φ (pre ++ [tok]) rest
          simp only [List.length_append, List.length_singleton] at hsp; exact hsp
        have hsl :
            sliceUnaryTokens ((pre ++ (tok :: bdFormTokens φ) ++ rest).flatMap encodeUnaryNat)
              (pre.length + 1) (bdFormTokens φ).length =
            (bdFormTokens φ).flatMap encodeUnaryNat := by
          rw [heq]; have hsp := sliceUnaryTokens_bdForm φ (pre ++ [tok]) rest
          simp only [List.length_append, List.length_singleton] at hsp; exact hsp
        rw [hbd, hsl]
      have hsubEq : ∀ a b : PrLuk2NatForm, a.sub b = .sim (.imp a (.sim (.sim b))) := fun _ _ ↦ rfl
      have htoBl (ψ : BDForm ℕ) :
          (FourLukProbForm.bl ψ).toPrLuk2 = .sub (.prob ψ) (.prob (ψ.conj ψ.neg)) := rfl
      have htoDb (ψ : BDForm ℕ) :
          (FourLukProbForm.db ψ).toPrLuk2 = .sub (.prob ψ.neg) (.prob (ψ.conj ψ.neg)) := rfl
      have htoCf (ψ : BDForm ℕ) : (FourLukProbForm.cf ψ).toPrLuk2 = .prob (ψ.conj ψ.neg) := rfl
      have htoUc (ψ : BDForm ℕ) :
          (FourLukProbForm.uc ψ).toPrLuk2 = .sim (.prob (ψ.disj ψ.neg)) := rfl
      first
      | refine toPrLuk2_eq_flatMap_emit_atom 0 (by decide) φ pre rest (.bl φ) rfl rfl ?_
        rw [hstep 0 (by decide) (.bl φ) rfl, htoBl, hsubEq]; simp [List.flatMap_append]
      | refine toPrLuk2_eq_flatMap_emit_atom 1 (by decide) φ pre rest (.db φ) rfl rfl ?_
        rw [hstep 1 (by decide) (.db φ) rfl, htoDb, hsubEq]; simp [List.flatMap_append]
      | refine toPrLuk2_eq_flatMap_emit_atom 2 (by decide) φ pre rest (.cf φ) rfl rfl ?_
        rw [hstep 2 (by decide) (.cf φ) rfl, htoCf]; simp [List.flatMap_append]
      | refine toPrLuk2_eq_flatMap_emit_atom 3 (by decide) φ pre rest (.uc φ) rfl rfl ?_
        rw [hstep 3 (by decide) (.uc φ) rfl, htoUc]; simp [List.flatMap_append]
    | sim β ih =>
      intro pre rest
      have htoSim : (FourLukProbForm.sim β).toPrLuk2 = .sim β.toPrLuk2 := rfl
      rw [fourLukProbTokens_sim, fourLukProbOuterMask_sim, htoSim, prLuk2Tokens_sim,
        List.flatMap_cons]
      simpa using hunary4 4 1 (by decide) rfl β ih pre rest
    | tri β ih =>
      intro pre rest
      have htoTri : (FourLukProbForm.tri β).toPrLuk2 = .tri β.toPrLuk2 := rfl
      rw [fourLukProbTokens_tri, fourLukProbOuterMask_tri, htoTri, prLuk2Tokens_tri,
        List.flatMap_cons]
      simpa using hunary4 5 3 (by decide) rfl β ih pre rest
    | imp β β' ih1 ih2 =>
      intro pre rest
      rw [fourLukProbTokens_imp, List.length_cons, List.length_append, List.range_succ_eq_map,
        List.flatMap_cons, Nat.add_zero, List.flatMap_map, List.range_add]
      have h0 : toPrLuk2TokenEmit
          ((pre ++ fourLukProbTokens (.imp β β') ++ rest).flatMap encodeUnaryNat)
          (List.replicate pre.length false ++ fourLukProbOuterMask (.imp β β') ++
            List.replicate rest.length false) pre.length = encodeUnaryNat 4 := by
        dsimp only [toPrLuk2TokenEmit]
        rw [fourLukProbOuterMask_imp, mask_getD_head, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ fourLukProbTokens (.imp β β') ++ rest).getD pre.length 0 = 6 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have hrec1 := ih1 (pre ++ [6]) (fourLukProbTokens β' ++ rest)
      have hrec2 := ih2 (pre ++ [6] ++ fourLukProbTokens β) rest
      have heqL1 : (pre ++ [6]) ++ fourLukProbTokens β ++ (fourLukProbTokens β' ++ rest) =
          pre ++ 6 :: (fourLukProbTokens β ++ fourLukProbTokens β') ++ rest := by
        simp [List.append_assoc]
      have heqL2 : (pre ++ [6] ++ fourLukProbTokens β) ++ fourLukProbTokens β' ++ rest =
          pre ++ 6 :: (fourLukProbTokens β ++ fourLukProbTokens β') ++ rest := by
        simp [List.append_assoc]
      rw [heqL1] at hrec1
      rw [heqL2] at hrec2
      simp only [List.length_append, List.length_singleton, Nat.add_assoc] at hrec1 hrec2
      have hc1 : (List.range (fourLukProbTokens β).length).flatMap
          (fun x ↦ toPrLuk2TokenEmit
            ((pre ++ fourLukProbTokens (.imp β β') ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ fourLukProbOuterMask (.imp β β') ++
              List.replicate rest.length false) (pre.length + (x + 1))) =
          (List.range (fourLukProbTokens β).length).flatMap
          (fun i ↦ toPrLuk2TokenEmit
            ((pre ++ 6 :: (fourLukProbTokens β ++ fourLukProbTokens β') ++ rest).flatMap
              encodeUnaryNat)
            (List.replicate (pre.length + 1) false ++ fourLukProbOuterMask β ++
              List.replicate ((fourLukProbTokens β').length + rest.length) false)
            (pre.length + 1 + i)) := by
        refine List.flatMap_congr fun i hi ↦ ?_
        rw [List.mem_range] at hi; dsimp only [toPrLuk2TokenEmit]
        have hidx : pre.length + (i + 1) = pre.length + 1 + i := by omega
        rw [fourLukProbTokens_imp, fourLukProbOuterMask_imp, hidx, mask_getD_shift pre.length]
        have hlt : i < (fourLukProbOuterMask β).length := by
          rw [length_fourLukProbOuterMask]; exact hi
        simp only [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append,
          List.length_replicate, show ¬ pre.length + 1 + i < pre.length + 1 by omega, ↓reduceIte,
          show pre.length + 1 + i - (pre.length + 1) = i by omega, hlt]
      have hc2 : ((List.range (fourLukProbTokens β').length).map
          (fun x ↦ (fourLukProbTokens β).length + x)).flatMap
          (fun x ↦ toPrLuk2TokenEmit
            ((pre ++ fourLukProbTokens (.imp β β') ++ rest).flatMap encodeUnaryNat)
            (List.replicate pre.length false ++ fourLukProbOuterMask (.imp β β') ++
              List.replicate rest.length false) (pre.length + (x + 1))) =
          (List.range (fourLukProbTokens β').length).flatMap
          (fun i ↦ toPrLuk2TokenEmit
            ((pre ++ 6 :: (fourLukProbTokens β ++ fourLukProbTokens β') ++ rest).flatMap
              encodeUnaryNat)
            (List.replicate (pre.length + 1 + (fourLukProbTokens β).length) false ++
              fourLukProbOuterMask β' ++ List.replicate rest.length false)
            (pre.length + 1 + (fourLukProbTokens β).length + i)) := by
        rw [List.flatMap_map]; refine List.flatMap_congr fun i _ ↦ ?_
        dsimp only [toPrLuk2TokenEmit]
        have hidx : pre.length + ((fourLukProbTokens β).length + i + 1) =
            pre.length + 1 + ((fourLukProbTokens β).length + i) := by omega
        have hidx2 : pre.length + 1 + ((fourLukProbTokens β).length + i) =
            pre.length + 1 + (fourLukProbTokens β).length + i := by omega
        rw [fourLukProbTokens_imp, fourLukProbOuterMask_imp, hidx,
          mask_getD_shift pre.length, hidx2]
        have hlenB := length_fourLukProbOuterMask β; congr 1
        simp only [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append,
          List.length_replicate, hlenB,
          show ¬ pre.length + 1 + (fourLukProbTokens β).length + i < pre.length + 1 by omega,
          show pre.length + 1 + (fourLukProbTokens β).length + i - (pre.length + 1) =
            (fourLukProbTokens β).length + i by omega,
          show ¬ (fourLukProbTokens β).length + i < (fourLukProbTokens β).length by omega,
          show (fourLukProbTokens β).length + i - (fourLukProbTokens β).length = i by omega,
          show ¬ pre.length + 1 + (fourLukProbTokens β).length + i <
            pre.length + 1 + (fourLukProbTokens β).length by omega,
          show pre.length + 1 + (fourLukProbTokens β).length + i -
            (pre.length + 1 + (fourLukProbTokens β).length) = i by omega, ↓reduceIte]
      have htoImp : (FourLukProbForm.imp β β').toPrLuk2 = .imp β.toPrLuk2 β'.toPrLuk2 := rfl
      rw [← fourLukProbTokens_imp, h0, List.flatMap_append]
      simp only [← Nat.add_assoc] at hrec1 hrec2
      rw [hc1, hc2, hrec1, hrec2, htoImp, prLuk2Tokens_imp,
        List.flatMap_cons, List.flatMap_append]
  have hmain := haux β [] []
  simp only [List.length_nil, List.replicate_zero, List.nil_append, List.append_nil,
    Nat.zero_add] at hmain
  rw [outerMask_four_eq, encodePrLuk2Form_def, encodeFourLukProbForm_def,
    numTokens_flatMap_encodeUnaryNat]
  exact hmain.symm

/-- Polynomial-time computability of `FourLukProbForm.toPrLuk2` (`β ↦ β.toPrLuk2`). -/
theorem computableInPolyTime_toPrLuk2 :
    ComputableInPolyTime encodeFourLukProbForm encodePrLuk2Form FourLukProbForm.toPrLuk2 := by
  have hbits : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ (List.range (numTokens L)).flatMap (toPrLuk2TokenEmit L (outerMask true L))) := by
    let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
    have hL : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
    have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
    have hm : ComputableInPolyTime enc encodeBool
        (fun q ↦ (outerMask true q.1).getD q.2 false) :=
      pgetD (pfst.comp (computableInPolyTime_outerMask true)) psnd
    have ht : ComputableInPolyTime enc unaryUnit (fun q ↦ nthUnaryToken q.1 q.2) := ptok hL hk
    have hbd : ComputableInPolyTime enc unaryUnit (fun q ↦ bdTokenLen q.1 (q.2 + 1)) :=
      (hL.prodMk (padd hk (pconst 1))).comp computableInPolyTime_bdTokenLen
    have hsl : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q ↦ sliceUnaryTokens q.1 (q.2 + 1) (bdTokenLen q.1 (q.2 + 1))) :=
      ((hL.prodMk (padd hk (pconst 1))).prodMk hbd).comp computableInPolyTime_sliceUnaryTokens
    have hb0 := papp (papp (papp (papp (papp (pconst ([1, 4, 0].flatMap encodeUnaryNat)) hsl)
      (pconst ([1, 1, 0, 2].flatMap encodeUnaryNat))) hsl) (pconst (encodeUnaryNat 1))) hsl
    have hb1 := papp (papp (papp (papp (papp (pconst ([1, 4, 0, 1].flatMap encodeUnaryNat)) hsl)
      (pconst ([1, 1, 0, 2].flatMap encodeUnaryNat))) hsl) (pconst (encodeUnaryNat 1))) hsl
    have hb2 := papp (papp (papp (pconst ([0, 2].flatMap encodeUnaryNat)) hsl)
      (pconst (encodeUnaryNat 1))) hsl
    have hb3 := papp (papp (papp (pconst ([1, 0, 3].flatMap encodeUnaryNat)) hsl)
      (pconst (encodeUnaryNat 1))) hsl
    have hbody : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q ↦ toPrLuk2TokenEmit q.1 (outerMask true q.1) q.2) :=
      (ComputableInPolyTime.ite hm
        (ComputableInPolyTime.ite (ple ht (pconst 3))
          (ComputableInPolyTime.ite (peq ht (pconst 0)) hb0
            (ComputableInPolyTime.ite (peq ht (pconst 1)) hb1
              (ComputableInPolyTime.ite (peq ht (pconst 2)) hb2 hb3)))
          (ComputableInPolyTime.ite (peq ht (pconst 4)) (pconst (encodeUnaryNat 1))
            (ComputableInPolyTime.ite (peq ht (pconst 5)) (pconst (encodeUnaryNat 3))
              (ComputableInPolyTime.ite (peq ht (pconst 6)) (pconst (encodeUnaryNat 4))
                (pconst [])))))
        (pconst [])).of_eq fun q ↦ by simp only [toPrLuk2TokenEmit, decide_eq_true_eq]
    exact computableInPolyTime_numTokens.build_flatMap_bool hbody
  exact hbits.reencode toPrLuk2_eq_flatMap_emit

/-! ### Section 2: Work-Stack Compiler for Positive Negation Normal Form (`posNNF`) -/

private lemma iterUnary_add_of_indep {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (hindep : ∀ x a b st, step ((x, a + b), st) = step ((x, b), st))
    (init : α → List Bool) (x : α) (a b : ℕ) :
    iterUnary step init x (a + b) =
      iterUnary step (fun y ↦ iterUnary step init y a) x b := by
  rw [iterUnary_add]; congr 1; funext p; exact hindep p.1.1 a p.1.2 p.2

private def nnfEmitFrame (tok : ℕ) : List Bool :=
  encodeUnaryNat 0 ++ encodeUnaryNat tok

private def nnfTaskFrame (pol : Bool) (start : ℕ) : List Bool :=
  encodeUnaryNat 1 ++ encodeUnaryNat (if pol then 1 else 0) ++ encodeUnaryNat start

private def encodeNnfState (stk out : List Bool) : List Bool :=
  encodeUnaryNat stk.length ++ stk ++ out

private def nnfStk (s : List Bool) : List Bool :=
  let n := nthUnaryToken s 0
  (List.range n).map fun i ↦ s.getD (n + 1 + i) false

private def nnfOut (s : List Bool) : List Bool :=
  let n := nthUnaryToken s 0
  (List.range (s.length - (2 * n + 1))).map fun i ↦ s.getD (2 * n + 1 + i) false

private lemma nnfStk_encodeNnfState (stk out : List Bool) :
    nnfStk (encodeNnfState stk out) = stk := by
  dsimp only [nnfStk, encodeNnfState]
  rw [show encodeUnaryNat stk.length ++ stk ++ out =
    encodeUnaryNat stk.length ++ (stk ++ out) by simp [List.append_assoc],
    nthUnaryToken_encodeUnaryNat_append]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hge : (encodeUnaryNat stk.length).length ≤ stk.length + 1 + i := by
    simp [length_encodeUnaryNat]
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hge, length_encodeUnaryNat,
    show stk.length + 1 + i - (stk.length + 1) = i by omega,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma nnfOut_encodeNnfState (stk out : List Bool) :
    nnfOut (encodeNnfState stk out) = out := by
  dsimp only [nnfOut, encodeNnfState]
  rw [show encodeUnaryNat stk.length ++ stk ++ out =
    encodeUnaryNat stk.length ++ (stk ++ out) by simp [List.append_assoc],
    nthUnaryToken_encodeUnaryNat_append]
  have hlen : (encodeUnaryNat stk.length ++ (stk ++ out)).length - (2 * stk.length + 1) =
      out.length := by simp [length_encodeUnaryNat]; omega
  rw [hlen]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hpre : (encodeUnaryNat stk.length ++ stk).length = 2 * stk.length + 1 := by
    simp [length_encodeUnaryNat]; omega
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    ← List.append_assoc, List.getElem?_append_right (by omega :
      (encodeUnaryNat stk.length ++ stk).length ≤ 2 * stk.length + 1 + i),
    hpre, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma nnfEmitFrame_spec (tok : ℕ) (rest : List Bool) :
    let st := nnfEmitFrame tok ++ rest
    nthUnaryToken st 0 = 0 ∧ nthUnaryToken st 1 = tok ∧
      (List.range (st.length - (tok + 2))).map (fun i ↦ st.getD (tok + 2 + i) false) = rest := by
  dsimp only [nnfEmitFrame]
  have h0 : nthUnaryToken (encodeUnaryNat 0 ++ encodeUnaryNat tok ++ rest) 0 = 0 := by
    simpa [List.append_assoc] using
      nthUnaryToken_encodeUnaryNat_append 0 (encodeUnaryNat tok ++ rest) 0
  have h1 : nthUnaryToken (encodeUnaryNat 0 ++ encodeUnaryNat tok ++ rest) 1 = tok := by
    simpa [List.append_assoc] using
      (nthUnaryToken_encodeUnaryNat_append 0 (encodeUnaryNat tok ++ rest) 1).trans
        (nthUnaryToken_encodeUnaryNat_append tok rest 0)
  have hlen : (encodeUnaryNat 0 ++ encodeUnaryNat tok ++ rest).length - (tok + 2) =
      rest.length := by
    simp [length_encodeUnaryNat]; omega
  refine ⟨h0, h1, ?_⟩
  rw [hlen]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hpre : (encodeUnaryNat 0 ++ encodeUnaryNat tok).length = tok + 2 := by
    simp [length_encodeUnaryNat]; omega
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : (encodeUnaryNat 0 ++ encodeUnaryNat tok).length ≤
      tok + 2 + i), hpre, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma nnfTaskFrame_spec (pol : Bool) (start : ℕ) (rest : List Bool) :
    let st := nnfTaskFrame pol start ++ rest
    let a := nthUnaryToken st 1
    let b := nthUnaryToken st 2
    nthUnaryToken st 0 = 1 ∧ decide (a = 1) = pol ∧ b = start ∧
      (List.range (st.length - (a + b + 4))).map
        (fun i ↦ st.getD (a + b + 4 + i) false) = rest := by
  dsimp only [nnfTaskFrame]
  set pBit := if pol then 1 else 0
  have h0 : nthUnaryToken
      (encodeUnaryNat 1 ++ encodeUnaryNat pBit ++ encodeUnaryNat start ++ rest) 0 = 1 := by
    simp only [List.append_assoc, nthUnaryToken_encodeUnaryNat_append]
  have h1 : nthUnaryToken
      (encodeUnaryNat 1 ++ encodeUnaryNat pBit ++ encodeUnaryNat start ++ rest) 1 = pBit := by
    simp only [List.append_assoc, nthUnaryToken_encodeUnaryNat_append]
  have h2 : nthUnaryToken
      (encodeUnaryNat 1 ++ encodeUnaryNat pBit ++ encodeUnaryNat start ++ rest) 2 = start := by
    simp only [List.append_assoc, nthUnaryToken_encodeUnaryNat_append]
  have hlen :
      (encodeUnaryNat 1 ++ encodeUnaryNat pBit ++ encodeUnaryNat start ++ rest).length -
        (pBit + start + 4) = rest.length := by
    simp [length_encodeUnaryNat]; omega
  have hpol : decide (pBit = 1) = pol := by cases pol <;> rfl
  refine ⟨h0, ?_, h2, ?_⟩
  · rw [h1]; exact hpol
  · rw [h1, h2, hlen]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    have hpre : (encodeUnaryNat 1 ++ encodeUnaryNat pBit ++ encodeUnaryNat start).length =
        pBit + start + 4 := by
      simp [length_encodeUnaryNat]; omega
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega :
        (encodeUnaryNat 1 ++ encodeUnaryNat pBit ++ encodeUnaryNat start).length ≤
          pBit + start + 4 + i), hpre, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi, Option.getD_some]

private def nnfStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let L := p.1.1; let st := nnfStk p.2; let out := nnfOut p.2
  if st.length = 0 then encodeNnfState st out
  else
    let tag := nthUnaryToken st 0
    let a := nthUnaryToken st 1
    let b := nthUnaryToken st 2
    let c := if tag = 0 then a + 2 else a + b + 4
    let rest := (List.range (st.length - c)).map fun i ↦ st.getD (c + i) false
    if tag = 0 then encodeNnfState rest (out ++ encodeUnaryNat a)
    else
      let pol := decide (a = 1)
      let start := b
      let t := nthUnaryToken L start
      if t = 0 then
        let d := bdTokenLen L (start + 1)
        let pref := if pol then [0, 1].flatMap encodeUnaryNat else encodeUnaryNat 0
        encodeNnfState rest (out ++ pref ++ sliceUnaryTokens L (start + 1) d)
      else if t = 1 then
        encodeNnfState (nnfEmitFrame 1 ++ nnfTaskFrame pol (start + 1) ++ rest) out
      else if t = 2 then
        encodeNnfState (nnfTaskFrame (!pol) (start + 1) ++ rest) out
      else if t = 3 then
        let push := if pol then
          nnfEmitFrame 1 ++ nnfEmitFrame 3 ++ nnfEmitFrame 1 ++ nnfTaskFrame true (start + 1)
        else
          nnfEmitFrame 3 ++ nnfTaskFrame false (start + 1)
        encodeNnfState (push ++ rest) out
      else if t = 4 then
        let mid := prLuk2SubtreeEnd L (start + 1)
        let push := if pol then
          nnfEmitFrame 1 ++ nnfEmitFrame 4 ++ nnfTaskFrame true mid ++ nnfTaskFrame true (start + 1)
        else
          nnfEmitFrame 4 ++ nnfTaskFrame false (start + 1) ++ nnfTaskFrame false mid
        encodeNnfState (push ++ rest) out
      else encodeNnfState rest out

private def nnfStepsAux : PrLuk2NatForm → ℕ × ℕ
  | .prob _ => (1, 1)
  | .sim α => let s := nnfStepsAux α; (s.1 + 2, s.2 + 2)
  | .neg α => let s := nnfStepsAux α; (s.2 + 1, s.1 + 1)
  | .tri α => let s := nnfStepsAux α; (s.1 + 2, s.2 + 4)
  | .imp α α' =>
      let s := nnfStepsAux α; let s' := nnfStepsAux α'
      (s.1 + s'.1 + 2, s.2 + s'.2 + 3)

private lemma nnfStepsAux_le : ∀ α : PrLuk2NatForm,
    (nnfStepsAux α).1 ≤ 4 * α.outerSize ∧ (nnfStepsAux α).2 ≤ 4 * α.outerSize
  | .prob _ => ⟨by simp [nnfStepsAux], by simp [nnfStepsAux]⟩
  | .sim α => by
      obtain ⟨h1, h2⟩ := nnfStepsAux_le α
      simp only [nnfStepsAux, PrLuk2Form.outerSize_sim]; exact ⟨by omega, by omega⟩
  | .neg α => by
      obtain ⟨h1, h2⟩ := nnfStepsAux_le α
      simp only [nnfStepsAux, PrLuk2Form.outerSize_neg]; exact ⟨by omega, by omega⟩
  | .tri α => by
      obtain ⟨h1, h2⟩ := nnfStepsAux_le α
      simp only [nnfStepsAux, PrLuk2Form.outerSize_tri]; exact ⟨by omega, by omega⟩
  | .imp α α' => by
      obtain ⟨h1, h2⟩ := nnfStepsAux_le α; obtain ⟨h1', h2'⟩ := nnfStepsAux_le α'
      simp only [nnfStepsAux, PrLuk2Form.outerSize_imp]; exact ⟨by omega, by omega⟩

private lemma iterUnary_nnfStep_emit (L : List Bool) (tok : ℕ) (rest out : List Bool)
    (initFn : List Bool → List Bool)
    (hinit : initFn L = encodeNnfState (nnfEmitFrame tok ++ rest) out) :
    iterUnary nnfStep initFn L 1 = encodeNnfState rest (out ++ encodeUnaryNat tok) := by
  rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [nnfStep]
  rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]
  obtain ⟨h0, h1, hrest⟩ := nnfEmitFrame_spec tok rest
  have hne : ¬ (nnfEmitFrame tok ++ rest).length = 0 := by
    simp [nnfEmitFrame, length_encodeUnaryNat]
  simp only [hne, ↓reduceIte, h0, h1, hrest]

private lemma iterUnary_nnfStep_exact (L : List Bool) :
    ∀ (α : PrLuk2NatForm) (pol : Bool) (pre rest : List ℕ) (stk out : List Bool)
      (initFn : List Bool → List Bool),
      L = (pre ++ prLuk2Tokens α ++ rest).flatMap encodeUnaryNat →
      initFn L = encodeNnfState (nnfTaskFrame pol pre.length ++ stk) out →
      iterUnary nnfStep initFn L
        (if pol then (nnfStepsAux α).2 else (nnfStepsAux α).1) =
        encodeNnfState stk
          (out ++ (prLuk2Tokens (if pol then α.negNNF else α.posNNF)).flatMap encodeUnaryNat)
  | .prob φ, pol, pre, rest, stk, out, initFn, hL, hinit => by
      have hsteps : (if pol then (nnfStepsAux (.prob φ)).2 else (nnfStepsAux (.prob φ)).1) = 1 := by
        cases pol <;> rfl
      rw [hsteps, iterUnary_succ, iterUnary_zero, hinit]; dsimp only [nnfStep]
      rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]
      obtain ⟨h0, hpol, hstart, hrest⟩ := nnfTaskFrame_spec pol pre.length stk
      have hne : ¬ (nnfTaskFrame pol pre.length ++ stk).length = 0 := by
        simp [nnfTaskFrame, length_encodeUnaryNat]
      simp only [hne, h0, one_ne_zero, ↓reduceIte, hpol, hL, nthUnaryToken_flatMap_encodeUnaryNat]
      rw [hrest, hstart]
      have hget : (pre ++ prLuk2Tokens (.prob φ) ++ rest).getD pre.length 0 = 0 := by
        simp [List.getD_eq_getElem?_getD]
      simp only [hget, eq_self, ↓reduceIte]
      have heq : pre ++ prLuk2Tokens (.prob φ) ++ rest =
          (pre ++ [0]) ++ bdFormTokens φ ++ rest := by simp [List.append_assoc]
      have hbd : bdTokenLen L (pre.length + 1) = (bdFormTokens φ).length := by
        have hsp := bdTokenLen_spec φ (pre ++ [0]) rest
        rw [hL, heq]; simpa [List.append_assoc] using hsp
      have hsl : sliceUnaryTokens L (pre.length + 1) (bdFormTokens φ).length =
          (bdFormTokens φ).flatMap encodeUnaryNat := by
        have hsp := sliceUnaryTokens_bdForm φ (pre ++ [0]) rest
        rw [hL, heq]; simpa [List.append_assoc] using hsp
      rw [← hL, hbd, hsl]; cases pol <;> simp [List.append_assoc]
  | .sim α, pol, pre, rest, stk, out, initFn, hL, hinit => by
      have hsteps : (if pol then (nnfStepsAux (.sim α)).2 else (nnfStepsAux (.sim α)).1) =
          1 + (1 + (if pol then (nnfStepsAux α).2 else (nnfStepsAux α).1)) := by
        cases pol <;> simp [nnfStepsAux] <;> omega
      rw [hsteps, iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
        iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl)]
      have hs1 : iterUnary nnfStep initFn L 1 =
          encodeNnfState (nnfEmitFrame 1 ++ (nnfTaskFrame pol (pre.length + 1) ++ stk)) out := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [nnfStep]
        rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]
        obtain ⟨h0, hpol, hstart, hrest⟩ := nnfTaskFrame_spec pol pre.length stk
        have hne : ¬ (nnfTaskFrame pol pre.length ++ stk).length = 0 := by
          simp [nnfTaskFrame, length_encodeUnaryNat]
        simp only [hne, h0, one_ne_zero, ↓reduceIte, hpol, hL, nthUnaryToken_flatMap_encodeUnaryNat]
        rw [hrest, hstart]
        have hget : (pre ++ prLuk2Tokens (.sim α) ++ rest).getD pre.length 0 = 1 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]
        simp only [one_ne_zero, eq_self, ↓reduceIte, List.append_assoc]
      have hs2 := iterUnary_nnfStep_emit L 1 (nnfTaskFrame pol (pre.length + 1) ++ stk) out
        (fun y ↦ iterUnary nnfStep initFn y 1) hs1
      have hrec := iterUnary_nnfStep_exact L α pol (pre ++ [1]) rest stk
        (out ++ encodeUnaryNat 1)
        (fun y ↦ iterUnary nnfStep (fun y ↦ iterUnary nnfStep initFn y 1) y 1)
        (by simpa [List.append_assoc] using hL)
        (by simpa [List.append_assoc] using hs2)
      cases pol <;> simpa [List.append_assoc] using hrec
  | .neg α, pol, pre, rest, stk, out, initFn, hL, hinit => by
      have hsteps : (if pol then (nnfStepsAux (.neg α)).2 else (nnfStepsAux (.neg α)).1) =
          1 + (if !pol then (nnfStepsAux α).2 else (nnfStepsAux α).1) := by
        cases pol <;> simp [nnfStepsAux] <;> omega
      rw [hsteps, iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl)]
      have hs1 : iterUnary nnfStep initFn L 1 =
          encodeNnfState (nnfTaskFrame (!pol) (pre.length + 1) ++ stk) out := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [nnfStep]
        rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]
        obtain ⟨h0, hpol, hstart, hrest⟩ := nnfTaskFrame_spec pol pre.length stk
        have hne : ¬ (nnfTaskFrame pol pre.length ++ stk).length = 0 := by
          simp [nnfTaskFrame, length_encodeUnaryNat]
        simp only [hne, h0, one_ne_zero, ↓reduceIte, hpol, hL, nthUnaryToken_flatMap_encodeUnaryNat]
        rw [hrest, hstart]
        have hget : (pre ++ prLuk2Tokens (.neg α) ++ rest).getD pre.length 0 = 2 := by
          simp [List.getD_eq_getElem?_getD]
        simp only [hget, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, eq_self, ↓reduceIte]
      have hrec := iterUnary_nnfStep_exact L α (!pol) (pre ++ [2]) rest stk out
        (fun y ↦ iterUnary nnfStep initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hs1)
      cases pol <;> simpa using hrec
  | .tri α, pol, pre, rest, stk, out, initFn, hL, hinit => by
      have hs1 : iterUnary nnfStep initFn L 1 =
          encodeNnfState ((if pol then nnfEmitFrame 1 ++ nnfEmitFrame 3 ++ nnfEmitFrame 1 ++
              nnfTaskFrame true (pre.length + 1)
            else nnfEmitFrame 3 ++ nnfTaskFrame false (pre.length + 1)) ++ stk) out := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [nnfStep]
        rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]
        obtain ⟨h0, hpol, hstart, hrest⟩ := nnfTaskFrame_spec pol pre.length stk
        have hne : ¬ (nnfTaskFrame pol pre.length ++ stk).length = 0 := by
          simp [nnfTaskFrame, length_encodeUnaryNat]
        simp only [hne, h0, one_ne_zero, ↓reduceIte, hpol, hL, nthUnaryToken_flatMap_encodeUnaryNat]
        rw [hrest, hstart]
        have hget : (pre ++ prLuk2Tokens (.tri α) ++ rest).getD pre.length 0 = 3 := by
          simp [List.getD_eq_getElem?_getD]
        simp only [hget, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, eq_self, ↓reduceIte]
      cases pol
      · have hsteps : (if false then (nnfStepsAux (.tri α)).2 else (nnfStepsAux (.tri α)).1) =
            1 + (1 + (nnfStepsAux α).1) := by simp [nnfStepsAux]; omega
        rw [hsteps, iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl)]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hs1
        have hs2 := iterUnary_nnfStep_emit L 3
          (nnfTaskFrame false (pre.length + 1) ++ stk) out
          (fun y ↦ iterUnary nnfStep initFn y 1) hs1
        have hrec := iterUnary_nnfStep_exact L α false (pre ++ [3]) rest stk
          (out ++ encodeUnaryNat 3)
          (fun y ↦ iterUnary nnfStep (fun y ↦ iterUnary nnfStep initFn y 1) y 1)
          (by simpa [List.append_assoc] using hL)
          (by simpa [List.append_assoc] using hs2)
        simpa [List.append_assoc] using hrec
      · have hsteps : (if true then (nnfStepsAux (.tri α)).2 else (nnfStepsAux (.tri α)).1) =
            1 + (1 + (1 + (1 + (nnfStepsAux α).2))) := by simp [nnfStepsAux]; omega
        rw [hsteps, iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl)]
        simp only [↓reduceIte, List.append_assoc] at hs1
        have hs2 := iterUnary_nnfStep_emit L 1
          (nnfEmitFrame 3 ++ (nnfEmitFrame 1 ++ (nnfTaskFrame true (pre.length + 1) ++ stk)))
          out (fun y ↦ iterUnary nnfStep initFn y 1) hs1
        have hs3 := iterUnary_nnfStep_emit L 3
          (nnfEmitFrame 1 ++ (nnfTaskFrame true (pre.length + 1) ++ stk))
          (out ++ encodeUnaryNat 1)
          (fun y ↦ iterUnary nnfStep (fun y ↦ iterUnary nnfStep initFn y 1) y 1) hs2
        have hs4 := iterUnary_nnfStep_emit L 1
          (nnfTaskFrame true (pre.length + 1) ++ stk)
          (out ++ encodeUnaryNat 1 ++ encodeUnaryNat 3)
          (fun y ↦ iterUnary nnfStep
            (fun y ↦ iterUnary nnfStep (fun y ↦ iterUnary nnfStep initFn y 1) y 1) y 1) hs3
        have hrec := iterUnary_nnfStep_exact L α true (pre ++ [3]) rest stk
          (out ++ encodeUnaryNat 1 ++ encodeUnaryNat 3 ++ encodeUnaryNat 1)
          (fun y ↦ iterUnary nnfStep (fun y ↦ iterUnary nnfStep
            (fun y ↦ iterUnary nnfStep (fun y ↦ iterUnary nnfStep initFn y 1) y 1) y 1) y 1)
          (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hs4)
        simpa [List.append_assoc] using hrec
  | .imp α α', pol, pre, rest, stk, out, initFn, hL, hinit => by
      have hmid : prLuk2SubtreeEnd L (pre.length + 1) =
          pre.length + 1 + (prLuk2Tokens α).length := by
        have heq : pre ++ prLuk2Tokens (.imp α α') ++ rest =
            (pre ++ [4]) ++ prLuk2Tokens α ++ (prLuk2Tokens α' ++ rest) := by
          simp [List.append_assoc]
        have hsp := prLuk2SubtreeEnd_spec α (pre ++ [4]) (prLuk2Tokens α' ++ rest)
        rw [hL, heq]; simpa [List.append_assoc] using hsp
      have hs1 : iterUnary nnfStep initFn L 1 =
          encodeNnfState ((if pol then nnfEmitFrame 1 ++ nnfEmitFrame 4 ++
              nnfTaskFrame true (pre.length + 1 + (prLuk2Tokens α).length) ++
              nnfTaskFrame true (pre.length + 1)
            else nnfEmitFrame 4 ++ nnfTaskFrame false (pre.length + 1) ++
              nnfTaskFrame false (pre.length + 1 + (prLuk2Tokens α).length)) ++ stk) out := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [nnfStep]
        rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]
        obtain ⟨h0, hpol, hstart, hrest⟩ := nnfTaskFrame_spec pol pre.length stk
        have hne : ¬ (nnfTaskFrame pol pre.length ++ stk).length = 0 := by
          simp [nnfTaskFrame, length_encodeUnaryNat]
        simp only [hne, h0, one_ne_zero, ↓reduceIte, hpol, hL, nthUnaryToken_flatMap_encodeUnaryNat]
        rw [hrest, hstart]
        have hget : (pre ++ prLuk2Tokens (.imp α α') ++ rest).getD pre.length 0 = 4 := by
          simp [List.getD_eq_getElem?_getD]
        simp only [hget, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, eq_self, ↓reduceIte, ← hL, hmid]
      cases pol
      · have hsteps : (if false then (nnfStepsAux (.imp α α')).2 else
            (nnfStepsAux (.imp α α')).1) =
            1 + (1 + ((nnfStepsAux α).1 + (nnfStepsAux α').1)) := by simp [nnfStepsAux]; omega
        rw [hsteps, iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl)]
        let f1 := fun y ↦ iterUnary nnfStep initFn y 1
        let f2 := fun y ↦ iterUnary nnfStep f1 y 1
        let f3 := fun y ↦ iterUnary nnfStep f2 y (nnfStepsAux α).1
        have hs1' : iterUnary nnfStep initFn L 1 =
            encodeNnfState (nnfEmitFrame 4 ++ (nnfTaskFrame false (pre.length + 1) ++
              (nnfTaskFrame false (pre.length + 1 + (prLuk2Tokens α).length) ++ stk))) out := by
          simpa [List.append_assoc] using hs1
        have hs2 : f2 L = encodeNnfState
            (nnfTaskFrame false (pre.length + 1) ++
              (nnfTaskFrame false (pre.length + 1 + (prLuk2Tokens α).length) ++ stk))
            (out ++ encodeUnaryNat 4) :=
          iterUnary_nnfStep_emit L 4
            (nnfTaskFrame false (pre.length + 1) ++
              (nnfTaskFrame false (pre.length + 1 + (prLuk2Tokens α).length) ++ stk)) out
            f1 hs1'
        have hrec1 := iterUnary_nnfStep_exact L α false (pre ++ [4]) (prLuk2Tokens α' ++ rest)
          (nnfTaskFrame false (pre.length + 1 + (prLuk2Tokens α).length) ++ stk)
          (out ++ encodeUnaryNat 4) f2
          (by simpa [List.append_assoc] using hL)
          (by simp only [List.length_append, List.length_singleton]; exact hs2)
        have hrec2 := iterUnary_nnfStep_exact L α' false (pre ++ [4] ++ prLuk2Tokens α) rest stk
          (out ++ encodeUnaryNat 4 ++ (prLuk2Tokens α.posNNF).flatMap encodeUnaryNat) f3
          (by simpa [List.append_assoc] using hL)
          (by simp only [List.length_append, List.length_singleton]; exact hrec1)
        have hout : out ++ encodeUnaryNat 4 ++ (prLuk2Tokens α.posNNF).flatMap encodeUnaryNat ++
            (prLuk2Tokens α'.posNNF).flatMap encodeUnaryNat =
            out ++ (prLuk2Tokens (α.imp α').posNNF).flatMap encodeUnaryNat := by
          simp only [PrLuk2Form.posNNF_imp, prLuk2Tokens_imp, List.flatMap_append,
            List.flatMap_cons, List.append_assoc]
        simp only [Bool.false_eq_true, ↓reduceIte, hout] at hrec2
        exact hrec2
      · have hsteps : (if true then (nnfStepsAux (.imp α α')).2 else
            (nnfStepsAux (.imp α α')).1) =
            1 + (1 + (1 + ((nnfStepsAux α').2 + (nnfStepsAux α).2))) := by
          simp [nnfStepsAux]; omega
        rw [hsteps, iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl),
          iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl)]
        let f1 := fun y ↦ iterUnary nnfStep initFn y 1
        let f2 := fun y ↦ iterUnary nnfStep f1 y 1
        let f3 := fun y ↦ iterUnary nnfStep f2 y 1
        let f4 := fun y ↦ iterUnary nnfStep f3 y (nnfStepsAux α').2
        have hs1' : iterUnary nnfStep initFn L 1 =
            encodeNnfState (nnfEmitFrame 1 ++ (nnfEmitFrame 4 ++
              (nnfTaskFrame true (pre.length + 1 + (prLuk2Tokens α).length) ++
                (nnfTaskFrame true (pre.length + 1) ++ stk)))) out := by
          simpa [List.append_assoc] using hs1
        have hs2 : f2 L = encodeNnfState
            (nnfEmitFrame 4 ++ (nnfTaskFrame true (pre.length + 1 + (prLuk2Tokens α).length) ++
              (nnfTaskFrame true (pre.length + 1) ++ stk))) (out ++ encodeUnaryNat 1) :=
          iterUnary_nnfStep_emit L 1
            (nnfEmitFrame 4 ++ (nnfTaskFrame true (pre.length + 1 + (prLuk2Tokens α).length) ++
              (nnfTaskFrame true (pre.length + 1) ++ stk))) out
            f1 hs1'
        have hs3 : f3 L = encodeNnfState
            (nnfTaskFrame true (pre.length + 1 + (prLuk2Tokens α).length) ++
              (nnfTaskFrame true (pre.length + 1) ++ stk))
            (out ++ encodeUnaryNat 1 ++ encodeUnaryNat 4) :=
          iterUnary_nnfStep_emit L 4
            (nnfTaskFrame true (pre.length + 1 + (prLuk2Tokens α).length) ++
              (nnfTaskFrame true (pre.length + 1) ++ stk)) (out ++ encodeUnaryNat 1) f2 hs2
        have hrec1 := iterUnary_nnfStep_exact L α' true (pre ++ [4] ++ prLuk2Tokens α) rest
          (nnfTaskFrame true (pre.length + 1) ++ stk)
          (out ++ encodeUnaryNat 1 ++ encodeUnaryNat 4) f3
          (by simpa [List.append_assoc] using hL)
          (by simp only [List.length_append, List.length_singleton]; exact hs3)
        have hrec2 := iterUnary_nnfStep_exact L α true (pre ++ [4]) (prLuk2Tokens α' ++ rest) stk
          (out ++ encodeUnaryNat 1 ++ encodeUnaryNat 4 ++
            (prLuk2Tokens α'.negNNF).flatMap encodeUnaryNat) f4
          (by simpa [List.append_assoc] using hL)
          (by simp only [List.length_append, List.length_singleton]; exact hrec1)
        have hout : out ++ encodeUnaryNat 1 ++ encodeUnaryNat 4 ++
            (prLuk2Tokens α'.negNNF).flatMap encodeUnaryNat ++
            (prLuk2Tokens α.negNNF).flatMap encodeUnaryNat =
            out ++ (prLuk2Tokens (α.imp α').negNNF).flatMap encodeUnaryNat := by
          simp only [PrLuk2Form.negNNF_imp, prLuk2Tokens_sim, prLuk2Tokens_imp, List.flatMap_append,
            List.flatMap_cons, List.append_assoc]
        simp only [↓reduceIte, hout] at hrec2
        exact hrec2

private lemma iterUnary_nnfStep_empty_noop (L out : List Bool) (m : ℕ)
    (initFn : List Bool → List Bool) (hinit : initFn L = encodeNnfState [] out) :
    iterUnary nnfStep initFn L m = encodeNnfState [] out := by
  induction m with
  | zero => rw [iterUnary_zero]; exact hinit
  | succ m ih =>
    rw [iterUnary_succ, ih]; dsimp only [nnfStep]
    rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]; rfl

private def compilePosNNF (L : List Bool) : List Bool :=
  nnfOut (iterUnary nnfStep (fun _ ↦ encodeNnfState (nnfTaskFrame false 0) []) L
    (4 * numTokens L))

private lemma compilePosNNF_spec (α : PrLuk2NatForm) :
    compilePosNNF (encodePrLuk2Form α) = encodePrLuk2Form α.posNNF := by
  dsimp only [compilePosNNF]; rw [encodePrLuk2Form_def, encodePrLuk2Form_def]
  rw [numTokens_flatMap_encodeUnaryNat]
  have hT : (nnfStepsAux α).1 ≤ 4 * (prLuk2Tokens α).length :=
    (nnfStepsAux_le α).1.trans (Nat.mul_le_mul_left 4 (outerSize_le_length_tokens α))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hT
  rw [hm, iterUnary_add_of_indep nnfStep (fun _ _ _ _ ↦ rfl)]
  have h1 := iterUnary_nnfStep_exact ((prLuk2Tokens α).flatMap encodeUnaryNat) α false [] [] [] []
    (fun _ ↦ encodeNnfState (nnfTaskFrame false 0) []) (by simp) (by simp)
  rw [iterUnary_nnfStep_empty_noop _ _ m _ (by simpa using h1), nnfOut_encodeNnfState]

private lemma computableInPolyTime_nnfStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) nnfStep := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.1) := pfst.comp pfst
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ nthUnaryToken q.2 0) :=
    ptok psnd (pconst 0)
  have hst : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ nnfStk q.2) :=
    pslice (α := (List Bool × ℕ) × List Bool) (fun q ↦ q.2) (fun q ↦ nthUnaryToken q.2 0 + 1)
      (fun q ↦ nthUnaryToken q.2 0) psnd (padd hn (pconst 1)) hn
  have hsnd : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hout : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ nnfOut q.2) :=
    (pslice (α := (List Bool × ℕ) × List Bool) (fun q ↦ q.2)
      (fun q ↦ nthUnaryToken q.2 0 + nthUnaryToken q.2 0 + 1)
      (fun q ↦ q.2.length - (nthUnaryToken q.2 0 + nthUnaryToken q.2 0 + 1))
      hsnd (padd (padd hn hn) (pconst 1)) (psub (plen hsnd) (padd (padd hn hn) (pconst 1)))).of_eq
      fun q ↦ by dsimp only [nnfOut]; rw [show 2 * nthUnaryToken q.2 0 + 1 =
        nthUnaryToken q.2 0 + nthUnaryToken q.2 0 + 1 by omega]
  have htag := ptok hst (pconst 0)
  have ha := ptok hst (pconst 1)
  have hb := ptok hst (pconst 2)
  have hc : ComputableInPolyTime enc unaryUnit
      (fun q ↦ if decide (nthUnaryToken (nnfStk q.2) 0 = 0) = true then
        nthUnaryToken (nnfStk q.2) 1 + 2
        else nthUnaryToken (nnfStk q.2) 1 + nthUnaryToken (nnfStk q.2) 2 + 4) :=
    ComputableInPolyTime.ite (peq htag (pconst 0)) (padd ha (pconst 2))
      (padd (padd ha hb) (pconst 4))
  have hrest : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ (List.range ((nnfStk q.2).length -
        (if decide (nthUnaryToken (nnfStk q.2) 0 = 0) = true then
          nthUnaryToken (nnfStk q.2) 1 + 2
          else nthUnaryToken (nnfStk q.2) 1 + nthUnaryToken (nnfStk q.2) 2 + 4))).map
        fun i ↦ (nnfStk q.2).getD
          ((if decide (nthUnaryToken (nnfStk q.2) 0 = 0) = true then
            nthUnaryToken (nnfStk q.2) 1 + 2
            else nthUnaryToken (nnfStk q.2) 1 + nthUnaryToken (nnfStk q.2) 2 + 4) + i) false) :=
    pslice (fun q ↦ nnfStk q.2) _ _ hst hc (psub (plen hst) hc)
  have hpol : ComputableInPolyTime enc encodeBool
      (fun q ↦ decide (nthUnaryToken (nnfStk q.2) 1 = 1)) := peq ha (pconst 1)
  have ht : ComputableInPolyTime enc unaryUnit
      (fun q ↦ nthUnaryToken q.1.1 (nthUnaryToken (nnfStk q.2) 2)) := ptok hL hb
  have hbd : ComputableInPolyTime enc unaryUnit
      (fun q ↦ bdTokenLen q.1.1 (nthUnaryToken (nnfStk q.2) 2 + 1)) :=
    (hL.prodMk (padd hb (pconst 1))).comp computableInPolyTime_bdTokenLen
  have hsl : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ sliceUnaryTokens q.1.1 (nthUnaryToken (nnfStk q.2) 2 + 1)
        (bdTokenLen q.1.1 (nthUnaryToken (nnfStk q.2) 2 + 1))) :=
    ((hL.prodMk (padd hb (pconst 1))).prodMk hbd).comp computableInPolyTime_sliceUnaryTokens
  have htaskFn (polFn : ((List Bool × ℕ) × List Bool) → Bool)
      (hp : ComputableInPolyTime enc encodeBool polFn)
      (startFn : ((List Bool × ℕ) × List Bool) → ℕ)
      (hs : ComputableInPolyTime enc unaryUnit startFn) :
      ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q ↦ nnfTaskFrame (polFn q) (startFn q)) :=
    papp (papp (pconst (encodeUnaryNat 1))
      (pencNat (ComputableInPolyTime.ite hp (pconst 1) (pconst 0)))) (pencNat hs)
  have hmid : ComputableInPolyTime enc unaryUnit
      (fun q ↦ prLuk2SubtreeEnd q.1.1 (nthUnaryToken (nnfStk q.2) 2 + 1)) :=
    (hL.prodMk (padd hb (pconst 1))).comp computableInPolyTime_prLuk2SubtreeEnd
  have hmkState {sFn oFn : ((List Bool × ℕ) × List Bool) → List Bool}
      (hs : ComputableInPolyTime enc (id : List Bool → List Bool) sFn)
      (ho : ComputableInPolyTime enc (id : List Bool → List Bool) oFn) :
      ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q ↦ encodeNnfState (sFn q) (oFn q)) :=
    papp (papp (pencNat (plen hs)) hs) ho
  exact (ComputableInPolyTime.ite (peq (plen hst) (pconst 0)) (hmkState hst hout)
    (ComputableInPolyTime.ite (peq htag (pconst 0))
      (hmkState hrest (papp hout (pencNat ha)))
      (ComputableInPolyTime.ite (peq ht (pconst 0))
        (hmkState hrest (papp (papp hout
          (ComputableInPolyTime.ite hpol (pconst ([0, 1].flatMap encodeUnaryNat))
            (pconst (encodeUnaryNat 0)))) hsl))
        (ComputableInPolyTime.ite (peq ht (pconst 1))
          (hmkState (papp (papp (pconst (nnfEmitFrame 1))
            (htaskFn _ hpol _ (padd hb (pconst 1)))) hrest) hout)
          (ComputableInPolyTime.ite (peq ht (pconst 2))
            (hmkState (papp (htaskFn (fun q ↦ !decide (nthUnaryToken (nnfStk q.2) 1 = 1))
              ((ComputableInPolyTime.ite hpol (pconst false) (pconst true)).of_eq fun q ↦ by
                cases decide (nthUnaryToken (nnfStk q.2) 1 = 1) <;> simp)
              _ (padd hb (pconst 1))) hrest) hout)
            (ComputableInPolyTime.ite (peq ht (pconst 3))
              (hmkState (papp (ComputableInPolyTime.ite hpol
                (papp (pconst (nnfEmitFrame 1 ++ nnfEmitFrame 3 ++ nnfEmitFrame 1))
                  (htaskFn _ (pconst true) _ (padd hb (pconst 1))))
                (papp (pconst (nnfEmitFrame 3))
                  (htaskFn _ (pconst false) _ (padd hb (pconst 1))))) hrest) hout)
              (ComputableInPolyTime.ite (peq ht (pconst 4))
                (hmkState (papp (ComputableInPolyTime.ite hpol
                  (papp (papp (pconst (nnfEmitFrame 1 ++ nnfEmitFrame 4))
                    (htaskFn _ (pconst true) _ hmid))
                    (htaskFn _ (pconst true) _ (padd hb (pconst 1))))
                  (papp (papp (pconst (nnfEmitFrame 4))
                    (htaskFn _ (pconst false) _ (padd hb (pconst 1))))
                    (htaskFn _ (pconst false) _ hmid))) hrest) hout)
                (hmkState hrest hout)))))))).of_eq fun q ↦ by
    dsimp only [nnfStep]
    by_cases h0 : (nnfStk q.2).length = 0
    · simp only [h0, decide_true, eq_self, ↓reduceIte]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases htag0 : nthUnaryToken (nnfStk q.2) 0 = 0
      · simp only [htag0, decide_true, eq_self, ↓reduceIte]
      · simp only [htag0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases ht0 : nthUnaryToken q.1.1 (nthUnaryToken (nnfStk q.2) 2) = 0
        · simp only [ht0, decide_true, eq_self, ↓reduceIte]
        · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases ht1 : nthUnaryToken q.1.1 (nthUnaryToken (nnfStk q.2) 2) = 1
          · simp only [ht1, decide_true, eq_self, ↓reduceIte]
          · simp only [ht1, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases ht2 : nthUnaryToken q.1.1 (nthUnaryToken (nnfStk q.2) 2) = 2
            · simp only [ht2, decide_true, eq_self, ↓reduceIte]
            · simp only [ht2, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases ht3 : nthUnaryToken q.1.1 (nthUnaryToken (nnfStk q.2) 2) = 3
              · simp only [ht3, decide_true, eq_self, ↓reduceIte]
              · simp only [ht3, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases ht4 : nthUnaryToken q.1.1 (nthUnaryToken (nnfStk q.2) 2) = 4
                · simp only [ht4, decide_true, eq_self, ↓reduceIte]
                · simp only [ht4, decide_false, Bool.false_eq_true, ↓reduceIte]

private def nnfFrameBytes : Sum ℕ (Bool × ℕ) → List Bool
  | .inl tok => nnfEmitFrame tok
  | .inr (pol, start) => nnfTaskFrame pol start

private lemma compilePosNNF_step_inv (L : List Bool) (j : ℕ) (hj : j ≤ 4 * numTokens L) :
    let stepInc := numTokens L * (3 + 2 * numTokens L) + 2
    ∃ (stk out : List Bool),
      iterUnary nnfStep (fun _ ↦ encodeNnfState (nnfTaskFrame false 0) []) L j =
        encodeNnfState stk out ∧
      (∃ frames : List (Sum ℕ (Bool × ℕ)),
        stk = frames.flatMap nnfFrameBytes ∧
        ∀ f ∈ frames, match f with
          | .inl tok => tok ≤ 4
          | .inr (_, start) => start ≤ j * stepInc) ∧
      stk.length + out.length ≤
        4 + j * (4 * numTokens L * (numTokens L * (3 + 2 * numTokens L) + 2) +
          (1 + 2 * numTokens L) * (L.length + 1) + 25) := by
  have htokLe : ∀ r : ℕ, nthUnaryToken L r ≤ L.length := fun r ↦ by
    rw [nthUnaryToken_def]; exact (List.length_filter_le _ _).trans (by simp)
  have hbdBound : ∀ idx : ℕ,
      (sliceUnaryTokens L idx (bdTokenLen L idx)).length ≤
        (1 + 2 * numTokens L) * (L.length + 1) := by
    intro idx
    have hlen1 : (sliceUnaryTokens L idx (bdTokenLen L idx)).length ≤
        bdTokenLen L idx * (L.length + 1) := by
      dsimp only [sliceUnaryTokens]
      induction (bdTokenLen L idx) with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          length_encodeUnaryNat, Nat.add_one_mul]
        have := htokLe (idx + n); omega
    exact hlen1.trans (Nat.mul_le_mul_right _ (bdTokenLen_le L idx))
  induction j with
  | zero =>
    refine ⟨nnfTaskFrame false 0, [], iterUnary_zero _ _ _,
      ⟨[.inr (false, 0)], by simp [nnfFrameBytes],
        fun f hf ↦ by simp only [List.mem_singleton] at hf; subst hf; exact Nat.zero_le _⟩, ?_⟩
    simp [nnfTaskFrame, length_encodeUnaryNat]
  | succ j ih =>
    obtain ⟨stk, out, hst, ⟨frames, rfl, hframes⟩, hlen⟩ := ih (by omega)
    rw [iterUnary_succ, hst]; dsimp only [nnfStep]
    rw [nnfStk_encodeNnfState, nnfOut_encodeNnfState]
    cases frames with
    | nil =>
      refine ⟨[], out, rfl, ⟨[], rfl, by simp⟩, ?_⟩
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_add] at hlen ⊢
      rw [Nat.add_one_mul]
      exact hlen.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    | cons hd tl =>
      have hhd := hframes hd (List.mem_cons_self ..)
      have htl : ∀ f ∈ tl, match f with
          | .inl tok => tok ≤ 4
          | .inr (_, start) =>
              start ≤ (j + 1) * (numTokens L * (3 + 2 * numTokens L) + 2) := by
        intro f hf; have := hframes f (List.mem_cons_of_mem _ hf)
        cases f with
        | inl tok => exact this
        | inr p => exact this.trans (Nat.mul_le_mul_right _ (Nat.le_succ j))
      cases hd with
      | inl tok =>
        obtain ⟨h0, h1, hrest⟩ := nnfEmitFrame_spec tok (tl.flatMap nnfFrameBytes)
        have hne : ¬ (nnfEmitFrame tok ++ tl.flatMap nnfFrameBytes).length = 0 := by
          simp [nnfEmitFrame, length_encodeUnaryNat]
        simp only [List.flatMap_cons, nnfFrameBytes] at hlen ⊢
        simp only [hne, ↓reduceIte, h0, h1, hrest]
        refine ⟨_, out ++ encodeUnaryNat tok, rfl, ⟨tl, rfl, htl⟩, ?_⟩
        simp only [List.length_append, length_encodeUnaryNat, nnfEmitFrame] at hlen ⊢
        dsimp only at hhd; rw [Nat.add_one_mul]; omega
      | inr ps =>
        obtain ⟨pol, start⟩ := ps; dsimp only at hhd
        obtain ⟨h0, hpol, hstart, hrest⟩ := nnfTaskFrame_spec pol start (tl.flatMap nnfFrameBytes)
        have hne : ¬ (nnfTaskFrame pol start ++ tl.flatMap nnfFrameBytes).length = 0 := by
          simp [nnfTaskFrame, length_encodeUnaryNat]
        simp only [List.flatMap_cons, nnfFrameBytes] at hlen ⊢
        simp only [hne, ↓reduceIte, h0, hpol, Nat.reduceEqDiff]
        rw [hrest, hstart]
        have h4nt : 4 * numTokens L * (numTokens L * (3 + 2 * numTokens L) + 2) =
            4 * (numTokens L * (numTokens L * (3 + 2 * numTokens L) + 2)) := by ring
        have hsB : start ≤ 4 * numTokens L * (numTokens L * (3 + 2 * numTokens L) + 2) :=
          hhd.trans ((Nat.mul_le_mul_right _ (Nat.le_succ j)).trans
            (Nat.mul_le_mul_right _ hj))
        have hbd1 := hbdBound (start + 1)
        have hmid1 := prLuk2SubtreeEnd_le L (start + 1)
        by_cases ht0 : nthUnaryToken L start = 0
        · simp only [ht0, ↓reduceIte]
          refine ⟨tl.flatMap nnfFrameBytes, _, rfl, ⟨tl, rfl, htl⟩, ?_⟩
          cases pol <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, nnfTaskFrame,
              encodeUnaryNat_def, List.flatMap_nil, List.append_nil, List.length_cons,
              List.length_nil, List.length_replicate] at hlen ⊢ <;>
            rw [Nat.add_one_mul] <;> omega
        · simp only [ht0, ↓reduceIte]
          by_cases ht1 : nthUnaryToken L start = 1
          · simp only [ht1, ↓reduceIte]
            refine ⟨_, out, rfl,
              ⟨.inl 1 :: .inr (pol, start + 1) :: tl, by simp [nnfFrameBytes], ?_⟩, ?_⟩
            · intro f hf; simp only [List.mem_cons] at hf
              rcases hf with rfl | rfl | hf
              · dsimp only; omega
              · rw [Nat.add_one_mul]; omega
              · exact htl f hf
            · simp only [List.length_append, nnfEmitFrame, nnfTaskFrame,
                length_encodeUnaryNat] at hlen ⊢
              rw [Nat.add_one_mul]; omega
          · simp only [ht1, ↓reduceIte]
            by_cases ht2 : nthUnaryToken L start = 2
            · simp only [ht2, ↓reduceIte]
              refine ⟨_, out, rfl, ⟨.inr (!pol, start + 1) :: tl, by simp [nnfFrameBytes], ?_⟩, ?_⟩
              · intro f hf; simp only [List.mem_cons] at hf
                rcases hf with rfl | hf
                · rw [Nat.add_one_mul]; omega
                · exact htl f hf
              · cases pol <;>
                  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                    List.length_append, nnfTaskFrame, length_encodeUnaryNat] at hlen ⊢ <;>
                  rw [Nat.add_one_mul] <;> omega
            · simp only [ht2, ↓reduceIte]
              by_cases ht3 : nthUnaryToken L start = 3
              · simp only [ht3, ↓reduceIte]
                refine ⟨_, out, rfl,
                  ⟨if pol then [.inl 1, .inl 3, .inl 1, .inr (true, start + 1)] ++ tl
                    else [.inl 3, .inr (false, start + 1)] ++ tl, ?_, ?_⟩, ?_⟩
                · cases pol <;> simp [nnfFrameBytes, List.append_assoc]
                · intro f hf
                  cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append,
                    List.nil_append, List.mem_cons] at hf
                  · rcases hf with rfl | rfl | hf
                    · dsimp only; omega
                    · rw [Nat.add_one_mul]; omega
                    · exact htl f hf
                  · rcases hf with rfl | rfl | rfl | rfl | hf
                    · dsimp only; omega
                    · dsimp only; omega
                    · dsimp only; omega
                    · rw [Nat.add_one_mul]; omega
                    · exact htl f hf
                · cases pol <;>
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, nnfEmitFrame,
                      nnfTaskFrame, length_encodeUnaryNat] at hlen ⊢ <;>
                    rw [Nat.add_one_mul] <;> omega
              · simp only [ht3, ↓reduceIte]
                by_cases ht4 : nthUnaryToken L start = 4
                · simp only [ht4, ↓reduceIte]
                  refine ⟨_, out, rfl,
                    ⟨if pol then
                        [.inl 1, .inl 4, .inr (true, prLuk2SubtreeEnd L (start + 1)),
                          .inr (true, start + 1)] ++ tl
                      else
                        [.inl 4, .inr (false, start + 1),
                          .inr (false, prLuk2SubtreeEnd L (start + 1))] ++ tl,
                      ?_, ?_⟩, ?_⟩
                  · cases pol <;> simp [nnfFrameBytes, List.append_assoc]
                  · intro f hf
                    have hmidStep : prLuk2SubtreeEnd L (start + 1) ≤
                        (j + 1) * (numTokens L * (3 + 2 * numTokens L) + 2) := by
                      rw [Nat.add_one_mul]; omega
                    cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append,
                      List.nil_append, List.mem_cons] at hf
                    · rcases hf with rfl | rfl | rfl | hf
                      · dsimp only; omega
                      · rw [Nat.add_one_mul]; omega
                      · exact hmidStep
                      · exact htl f hf
                    · rcases hf with rfl | rfl | rfl | rfl | hf
                      · dsimp only; omega
                      · dsimp only; omega
                      · exact hmidStep
                      · rw [Nat.add_one_mul]; omega
                      · exact htl f hf
                  · have hge : numTokens L * (3 + 2 * numTokens L) ≤
                        (1 + 2 * numTokens L) * (L.length + 1) := by
                      have := numTokens_le_length L; nlinarith
                    cases pol <;>
                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,
                        nnfEmitFrame, nnfTaskFrame, length_encodeUnaryNat] at hlen ⊢ <;>
                      rw [Nat.add_one_mul] <;> omega
                · simp only [ht4, ↓reduceIte]
                  refine ⟨tl.flatMap nnfFrameBytes, out, rfl, ⟨tl, rfl, htl⟩, ?_⟩
                  simp only [List.length_append, nnfTaskFrame, length_encodeUnaryNat] at hlen ⊢
                  rw [Nat.add_one_mul]; omega

private lemma computableInPolyTime_compilePosNNF :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      compilePosNNF := by
  have hlenBound : ∀ (L : List Bool) (j : ℕ), j ≤ 4 * numTokens L →
      (iterUnary nnfStep (fun _ ↦ encodeNnfState (nnfTaskFrame false 0) []) L j).length ≤
        (Polynomial.C 80 * Polynomial.X ^ 4 + Polynomial.C 120 * Polynomial.X ^ 3 +
          Polynomial.C 300 * Polynomial.X ^ 2 + Polynomial.C 400 * Polynomial.X +
          Polynomial.C 20).eval L.length := by
    intro L j hj
    obtain ⟨stk, out, hst, _, hlen⟩ := compilePosNNF_step_inv L j hj
    rw [hst]; dsimp only [encodeNnfState]
    rw [List.length_append, List.length_append, length_encodeUnaryNat]
    have hnt : numTokens L ≤ L.length := numTokens_le_length L
    have hj' : j ≤ 4 * L.length := hj.trans (Nat.mul_le_mul_left 4 hnt)
    have hmul : j * (4 * numTokens L * (numTokens L * (3 + 2 * numTokens L) + 2) +
        (1 + 2 * numTokens L) * (L.length + 1) + 25) ≤
        (4 * L.length) * (4 * L.length * (L.length * (3 + 2 * L.length) + 2) +
          (1 + 2 * L.length) * (L.length + 1) + 25) :=
      Nat.mul_le_mul hj' (by
        have := Nat.mul_le_mul hnt (by omega : 3 + 2 * numTokens L ≤ 3 + 2 * L.length)
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hnt)
          (by omega : numTokens L * (3 + 2 * numTokens L) + 2 ≤ L.length * (3 + 2 * L.length) + 2)
        have := Nat.mul_le_mul_right (L.length + 1)
          (by omega : 1 + 2 * numTokens L ≤ 1 + 2 * L.length)
        omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]; nlinarith
  have hiter := ((pconst 4).prodMk computableInPolyTime_numTokens |>.comp
    computableInPolyTime_mul_unary).iterate_unary
    (pconst (encodeNnfState (nnfTaskFrame false 0) [])) computableInPolyTime_nnfStep _ hlenBound
  have hn1 : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun s ↦ nthUnaryToken s 0) :=
    ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk (pconst 0)).comp
      computableInPolyTime_nthUnaryToken
  have hoff := padd (padd hn1 hn1) (pconst 1)
  have hnnfOut : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      nnfOut :=
    (pslice (id : List Bool → List Bool) _ _ (computableInPolyTime_id (id : List Bool → List Bool))
      hoff (psub (plen (computableInPolyTime_id (id : List Bool → List Bool))) hoff)).of_eq
      fun s ↦ by
        dsimp only [nnfOut, id_eq]
        rw [show 2 * nthUnaryToken s 0 + 1 = nthUnaryToken s 0 + nthUnaryToken s 0 + 1 by omega]
  exact hiter.comp hnnfOut

/-- Polynomial-time computability of `PrLuk2Form.posNNF` (`α ↦ α.posNNF`). -/
theorem computableInPolyTime_posNNF :
    ComputableInPolyTime encodePrLuk2Form encodePrLuk2Form PrLuk2Form.posNNF :=
  computableInPolyTime_compilePosNNF.reencode fun α ↦ (compilePosNNF_spec α).symm

/-- Polynomial-time computability of `PrLuk2Form.toFour` (`α ↦ α.toFour`). -/
theorem computableInPolyTime_toFour :
    ComputableInPolyTime encodePrLuk2Form encodeFourLukProbForm PrLuk2Form.toFour :=
  (computableInPolyTime_compilePosNNF.comp computableInPolyTime_toFour_from_posNNF).reencode
    fun α ↦ by dsimp only [Function.comp_apply]; rw [toFour_eq_flatMap_emit, compilePosNNF_spec]

end Papers.arxiv_2303_04565
