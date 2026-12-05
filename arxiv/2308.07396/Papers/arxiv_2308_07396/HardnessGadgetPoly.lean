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

public import Papers.arxiv_2308_07396.HardnessGadgetDefs

import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Papers.arxiv_2308_07396.HardnessArith

/-!
# Polynomial-Time Computability of the Subset Sum Reduction

Proves under standard Lean axioms that the Subset Sum reduction `subsetSumToRatNetwork` defined in
`Papers.arxiv_2308_07396.HardnessGadgetDefs` is computable in polynomial time from
`encodeSubsetSumPair` to `encodeRatNetworkInput`.

## Main declarations

- `Papers.arxiv_2308_07396.computableInPolyTime_subsetSumToRatNetwork`: polynomial-time
  computability of `subsetSumToRatNetwork`.

## Source correspondence

Polynomial-time reduction bound of Section 4.2 (`thm:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

None (uses the repaired reduction `subsetSumToRatNetwork` from
`Papers.arxiv_2308_07396.HardnessGadget`; see that module's header for the Section 4.2 bound
discrepancy).
-/

public section

namespace Papers.arxiv_2308_07396

open Computability

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons
private lemma plist (f : α → Bool) (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ [f x]) :=
  hf.comp computableInPolyTime_list_encodeBool_to_list

end PolyHelpers

private def packBits (bs : List Bool) : List Bool :=
  bs.flatMap (fun b ↦ [true, b]) ++ [false, false]

private lemma list_map_range_getD (bs : List Bool) :
    (List.range bs.length).map (fun i ↦ bs.getD i false) = bs := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

private lemma flatMap_range_getD (bs : List Bool) (g : Bool → List Bool) :
    (List.range bs.length).flatMap (fun i ↦ g (bs.getD i false)) = bs.flatMap g := by
  conv_rhs => rw [← list_map_range_getD bs]
  rw [List.flatMap_map]

private lemma ppack {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ packBits (f x)) := by
  have hflat : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (f x).length).flatMap (fun i ↦ [true, (f x).getD i false])) :=
    (hf.comp (computableInPolyTime_length id)).build_flatMap_bool
      (pcons (pconst true) (plist _ (pgetD (pfst.comp hf) psnd)))
  exact (papp hflat (pconst [false, false])).of_eq fun x ↦ by
    dsimp only [packBits]
    rw [flatMap_range_getD (f x) (fun b ↦ [true, b])]

private lemma packBits_two_mul {a : ℕ} (ha : 1 ≤ a) :
    packBits (encodeBinaryNat (2 * a)) = [true, false] ++ packBits (encodeBinaryNat a) := by
  rw [encodeBinaryNat_append_two_mul ha, packBits, packBits, List.flatMap_cons,
    List.append_assoc]

private lemma encodeBinaryNatList_cons_eq_packBits (d : ℕ) (ds : List ℕ) :
    encodeBinaryNatList (d :: ds) = packBits (encodeBinaryNat d) ++ encodeBinaryNatList ds := by
  rw [encodeBinaryNatList_cons, packBits, List.append_assoc]

private lemma encodeBinaryNatList_append (a b : List ℕ) :
    encodeBinaryNatList (a ++ b) = encodeBinaryNatList a ++ encodeBinaryNatList b := by
  induction a with
  | nil => rw [List.nil_append, encodeBinaryNatList_nil, List.nil_append]
  | cons d ds ih =>
    rw [List.cons_append, encodeBinaryNatList_cons_eq_packBits,
      encodeBinaryNatList_cons_eq_packBits, ih, List.append_assoc]

private lemma encodeBinaryNatList_flatMap {γ : Type*} (l : List γ) (f : γ → List ℕ) :
    encodeBinaryNatList (l.flatMap f) = l.flatMap (fun x ↦ encodeBinaryNatList (f x)) := by
  induction l with
  | nil => rw [List.flatMap_nil, List.flatMap_nil, encodeBinaryNatList_nil]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, encodeBinaryNatList_append, ih]

private lemma encodeBinaryNatList_singleton (d : ℕ) :
    encodeBinaryNatList [d] = packBits (encodeBinaryNat d) := by
  rw [encodeBinaryNatList_cons_eq_packBits, encodeBinaryNatList_nil, List.append_nil]

private def sumLeftOpt : Bool ⊕ Bool → Option Bool
  | Sum.inl b => some b
  | Sum.inr _ => none

private def sumRightOpt : Bool ⊕ Bool → Option Bool
  | Sum.inl _ => none
  | Sum.inr b => some b

private lemma filterMap_sumLeftOpt (a b : List Bool) :
    (a.map Sum.inl ++ b.map Sum.inr).filterMap sumLeftOpt = a := by
  rw [List.filterMap_append]
  have h1 : (a.map Sum.inl).filterMap sumLeftOpt = a := by
    induction a with | nil => rfl | cons x xs ih => simp [sumLeftOpt, ih]
  have h2 : (b.map Sum.inr).filterMap sumLeftOpt = [] := by
    induction b with | nil => rfl | cons x xs _ => simp [sumLeftOpt]
  rw [h1, h2, List.append_nil]

private lemma filterMap_sumRightOpt (a b : List Bool) :
    (a.map Sum.inl ++ b.map Sum.inr).filterMap sumRightOpt = b := by
  rw [List.filterMap_append]
  have h1 : (a.map Sum.inl).filterMap sumRightOpt = [] := by
    induction a with | nil => rfl | cons x xs _ => simp [sumRightOpt]
  have h2 : (b.map Sum.inr).filterMap sumRightOpt = b := by
    induction b with | nil => rfl | cons x xs ih => simp [sumRightOpt, ih]
  rw [h1, h2, List.nil_append]

private def e01PreBits : List Bool :=
  encodeBinaryNatList
    [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1,
     1, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0]

private def e23PostBits : List Bool :=
  encodeBinaryNatList [1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1]

private def v03Bits : List Bool :=
  encodeBinaryNatList
    [1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1,
     0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]

private def vGadgetBits : List Bool := encodeBinaryNatList [1, 0, 0, 1, 0, 0, 0, 1]

private def subsetSumCond (L : List (Bool ⊕ Bool)) : Bool :=
  let Lxs := L.filterMap sumLeftOpt
  let LT := L.filterMap sumRightOpt
  let n := binTokenCount Lxs
  decide (1 ≤ n) && (List.range n).all (fun i ↦ cmpBits [true] (nthBinTokenBits Lxs i)) &&
    cmpBits [true] LT

private def gadgetEdgeBits (L : List (Bool ⊕ Bool)) (i : ℕ) : List Bool :=
  let Lxs := L.filterMap sumLeftOpt
  let tok4i := packBits (encodeBinaryNat (4 + i))
  let tok2x := [true, false] ++ packBits (nthBinTokenBits Lxs i)
  encodeBinaryNatList [0] ++ tok4i ++ encodeBinaryNatList [0] ++ tok2x ++
    encodeBinaryNatList [1, 1, 0, 0, 1, 0, 0, 0, 1] ++
    tok4i ++ encodeBinaryNatList [3, 0] ++ tok2x ++
    encodeBinaryNatList [1, 0, 0, 0, 1, 0, 0, 0, 1]

private def subsetSumPosBits (L : List (Bool ⊕ Bool)) : List Bool :=
  let Lxs := L.filterMap sumLeftOpt
  let LT := L.filterMap sumRightOpt
  let n := binTokenCount Lxs
  packBits (encodeBinaryNat (n + 4)) ++ packBits (encodeBinaryNat (2 * n + 4)) ++
    e01PreBits ++ packBits LT ++ e23PostBits ++
    (List.range n).flatMap (gadgetEdgeBits L) ++
    v03Bits ++ (List.range n).flatMap (fun _ ↦ vGadgetBits)

private def subsetSumTokensBits (L : List (Bool ⊕ Bool)) : List Bool :=
  if subsetSumCond L then subsetSumPosBits L else encodeRatNetworkInput unitK2RatNetwork

private lemma subsetSumCond_eq (I : SubsetSumPairInstance) :
    subsetSumCond (encodeSubsetSumPair I) =
      decide (1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2) := by
  rcases I with ⟨xs, β⟩
  rw [encodeSubsetSumPair_apply]
  dsimp only [subsetSumCond]
  rw [filterMap_sumLeftOpt, filterMap_sumRightOpt, binTokenCount_encodeBinaryNatList]
  have h1 : (List.range xs.length).all
      (fun i ↦ cmpBits [true] (nthBinTokenBits (encodeBinaryNatList xs) i)) =
      decide (∀ a ∈ xs, 1 ≤ a) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    simp only [List.mem_range]
    constructor
    · intro hall a ha
      rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
      have hcmp := hall i hi
      rw [nthBinTokenBits_encodeBinaryNatList, cmpBits_eq_decide, evalBits_encodeBinaryNat,
        show evalBits [true] = 1 by decide, decide_eq_true_eq] at hcmp
      simpa [List.getD_eq_getElem?_getD, hi] using hcmp
    · intro hxs i hi
      rw [nthBinTokenBits_encodeBinaryNatList, cmpBits_eq_decide, evalBits_encodeBinaryNat,
        show evalBits [true] = 1 by decide, decide_eq_true_eq]
      exact hxs (xs.getD i 0) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
  have h2 : cmpBits [true] (encodeBinaryNat β) = decide (1 ≤ β) := by
    rw [cmpBits_eq_decide, evalBits_encodeBinaryNat, show evalBits [true] = 1 by decide]
  rw [h1, h2]
  by_cases ha : 1 ≤ xs.length <;> by_cases hb : ∀ a ∈ xs, 1 ≤ a <;> by_cases hc : 1 ≤ β <;>
    simp [ha, hb, hc]

private lemma subsetSumTokensBits_eq (I : SubsetSumPairInstance) :
    encodeRatNetworkInput (subsetSumToRatNetwork I) =
      subsetSumTokensBits (encodeSubsetSumPair I) := by
  rcases I with ⟨xs, β⟩
  dsimp only [subsetSumTokensBits]
  rw [subsetSumCond_eq]
  by_cases h : 1 ≤ xs.length ∧ (∀ a ∈ xs, 1 ≤ a) ∧ 1 ≤ β
  · have hc : decide (1 ≤ xs.length ∧ (∀ a ∈ xs, 1 ≤ a) ∧ 1 ≤ β) = true := decide_eq_true h
    rw [hc, ite_eq_left_iff.mpr (fun hf ↦ absurd rfl hf), subsetSumToRatNetwork_of_pos h,
      encodeRatNetworkInput_def, ratNetworkTokens_mkSubsetSumRatNetwork]
    dsimp only [subsetSumPosBits]
    rw [encodeSubsetSumPair_apply, filterMap_sumLeftOpt, filterMap_sumRightOpt,
      binTokenCount_encodeBinaryNatList]
    have hsplit :
        [xs.length + 4, 2 * xs.length + 4] ++
        [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1] ++
        [1, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
        [2, 0, 0, β, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
        [2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] =
        [xs.length + 4] ++ [2 * xs.length + 4] ++
        [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1,
         1, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0] ++
        [β] ++
        [1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] := rfl
    have hpre :
        encodeBinaryNatList ([xs.length + 4, 2 * xs.length + 4] ++
          [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1] ++
          [1, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
          [2, 0, 0, β, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
          [2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1]) =
        packBits (encodeBinaryNat (xs.length + 4)) ++
        packBits (encodeBinaryNat (2 * xs.length + 4)) ++
        e01PreBits ++ packBits (encodeBinaryNat β) ++ e23PostBits := by
      rw [hsplit, encodeBinaryNatList_append, encodeBinaryNatList_append,
        encodeBinaryNatList_append, encodeBinaryNatList_append,
        encodeBinaryNatList_singleton, encodeBinaryNatList_singleton,
        encodeBinaryNatList_singleton]
      simp only [e01PreBits, e23PostBits, List.append_assoc]
    have hE : encodeBinaryNatList ((List.range xs.length).flatMap fun i ↦
        [0, 4 + i, 0, 2 * xs.getD i 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] ++
        [4 + i, 3, 0, 2 * xs.getD i 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]) =
        (List.range xs.length).flatMap
          (gadgetEdgeBits ((encodeBinaryNatList xs).map Sum.inl ++
            (encodeBinaryNat β).map Sum.inr)) := by
      rw [encodeBinaryNatList_flatMap]
      refine List.flatMap_congr fun i hi ↦ ?_
      have hi' : i < xs.length := List.mem_range.mp hi
      have hpos_i : 1 ≤ xs.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact h.2.1 _ (List.getElem_mem hi')
      dsimp only [gadgetEdgeBits]
      rw [filterMap_sumLeftOpt, nthBinTokenBits_encodeBinaryNatList, ← packBits_two_mul hpos_i]
      have hchunk :
          [0, 4 + i, 0, 2 * xs.getD i 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] ++
          [4 + i, 3, 0, 2 * xs.getD i 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] =
          [0] ++ [4 + i] ++ [0] ++ [2 * xs.getD i 0] ++ [1, 1, 0, 0, 1, 0, 0, 0, 1] ++
          [4 + i] ++ [3, 0] ++ [2 * xs.getD i 0] ++ [1, 0, 0, 0, 1, 0, 0, 0, 1] := rfl
      rw [hchunk, encodeBinaryNatList_append, encodeBinaryNatList_append,
        encodeBinaryNatList_append, encodeBinaryNatList_append, encodeBinaryNatList_append,
        encodeBinaryNatList_append, encodeBinaryNatList_append, encodeBinaryNatList_append,
        encodeBinaryNatList_singleton, encodeBinaryNatList_singleton,
        encodeBinaryNatList_singleton (2 * xs.getD i 0)]
    have hV : encodeBinaryNatList
        ((List.range xs.length).flatMap fun _ ↦ [1, 0, 0, 1, 0, 0, 0, 1]) =
        (List.range xs.length).flatMap fun _ ↦ vGadgetBits := by
      rw [encodeBinaryNatList_flatMap]; rfl
    rw [encodeBinaryNatList_append, encodeBinaryNatList_append, encodeBinaryNatList_append,
      hpre, hE, hV]
    simp only [v03Bits, List.append_assoc]
  · have hc : decide (1 ≤ xs.length ∧ (∀ a ∈ xs, 1 ≤ a) ∧ 1 ≤ β) = false := decide_eq_false h
    rw [hc, ite_eq_right_iff.mpr (fun ht ↦ absurd ht Bool.false_ne_true),
      subsetSumToRatNetwork_of_not_pos h]

private lemma subsetSumTokensBits_poly :
    ComputableInPolyTime (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool)) id
      subsetSumTokensBits := by
  let eL : List (Bool ⊕ Bool) → List (Bool ⊕ Bool) := id
  let eid : List Bool → List Bool := id
  have hLxs : ComputableInPolyTime eL eid (fun L ↦ L.filterMap sumLeftOpt) :=
    computableInPolyTime_filterMap sumLeftOpt
  have hLT : ComputableInPolyTime eL eid (fun L ↦ L.filterMap sumRightOpt) :=
    computableInPolyTime_filterMap sumRightOpt
  have hn : ComputableInPolyTime eL unaryUnit (fun L ↦ binTokenCount (L.filterMap sumLeftOpt)) :=
    hLxs.comp computableInPolyTime_binTokenCount
  have hnth : ComputableInPolyTime (encodeProdList eL unaryUnit) eid
      (fun p : List (Bool ⊕ Bool) × ℕ ↦ nthBinTokenBits (p.1.filterMap sumLeftOpt) p.2) :=
    ((pfst.comp hLxs).prodMk psnd).comp computableInPolyTime_nthBinTokenBits
  have hcond : ComputableInPolyTime eL encodeBool subsetSumCond :=
    ((ple (pconst 1) hn).and
      (hn.forall_lt (((pconst (ea := encodeProdList eL unaryUnit) [true]).prodMk hnth).comp
        computableInPolyTime_cmpBits))).and
      (((pconst (ea := eL) [true]).prodMk hLT).comp computableInPolyTime_cmpBits)
  have hEdge : ComputableInPolyTime (encodeProdList eL unaryUnit) eid
      (fun p : List (Bool ⊕ Bool) × ℕ ↦ gadgetEdgeBits p.1 p.2) := by
    have h4i : ComputableInPolyTime (encodeProdList eL unaryUnit) eid
        (fun p : List (Bool ⊕ Bool) × ℕ ↦ packBits (encodeBinaryNat (4 + p.2))) :=
      ppack ((padd (pconst 4) psnd).comp computableInPolyTime_encodeBinaryNat_unary)
    have h2x : ComputableInPolyTime (encodeProdList eL unaryUnit) eid
        (fun p : List (Bool ⊕ Bool) × ℕ ↦
          [true, false] ++ packBits (nthBinTokenBits (p.1.filterMap sumLeftOpt) p.2)) :=
      papp (pconst [true, false]) (ppack hnth)
    exact (papp (papp (papp (papp (papp (papp (papp (papp
      (pconst (encodeBinaryNatList [0])) h4i) (pconst (encodeBinaryNatList [0]))) h2x)
      (pconst (encodeBinaryNatList [1, 1, 0, 0, 1, 0, 0, 0, 1]))) h4i)
      (pconst (encodeBinaryNatList [3, 0]))) h2x)
      (pconst (encodeBinaryNatList [1, 0, 0, 0, 1, 0, 0, 0, 1]))).of_eq fun p ↦ by
      simp only [gadgetEdgeBits, List.append_assoc]
  have hpos : ComputableInPolyTime eL eid subsetSumPosBits := by
    have hVtok := ppack ((padd hn (pconst 4)).comp computableInPolyTime_encodeBinaryNat_unary)
    have hEtok := ppack ((padd (pmul (pconst 2) hn) (pconst 4)).comp
      computableInPolyTime_encodeBinaryNat_unary)
    have hEdges := hn.build_flatMap_bool hEdge
    have hVerts := hn.build_flatMap_bool (pconst vGadgetBits)
    exact (papp (papp (papp (papp (papp (papp (papp hVtok hEtok)
      (pconst e01PreBits)) (ppack hLT)) (pconst e23PostBits)) hEdges)
      (pconst v03Bits)) hVerts).of_eq fun L ↦ by
      simp only [subsetSumPosBits, Function.comp_apply, List.append_assoc]
  exact ComputableInPolyTime.ite hcond hpos (pconst (encodeRatNetworkInput unitK2RatNetwork))

/-- `subsetSumToRatNetwork` is computable in polynomial time from `encodeSubsetSumPair` to
`encodeRatNetworkInput`. -/
theorem computableInPolyTime_subsetSumToRatNetwork :
    ComputableInPolyTime encodeSubsetSumPair encodeRatNetworkInput subsetSumToRatNetwork :=
  subsetSumTokensBits_poly.reencode subsetSumTokensBits_eq

end Papers.arxiv_2308_07396
