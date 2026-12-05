module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.BaseTreePolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of the Intermediate Problem (`arXiv:2304.02781`, Sections 3–4)

Completes the quasi-polynomial-time reduction from `GapOneInEKHS k (1 / 2)` (and hence `SAT`) to
the `{1, ⊥}` decision-tree maximization problem (`FixYes κ` vs. `FixNo κ`), proving
**Theorem `\ref{fix}`** (`theorem_fix`, `main.tex:118-125`).

## Main definitions

* `FixYes`, `FixNo`, `FixPromise`: yes-instances, no-instances, and promise problem for
  Theorem `\ref{fix}`.
* `fixReduction`: quasi-polynomial-time reduction `φ ↦ buildRepeatTree C (compressAndCap k φ)`.

## Main results

* `computableInO_fixReduction`: explicit quasi-polynomial time and workspace certificate for
  `fixReduction`.
* `theorem_fix`, `theorem_fix_set`, `theorem_fix_promise`: **Theorem `\ref{fix}`**
  (`main.tex:118-125`).
* `exists_nondegenerate_fixYes_and_fixNo`: unconditional non-vacuity witnesses for `FixYes κ` and
  `FixNo κ`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.BitString Cslib.Complexity Cslib.Logic.PL Cslib.Probability
open Turing.MultiTapeTM

/-! ### Part 1: Problem statement and overlap / promise properties (`main.tex:118-125`) -/

/-- Yes-instances of the intermediate problem (`main.tex:122`): decision trees `T` over `n`
variables admitting a `{1, ⊥}` partial input `y` with `evalProb T.tree y ≥ 1 - κ`. -/
@[expose] def FixYes (κ : ℝ) : Set FinDecisionTree :=
  {T | ∃ y : PartialAssignment (Fin T.numVars), IsOneBot y ∧ 1 - κ ≤ evalProb T.tree y}

/-- No-instances of the intermediate problem (`main.tex:123`): decision trees `T` over `n`
variables admitting no `{1, ⊥}` partial input `y` with `evalProb T.tree y ≥ κ`. -/
@[expose] def FixNo (κ : ℝ) : Set FinDecisionTree :=
  {T | ¬∃ y : PartialAssignment (Fin T.numVars), IsOneBot y ∧ κ ≤ evalProb T.tree y}

/-- Pointwise characterization of `FixNo κ`. -/
theorem mem_fixNo_iff {κ : ℝ} {T : FinDecisionTree} :
    T ∈ FixNo κ ↔
      ∀ y : PartialAssignment (Fin T.numVars), IsOneBot y → evalProb T.tree y < κ := by
  simp only [FixNo, Set.mem_ofPred_eq, not_exists, not_and, not_le]

/-- When `κ ≤ 1 / 2`, `FixYes κ` and `FixNo κ` are disjoint, forming a `PromiseProblem`. -/
@[expose] def FixPromise (κ : ℝ) (hκ : κ ≤ 1 / 2) : PromiseProblem FinDecisionTree where
  yes := FixYes κ
  no := FixNo κ
  disjoint := Set.disjoint_left.2 fun T ⟨y, hy1, hy⟩ hno =>
    hno ⟨y, hy1, by linarith⟩

/-- For `κ > 1 / 2`, the 1-variable tree `¬x₀` belongs to both `FixYes κ` and `FixNo κ`. -/
private theorem overlap_fixYes_fixNo_of_gt_half {κ : ℝ} (hκ : 1 / 2 < κ) :
    ∃ T : FinDecisionTree, T ∈ FixYes κ ∧ T ∈ FixNo κ := by
  let T : FinDecisionTree := ⟨1, .node 0 (.leaf true) (.leaf false)⟩
  refine ⟨T, ?_, ?_⟩
  · refine ⟨fun _ => none, fun _ => by simp, ?_⟩
    have h0 : (0 : Fin 1) ∉ queriesSet (.leaf true : DecisionTree (Fin 1) Bool) := by
      simp
    have h1 : (0 : Fin 1) ∉ queriesSet (.leaf false : DecisionTree (Fin 1) Bool) := by
      simp
    have hev := evalProb_node_of_not_mem h0 h1 (fun _ : Fin 1 => none)
    simp only [evalProb_leaf, ↓reduceIte, Bool.false_eq_true] at hev
    change 1 - κ ≤ evalProb (.node 0 (.leaf true) (.leaf false)) (fun _ => none)
    rw [hev]
    linarith
  · rw [mem_fixNo_iff]
    intro y hy
    have h0 : (0 : Fin 1) ∉ queriesSet (.leaf true : DecisionTree (Fin 1) Bool) := by
      simp
    have h1 : (0 : Fin 1) ∉ queriesSet (.leaf false : DecisionTree (Fin 1) Bool) := by
      simp
    have hev := evalProb_node_of_not_mem h0 h1 y
    change evalProb (.node 0 (.leaf true) (.leaf false)) y < κ
    rw [hev]
    cases hy0 : y 0 with
    | none =>
      simp only [evalProb_leaf, ↓reduceIte, Bool.false_eq_true]
      linarith
    | some b =>
      cases b
      · exact absurd hy0 (hy 0)
      · simp only [evalProb_leaf, Bool.false_eq_true, ↓reduceIte]
        linarith

/-! ### Part 2: Quasi-polynomial-time `fixReduction` -/

/-- The quasi-polynomial-time reduction from `OneInEKHS` to `FinDecisionTree` (`main.tex:187-212`):
applies variable compression and width-`k` capping, then builds the `K`-fold repeated tree `T`. -/
@[expose] def fixReduction (k C : ℕ) (φ : OneInEKHS) : FinDecisionTree :=
  buildRepeatTree C (compressAndCap k φ)

private theorem dtToPreorder_dtBind_shiftTree (t : DecisionTree ℕ Bool) (off : ℕ)
    (g : Bool → DecisionTree ℕ Bool) :
    dtToPreorder (dtBind (shiftTree off t) g) =
      (dtToPreorder t).flatMap fun tok =>
        if tok.1 then [(true, tok.2 + off)]
        else if tok.2 == 1 then dtToPreorder (g true)
        else dtToPreorder (g false) := by
  induction t with
  | leaf b => cases b <;> simp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp [List.flatMap_append, ih₀, ih₁]

private def repeatLayerStep (par : List (Bool × ℕ) × ℕ)
    (layer : List (List (Bool × ℕ))) (j : ℕ) : List (List (Bool × ℕ)) :=
  let tokL := par.1
  let B := par.2
  (List.range (j + 1)).map fun s =>
    let tFalse := layer.getD s []
    let tTrue := layer.getD (s + 1) []
    tokL.flatMap fun tok =>
      if tok.1 then [(true, tok.2 + j * B)]
      else if tok.2 == 1 then tTrue
      else tFalse

private def fixPar (k : ℕ) (φ : OneInEKHS) : List (Bool × ℕ) × ℕ :=
  (buildLPreorder k φ, numVarsOf (compressAndCap k φ) + 2 * paramL (compressAndCap k φ) + 2)

private def fixList (k C : ℕ) (φ : OneInEKHS) : List ℕ :=
  (List.range (C * paramL (compressAndCap k φ))).reverse

private def fixThresh (k C : ℕ) (φ : OneInEKHS) : ℕ :=
  let l := paramL (compressAndCap k φ)
  let K := C * l
  (7 * K) / 8 - K / (256 * (Nat.sqrt l + 1))

private def fixInit (k C : ℕ) (φ : OneInEKHS) : List (List (Bool × ℕ)) :=
  (List.range (C * paramL (compressAndCap k φ) + 1)).map fun s =>
    [(false, if fixThresh k C φ ≤ s then 1 else 0)]

private def fixFold (k C : ℕ) (φ : OneInEKHS) : List (List (Bool × ℕ)) :=
  (fixList k C φ).foldl (repeatLayerStep (fixPar k φ)) (fixInit k C φ)

private def buildRepeatPair (k C : ℕ) (φ : OneInEKHS) : ℕ × List (Bool × ℕ) :=
  (C * paramL (compressAndCap k φ) * (fixPar k φ).2, (fixFold k C φ).headD [])

private theorem queriesSet_repeatTreeAux_lt_all {B K thresh : ℕ} {t : DecisionTree ℕ Bool}
    (ht : ∀ v ∈ queriesSet t, v < B) :
    ∀ (rem : ℕ) (_ : rem ≤ K) (ones : ℕ),
      ∀ v ∈ queriesSet (repeatTreeAux t B K thresh rem ones), v < K * B := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hv; simp at hv
  | succ rem ih =>
    intro hrem ones v hv
    simp only [repeatTreeAux_succ] at hv
    have hsub := queriesSet_dtBind_subset _ _ hv
    simp only [Finset.mem_union] at hsub
    rcases hsub with (h1 | h2) | h3
    · obtain ⟨w, hw, rfl⟩ := mem_queriesSet_shiftTree.1 h1
      have hwB := ht w hw
      have hj : K - (rem + 1) < K := by omega
      nlinarith
    · exact ih (by omega) _ v h2
    · exact ih (by omega) _ v h3

private theorem foldl_fix_eq_repeatTreeAux (k C : ℕ) (φ : OneInEKHS) :
    ∀ {m : ℕ}, m ≤ C * paramL (compressAndCap k φ) →
    ((fixList k C φ).take m).foldl (repeatLayerStep (fixPar k φ)) (fixInit k C φ) =
      (List.range (C * paramL (compressAndCap k φ) - m + 1)).map fun s =>
        dtToPreorder (repeatTreeAux
          (buildLTreeAux (compressAndCap k φ) (numVarsOf (compressAndCap k φ))
            (paramL (compressAndCap k φ)) (2 * paramL (compressAndCap k φ) + 1) 0 false 0)
          (fixPar k φ).2 (C * paramL (compressAndCap k φ)) (fixThresh k C φ) m s) := by
  set K := C * paramL (compressAndCap k φ)
  set rawL := buildLTreeAux (compressAndCap k φ) (numVarsOf (compressAndCap k φ))
    (paramL (compressAndCap k φ)) (2 * paramL (compressAndCap k φ) + 1) 0 false 0
  have htokL : (fixPar k φ).1 = dtToPreorder rawL := buildLPreorder_eq k φ
  have hlist_eq : fixList k C φ = (List.range K).reverse := rfl
  have hinit_eq : fixInit k C φ =
      (List.range (K + 1)).map fun s => [(false, if fixThresh k C φ ≤ s then 1 else 0)] := rfl
  rw [hlist_eq, hinit_eq]
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ihm =>
    intro hm
    have hlt_rev : m < ((List.range K).reverse).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt_rev, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ihm (by omega)]
    set j := K - (m + 1)
    have hrev : ((List.range K).reverse)[m]'hlt_rev = j := by
      rw [List.getElem_reverse]; simp [j]; omega
    rw [hrev]
    unfold repeatLayerStep
    dsimp only
    rw [htokL]
    apply List.ext_getElem (by simp [j])
    intro s hs1 _
    simp only [List.length_map, List.length_range] at hs1
    simp only [List.getElem_map, List.getElem_range]
    have hs0 : s < K - m + 1 := by omega
    have hs1' : s + 1 < K - m + 1 := by omega
    have hmap_len : ((List.range (K - m + 1)).map fun s =>
        dtToPreorder (repeatTreeAux rawL (fixPar k φ).2 K (fixThresh k C φ) m s)).length =
        K - m + 1 := by simp
    rw [list_getD_eq _ _ (by rw [hmap_len]; exact hs1'),
      list_getD_eq _ _ (by rw [hmap_len]; exact hs0)]
    simp only [List.getElem_map, List.getElem_range]
    rw [repeatTreeAux_succ, dtToPreorder_dtBind_shiftTree]
    simp [j]

private theorem encFinDecisionTree_fixReduction_eq (k C : ℕ) (φ : OneInEKHS) :
    encFinDecisionTree (fixReduction k C φ) =
      encPair encUnary (encList encTok) (buildRepeatPair k C φ) := by
  rw [encFinDecisionTree_eq]
  congr 1
  set φ' := compressAndCap k φ
  set n := numVarsOf φ'
  set l := paramL φ'
  set B := n + 2 * l + 2
  set K := C * l
  set thresh := (7 * K) / 8 - K / (256 * (Nat.sqrt l + 1))
  set rawL := buildLTreeAux φ' n l (2 * l + 1) 0 false 0
  have hltL : ∀ v ∈ queriesSet rawL, v < B :=
    queriesSet_buildLTreeAux_lt_all φ' (2 * l + 1) le_rfl 0 false 0
  have hltR : ∀ v ∈ queriesSet (repeatTreeAux rawL B K thresh K 0), v < K * B :=
    queriesSet_repeatTreeAux_lt_all hltL K le_rfl 0
  have hmapQ : (fixReduction k C φ).tree.mapQueries Fin.val =
      repeatTreeAux rawL B K thresh K 0 :=
    mapQueries_toFinTree _ hltR
  have hfin := foldl_fix_eq_repeatTreeAux k C φ le_rfl
  have htake : (fixList k C φ).take K = fixList k C φ :=
    List.take_of_length_le (by simp [fixList, K, l, φ'])
  change ((fixList k C φ).take K).foldl (repeatLayerStep (fixPar k φ)) (fixInit k C φ) =
      (List.range (K - K + 1)).map fun s => dtToPreorder (repeatTreeAux rawL B K thresh K s)
      at hfin
  rw [htake, Nat.sub_self] at hfin
  unfold buildRepeatPair fixFold
  refine Prod.ext rfl ?_
  rw [hmapQ]
  have hhead := congrArg (fun x => x.headD []) hfin.symm
  simpa only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, List.headD_cons]
    using hhead

private theorem length_dtToPreorder_repeatTreeAux_le {B K thresh : ℕ} {t : DecisionTree ℕ Bool} :
    ∀ rem ones,
      (dtToPreorder (repeatTreeAux t B K thresh rem ones)).length ≤
        (max 1 (dtToPreorder t).length) ^ rem := by
  intro rem
  induction rem with
  | zero => intro _; simp
  | succ rem ih =>
    intro ones
    rw [repeatTreeAux_succ, dtToPreorder_dtBind_shiftTree, List.length_flatMap]
    have hle : ∀ tok ∈ dtToPreorder t,
        (if tok.1 then [(true, tok.2 + (K - (rem + 1)) * B)]
         else if tok.2 == 1 then dtToPreorder (repeatTreeAux t B K thresh rem (ones + 1))
         else dtToPreorder (repeatTreeAux t B K thresh rem ones)).length ≤
        (max 1 (dtToPreorder t).length) ^ rem := by
      intro tok _
      split_ifs
      · simp only [List.length_singleton]
        exact Nat.one_le_pow rem _ (by omega)
      · exact ih (ones + 1)
      · exact ih ones
    have hsum := List.sum_le_length_nsmul _ ((max 1 (dtToPreorder t).length) ^ rem)
      (fun x hx => by obtain ⟨tok, htok, rfl⟩ := List.mem_map.1 hx; exact hle tok htok)
    simp only [List.length_map, smul_eq_mul] at hsum
    refine hsum.trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (le_max_right 1 _)

private theorem isPolyTime_paramL_compressAndCap (k : ℕ) :
    ComputableInPolyTime (fun φ : OneInEKHS => paramL (compressAndCap k φ))
      encOneInEKHS encUnary := by
  have heq : (fun φ : OneInEKHS => paramL (compressAndCap k φ)) = paramL := by
    funext φ; exact paramL_congr_length (length_compressAndCap k φ)
  rw [heq]; exact isPolyTime_paramL

private theorem isPolyTime_fixPar (k : ℕ) :
    ComputableInPolyTime (fixPar k) encOneInEKHS (encPair (encList encTok) encUnary) := by
  have hl := isPolyTime_paramL_compressAndCap k
  have hn := isPolyTime_numVarsOf_compressAndCap k
  have hB : ComputableInPolyTime
      (fun φ : OneInEKHS =>
        numVarsOf (compressAndCap k φ) + 2 * paramL (compressAndCap k φ) + 2)
      encOneInEKHS encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hn
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.const (encOut := encUnary) 2) hl))
      (ComputableInPolyTime.const (encOut := encUnary) 2)
  exact (isPolyTime_buildLPreorder k).prod hB

private theorem isPolyTime_fixList (k C : ℕ) :
    ComputableInPolyTime (fixList k C) encOneInEKHS (encList encUnary) := by
  have hK := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const (encOut := encUnary) C) (isPolyTime_paramL_compressAndCap k)
  exact (ComputableInPolyTime.listReverse encUnary).comp'
    (ComputableInPolyTime.range.comp' hK)

private theorem isPolyTime_fixThresh (k C : ℕ) :
    ComputableInPolyTime (fixThresh k C) encOneInEKHS encUnary := by
  have hl := isPolyTime_paramL_compressAndCap k
  have hK := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const (encOut := encUnary) C) hl
  have h7K := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const (encOut := encUnary) 7) hK
  have hq1 := isPolyTime_unary_div.comp'
    (h7K.prod (ComputableInPolyTime.const (encOut := encUnary) 8))
  have hden := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const (encOut := encUnary) 256)
    (isPolyTime_unary_sqrt_succ.comp' hl)
  have hq2 := isPolyTime_unary_div.comp' (hK.prod hden)
  exact ComputableInPolyTime.unary_sub' hq1 hq2

private theorem isPolyTime_fixInit (k C : ℕ) :
    ComputableInPolyTime (fixInit k C) encOneInEKHS (encList (encList encTok)) := by
  have hK := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const (encOut := encUnary) C) (isPolyTime_paramL_compressAndCap k)
  have hK1 := ComputableInPolyTime.range.comp'
    (ComputableInPolyTime.unary_add' hK (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hbody : ComputableInPolyTime
      (fun p : ℕ × ℕ => ([(false, if p.1 ≤ p.2 then 1 else 0)] : List (Bool × ℕ)))
      (encPair encUnary encUnary) (encList encTok) := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    exact (hle.ite'
      (ComputableInPolyTime.const (encOut := encList encTok) [(false, 1)])
      (ComputableInPolyTime.const (encOut := encList encTok) [(false, 0)])).of_enc_eq fun p => by
      by_cases h : p.1 ≤ p.2 <;> simp [h]
  exact ComputableInPolyTime.mapWith hbody (isPolyTime_fixThresh k C) hK1

private theorem isPolyTime_repeatLayerStep :
    ComputableInPolyTime
      (fun p : ((List (Bool × ℕ) × ℕ) × List (List (Bool × ℕ))) × ℕ =>
        repeatLayerStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encList encTok) encUnary) (encList (encList encTok))) encUnary)
      (encList (encList encTok)) := by
  let encPar := encPair (encList encTok) encUnary
  let encLay := encList (encList encTok)
  let encOuter := encPair (encPair encPar encLay) encUnary
  have hj1 : ComputableInPolyTime
      (fun p : ((List (Bool × ℕ) × ℕ) × List (List (Bool × ℕ))) × ℕ => List.range (p.2 + 1))
      encOuter (encList encUnary) :=
    ComputableInPolyTime.range.comp'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.snd (encPair encPar encLay) encUnary)
        (ComputableInPolyTime.const (encOut := encUnary) 1))
  let encMid := encPair encOuter encUnary
  have hs_body : ComputableInPolyTime
      (fun q : (((List (Bool × ℕ) × ℕ) × List (List (Bool × ℕ))) × ℕ) × ℕ =>
        let tokL := q.1.1.1.1
        let B := q.1.1.1.2
        let layer := q.1.1.2
        let j := q.1.2
        let s := q.2
        let tFalse := layer.getD s []
        let tTrue := layer.getD (s + 1) []
        tokL.flatMap fun tok =>
          if tok.1 then [(true, tok.2 + j * B)]
          else if tok.2 == 1 then tTrue
          else tFalse)
      encMid (encList encTok) := by
    have hq1 := ComputableInPolyTime.fst encOuter encUnary
    have htokL := ((hq1.fst').fst').fst'
    have hB' := ((hq1.fst').fst').snd'
    have hlay := (hq1.fst').snd'
    have hj' := hq1.snd'
    have hs' := ComputableInPolyTime.snd encOuter encUnary
    have htFalse := ComputableInPolyTime.listGetDWithInput hlay hs' []
    have htTrue := ComputableInPolyTime.listGetDWithInput hlay
      (ComputableInPolyTime.unary_add' hs'
        (ComputableInPolyTime.const (encOut := encUnary) 1)) []
    have hjB_bin := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_mul' hj' hB')
    let encCap := encPair (encPair encNat (encList encTok)) (encList encTok)
    have hcap := (hjB_bin.prod htTrue).prod htFalse
    have htok_step : ComputableInPolyTime
        (fun r : ((ℕ × List (Bool × ℕ)) × List (Bool × ℕ)) × (Bool × ℕ) =>
          if r.2.1 then [(true, r.2.2 + r.1.1.1)]
          else if r.2.2 == 1 then r.1.1.2
          else r.1.2)
        (encPair encCap encTok) (encList encTok) := by
      have hrfst := ComputableInPolyTime.fst encCap encTok
      have hrsnd := ComputableInPolyTime.snd encCap encTok
      have hb1 := hrsnd.fst'
      have hv2 := hrsnd.snd'
      have hoff := (hrfst.fst').fst'
      have htT := (hrfst.fst').snd'
      have htF := hrfst.snd'
      have hsum := ComputableInPolyTime.binary_add' hv2 hoff
      have hnode : ComputableInPolyTime
          (fun r : ((ℕ × List (Bool × ℕ)) × List (Bool × ℕ)) × (Bool × ℕ) =>
            [(true, r.2.2 + r.1.1.1)])
          (encPair encCap encTok) (encList encTok) :=
        ((ComputableInPolyTime.const (encOut := encBool) true).prod hsum).cons'
          (ComputableInPolyTime.const (encOut := encList encTok) [])
      have heq1 := ComputableInPolyTime.beq hv2
        (ComputableInPolyTime.const (encOut := encNat) 1)
      exact hb1.ite' hnode (heq1.ite' htT htF)
    exact ComputableInPolyTime.flatMapWith htok_step hcap htokL
  exact ComputableInPolyTime.mapWith hs_body .id' hj1

private theorem length_foldl_fix_le (k C : ℕ) (φ : OneInEKHS) {i : ℕ}
    (hi : i ≤ (fixList k C φ).length) :
    (encList (encList encTok)
      (((fixList k C φ).take i).foldl (repeatLayerStep (fixPar k φ)) (fixInit k C φ))).length ≤
      2 ^ ((C + 2) * (k + 24) * (Nat.log 2 (encOneInEKHS φ).length + 1) ^ 2) := by
  simp only [fixList, List.length_reverse, List.length_range] at hi
  rw [foldl_fix_eq_repeatTreeAux k C φ hi]
  set φ' := compressAndCap k φ
  set n := numVarsOf φ'
  set l := paramL φ'
  set B := (fixPar k φ).2
  set K := C * l
  set thresh := fixThresh k C φ
  set rawL := buildLTreeAux φ' n l (2 * l + 1) 0 false 0
  set L := Nat.log 2 (encOneInEKHS φ).length + 1
  set E0 := (C + 2) * (k + 24)
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hNp : (encOneInEKHS φ).length + 1 ≤ 2 ^ L :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (encOneInEKHS φ).length
  have hl_le : l ≤ L := by
    have h1 : l ≤ Nat.log 2 φ'.length + 1 := paramL_le_log_add_one φ'
    rw [length_compressAndCap k φ] at h1
    have h3 : Nat.log 2 φ.length ≤ Nat.log 2 (encOneInEKHS φ).length :=
      Nat.log_mono_right (length_le_encOneInEKHS φ)
    dsimp [L]; omega
  have hK_le : K ≤ C * L := Nat.mul_le_mul_left C hl_le
  have hraw_len : max 1 (dtToPreorder rawL).length ≤ 2 ^ (2 * L + k + 4) := by
    have h1 : (dtToPreorder rawL).length + 1 ≤ 2 ^ (2 * l + 1) * (4 * 2 ^ k) :=
      length_dtToPreorder_buildLTreeAux_le φ'
        (fun c hc => clause_length_le_compressAndCap hc) n l (2 * l + 1) 0 false 0
    have h2 : 4 * 2 ^ k = 2 ^ (k + 2) := by rw [pow_add]; ring
    rw [h2, ← pow_add] at h1
    have h3 : 2 ^ (2 * l + 1 + (k + 2)) ≤ 2 ^ (2 * L + k + 4) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (dtToPreorder rawL).length ≤ 2 ^ (2 * L + k + 4) := by
      have := h1.trans h3; omega
    exact max_le (Nat.one_le_pow _ 2 (by norm_num)) h4
  have hts_len : ∀ s, (dtToPreorder (repeatTreeAux rawL B K thresh i s)).length ≤
      2 ^ ((2 * L + k + 4) * (C * L)) := fun s =>
    calc (dtToPreorder (repeatTreeAux rawL B K thresh i s)).length
        ≤ (max 1 (dtToPreorder rawL).length) ^ i :=
          length_dtToPreorder_repeatTreeAux_le i s
      _ ≤ (2 ^ (2 * L + k + 4)) ^ i := Nat.pow_le_pow_left hraw_len i
      _ ≤ (2 ^ (2 * L + k + 4)) ^ (C * L) :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by norm_num)) (hi.trans hK_le)
      _ = 2 ^ ((2 * L + k + 4) * (C * L)) := (pow_mul 2 _ _).symm
  have hB_le : B ≤ 6 * 2 ^ L := by
    have hn_le : n ≤ (encOneInEKHS φ).length + 1 :=
      (numVarsOf_compressAndCap_le k φ).trans
        (Nat.add_le_add_right (length_flatten_le_encOneInEKHS φ) 1)
    have hL2 : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
    have hB_eq : B = n + 2 * l + 2 := rfl
    omega
  have hKB_le : K * B + 1 ≤ 6 * (C + 1) * 2 ^ (2 * L) := by
    have hKL : K ≤ C * 2 ^ L :=
      hK_le.trans (Nat.mul_le_mul_left C (Nat.le_of_lt Nat.lt_two_pow_self))
    have hprod : K * B ≤ (C * 2 ^ L) * (6 * 2 ^ L) := Nat.mul_le_mul hKL hB_le
    have hpow2 : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    have h1 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ 2 (by norm_num)
    nlinarith
  have htok_bnd : ∀ s, ∀ tk ∈ dtToPreorder (repeatTreeAux rawL B K thresh i s),
      (encTok tk).length ≤ 2 ^ (C + 10 + 2 * L) := by
    intro s tk htk
    have hpre : ∀ (u : DecisionTree ℕ Bool) (tk' : Bool × ℕ),
        tk' ∈ dtToPreorder u → tk'.2 ≤ 1 ∨ tk'.2 ∈ queriesSet u := by
      intro u; induction u with
      | leaf b =>
        intro tk' h; simp only [dtToPreorder_leaf, List.mem_singleton] at h
        subst h; left; cases b <;> simp
      | node v u0 u1 i0 i1 =>
        intro tk' h; simp only [dtToPreorder_node, List.mem_cons, List.mem_append] at h
        rcases h with rfl | h0 | h1
        · right; simp
        · exact (i0 tk' h0).imp id fun hq => by simp [hq]
        · exact (i1 tk' h1).imp id fun hq => by simp [hq]
    have hltL : ∀ v ∈ queriesSet rawL, v < B :=
      queriesSet_buildLTreeAux_lt_all φ' (2 * l + 1) le_rfl 0 false 0
    have htk2 : tk.2 ≤ K * B + 1 := by
      rcases hpre _ tk htk with h1 | hq
      · omega
      · have := queriesSet_repeatTreeAux_lt_all hltL i hi s tk.2 hq
        omega
    have hbits : (encNat tk.2).length ≤ tk.2 := length_encNat_le_self tk.2
    have henc : (encTok tk).length ≤ tk.2 + 6 := length_encTok_le_of_encNat hbits
    have h6C : 6 * (C + 1) + 6 ≤ 2 ^ (C + 10) := by
      have hC2 : C + 2 ≤ 2 ^ (C + 2) := Nat.le_of_lt Nat.lt_two_pow_self
      have h8 : 2 ^ (C + 10) = 256 * 2 ^ (C + 2) := by
        rw [show C + 10 = 8 + (C + 2) by omega, pow_add]; norm_num
      omega
    calc (encTok tk).length
        ≤ K * B + 1 + 6 := by omega
      _ ≤ 6 * (C + 1) * 2 ^ (2 * L) + 6 * 2 ^ (2 * L) := by
          have : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ 2 (by norm_num)
          nlinarith
      _ = (6 * (C + 1) + 6) * 2 ^ (2 * L) := by ring
      _ ≤ 2 ^ (C + 10) * 2 ^ (2 * L) := Nat.mul_le_mul_right _ h6C
      _ = 2 ^ (C + 10 + 2 * L) := by rw [← pow_add]
  have hinner : ∀ ts ∈ (List.range (K - i + 1)).map
      (fun s => dtToPreorder (repeatTreeAux rawL B K thresh i s)),
      (encList encTok ts).length ≤
        2 ^ ((2 * L + k + 4) * (C * L) + (C + 12 + 2 * L)) := by
    intro ts hts
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hts
    have h1 := length_encList_le encTok _ (htok_bnd s)
    have h2 : 2 * 2 ^ (C + 10 + 2 * L) + 1 ≤ 2 ^ (C + 12 + 2 * L) := by
      have hp1 : 1 ≤ 2 ^ (C + 10 + 2 * L) := Nat.one_le_pow _ 2 (by norm_num)
      rw [show C + 12 + 2 * L = (C + 10 + 2 * L) + 1 + 1 by omega, pow_succ', pow_succ']
      omega
    calc (encList encTok (dtToPreorder (repeatTreeAux rawL B K thresh i s))).length
        ≤ 2 ^ ((2 * L + k + 4) * (C * L)) * (2 * 2 ^ (C + 10 + 2 * L) + 1) :=
          h1.trans (Nat.mul_le_mul_right _ (hts_len s))
      _ ≤ 2 ^ ((2 * L + k + 4) * (C * L)) * 2 ^ (C + 12 + 2 * L) :=
          Nat.mul_le_mul_left _ h2
      _ = 2 ^ ((2 * L + k + 4) * (C * L) + (C + 12 + 2 * L)) := by rw [← pow_add]
  have houter := length_encList_le (encList encTok) _ hinner
  simp only [List.length_map, List.length_range] at houter
  have hK1_pow : K - i + 1 ≤ 2 ^ (C + 2 + L) := by
    have h1 : K - i + 1 ≤ C * L + 1 := by omega
    have hC_p : C + 1 ≤ 2 ^ (C + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hL_p : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
    have hp : (C + 1) * L ≤ 2 ^ (C + 1) * 2 ^ L := Nat.mul_le_mul hC_p hL_p
    rw [← pow_add] at hp
    have h2 : 2 ^ (C + 2 + L) = 2 * 2 ^ (C + 1 + L) := by
      rw [show C + 2 + L = (C + 1 + L) + 1 by omega, pow_succ']
    nlinarith
  set M_in := (2 * L + k + 4) * (C * L) + (C + 12 + 2 * L)
  have h2M : 2 * 2 ^ M_in + 1 ≤ 2 ^ (M_in + 2) := by
    have hp1 : 1 ≤ 2 ^ M_in := Nat.one_le_pow _ 2 (by norm_num)
    rw [show M_in + 2 = (M_in + 1) + 1 by omega, pow_succ', pow_succ']
    omega
  have hexp_le : C + 2 + L + (M_in + 2) ≤ E0 * L ^ 2 := by
    have hL_sq : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    have h1L : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL1
    have hterm1 : (2 * L + k + 4) * (C * L) ≤ C * (k + 6) * L ^ 2 := by
      have hlin : 2 * L + k + 4 ≤ (k + 6) * L := by nlinarith
      calc (2 * L + k + 4) * (C * L) ≤ ((k + 6) * L) * (C * L) := Nat.mul_le_mul_right _ hlin
        _ = C * (k + 6) * L ^ 2 := by ring
    have hterm2 : 2 * C + 16 + 3 * L ≤ (2 * C + 19) * L ^ 2 := by
      calc 2 * C + 16 + 3 * L ≤ (2 * C + 16) * L ^ 2 + 3 * L ^ 2 :=
            Nat.add_le_add (Nat.le_mul_of_pos_right _ h1L) (Nat.mul_le_mul_left 3 hL_sq)
        _ = (2 * C + 19) * L ^ 2 := by ring
    have hcoef : C * (k + 6) + (2 * C + 19) ≤ E0 := by dsimp [E0]; nlinarith
    calc C + 2 + L + (M_in + 2)
        = (2 * L + k + 4) * (C * L) + (2 * C + 16 + 3 * L) := by dsimp [M_in]; ring
      _ ≤ C * (k + 6) * L ^ 2 + (2 * C + 19) * L ^ 2 := Nat.add_le_add hterm1 hterm2
      _ = (C * (k + 6) + (2 * C + 19)) * L ^ 2 := by ring
      _ ≤ E0 * L ^ 2 := Nat.mul_le_mul_right _ hcoef
  exact houter.trans ((Nat.mul_le_mul hK1_pow h2M).trans
    ((pow_add 2 _ _).symm.le.trans (Nat.pow_le_pow_right (by norm_num) hexp_le)))

private theorem mul_succ_le_two_pow_add {c e x : ℕ} (hx : x ≤ 2 ^ e) :
    c * (x + 1) ≤ 2 ^ (c + 1 + e) := by
  have hc : c * 2 ≤ 2 ^ (c + 1) := by
    have := Nat.le_of_lt (Nat.lt_two_pow_self (n := c))
    rw [pow_succ] at *; omega
  have hp1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ 2 (by norm_num)
  calc c * (x + 1) ≤ c * (2 * 2 ^ e) := Nat.mul_le_mul_left c (by omega)
    _ = (c * 2) * 2 ^ e := (Nat.mul_assoc c 2 _).symm
    _ ≤ 2 ^ (c + 1) * 2 ^ e := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (c + 1 + e) := (pow_add 2 _ _).symm

private theorem add_mul_le_mul {a b L : ℕ} (hL : 1 ≤ L) {K : ℕ} (hK : a + b ≤ K) :
    a + b * L ≤ K * L :=
  (Nat.add_le_add_right (Nat.le_mul_of_pos_right a hL) (b * L)).trans
    ((Nat.add_mul a b L).symm.le.trans (Nat.mul_le_mul_right L hK))

private theorem dh_A_bound (dh K : ℕ) : 2 + (dh + 1) * K ≤ (dh + 2) * (K + 4) := by
  nlinarith

/-- **Quasi-polynomial-time computability of `fixReduction k C`**: there exists an exponent
constant `A` such that `fixReduction k C` runs in time and charged workspace
`O(2 ^ (A * (log₂ |enc φ| + 1)²))`. -/
theorem computableInO_fixReduction (k C : ℕ) :
    ∃ A : ℕ, ComputableInO (fixReduction k C) encOneInEKHS encFinDecisionTree
      (fun φ => 2 ^ (A * (Nat.log 2 (encOneInEKHS φ).length + 1) ^ 2))
      (fun φ => 2 ^ (A * (Nat.log 2 (encOneInEKHS φ).length + 1) ^ 2)) := by
  let encPar := encPair (encList encTok) encUnary
  let encLay := encList (encList encTok)
  obtain ⟨dp, hpO⟩ := computableInO_of_polyTime (isPolyTime_fixPar k)
  obtain ⟨dl, hlO⟩ := computableInO_of_polyTime (isPolyTime_fixList k C)
  obtain ⟨di, hiO⟩ := computableInO_of_polyTime (isPolyTime_fixInit k C)
  obtain ⟨ds, hsO⟩ := computableInO_of_polyTime isPolyTime_repeatLayerStep
  obtain ⟨cp, hp_len⟩ := hpO.length_le
  obtain ⟨cl, hl_len⟩ := hlO.length_le
  let L_log (φ : OneInEKHS) : ℕ := Nat.log 2 (encOneInEKHS φ).length + 1
  let E0 : ℕ := (C + 2) * (k + 24)
  let B_state (φ : OneInEKHS) : ℕ := 2 ^ (E0 * (L_log φ) ^ 2)
  have hN_pow : ∀ φ : OneInEKHS, (encOneInEKHS φ).length + 1 ≤ 2 ^ L_log φ := fun φ =>
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (encOneInEKHS φ).length
  have hstate_bnd : ∀ φ : OneInEKHS, ∀ i ≤ (fixList k C φ).length,
      (encLay (((fixList k C φ).take i).foldl
        (repeatLayerStep (fixPar k φ)) (fixInit k C φ))).length ≤ B_state φ :=
    fun φ _ hi => length_foldl_fix_le k C φ hi
  let E1 : ℕ := ds * (E0 + dp + dl + cp + cl + 16)
  let RQ (φ : OneInEKHS) : ℕ := 2 ^ (E1 * (L_log φ) ^ 2)
  have hround_bnd : ∀ φ i (hi : i < (fixList k C φ).length),
      ((encPair (encPair encPar encLay) encUnary
        ((fixPar k φ,
          ((fixList k C φ).take i).foldl (repeatLayerStep (fixPar k φ)) (fixInit k C φ)),
         (fixList k C φ)[i])).length + 1) ^ ds ≤ RQ φ := by
    intro φ i hi
    set L := L_log φ
    set L2 := L ^ 2
    set st_i := ((fixList k C φ).take i).foldl (repeatLayerStep (fixPar k φ)) (fixInit k C φ)
    set el_i := (fixList k C φ)[i]
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL2 : 1 ≤ L2 := Nat.one_le_pow 2 L hL1
    have hLL2 : L ≤ L2 := Nat.le_self_pow (by norm_num) L
    have hNp : (encOneInEKHS φ).length + 1 ≤ 2 ^ L := hN_pow φ
    have hpoly_le : ∀ d : ℕ, ((encOneInEKHS φ).length + 1) ^ d ≤ 2 ^ (d * L2) := fun d => by
      calc ((encOneInEKHS φ).length + 1) ^ d ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left hNp d
        _ = 2 ^ (d * L) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (d * L2) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left d hLL2)
    let K_rnd : ℕ := E0 + dp + dl + cp + cl + 12
    have hpar_le : (encPar (fixPar k φ)).length ≤ 2 ^ (K_rnd * L2) :=
      ((hp_len φ).trans (mul_succ_le_two_pow_add (hpoly_le dp))).trans
        (Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by dsimp only [K_rnd]; omega)))
    have hj_le : (encUnary el_i).length ≤ 2 ^ (K_rnd * L2) :=
      ((SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        (fixList k C φ) el_i (List.getElem_mem hi)).trans
        ((hl_len φ).trans (mul_succ_le_two_pow_add (hpoly_le dl)))).trans
        (Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by dsimp only [K_rnd]; omega)))
    have hs_le : (encLay st_i).length ≤ 2 ^ (K_rnd * L2) :=
      (hstate_bnd φ i hi.le).trans
        (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right L2 (by dsimp only [K_rnd]; omega)))
    set E_sum := (E0 + dp + dl + cp + cl + 16) * L2
    have htot_len :
        (encPair (encPair encPar encLay) encUnary ((fixPar k φ, st_i), el_i)).length + 1 ≤
          2 ^ E_sum := by
      simp only [length_encPair]
      have h16 : 16 * 2 ^ (K_rnd * L2) ≤ 2 ^ E_sum := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num)
          (add_mul_le_mul hL2 (by dsimp only [K_rnd]; omega))
      have hp1 : 1 ≤ 2 ^ (K_rnd * L2) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    calc ((encPair (encPair encPar encLay) encUnary ((fixPar k φ, st_i), el_i)).length + 1) ^ ds
        ≤ (2 ^ E_sum) ^ ds := Nat.pow_le_pow_left htot_len ds
      _ = 2 ^ (E_sum * ds) := by rw [← pow_mul]
      _ = RQ φ := by
        change 2 ^ ((E0 + dp + dl + cp + cl + 16) * L2 * ds) =
          2 ^ (ds * (E0 + dp + dl + cp + cl + 16) * L2)
        congr 1; ring
  have hfoldO : ComputableInO (fixFold k C) encOneInEKHS encLay _ _ :=
    ComputableInO.foldlWith hpO hlO hiO hsO hround_bnd hround_bnd hstate_bnd
  have hhead_poly : ComputableInPolyTime (fun l : List (List (Bool × ℕ)) => l.headD [])
      encLay (encList encTok) :=
    ComputableInPolyTime.headD []
  obtain ⟨dh, hhO⟩ := computableInO_of_polyTime hhead_poly
  have hfinalTokO := hhO.comp hfoldO
  have hKB_poly : ComputableInPolyTime
      (fun φ : OneInEKHS => C * paramL (compressAndCap k φ) * (fixPar k φ).2)
      encOneInEKHS encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encOut := encUnary) C) (isPolyTime_paramL_compressAndCap k))
      (isPolyTime_fixPar k).snd'
  obtain ⟨dkb, hkbO⟩ := computableInO_of_polyTime hKB_poly
  have hpairO := hkbO.prod hfinalTokO
  obtain ⟨cf, hf_len⟩ := hfoldO.length_le
  let K_in : ℕ := E1 + E0 + cp + dp + cl + dl + 2
  let K_sub : ℕ := K_in + cl + dl + di + dkb + 16
  let K_sum : ℕ := K_sub + cf + 8
  let A : ℕ := (dh + 2) * (K_sum + 4)
  have henc_eq : ∀ φ : OneInEKHS,
      encFinDecisionTree (fixReduction k C φ) =
        encPair encUnary (encList encTok)
          (C * paramL (compressAndCap k φ) * (fixPar k φ).2,
           ((fun l : List (List (Bool × ℕ)) => l.headD []) ∘ fixFold k C) φ) := fun φ => by
    rw [encFinDecisionTree_fixReduction_eq k C φ]
    rfl
  have hboth : ∀ φ : OneInEKHS,
      let L2 := (L_log φ) ^ 2
      ((encOneInEKHS φ).length + 1) ^ dkb ≤ 2 ^ (K_sum * L2) ∧
      ((encOneInEKHS φ).length + 1) ^ dp + ((encOneInEKHS φ).length + 1) ^ dl +
        ((encOneInEKHS φ).length + 1) ^ di + RQ φ + B_state φ +
        ((encPair (encList encTok) encUnary) (fixPar k φ)).length +
        (encList encUnary (fixList k C φ)).length + 1 ≤ 2 ^ (4 + K_sub * L2) ∧
      ((encLay (fixFold k C φ)).length + 1) ^ dh ≤ 2 ^ (dh * (K_sum * L2)) ∧
      ((encOneInEKHS φ).length + 1) ^ dp + ((encOneInEKHS φ).length + 1) ^ dl +
        ((encOneInEKHS φ).length + 1) ^ di +
        ((fixList k C φ).length + 1) *
          (RQ φ + B_state φ + ((encPair (encList encTok) encUnary) (fixPar k φ)).length +
            (encList encUnary (fixList k C φ)).length) ≤
        2 ^ (K_sum * L2) ∧
      4 * 2 ^ ((dh + 1) * (K_sum * L2)) ≤ 2 ^ (A * L2) := by
    intro φ
    set L := L_log φ
    set L2 := L ^ 2
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL2 : 1 ≤ L2 := Nat.one_le_pow 2 L hL1
    have hLL2 : L ≤ L2 := Nat.le_self_pow (by norm_num) L
    have hNp : (encOneInEKHS φ).length + 1 ≤ 2 ^ L := hN_pow φ
    have hpoly_le : ∀ d : ℕ, ((encOneInEKHS φ).length + 1) ^ d ≤ 2 ^ (d * L2) := fun d => by
      calc ((encOneInEKHS φ).length + 1) ^ d ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left hNp d
        _ = 2 ^ (d * L) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (d * L2) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left d hLL2)
    have hpar_pow : ((encPair (encList encTok) encUnary) (fixPar k φ)).length ≤
        2 ^ (cp + 1 + dp * L2) :=
      (hp_len φ).trans (mul_succ_le_two_pow_add (hpoly_le dp))
    have hlist_pow : (encList encUnary (fixList k C φ)).length ≤ 2 ^ (cl + 1 + dl * L2) :=
      (hl_len φ).trans (mul_succ_le_two_pow_add (hpoly_le dl))
    have hK_pow : (fixList k C φ).length + 1 ≤ 2 ^ (cl + 2 + dl * L2) := by
      have h1 := (SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary)
        (fixList k C φ)).trans hlist_pow
      have hp1 : 1 ≤ 2 ^ (cl + 1 + dl * L2) := Nat.one_le_pow _ 2 (by norm_num)
      have heq : 2 ^ (cl + 2 + dl * L2) = 2 * 2 ^ (cl + 1 + dl * L2) := by
        rw [show cl + 2 + dl * L2 = (cl + 1 + dl * L2) + 1 by omega, pow_succ']
      omega
    have hkb_le : ((encOneInEKHS φ).length + 1) ^ dkb ≤ 2 ^ (K_sum * L2) :=
      (hpoly_le dkb).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_right L2 (by omega)))
    have hfold_S_le : ((encOneInEKHS φ).length + 1) ^ dp + ((encOneInEKHS φ).length + 1) ^ dl +
        ((encOneInEKHS φ).length + 1) ^ di + RQ φ + B_state φ +
        ((encPair (encList encTok) encUnary) (fixPar k φ)).length +
        (encList encUnary (fixList k C φ)).length + 1 ≤ 2 ^ (4 + K_sub * L2) := by
      have b1 : ((encOneInEKHS φ).length + 1) ^ dp ≤ 2 ^ (K_sub * L2) :=
        (hpoly_le dp).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right L2 (by omega)))
      have b2 : ((encOneInEKHS φ).length + 1) ^ dl ≤ 2 ^ (K_sub * L2) :=
        (hpoly_le dl).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right L2 (by omega)))
      have b3 : ((encOneInEKHS φ).length + 1) ^ di ≤ 2 ^ (K_sub * L2) :=
        (hpoly_le di).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right L2 (by omega)))
      have b4 : RQ φ ≤ 2 ^ (K_sub * L2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 (by omega))
      have b5 : B_state φ ≤ 2 ^ (K_sub * L2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 (by omega))
      have b6 : ((encPair (encList encTok) encUnary) (fixPar k φ)).length ≤ 2 ^ (K_sub * L2) :=
        hpar_pow.trans (Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega)))
      have b7 : (encList encUnary (fixList k C φ)).length ≤ 2 ^ (K_sub * L2) :=
        hlist_pow.trans (Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega)))
      have h16 : 2 ^ (4 + K_sub * L2) = 16 * 2 ^ (K_sub * L2) := by rw [pow_add]; norm_num
      have hp1 : 1 ≤ 2 ^ (K_sub * L2) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    have hhead_in : ((encLay (fixFold k C φ)).length + 1) ^ dh ≤ 2 ^ (dh * (K_sum * L2)) := by
      have h1 := hf_len φ
      have hcf : cf ≤ 2 ^ cf := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : (encLay (fixFold k C φ)).length + 1 ≤ 2 ^ (K_sum * L2) := by
        have hmul := Nat.mul_le_mul hcf hfold_S_le
        rw [← pow_add] at hmul
        have h2pow : 2 * 2 ^ (cf + (4 + K_sub * L2)) ≤ 2 ^ (K_sum * L2) := by
          rw [← pow_succ', show (cf + (4 + K_sub * L2)) + 1 = (cf + 5) + K_sub * L2 by omega]
          exact Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega))
        have hp1 : 1 ≤ 2 ^ (cf + (4 + K_sub * L2)) := Nat.one_le_pow _ 2 (by norm_num)
        omega
      exact (Nat.pow_le_pow_left h2 dh).trans_eq (by rw [← pow_mul, mul_comm])
    have hfold_T_le : ((encOneInEKHS φ).length + 1) ^ dp + ((encOneInEKHS φ).length + 1) ^ dl +
        ((encOneInEKHS φ).length + 1) ^ di +
        ((fixList k C φ).length + 1) *
          (RQ φ + B_state φ + ((encPair (encList encTok) encUnary) (fixPar k φ)).length +
            (encList encUnary (fixList k C φ)).length) ≤
        2 ^ (K_sum * L2) := by
      have hinner_sum : RQ φ + B_state φ +
          ((encPair (encList encTok) encUnary) (fixPar k φ)).length +
          (encList encUnary (fixList k C φ)).length ≤ 4 * 2 ^ (K_in * L2) := by
        have s1 : RQ φ ≤ 2 ^ (K_in * L2) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 (by omega))
        have s2 : B_state φ ≤ 2 ^ (K_in * L2) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 (by omega))
        have s3 : ((encPair (encList encTok) encUnary) (fixPar k φ)).length ≤ 2 ^ (K_in * L2) :=
          hpar_pow.trans (Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega)))
        have s4 : (encList encUnary (fixList k C φ)).length ≤ 2 ^ (K_in * L2) :=
          hlist_pow.trans (Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega)))
        omega
      have hK_le' : 2 ^ (cl + 2 + dl * L2) ≤ 2 ^ ((cl + 2 + dl) * L2) :=
        Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 le_rfl)
      have hprod_le : ((fixList k C φ).length + 1) *
          (RQ φ + B_state φ + ((encPair (encList encTok) encUnary) (fixPar k φ)).length +
            (encList encUnary (fixList k C φ)).length) ≤
          4 * 2 ^ (K_sub * L2) := by
        calc _ ≤ 2 ^ ((cl + 2 + dl) * L2) * (4 * 2 ^ (K_in * L2)) :=
              Nat.mul_le_mul (hK_pow.trans hK_le') hinner_sum
          _ = 4 * 2 ^ (((cl + 2 + dl) + K_in) * L2) := by
              rw [← mul_left_comm, ← pow_add, ← add_mul]
          _ ≤ 4 * 2 ^ (K_sub * L2) := Nat.mul_le_mul_left 4
              (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 (by omega)))
      have b1 : ((encOneInEKHS φ).length + 1) ^ dp ≤ 2 ^ (K_sub * L2) :=
        (hpoly_le dp).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right L2 (by omega)))
      have b2 : ((encOneInEKHS φ).length + 1) ^ dl ≤ 2 ^ (K_sub * L2) :=
        (hpoly_le dl).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right L2 (by omega)))
      have b3 : ((encOneInEKHS φ).length + 1) ^ di ≤ 2 ^ (K_sub * L2) :=
        (hpoly_le di).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right L2 (by omega)))
      have h8 : 8 * 2 ^ (K_sub * L2) ≤ 2 ^ (K_sum * L2) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega))
      omega
    have htot_A : 4 * 2 ^ ((dh + 1) * (K_sum * L2)) ≤ 2 ^ (A * L2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← Nat.mul_assoc]
      exact Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (dh_A_bound dh K_sum))
    exact ⟨hkb_le, hfold_S_le, hhead_in, hfold_T_le, htot_A⟩
  refine ⟨A, (hpairO.of_enc_eq henc_eq).mono_le (fun φ => ?_) (fun φ => ?_)⟩
  · obtain ⟨hkb_le, _, hhead_in, hfold_T_le, htot_A⟩ := hboth φ
    set E_mid := K_sum * (L_log φ) ^ 2
    have hdh1 : 2 ^ E_mid ≤ 2 ^ ((dh + 1) * E_mid) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos dh))
    have hdh2 : 2 ^ (dh * E_mid) ≤ 2 ^ ((dh + 1) * E_mid) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right E_mid (Nat.le_succ dh))
    have := hkb_le.trans hdh1
    have := hfold_T_le.trans hdh1
    have := hhead_in.trans hdh2
    change _ ≤ 2 ^ (A * (L_log φ) ^ 2)
    omega
  · obtain ⟨hkb_le, hfold_S_le, hhead_in, _, htot_A⟩ := hboth φ
    set L2 := (L_log φ) ^ 2
    set E_mid := K_sum * L2
    have hL2 : 1 ≤ L2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hfs : 2 ^ (4 + K_sub * L2) ≤ 2 ^ E_mid :=
      Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega))
    have hdh1 : 2 ^ E_mid ≤ 2 ^ ((dh + 1) * E_mid) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos dh))
    have hdh2 : 2 ^ (dh * E_mid) ≤ 2 ^ ((dh + 1) * E_mid) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right E_mid (Nat.le_succ dh))
    have := hfold_S_le.trans (hfs.trans hdh1)
    have := hkb_le.trans hdh1
    have := hhead_in.trans hdh2
    change _ ≤ 2 ^ (A * L2)
    omega

/-! ### Part 3: Proof of Theorem `\ref{fix}` (`main.tex:118-125`) -/

/-- **Theorem `\ref{fix}` (`main.tex:118-125`)**:
Unless `SAT` can be solved in quasi-polynomial time (`SAT ∈ QuasiP encCNF`), for every `κ > 0`
there exists no polynomial-time algorithm distinguishing decision trees `T` admitting a `{1, ⊥}`
partial input `y` with `T(y) ≥ 1 - κ` (`FixYes κ`) from decision trees admitting no `{1, ⊥}`
partial input `y` with `T(y) ≥ κ` (`FixNo κ`). -/
theorem theorem_fix (hSAT : SAT ∉ QuasiP encCNF) {κ : ℝ} (hκ : 0 < κ) :
    ¬∃ alg : FinDecisionTree → Bool,
      ComputableInPolyTime alg encFinDecisionTree encBool ∧
      (∀ T ∈ FixYes κ, alg T = true) ∧
      (∀ T ∈ FixNo κ, alg T = false) := by
  by_cases hκ_half : κ ≤ 1 / 2
  · rintro ⟨alg, halg, hyes_alg, hno_alg⟩
    let B : Set FinDecisionTree := {T | alg T = true}
    have hB_P : B ∈ P encFinDecisionTree := mem_P.2 ⟨alg, halg, fun _ => Iff.rfl⟩
    obtain ⟨dB, hB_dtime⟩ := mem_P_iff_exists_mem_DTIME.1 hB_P
    obtain ⟨k, hk2, hnp⟩ := exists_one_in_ekhs_half_npHard
    obtain ⟨f₀, hf₀_poly, hf₀_yes, hf₀_no⟩ := hnp encCNF SAT SAT.mem_NP
    let f : CNF ℕ → OneInEKHS := fun ψ =>
      if (f₀ ψ).isEmpty then [List.range k] else f₀ ψ
    have hf_poly : ComputableInPolyTime f encCNF encOneInEKHS :=
      ((ComputableInPolyTime.listIsEmpty' (encList encNat)).comp' hf₀_poly).ite'
        (.const [List.range k]) hf₀_poly
    let C : ℕ := max 2048 (Nat.ceil (524288 * Real.log (2 / κ)) + 1)
    have hC1 : 2048 ≤ C := le_max_left _ _
    have hC2 : (524288 * Real.log (2 / κ) : ℝ) < (C : ℝ) := by
      have h1 : 524288 * Real.log (2 / κ) ≤ (Nat.ceil (524288 * Real.log (2 / κ)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (524288 * Real.log (2 / κ)) + 1 : ℕ) ≤ C := le_max_right _ _
      have h2R : ((Nat.ceil (524288 * Real.log (2 / κ)) : ℝ) + 1) ≤ (C : ℝ) := by
        exact_mod_cast h2
      linarith
    obtain ⟨df, hfO⟩ := computableInO_of_polyTime hf_poly
    obtain ⟨cf, hf_len⟩ := hfO.length_le
    obtain ⟨A, hfixO⟩ := computableInO_fixReduction k C
    obtain ⟨c_fix, hfix_len⟩ := hfixO.length_le
    let fullRed : CNF ℕ → FinDecisionTree := fixReduction k C ∘ f
    have hfullO := hfixO.comp hfO
    have hlog_f : ∀ ψ : CNF ℕ,
        Nat.log 2 (encOneInEKHS (f ψ)).length + 1 ≤
          (cf + df + 4) * (Nat.log 2 (encCNF ψ).length + 1) := by
      intro ψ
      set L := Nat.log 2 (encCNF ψ).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hN : (encCNF ψ).length + 1 ≤ 2 ^ L :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (encCNF ψ).length
      have h2 : (encOneInEKHS (f ψ)).length < 2 ^ ((cf + 2 + df) * L) := by
        have hp : ((encCNF ψ).length + 1) ^ df ≤ 2 ^ (df * L) :=
          (Nat.pow_le_pow_left hN df).trans_eq (by rw [← pow_mul, mul_comm])
        have hle := (hf_len ψ).trans (mul_succ_le_two_pow_add hp)
        refine lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) ?_)
        exact lt_of_lt_of_le (by omega : cf + 1 + df * L < cf + 2 + df * L)
          (add_mul_le_mul hL1 le_rfl)
      have hlog_lt : Nat.log 2 (encOneInEKHS (f ψ)).length < (cf + 2 + df) * L := by
        rcases Nat.eq_zero_or_pos (encOneInEKHS (f ψ)).length with hz | hpos
        · rw [hz]; simp only [Nat.log_zero_right]; exact Nat.mul_pos (by omega) hL1
        · exact (Nat.log_lt_iff_lt_pow (by norm_num) hpos.ne').2 h2
      exact (Nat.succ_le_of_lt hlog_lt).trans (Nat.mul_le_mul_right L (by omega))
    let S_inner : ℕ := A * (cf + df + 4) ^ 2
    let E_inner : ℕ := S_inner + c_fix + df + 8
    let E_tot : ℕ := (dB + 2) * E_inner
    let c_exp : ℕ := 4 * E_tot + 2
    let C_const : ℕ := 2 ^ (4 * E_tot)
    have htime_tot : ∀ ψ : CNF ℕ,
        (((encCNF ψ).length + 1) ^ df +
          2 ^ (A * (Nat.log 2 (encOneInEKHS (f ψ)).length + 1) ^ 2)) +
          (encFinDecisionTree (fullRed ψ)).length ^ dB ≤
        C_const * 2 ^ (Nat.log 2 (encCNF ψ).length ^ c_exp) + C_const := by
      intro ψ
      set n := (encCNF ψ).length
      set L := Nat.log 2 n + 1
      set L2 := L ^ 2
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : 1 ≤ L2 := Nat.one_le_pow 2 L hL1
      have hLL2 : L ≤ L2 := Nat.le_self_pow (by norm_num) L
      have hN : n + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hdf_p : (n + 1) ^ df ≤ 2 ^ (df * L2) := by
        calc (n + 1) ^ df ≤ (2 ^ L) ^ df := Nat.pow_le_pow_left hN df
          _ = 2 ^ (df * L) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (df * L2) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left df hLL2)
      have hA_p : 2 ^ (A * (Nat.log 2 (encOneInEKHS (f ψ)).length + 1) ^ 2) ≤
          2 ^ (S_inner * L2) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 := hlog_f ψ
        have hsq : (Nat.log 2 (encOneInEKHS (f ψ)).length + 1) ^ 2 ≤
            ((cf + df + 4) * L) ^ 2 := Nat.pow_le_pow_left h1 2
        calc A * (Nat.log 2 (encOneInEKHS (f ψ)).length + 1) ^ 2
            ≤ A * (((cf + df + 4) * L) ^ 2) := Nat.mul_le_mul_left A hsq
          _ = S_inner * L2 := by dsimp [S_inner, L2]; ring
      have hout_p : (encFinDecisionTree (fullRed ψ)).length ^ dB ≤
          2 ^ (dB * (c_fix + 2 + S_inner) * L2) := by
        have h2 : (encFinDecisionTree (fullRed ψ)).length ≤
            2 ^ ((c_fix + 2 + S_inner) * L2) :=
          ((hfix_len (f ψ)).trans (mul_succ_le_two_pow_add hA_p)).trans
            (Nat.pow_le_pow_right (by norm_num) (add_mul_le_mul hL2 (by omega)))
        calc (encFinDecisionTree (fullRed ψ)).length ^ dB
            ≤ (2 ^ ((c_fix + 2 + S_inner) * L2)) ^ dB := Nat.pow_le_pow_left h2 dB
          _ = 2 ^ (dB * (c_fix + 2 + S_inner) * L2) := by rw [← pow_mul]; ring_nf
      have hsum_E : (n + 1) ^ df +
          2 ^ (A * (Nat.log 2 (encOneInEKHS (f ψ)).length + 1) ^ 2) +
          (encFinDecisionTree (fullRed ψ)).length ^ dB ≤ 2 ^ (E_tot * L2) := by
        set M_sub := (dB + 1) * E_inner * L2
        have b1 : 2 ^ (df * L2) ≤ 2 ^ M_sub := by
          refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 ?_)
          exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos dB))
        have b2 : 2 ^ (S_inner * L2) ≤ 2 ^ M_sub := by
          refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 ?_)
          exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos dB))
        have b3 : 2 ^ (dB * (c_fix + 2 + S_inner) * L2) ≤ 2 ^ M_sub := by
          refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L2 ?_)
          exact Nat.mul_le_mul (Nat.le_succ dB) (by omega)
        have h4 : 4 * 2 ^ M_sub ≤ 2 ^ (E_tot * L2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hE2 : 2 ≤ E_inner * L2 :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hL2)
          have heq : E_tot * L2 = E_inner * L2 + M_sub := by dsimp [E_tot, M_sub]; ring
          omega
        have := hdf_p.trans b1
        have := hA_p.trans b2
        have := hout_p.trans b3
        omega
      by_cases hn4 : n < 4
      · have hlog_le : Nat.log 2 n ≤ 1 := by
          have hlt4 : n < 2 ^ 2 := by omega
          rcases Nat.eq_zero_or_pos n with hn0 | hpos
          · rw [hn0]; simp
          · have := (Nat.log_lt_iff_lt_pow (by norm_num) hpos.ne').2 hlt4
            omega
        have hL_le2 : L ≤ 2 := by dsimp [L]; omega
        have hL2_le4 : L2 ≤ 4 := Nat.pow_le_pow_left hL_le2 2
        have hpow_le : 2 ^ (E_tot * L2) ≤ C_const :=
          Nat.pow_le_pow_right (by norm_num)
            ((Nat.mul_le_mul_left E_tot hL2_le4).trans_eq (Nat.mul_comm _ _))
        exact hsum_E.trans (hpow_le.trans (Nat.le_add_left C_const _))
      · have hlog2 : 2 ≤ Nat.log 2 n := by
          have h4 : 4 ≤ n := by omega
          have hlog4 : Nat.log 2 4 = 2 := by decide
          rw [← hlog4]
          exact Nat.log_mono_right h4
        set g := Nat.log 2 n
        have hL_le : L ≤ 2 * g := by dsimp [L]; omega
        have hEL : E_tot * L2 ≤ 4 * E_tot * g ^ 2 := by
          have hsq : L2 ≤ (2 * g) ^ 2 := Nat.pow_le_pow_left hL_le 2
          calc E_tot * L2 ≤ E_tot * ((2 * g) ^ 2) := Nat.mul_le_mul_left E_tot hsq
            _ = 4 * E_tot * g ^ 2 := by ring
        have h4E : 4 * E_tot ≤ g ^ (4 * E_tot) := by
          have h1 : 4 * E_tot ≤ 2 ^ (4 * E_tot) := Nat.le_of_lt Nat.lt_two_pow_self
          have h2 : 2 ^ (4 * E_tot) ≤ g ^ (4 * E_tot) := Nat.pow_le_pow_left hlog2 _
          exact h1.trans h2
        have hg_exp : 4 * E_tot * g ^ 2 ≤ g ^ c_exp := by
          calc 4 * E_tot * g ^ 2 ≤ g ^ (4 * E_tot) * g ^ 2 := Nat.mul_le_mul_right _ h4E
            _ = g ^ (4 * E_tot + 2) := by rw [← pow_add]
            _ = g ^ c_exp := rfl
        have hpow_le : 2 ^ (E_tot * L2) ≤ 2 ^ (g ^ c_exp) :=
          Nat.pow_le_pow_right (by norm_num) (hEL.trans hg_exp)
        have hC_pos : 1 ≤ C_const := Nat.one_le_pow _ 2 (by norm_num)
        have hmul_C : 2 ^ (g ^ c_exp) ≤ C_const * 2 ^ (g ^ c_exp) :=
          Nat.le_mul_of_pos_left _ hC_pos
        exact hsum_E.trans ((hpow_le.trans hmul_C).trans (Nat.le_add_right _ C_const))
    have hpre_dtime : fullRed ⁻¹' B ∈ DTIME encCNF (fun n => 2 ^ (Nat.log 2 n ^ c_exp)) :=
      preimage_mem_DTIME (C := C_const) hB_dtime hfullO htime_tot
    have hpre_eq : fullRed ⁻¹' B = SAT := by
      ext ψ
      simp only [Set.mem_preimage, B, Set.mem_ofPred_eq]
      constructor
      · intro htrue
        by_contra hnot
        have hno_f0 : f₀ ψ ∈ (GapOneInEKHS k (1 / 2)).no := hf₀_no hnot
        have hne0 : f₀ ψ ≠ [] := ne_nil_of_mem_no_GapOneInEKHS (by norm_num) hno_f0
        have hf_eq : f ψ = f₀ ψ := by
          dsimp only [f]
          exact ite_eq_right (by simp [hne0])
        have hk_f0 : IsExactKHS k (f₀ ψ) := hno_f0.2
        have hsnd_f0 : ∀ α : ℕ → Bool, satFracOneIn (f₀ ψ) α ≤ 1 / 2 :=
          satFracOneIn_le_of_mem_no_GapOneInEKHS (by norm_num) hno_f0
        have hno_tree : fullRed ψ ∈ FixNo κ := by
          dsimp only [fullRed, Function.comp_apply, fixReduction]
          rw [hf_eq, mem_fixNo_iff]
          intro Y hY1
          exact evalProb_buildRepeatTree_soundness hκ hC1 hC2
            (compressAndCap_ne_nil_iff.2 hne0)
            (isExactKHS_compressAndCap hk_f0)
            (satFracOneIn_compressAndCap_le hk_f0 hsnd_f0)
            Y hY1
        have hfalse := hno_alg (fullRed ψ) hno_tree
        rw [htrue] at hfalse
        cases hfalse
      · intro hsat_ψ
        have hyes_f0 : f₀ ψ ∈ (GapOneInEKHS k (1 / 2)).yes := hf₀_yes hsat_ψ
        obtain ⟨hk_f0, hsat_f0⟩ := satisfiableOneIn_of_mem_yes_GapOneInEKHS hyes_f0
        have hf_prop : f ψ ≠ [] ∧ IsExactKHS k (f ψ) ∧ SatisfiableOneIn (f ψ) := by
          by_cases hemp : (f₀ ψ).isEmpty = true
          · simp only [f, hemp, ↓reduceIte]
            refine ⟨by simp, ?_, ?_⟩
            · intro c hc
              simp only [List.mem_singleton] at hc; subst hc
              exact ⟨List.length_range, List.nodup_range⟩
            · refine ⟨fun v => decide (v = 0), fun c hc => ?_⟩
              simp only [List.mem_singleton] at hc; subst hc
              have hsplit : List.range k = 0 :: (List.range (k - 1)).map Nat.succ := by
                rcases k with _ | k'
                · omega
                · simpa using @List.range_succ_eq_map k'
              have hzero : ((List.range (k - 1)).map Nat.succ).countP
                  (fun v => decide (v = 0)) = 0 :=
                List.countP_eq_zero.2 fun x hx => by
                  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx; simp
              rw [evalOneInClause_eq_true_iff]
              simp [hsplit, hzero]
          · have hne0 : f₀ ψ ≠ [] := fun h => hemp (by simp [h])
            simp only [f, hemp, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hne0, hk_f0, hsat_f0 hne0⟩
        obtain ⟨hne_f, hk_f, hsat_f⟩ := hf_prop
        have hyes_tree : fullRed ψ ∈ FixYes κ :=
          evalProb_buildRepeatTree_completeness hκ hC1 hC2.le
            (compressAndCap_ne_nil_iff.2 hne_f)
            (isExactKHS_compressAndCap hk_f)
            ((satisfiableOneIn_compressAndCap_iff hk_f).2 hsat_f)
        exact hyes_alg (fullRed ψ) hyes_tree
    rw [hpre_eq] at hpre_dtime
    exact hSAT (Set.mem_iUnion.2 ⟨c_exp, hpre_dtime⟩)
  · rintro ⟨alg, -, hyes_alg, hno_alg⟩
    obtain ⟨T, hY, hN⟩ := overlap_fixYes_fixNo_of_gt_half (not_le.1 hκ_half)
    have h1 := hyes_alg T hY
    have h2 := hno_alg T hN
    rw [h1] at h2
    cases h2

/-- Set-theoretic formulation of **Theorem `\ref{fix}`** (`main.tex:118-125`) in terms of `P`. -/
theorem theorem_fix_set (hSAT : SAT ∉ QuasiP encCNF) {κ : ℝ} (hκ : 0 < κ) :
    ¬∃ B ∈ P encFinDecisionTree, FixYes κ ⊆ B ∧ Disjoint B (FixNo κ) := by
  rintro ⟨B, hBP, hyes, hno⟩
  obtain ⟨alg, halg, hB_iff⟩ := mem_P.1 hBP
  exact theorem_fix hSAT hκ ⟨alg, halg,
    fun T hT => (hB_iff T).1 (hyes hT),
    fun T hT => Bool.eq_false_iff.2 fun htrue =>
      Set.disjoint_left.1 hno ((hB_iff T).2 htrue) hT⟩

/-- Promise-problem formulation of **Theorem `\ref{fix}`** (`0 < κ ≤ 1 / 2`):
`FixPromise κ hκ_half ∉ PromiseP encFinDecisionTree`. -/
theorem theorem_fix_promise (hSAT : SAT ∉ QuasiP encCNF) {κ : ℝ} (hκ : 0 < κ)
    (hκ_half : κ ≤ 1 / 2) :
    FixPromise κ hκ_half ∉ PromiseP encFinDecisionTree := by
  intro hmem
  obtain ⟨alg, halg, hyes, hno⟩ := mem_PromiseP_iff.1 hmem
  exact theorem_fix hSAT hκ ⟨alg, halg, hyes, hno⟩

/-! ### Part 4: Unconditional non-degenerate witnesses for `FixYes κ` and `FixNo κ` -/

private def allZeroTree : ℕ → DecisionTree ℕ Bool
  | 0 => .leaf true
  | d + 1 => .node d (allZeroTree d) (.leaf false)

private theorem queriesSet_allZeroTree_lt (d : ℕ) :
    ∀ v ∈ queriesSet (allZeroTree d), v < d := by
  induction d with
  | zero => simp [allZeroTree]
  | succ d ih =>
    intro v hv
    simp only [allZeroTree, queriesSet_node, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | h0 | h1
    · omega
    · exact Nat.lt_succ_of_lt (ih v h0)
    · simp at h1

private theorem evalProb_allZeroTree_le {N : ℕ} (d : ℕ) (hd : d ≤ N)
    (y : PartialAssignment (Fin N)) (hy : IsOneBot y) :
    evalProb (toFinTree N (allZeroTree d)) y ≤ (1 / 2 : ℝ) ^ d := by
  induction d with
  | zero => simp [allZeroTree, evalProb_leaf]
  | succ d ih =>
    have hdN : d < N := by omega
    simp only [allZeroTree, toFinTree_node, toFinTree_leaf, hdN, ↓reduceDIte]
    have h0 : (⟨d, hdN⟩ : Fin N) ∉ queriesSet (toFinTree N (allZeroTree d)) := fun hm => by
      have hlt := queriesSet_allZeroTree_lt d d (mem_queriesSet_toFinTree_val hm)
      exact Nat.lt_irrefl d hlt
    have h1 : (⟨d, hdN⟩ : Fin N) ∉ queriesSet (.leaf false : DecisionTree (Fin N) Bool) := by
      simp
    rw [evalProb_node_of_not_mem h0 h1]
    have hih := ih (by omega)
    cases hyd : y ⟨d, hdN⟩ with
    | none =>
      simp only [evalProb_leaf, Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]
      linarith
    | some b =>
      cases b
      · exact absurd hyd (hy _)
      · simp only [evalProb_leaf, Bool.false_eq_true, ↓reduceIte]
        positivity

/-- **Non-vacuity witness**: for every `κ > 0`, both `FixYes κ` and `FixNo κ` contain concrete
multi-variable decision trees (`numVars ≥ 2`). -/
theorem exists_nondegenerate_fixYes_and_fixNo {κ : ℝ} (hκ : 0 < κ) :
    (∃ T ∈ FixYes κ, 2 ≤ T.numVars) ∧ (∃ T ∈ FixNo κ, 2 ≤ T.numVars) := by
  refine ⟨?_, ?_⟩
  · let T_yes : FinDecisionTree := ⟨2, .node 0 (.leaf false) (.node 1 (.leaf true) (.leaf true))⟩
    refine ⟨T_yes, ?_, by decide⟩
    refine ⟨fun i => if i = 0 then some true else none, fun i => by fin_cases i <;> simp, ?_⟩
    have h0 : (0 : Fin 2) ∉ queriesSet (.leaf false : DecisionTree (Fin 2) Bool) := by
      simp
    have h1 : (0 : Fin 2) ∉
        queriesSet (.node 1 (.leaf true) (.leaf true) : DecisionTree (Fin 2) Bool) := by
      simp
    have h10 : (1 : Fin 2) ∉ queriesSet (.leaf true : DecisionTree (Fin 2) Bool) := by
      simp
    dsimp only [T_yes]
    rw [evalProb_node_of_not_mem h0 h1]
    simp only [↓reduceIte]
    rw [evalProb_node_of_not_mem h10 h10]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, evalProb_leaf]
    linarith
  · let r : ℕ := max 2 (Nat.ceil (Real.logb 2 (1 / κ)) + 1)
    let T_no : FinDecisionTree := ⟨r, toFinTree r (allZeroTree r)⟩
    refine ⟨T_no, ?_, le_max_left 2 _⟩
    rw [mem_fixNo_iff]
    intro y hy
    have hle := evalProb_allZeroTree_le r le_rfl y hy
    have hpow_lt : (1 / 2 : ℝ) ^ r < κ := by
      have hr_gt : Real.logb 2 (1 / κ) < (r : ℝ) := by
        have h1 : Real.logb 2 (1 / κ) ≤ (Nat.ceil (Real.logb 2 (1 / κ)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.logb 2 (1 / κ)) + 1 : ℕ) ≤ r := le_max_right 2 _
        have h2R : (Nat.ceil (Real.logb 2 (1 / κ)) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h2
        linarith
      have h2r : (1 / κ) < (2 : ℝ) ^ r := by
        have hpow_eq : (2 : ℝ) ^ r = (2 : ℝ) ^ (r : ℝ) := (Real.rpow_natCast 2 r).symm
        rw [hpow_eq, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (by positivity : 0 < 1 / κ)]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr_gt
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hinv : (1 / 2 : ℝ) ^ r = ((2 : ℝ) ^ r)⁻¹ := by rw [one_div, inv_pow]
      rw [hinv, inv_lt_comm₀ hpos2 hκ]
      simpa [one_div] using h2r
    exact lt_of_le_of_lt hle hpow_lt

end Papers.arxiv_2304_02781
