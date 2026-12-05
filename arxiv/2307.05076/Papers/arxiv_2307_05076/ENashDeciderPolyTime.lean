module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.ENashDeciderBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of E-Nash Decider Primitives

Establishes `ComputableInPolyTime` for the `FinGame`/`RawDPW`/`RawNBW` field accessors, the
double-logarithmic budget `enashDoubleLogBound`, the mixed-radix packing/unpacking primitives
(`rawProfileCount`, `rawSetActionIdx`, `rawProdList`, `rawUnpackMixed`, `rawPackMixed`), the
punishment parity-game builder (`buildRawPunGame`), and fixed-point reachability (`rawReachIn`).

## Main results

* `Papers.arxiv_2307_05076.computableInPolyTime_enashDoubleLogBound`: polynomial-time
  computability of `enashDoubleLogBound` in unary.
* `Papers.arxiv_2307_05076.computableInPolyTime_rawSetActionIdx`,
  `computableInPolyTime_rawProdList`, `computableInPolyTime_rawUnpackMixed`,
  `computableInPolyTime_rawPackMixed`: polynomial-time mixed-radix primitives.
* `Papers.arxiv_2307_05076.computableInPolyTime_buildRawPunGame`: polynomial-time builder for
  punishment parity games.
* `Papers.arxiv_2307_05076.computableInPolyTime_rawReachIn`: polynomial-time bitvector
  reachability inside an allowed vertex subset.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### `FinGame.transRaw`, `RawNBW`, and `RawDPW` Field Projections -/

theorem computableInPolyTime_transRaw :
    ComputableInPolyTime (fun p : FinGame × ℕ × ℕ => p.1.transRaw p.2.1 p.2.2)
      (encPair encFinGame (encPair encUnary encUnary)) encUnary := by
  let eNN := encPair encUnary encUnary
  have hG := ComputableInPolyTime.fst encFinGame eNN
  have hNN := ComputableInPolyTime.snd encFinGame eNN
  have hs := (ComputableInPolyTime.fst encUnary encUnary).comp hNN
  have hidx := (ComputableInPolyTime.snd encUnary encUnary).comp hNN
  have hTr := computableInPolyTime_finGame_transTable.comp hG
  have hRow := ComputableInPolyTime.listGetDWithInput hTr hs ([] : List ℕ)
  have hVal := ComputableInPolyTime.listGetDWithInput hRow hidx 0
  have hS := ComputableInPolyTime.unary_add'
    (computableInPolyTime_finGame_statesMinusOne.comp hG) (ComputableInPolyTime.const 1)
  exact computableInPolyTime_congr (ComputableInPolyTime.unary_mod' hVal hS)
    fun ⟨G, s, idx⟩ => (G.transRaw_eq s idx).symm

theorem computableInPolyTime_rawNBW_numStates :
    ComputableInPolyTime RawNBW.numStates encRawNBW encUnary := by
  have h := computableInPolyTime_rawNBW_toRep
  rw [RawNBW.encRep_eq] at h
  exact computableInPolyTime_congr ((ComputableInPolyTime.fst encUnary _).comp h) fun _ => rfl

theorem computableInPolyTime_rawDPW_numStates :
    ComputableInPolyTime RawDPW.numStates encRawDPW encUnary := by
  have h := computableInPolyTime_rawDPW_toRep
  exact computableInPolyTime_congr ((ComputableInPolyTime.fst encUnary _).comp h) fun _ => rfl

theorem computableInPolyTime_rawDPW_init :
    ComputableInPolyTime RawDPW.init encRawDPW encUnary := by
  have h := computableInPolyTime_rawDPW_toRep
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp h)) fun _ => rfl

theorem computableInPolyTime_rawDPW_step :
    ComputableInPolyTime RawDPW.step encRawDPW (encList (encList encUnary)) := by
  have h := computableInPolyTime_rawDPW_toRep
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.fst (encList (encList encUnary)) (encList encUnary)).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp h))) fun _ => rfl

theorem computableInPolyTime_rawDPW_prio :
    ComputableInPolyTime RawDPW.prio encRawDPW (encList encUnary) := by
  have h := computableInPolyTime_rawDPW_toRep
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.snd (encList (encList encUnary)) (encList encUnary)).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd encUnary _).comp h))) fun _ => rfl

/-! ### `ltlRawSize`, `foldl max`, and `enashDoubleLogBound` -/

theorem computableInPolyTime_ltlRawSize :
    ComputableInPolyTime ltlRawSize encLTLNat encUnary := by
  have harg : ComputableInPolyTime
      (fun φ : LTL ℕ => ((1, 1, ([] : List (List Bool)), φ), 1))
      encLTLNat
      (encPair (encPair encUnary (encPair encUnary (encPair (encList encBits) encLTLNat)))
        encUnary) :=
    ((ComputableInPolyTime.const 1).prod
      ((ComputableInPolyTime.const 1).prod
        ((ComputableInPolyTime.const ([] : List (List Bool))).prod
          ComputableInPolyTime.id'))).prod
      (ComputableInPolyTime.const 1)
  exact computableInPolyTime_congr
    (computableInPolyTime_rawNBW_numStates.comp (computableInPolyTime_ltlToRawNBW.comp harg))
    fun _ => rfl

private lemma unary_mem_le_length_encList {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ (encList encUnary l).length := by
  have hsum := sum_length_le_length_encList encUnary l
  have hmem : (encUnary a).length ∈ l.map (fun x => (encUnary x).length) :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hle : (encUnary a).length ≤ (l.map (fun x => (encUnary x).length)).sum :=
    List.le_sum_of_mem hmem
  simpa only [encUnary_apply, List.length_replicate] using hle.trans hsum

theorem computableInPolyTime_foldlMax :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.foldl max p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  let eIn := encPair (encList encUnary) encUnary
  have hL := ComputableInPolyTime.fst (encList encUnary) encUnary
  have hInit := ComputableInPolyTime.snd (encList encUnary) encUnary
  have hstep : ComputableInPolyTime (fun q : (Unit × ℕ) × ℕ => max q.1.2 q.2)
      (encPair (encPair encUnit encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_max.comp
      (((ComputableInPolyTime.snd encUnit encUnary).comp
        (ComputableInPolyTime.fst (encPair encUnit encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encUnit encUnary) encUnary))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encA := encUnary) (encB := encUnary)
    (step := fun (_ : Unit) acc a => max acc a)
    (ComputableInPolyTime.const ()) hL hInit hstep
    (fun p _ st => st ≤ (eIn p).length)
    (fun p => by
      simp only [eIn, length_encPair, encUnary_apply, List.length_replicate]
      omega)
    (fun p _ st a hpref hst => by
      have haMem : a ∈ p.1 := hpref.subset (by simp)
      have haLe : a ≤ (encList encUnary p.1).length := unary_mem_le_length_encList haMem
      have hlen : (encList encUnary p.1).length ≤ (eIn p).length := by
        simp only [eIn, length_encPair]; omega
      exact max_le hst (haLe.trans hlen))
    (size := fun p => (eIn p).length)
    PolyBounded.self
    (fun p _ st _ hst => by
      simpa only [encUnary_apply, List.length_replicate] using hst)
  exact hfold.1

theorem computableInPolyTime_enashDoubleLogBound :
    ComputableInPolyTime (fun p : FinGame × LTL ℕ => enashDoubleLogBound p.1 p.2)
      encFinGameGoal encUnary := by
  rw [encFinGameGoal_eq]
  have hG := ComputableInPolyTime.fst encFinGame encLTLNat
  have hΥ := ComputableInPolyTime.snd encFinGame encLTLNat
  have hS := ComputableInPolyTime.unary_add'
    (computableInPolyTime_finGame_statesMinusOne.comp hG) (ComputableInPolyTime.const 1)
  have hAc := computableInPolyTime_finGame_actionCounts.comp hG
  have hN := (ComputableInPolyTime.length_list encUnary).comp hAc
  have haMax := computableInPolyTime_foldlMax.comp (hAc.prod (ComputableInPolyTime.const 0))
  have hGoalsTake := ComputableInPolyTime.listTakeWithInput
    (computableInPolyTime_finGame_goals.comp hG) hN
  have hGoalSizes := (ComputableInPolyTime.map computableInPolyTime_ltlRawSize).comp hGoalsTake
  have hFoldGoals := computableInPolyTime_foldlMax.comp
    (hGoalSizes.prod (ComputableInPolyTime.const 2))
  have hsMax := ComputableInPolyTime.unary_max.comp
    ((computableInPolyTime_ltlRawSize.comp hΥ).prod hFoldGoals)
  have hB := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hS hN) haMax) hsMax)
    (ComputableInPolyTime.const 4)
  have hRes := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10)
    ((ComputableInPolyTime.unary_pow 2).comp hB)
  exact computableInPolyTime_congr hRes fun ⟨G, Υ⟩ => by
    rw [enashDoubleLogBound_eq]
    dsimp only [Function.comp_apply]
    rw [List.foldl_map]

/-! ### Mixed-Radix Primitives (`rawProfileCount`, `rawSetActionIdx`, `rawPackMixed`) -/

private lemma computableInPolyTime_foldlClamped {α β : Type}
    {eL : α ↪ List Bool} {eA : β ↪ List Bool}
    {fL : α × ℕ → List β} {fInit : α × ℕ → ℕ} {step : ℕ → ℕ → β → ℕ}
    (hfL : ComputableInPolyTime fL (encPair eL encUnary) (encList eA))
    (hfInit : ComputableInPolyTime fInit (encPair eL encUnary) encUnary)
    (hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × β => step q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) eA) encUnary)
    (hInitLe : ∀ p : α × ℕ, fInit p ≤ p.2)
    (hStepLe : ∀ M acc a, step M acc a ≤ M) :
    ComputableInPolyTime (fun p : α × ℕ => (fL p).foldl (step p.2) (fInit p))
      (encPair eL encUnary) encUnary := by
  let eIn := encPair eL encUnary
  have hM := ComputableInPolyTime.snd eL encUnary
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encA := eA) (encB := encUnary)
    (step := step) hM hfL hfInit hstep
    (fun p _ st => st ≤ p.2)
    hInitLe
    (fun p _ _ a _ _ => hStepLe p.2 _ a)
    (size := fun p => (eIn p).length)
    PolyBounded.self
    (fun p _ st _ hst => by
      simp only [eIn, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact hfold.1

theorem computableInPolyTime_rawProfileCount :
    ComputableInPolyTime (fun p : List ℕ × ℕ => rawProfileCount p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  have hCs := ComputableInPolyTime.fst (encList encUnary) encUnary
  have hM := ComputableInPolyTime.snd (encList encUnary) encUnary
  have hInit := computableInPolyTime_unary_min' (ComputableInPolyTime.const 1) hM
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min (q.1.2 * (q.2 + 1)) q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    have h1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have ha := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hm := (ComputableInPolyTime.fst encUnary encUnary).comp h1
    have hacc := (ComputableInPolyTime.snd encUnary encUnary).comp h1
    exact computableInPolyTime_unary_min'
      (ComputableInPolyTime.unary_mul' hacc
        (ComputableInPolyTime.unary_add' ha (ComputableInPolyTime.const 1))) hm
  exact computableInPolyTime_congr
    (computableInPolyTime_foldlClamped (step := fun M acc a => min (acc * (a + 1)) M)
      hCs hInit hstep (fun p => min_le_right 1 p.2) (fun _ _ _ => min_le_right _ _))
    fun _ => rfl

theorem computableInPolyTime_rawSetActionIdx :
    ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ => rawSetActionIdx p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) (encPair encUnary encUnary))
        encUnary)
      encUnary := by
  let e1 := encPair (encList encUnary) encUnary
  let e2 := encPair encUnary encUnary
  let e12 := encPair e1 e2
  have h12 := ComputableInPolyTime.fst e12 encUnary
  have hM := ComputableInPolyTime.snd e12 encUnary
  have h1 := (ComputableInPolyTime.fst e1 e2).comp h12
  have h2 := (ComputableInPolyTime.snd e1 e2).comp h12
  have hCs := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp h1
  have hIdx := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp h1
  have hI := (ComputableInPolyTime.fst encUnary encUnary).comp h2
  have hV := (ComputableInPolyTime.snd encUnary encUnary).comp h2
  have hLen := (ComputableInPolyTime.length_list encUnary).comp hCs
  have hPref := computableInPolyTime_rawProfileCount.comp
    ((ComputableInPolyTime.listTakeWithInput hCs hI).prod hM)
  have hA1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.listGetDWithInput hCs hI 0) (ComputableInPolyTime.const 1)
  have hOldD := ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.unary_div' hIdx hPref) hA1
  have hThen := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_sub' hIdx (ComputableInPolyTime.unary_mul' hOldD hPref))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mod' hV hA1) hPref)
  exact computableInPolyTime_congr
    (computableInPolyTime_ite_lt hI hLen hThen hIdx) fun _ => rfl

theorem computableInPolyTime_rawProdList :
    ComputableInPolyTime (fun p : List ℕ × ℕ => rawProdList p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  have hDims := ComputableInPolyTime.fst (encList encUnary) encUnary
  have hM := ComputableInPolyTime.snd (encList encUnary) encUnary
  have hInit := computableInPolyTime_unary_min' (ComputableInPolyTime.const 1) hM
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min (q.1.2 * q.2) q.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    have h1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hd := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hm := (ComputableInPolyTime.fst encUnary encUnary).comp h1
    have hacc := (ComputableInPolyTime.snd encUnary encUnary).comp h1
    exact computableInPolyTime_unary_min' (ComputableInPolyTime.unary_mul' hacc hd) hm
  exact computableInPolyTime_congr
    (computableInPolyTime_foldlClamped (step := fun M acc d => min (acc * d) M)
      hDims hInit hstep (fun p => min_le_right 1 p.2) (fun _ _ _ => min_le_right _ _))
    fun _ => rfl

theorem computableInPolyTime_rawUnpackMixed :
    ComputableInPolyTime (fun p : List ℕ × ℕ => rawUnpackMixed p.1 p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
  let eIn := encPair (encList encUnary) encUnary
  let eSt := encPair encUnary (encList encUnary)
  have hDims := ComputableInPolyTime.fst (encList encUnary) encUnary
  have hX := ComputableInPolyTime.snd (encList encUnary) encUnary
  have hInit : ComputableInPolyTime (fun p : List ℕ × ℕ => (p.2, ([] : List ℕ))) eIn eSt :=
    hX.prod (ComputableInPolyTime.const [])
  have hstep : ComputableInPolyTime
      (fun q : (Unit × (ℕ × List ℕ)) × ℕ => (q.1.2.1 / q.2, (q.1.2.1 % q.2) :: q.1.2.2))
      (encPair (encPair encUnit eSt) encUnary) eSt := by
    have hst := (ComputableInPolyTime.snd encUnit eSt).comp
      (ComputableInPolyTime.fst (encPair encUnit eSt) encUnary)
    have hd := ComputableInPolyTime.snd (encPair encUnit eSt) encUnary
    have hx := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hst
    have hacc := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hst
    exact (ComputableInPolyTime.unary_div' hx hd).prod
      ((ComputableInPolyTime.cons encUnary).comp
        ((ComputableInPolyTime.unary_mod' hx hd).prod hacc))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encA := encUnary) (encB := eSt)
    (step := fun (_ : Unit) (st : ℕ × List ℕ) d => (st.1 / d, (st.1 % d) :: st.2))
    (ComputableInPolyTime.const ()) hDims hInit hstep
    (fun p pref st => st.1 ≤ p.2 ∧ st.2.length ≤ pref.length ∧ ∀ v ∈ st.2, v ≤ p.2)
    (fun _ => ⟨le_rfl, le_rfl, fun _ h => by cases h⟩)
    (fun p pref st d _ hst => by
      obtain ⟨hxLe, hlenLe, hvLe⟩ := hst
      refine ⟨(Nat.div_le_self _ _).trans hxLe, by simp; omega, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact (Nat.mod_le _ _).trans hxLe
      · exact hvLe v hv')
    (size := fun p =>
      let S := (eIn p).length
      2 * S + 1 + S * (2 * S + 1))
    (PolyBounded.of_forall_le 10 2 fun p => by
      dsimp only; set S := (eIn p).length; nlinarith [sq_nonneg S])
    (fun p pref st hpref hst => by
      obtain ⟨hxLe, hlenLe, hvLe⟩ := hst
      set S := (eIn p).length
      have hS : S = 2 * (encList encUnary p.1).length + 1 + p.2 := by
        simp only [S, eIn, length_encPair, encUnary_apply, List.length_replicate]
      have hprefLe : pref.length ≤ S := by
        have h1 : pref.length ≤ p.1.length := hpref.length_le
        have h2 : p.1.length ≤ (encList encUnary p.1).length :=
          length_le_length_encList encUnary p.1
        omega
      have hL : (encList encUnary st.2).length ≤ S * (2 * S + 1) := by
        have h1 := length_encList_le encUnary st.2 (b := S) fun v hv => by
          rw [encUnary_apply, List.length_replicate]
          have := hvLe v hv
          omega
        exact h1.trans (Nat.mul_le_mul_right _ (hlenLe.trans hprefLe))
      simp only [eSt, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.listReverse encUnary).comp
      ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp hfold.1))
    fun _ => rfl

theorem computableInPolyTime_rawPackMixed :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => rawPackMixed p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary := by
  let eLL := encPair (encList encUnary) (encList encUnary)
  let ePairU := encPair encUnary encUnary
  have hLL := ComputableInPolyTime.fst eLL encUnary
  have hZippedRev := (ComputableInPolyTime.listReverse ePairU).comp
    ((ComputableInPolyTime.zip encUnary encUnary).comp hLL)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => min (q.2.2 + q.2.1 * q.1.2) q.1.1)
      (encPair ePairU ePairU) encUnary := by
    have h1 := ComputableInPolyTime.fst ePairU ePairU
    have h2 := ComputableInPolyTime.snd ePairU ePairU
    have hm := (ComputableInPolyTime.fst encUnary encUnary).comp h1
    have hacc := (ComputableInPolyTime.snd encUnary encUnary).comp h1
    have hd := (ComputableInPolyTime.fst encUnary encUnary).comp h2
    have hv := (ComputableInPolyTime.snd encUnary encUnary).comp h2
    exact computableInPolyTime_unary_min'
      (ComputableInPolyTime.unary_add' hv (ComputableInPolyTime.unary_mul' hd hacc)) hm
  exact computableInPolyTime_congr
    (computableInPolyTime_foldlClamped (step := fun M acc dv => min (dv.2 + dv.1 * acc) M)
      hZippedRev (ComputableInPolyTime.const 0) hstep
      (fun _ => Nat.zero_le _) (fun _ _ _ => min_le_right _ _))
    fun _ => rfl

/-! ### Punishment Parity-Game Builder (`buildRawPunGame`) -/

private theorem computableInPolyTime_punEdgeCell :
    ComputableInPolyTime
      (fun q : (((FinGame × RawDPW) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        let G := q.1.1.1.1
        let D := q.1.1.1.2
        let i := q.1.1.2.1
        let M := q.1.1.2.2
        let SQ := q.1.2.1.1
        let P := q.1.2.1.2
        let acI := q.1.2.2.1
        let u := q.1.2.2.2
        let v := q.2
        if u < SQ then
          decide (SQ ≤ v ∧ (v - SQ) / P = u)
        else
          let S := G.statesMinusOne + 1
          let Q := D.numStates
          let rem := u - SQ
          let sq := rem / P
          let α := rem % P
          let s := sq / Q
          let q0 := sq % Q
          let q' := ((D.step.getD q0 []).getD (s % S) 0) % Q
          (List.range acI).any fun a =>
            let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i a M)
            v == s' * Q + q')
      (encPair (encPair (encPair (encPair encFinGame encRawDPW) (encPair encUnary encUnary))
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) encUnary)
      encBool := by
  let eGD := encPair encFinGame encRawDPW
  let eIM := encPair encUnary encUnary
  let e1 := encPair eGD eIM
  let e2 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  let ePar := encPair e1 e2
  have hPar := ComputableInPolyTime.fst ePar encUnary
  have hV := ComputableInPolyTime.snd ePar encUnary
  have h1 := (ComputableInPolyTime.fst e1 e2).comp hPar
  have h2 := (ComputableInPolyTime.snd e1 e2).comp hPar
  have hGD := (ComputableInPolyTime.fst eGD eIM).comp h1
  have hIM := (ComputableInPolyTime.snd eGD eIM).comp h1
  have hG := (ComputableInPolyTime.fst encFinGame encRawDPW).comp hGD
  have hD := (ComputableInPolyTime.snd encFinGame encRawDPW).comp hGD
  have hI := (ComputableInPolyTime.fst encUnary encUnary).comp hIM
  have hM := (ComputableInPolyTime.snd encUnary encUnary).comp hIM
  have hSQP := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encUnary encUnary)).comp h2
  have hAcU := (ComputableInPolyTime.snd (encPair encUnary encUnary)
    (encPair encUnary encUnary)).comp h2
  have hSQ := (ComputableInPolyTime.fst encUnary encUnary).comp hSQP
  have hP := (ComputableInPolyTime.snd encUnary encUnary).comp hSQP
  have hAcI := (ComputableInPolyTime.fst encUnary encUnary).comp hAcU
  have hU := (ComputableInPolyTime.snd encUnary encUnary).comp hAcU
  have hThen : ComputableInPolyTime
      (fun q : (((FinGame × RawDPW) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        decide (q.1.2.1.1 ≤ q.2 ∧ (q.2 - q.1.2.1.1) / q.1.2.1.2 = q.1.2.2.2))
      (encPair ePar encUnary) encBool := by
    have hle := ComputableInPolyTime.unary_le' hSQ hV
    have heq := ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_sub' hV hSQ) hP) hU
    exact computableInPolyTime_congr (ComputableInPolyTime.bool_and' hle heq) fun q => by
      cases h1 : decide (q.1.2.1.1 ≤ q.2) <;>
        cases h2 : ((q.2 - q.1.2.1.1) / q.1.2.1.2 == q.1.2.2.2) <;> simp_all
  have hS := ComputableInPolyTime.unary_add'
    (computableInPolyTime_finGame_statesMinusOne.comp hG) (ComputableInPolyTime.const 1)
  have hQ := computableInPolyTime_rawDPW_numStates.comp hD
  have hRem := ComputableInPolyTime.unary_sub' hU hSQ
  have hSq := ComputableInPolyTime.unary_div' hRem hP
  have hAlpha := ComputableInPolyTime.unary_mod' hRem hP
  have hSt := ComputableInPolyTime.unary_div' hSq hQ
  have hQ0 := ComputableInPolyTime.unary_mod' hSq hQ
  have hStepRow := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_rawDPW_step.comp hD) hQ0 ([] : List ℕ)
  have hQ' := ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.listGetDWithInput hStepRow
      (ComputableInPolyTime.unary_mod' hSt hS) 0) hQ
  let eAnyPar := encPair (encPair encFinGame (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hAnyPred : ComputableInPolyTime
      (fun r : ((FinGame × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        let G := r.1.1.1
        let s := r.1.1.2.1
        let α := r.1.1.2.2
        let i := r.1.2.1.1
        let M := r.1.2.1.2
        let Q := r.1.2.2.1
        let q' := r.1.2.2.2
        let a := r.2
        let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i a M)
        s' * Q + q')
      (encPair eAnyPar encUnary) encUnary := by
    have hr1 := ComputableInPolyTime.fst eAnyPar encUnary
    have ha := ComputableInPolyTime.snd eAnyPar encUnary
    have hL := (ComputableInPolyTime.fst
      (encPair encFinGame (encPair encUnary encUnary)) _).comp hr1
    have hR := (ComputableInPolyTime.snd
      (encPair encFinGame (encPair encUnary encUnary)) _).comp hr1
    have hG' := (ComputableInPolyTime.fst encFinGame (encPair encUnary encUnary)).comp hL
    have hSA := (ComputableInPolyTime.snd encFinGame (encPair encUnary encUnary)).comp hL
    have hs' := (ComputableInPolyTime.fst encUnary encUnary).comp hSA
    have hα' := (ComputableInPolyTime.snd encUnary encUnary).comp hSA
    have hIM' := (ComputableInPolyTime.fst (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hR
    have hQQ' := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hR
    have hi' := (ComputableInPolyTime.fst encUnary encUnary).comp hIM'
    have hm' := (ComputableInPolyTime.snd encUnary encUnary).comp hIM'
    have hQ1 := (ComputableInPolyTime.fst encUnary encUnary).comp hQQ'
    have hq1 := (ComputableInPolyTime.snd encUnary encUnary).comp hQQ'
    have hNewIdx := computableInPolyTime_rawSetActionIdx.comp
      ((((computableInPolyTime_finGame_actionCounts.comp hG').prod hα').prod
        (hi'.prod ha)).prod hm')
    have hSNext := computableInPolyTime_transRaw.comp (hG'.prod (hs'.prod hNewIdx))
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hSNext hQ1) hq1
  have hAnyCheck : ComputableInPolyTime
      (fun r : ((((FinGame × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ)) × ℕ =>
        r.1.2 ==
          r.1.1.1.1.transRaw r.1.1.1.2.1
            (rawSetActionIdx r.1.1.1.1.actionCounts r.1.1.1.2.2
              r.1.1.2.1.1 r.2 r.1.1.2.1.2) * r.1.1.2.2.1 + r.1.1.2.2.2)
      (encPair (encPair eAnyPar encUnary) encUnary) encBool := by
    have hr1 := ComputableInPolyTime.fst (encPair eAnyPar encUnary) encUnary
    have ha := ComputableInPolyTime.snd (encPair eAnyPar encUnary) encUnary
    have hSub := (ComputableInPolyTime.fst eAnyPar encUnary).comp hr1
    have hv' := (ComputableInPolyTime.snd eAnyPar encUnary).comp hr1
    exact ComputableInPolyTime.unary_beq hv' (hAnyPred.comp (hSub.prod ha))
  have hElse := computableInPolyTime_anyRange
    (pred := fun (p : ((FinGame × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) (a : ℕ) =>
      p.2 == p.1.1.1.transRaw p.1.1.2.1
        (rawSetActionIdx p.1.1.1.actionCounts p.1.1.2.2 p.1.2.1.1 a p.1.2.1.2) *
          p.1.2.2.1 + p.1.2.2.2)
    (((hG.prod (hSt.prod hAlpha)).prod ((hI.prod hM).prod (hQ.prod hQ'))).prod hV)
    hAcI hAnyCheck
  exact computableInPolyTime_congr (computableInPolyTime_ite_lt hU hSQ hThen hElse) fun _ => rfl

theorem computableInPolyTime_buildRawPunGame :
    ComputableInPolyTime
      (fun p : ((FinGame × RawDPW) × ℕ) × ℕ => buildRawPunGame p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encFinGame encRawDPW) encUnary) encUnary)
      encRawParityGame := by
  let eGD := encPair encFinGame encRawDPW
  let eGDI := encPair eGD encUnary
  have hGDI := ComputableInPolyTime.fst eGDI encUnary
  have hM := ComputableInPolyTime.snd eGDI encUnary
  have hGD := (ComputableInPolyTime.fst eGD encUnary).comp hGDI
  have hI := (ComputableInPolyTime.snd eGD encUnary).comp hGDI
  have hG := (ComputableInPolyTime.fst encFinGame encRawDPW).comp hGD
  have hD := (ComputableInPolyTime.snd encFinGame encRawDPW).comp hGD
  have hS := ComputableInPolyTime.unary_add'
    (computableInPolyTime_finGame_statesMinusOne.comp hG) (ComputableInPolyTime.const 1)
  have hQ := computableInPolyTime_rawDPW_numStates.comp hD
  have hSQ := computableInPolyTime_unary_min' (ComputableInPolyTime.unary_mul' hS hQ) hM
  have hP := computableInPolyTime_rawProfileCount.comp
    ((computableInPolyTime_finGame_actionCounts.comp hG).prod hM)
  have hV := computableInPolyTime_unary_min'
    (ComputableInPolyTime.unary_mul' hSQ
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hP)) hM
  have hAcI := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_finGame_actionCounts.comp hG) hI 0)
    (ComputableInPolyTime.const 1)
  have hOwnCell : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 < q.1))
      (encPair encUnary encUnary) encBool :=
    computableInPolyTime_unary_lt'
      (ComputableInPolyTime.snd encUnary encUnary) (ComputableInPolyTime.fst encUnary encUnary)
  have hOwner := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hOwnCell hSQ (ComputableInPolyTime.range.comp hV))
  have hPrioCell : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        let sq := if q.2 < q.1.2.1 then q.2 else (q.2 - q.1.2.1) / q.1.2.2
        q.1.1.1.getD (sq % q.1.1.2) 0)
      (encPair (encPair (encPair (encList encUnary) encUnary) (encPair encUnary encUnary))
        encUnary) encUnary := by
    let ePQ := encPair (encList encUnary) encUnary
    let eSP := encPair encUnary encUnary
    have h1 := ComputableInPolyTime.fst (encPair ePQ eSP) encUnary
    have hu := ComputableInPolyTime.snd (encPair ePQ eSP) encUnary
    have hpq := (ComputableInPolyTime.fst ePQ eSP).comp h1
    have hsp := (ComputableInPolyTime.snd ePQ eSP).comp h1
    have hpr := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hpq
    have hq := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hpq
    have hsq := (ComputableInPolyTime.fst encUnary encUnary).comp hsp
    have hp := (ComputableInPolyTime.snd encUnary encUnary).comp hsp
    have hSqVal := computableInPolyTime_ite_lt hu hsq hu
      (ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_sub' hu hsq) hp)
    exact ComputableInPolyTime.listGetDWithInput hpr
      (ComputableInPolyTime.unary_mod' hSqVal hq) 0
  have hPrio := ComputableInPolyTime.mapWith hPrioCell
    (((computableInPolyTime_rawDPW_prio.comp hD).prod hQ).prod (hSQ.prod hP))
    (ComputableInPolyTime.range.comp hV)
  let eRowPar := encPair (encPair (encPair encFinGame encRawDPW) (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hEdgeRow : ComputableInPolyTime
      (fun q : (((FinGame × RawDPW) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        (List.range q.1.2.2.2).map fun v =>
          if q.2 < q.1.2.1.1 then
            decide (q.1.2.1.1 ≤ v ∧ (v - q.1.2.1.1) / q.1.2.1.2 = q.2)
          else
            let G := q.1.1.1.1
            let D := q.1.1.1.2
            let S := G.statesMinusOne + 1
            let Q := D.numStates
            let rem := q.2 - q.1.2.1.1
            let sq := rem / q.1.2.1.2
            let α := rem % q.1.2.1.2
            let s := sq / Q
            let q0 := sq % Q
            let q' := ((D.step.getD q0 []).getD (s % S) 0) % Q
            (List.range q.1.2.2.1).any fun a =>
              let s' := G.transRaw s (rawSetActionIdx G.actionCounts α q.1.1.2.1 a q.1.1.2.2)
              v == s' * Q + q')
      (encPair eRowPar encUnary) encBits := by
    have h1 := ComputableInPolyTime.fst eRowPar encUnary
    have hu := ComputableInPolyTime.snd eRowPar encUnary
    have h1a := (ComputableInPolyTime.fst
      (encPair (encPair encFinGame encRawDPW) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))).comp h1
    have h1b := (ComputableInPolyTime.snd
      (encPair (encPair encFinGame encRawDPW) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))).comp h1
    have hsqp := (ComputableInPolyTime.fst (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp h1b
    have hacv := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp h1b
    have haci := (ComputableInPolyTime.fst encUnary encUnary).comp hacv
    have hv := (ComputableInPolyTime.snd encUnary encUnary).comp hacv
    have hmap := ComputableInPolyTime.mapWith computableInPolyTime_punEdgeCell
      (h1a.prod (hsqp.prod (haci.prod hu)))
      (ComputableInPolyTime.range.comp hv)
    exact (bits_encList_polyTime encBool).2.comp hmap
  have hEdge := ComputableInPolyTime.mapWith hEdgeRow
    ((hGD.prod (hI.prod hM)).prod ((hSQ.prod hP).prod (hAcI.prod hV)))
    (ComputableInPolyTime.range.comp hV)
  apply computableInPolyTime_rawPG_ofRep
  exact computableInPolyTime_congr (hV.prod (hOwner.prod (hPrio.prod hEdge))) fun _ => by
    rw [RawParityGame.toRep_eq]; rfl

/-! ### Fixed-Point Bitvector Reachability (`rawReachStep` and `rawReachIn`) -/

theorem computableInPolyTime_rawReachStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool) × List Bool) × List Bool =>
        rawReachStep p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair (encList encBits) encBits)) encBits)
      encBits := by
  let eAB := encPair (encList encBits) encBits
  let ePar := encPair encUnary eAB
  have hPar := ComputableInPolyTime.fst ePar encBits
  have hVis := ComputableInPolyTime.snd ePar encBits
  have hV := (ComputableInPolyTime.fst encUnary eAB).comp hPar
  have hAB := (ComputableInPolyTime.snd encUnary eAB).comp hPar
  have hAdj := (ComputableInPolyTime.fst (encList encBits) encBits).comp hAB
  have hAll := (ComputableInPolyTime.snd (encList encBits) encBits).comp hAB
  have hCell : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool) × List Bool) × List Bool) × ℕ =>
        q.1.1.2.2.getD q.2 false &&
          (q.1.2.getD q.2 false ||
            (List.range q.1.1.1).any fun u =>
              q.1.2.getD u false && (q.1.1.2.1.getD u []).getD q.2 false))
      (encPair (encPair ePar encBits) encUnary) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair ePar encBits) encUnary
    have hv := ComputableInPolyTime.snd (encPair ePar encBits) encUnary
    have hpar := (ComputableInPolyTime.fst ePar encBits).comp hq1
    have hvis := (ComputableInPolyTime.snd ePar encBits).comp hq1
    have hvc := (ComputableInPolyTime.fst encUnary eAB).comp hpar
    have hab := (ComputableInPolyTime.snd encUnary eAB).comp hpar
    have hadj := (ComputableInPolyTime.fst (encList encBits) encBits).comp hab
    have hall := (ComputableInPolyTime.snd (encList encBits) encBits).comp hab
    have hAnyPred : ComputableInPolyTime
        (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ =>
          r.1.1.2.getD r.2 false && (r.1.1.1.getD r.2 []).getD r.1.2 false)
        (encPair (encPair (encPair (encList encBits) encBits) encUnary) encUnary) encBool := by
      have hr1 := ComputableInPolyTime.fst (encPair (encPair (encList encBits) encBits) encUnary)
        encUnary
      have hu := ComputableInPolyTime.snd (encPair (encPair (encList encBits) encBits) encUnary)
        encUnary
      have hav := (ComputableInPolyTime.fst (encPair (encList encBits) encBits) encUnary).comp hr1
      have hv' := (ComputableInPolyTime.snd (encPair (encList encBits) encBits) encUnary).comp hr1
      have hadj' := (ComputableInPolyTime.fst (encList encBits) encBits).comp hav
      have hvis' := (ComputableInPolyTime.snd (encList encBits) encBits).comp hav
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hvis' hu false)
        (ComputableInPolyTime.bitsGetDWithInput
          (ComputableInPolyTime.listGetDWithInput hadj' hu ([] : List Bool)) hv' false)
    have hAny := computableInPolyTime_anyRange
      (pred := fun (p : (List (List Bool) × List Bool) × ℕ) (u : ℕ) =>
        p.1.2.getD u false && (p.1.1.getD u []).getD p.2 false)
      ((hadj.prod hvis).prod hv) hvc hAnyPred
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput hall hv false)
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bitsGetDWithInput hvis hv false) hAny)
  have hmap := ComputableInPolyTime.mapWith hCell (hPar.prod hVis)
    (ComputableInPolyTime.range.comp hV)
  exact computableInPolyTime_congr ((bits_encList_polyTime encBool).2.comp hmap) fun _ => rfl

theorem computableInPolyTime_rawReachIn :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool) × List Bool) × ℕ =>
        rawReachIn p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair (encList encBits) encBits)) encUnary)
      encBits := by
  let eAB := encPair (encList encBits) encBits
  let ePar := encPair encUnary eAB
  let eIn := encPair ePar encUnary
  have hPar := ComputableInPolyTime.fst ePar encUnary
  have hSrc := ComputableInPolyTime.snd ePar encUnary
  have hV := (ComputableInPolyTime.fst encUnary eAB).comp hPar
  have hAll := (ComputableInPolyTime.snd (encList encBits) encBits).comp
    ((ComputableInPolyTime.snd encUnary eAB).comp hPar)
  have hInitCell : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => (q.2 == q.1.1) && q.1.2.getD q.2 false)
      (encPair (encPair encUnary encBits) encUnary) encBool := by
    have h1 := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
    have hv := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    have hs := (ComputableInPolyTime.fst encUnary encBits).comp h1
    have ha := (ComputableInPolyTime.snd encUnary encBits).comp h1
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hv hs)
      (ComputableInPolyTime.bitsGetDWithInput ha hv false)
  have hInit := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hInitCell (hSrc.prod hAll) (ComputableInPolyTime.range.comp hV))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun (par : ℕ × List (List Bool) × List Bool) vis =>
      rawReachStep par.1 par.2.1 par.2.2 vis)
    hPar hV hInit computableInPolyTime_rawReachStep
    (fun p _ vis => vis.length ≤ p.1.1)
    (fun p => by simp)
    (fun p _ _ _ _ => by simp [rawReachStep_length])
    (size := fun p => (eIn p).length)
    PolyBounded.self
    (fun p _ vis _ hvis => by
      simp only [eIn, ePar, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega)
  exact computableInPolyTime_congr hiter.1 fun _ => rfl

end

end Papers.arxiv_2307_05076
