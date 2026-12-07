module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Combs
public import Papers.arxiv_2306_16899.PolyRule3

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Executable Comb Reconstruction, Validation, and Prefix Packing

This module implements executable polynomial-time primitives for Rules 4 and 5:

* `firstPrefixGe`: smallest `r`-packing prefix index of a list of vertex parts,
* `combCparts`, `combVp`, `combRparts`, `combVf`: candidate comb reconstruction from a triple
  `(x0, x1, xlast)` of shaft vertices,
* `isValidComb`: full executable validator for `CombDecomp (inducedVerts G vs)`,
* `combDecomp_of_isValidComb`: soundness of `isValidComb`,
* polynomial-time computability proofs (`ComputableInPolyTime`) for every primitive above.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local instance] fintypeMemList

/-- Helper: sublist monotonicity for `List.sum` on `ℕ`. -/
theorem sublist_sum_le {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

/-! ### Executable `r`-packing prefix search -/

/-- Smallest `p ∈ {1, ..., parts.length}` whose first `p` parts have total length `≥ r`, or
`parts.length + 1` if no such prefix exists. -/
@[expose] def firstPrefixGe (parts : List (List ℕ)) (r : ℕ) : ℕ :=
  (((List.range parts.length).map (· + 1)).filter fun p =>
    decide (r ≤ (parts.take p).flatten.length)).headD (parts.length + 1)

theorem firstPrefixGe_spec (parts : List (List ℕ)) (r : ℕ)
    (hp : firstPrefixGe parts r ≤ parts.length) :
    1 ≤ firstPrefixGe parts r ∧
      r ≤ (parts.take (firstPrefixGe parts r)).flatten.length ∧
      ∀ p', 1 ≤ p' → p' ≤ parts.length → r ≤ (parts.take p').flatten.length →
        firstPrefixGe parts r ≤ p' := by
  let L := ((List.range parts.length).map (· + 1)).filter fun p =>
    decide (r ≤ (parts.take p).flatten.length)
  have hdef : firstPrefixGe parts r = L.headD (parts.length + 1) := rfl
  cases hL : L with
  | nil => rw [hdef, hL] at hp; simp at hp
  | cons a t =>
    have ha_eq : firstPrefixGe parts r = a := by rw [hdef, hL]; rfl
    rw [ha_eq]
    have ha_mem : a ∈ L := hL ▸ List.mem_cons_self
    simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at ha_mem
    obtain ⟨⟨i, hi, rfl⟩, hge⟩ := ha_mem
    refine ⟨by omega, hge, fun p' hp'1 hp'2 hge' ↦ ?_⟩
    have hp'_mem : p' ∈ L := by
      simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨p' - 1, by omega, by omega⟩, hge'⟩
    have hsorted : L.Pairwise (· < ·) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h ↦ by omega
    rw [hL] at hsorted hp'_mem
    rcases List.mem_cons.mp hp'_mem with rfl | ht
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 p' ht)

theorem firstPrefixGe_eq_of_isRPacking {V : Type*} (S : List (Finset V))
    (parts : List (List ℕ)) (hlen : parts.map List.length = S.map Finset.card)
    (hne : ∀ X ∈ S, 1 ≤ X.card) {r p : ℕ} (hpack : IsRPacking S r p) :
    firstPrefixGe parts r = p := by
  have hlen_eq : parts.length = S.length := by
    simpa only [List.length_map] using congrArg List.length hlen
  have hsum_eq : ∀ q : ℕ, (parts.take q).flatten.length = ((S.take q).map Finset.card).sum := by
    intro q
    rw [List.length_flatten, List.map_take, hlen, ← List.map_take]
  have hp1 : 1 ≤ p := hpack.1
  have hp2 : p ≤ S.length := hpack.2.1
  have hL_ne : (((List.range parts.length).map (· + 1)).filter fun q =>
      decide (r ≤ (parts.take q).flatten.length)) ≠ [] := by
    intro hemp
    have hmem : p ∈ ((List.range parts.length).map (· + 1)).filter fun q =>
        decide (r ≤ (parts.take q).flatten.length) := by
      simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, hsum_eq]
      exact ⟨⟨p - 1, by omega, by omega⟩, hpack.2.2.1⟩
    rw [hemp] at hmem; cases hmem
  have hle_len : firstPrefixGe parts r ≤ parts.length := by
    let L := ((List.range parts.length).map (· + 1)).filter fun q =>
      decide (r ≤ (parts.take q).flatten.length)
    cases hL : L with
    | nil => exact (hL_ne hL).elim
    | cons a t =>
      have ha : a ∈ L := hL ▸ List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_map, List.mem_range] at ha
      rcases ha.1 with ⟨i, hi, rfl⟩
      change L.headD (parts.length + 1) ≤ parts.length
      rw [hL]; simp; omega
  obtain ⟨hf1, hf_ge, hf_min⟩ := firstPrefixGe_spec parts r hle_len
  set f := firstPrefixGe parts r
  have hf_le_p : f ≤ p := hf_min p hp1 (by omega) (by rw [hsum_eq]; exact hpack.2.2.1)
  have hmin_sum : ((S.take p).map Finset.card).sum ≤ ((S.take f).map Finset.card).sum :=
    hpack.2.2.2 f hf1 (by omega) (by rw [← hsum_eq]; exact hf_ge)
  by_contra hne_fp
  have hlt : f < p := lt_of_le_of_ne hf_le_p hne_fp
  have hstrict : ∀ a b : ℕ, a < b → b ≤ S.length →
      ((S.take a).map Finset.card).sum < ((S.take b).map Finset.card).sum := by
    intro a b hab hb
    have hstep : ∀ q < S.length,
        ((S.take q).map Finset.card).sum < ((S.take (q + 1)).map Finset.card).sum := by
      intro q hq
      rw [List.take_add_one, List.getElem?_eq_getElem hq, Option.toList_some, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      have hpos := hne S[q] (List.getElem_mem hq)
      omega
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq; exact hstep a (by omega)
      · exact (ih (by omega) (by omega)).trans (hstep b (by omega))
  have := hstrict f p hlt hp2
  omega

theorem isRPacking_of_firstPrefixGe {V : Type*} (S : List (Finset V))
    (parts : List (List ℕ)) (hlen : parts.map List.length = S.map Finset.card)
    {r : ℕ} (hp : firstPrefixGe parts r ≤ parts.length) :
    IsRPacking S r (firstPrefixGe parts r) := by
  have hlen_eq : parts.length = S.length := by
    simpa only [List.length_map] using congrArg List.length hlen
  have hsum_eq : ∀ q : ℕ, (parts.take q).flatten.length = ((S.take q).map Finset.card).sum := by
    intro q
    rw [List.length_flatten, List.map_take, hlen, ← List.map_take]
  obtain ⟨hf1, hf_ge, hf_min⟩ := firstPrefixGe_spec parts r hp
  refine ⟨hf1, by omega, by rw [← hsum_eq]; exact hf_ge, fun p' hp'1 hp'2 hge' ↦ ?_⟩
  have hle : firstPrefixGe parts r ≤ p' := hf_min p' hp'1 (by omega) (by rw [hsum_eq]; exact hge')
  have hpre : (S.take (firstPrefixGe parts r)).Sublist (S.take p') := by
    have htake : S.take (firstPrefixGe parts r) = (S.take p').take (firstPrefixGe parts r) := by
      rw [List.take_take, min_eq_left hle]
    rw [htake]; exact List.take_sublist _ _
  exact sublist_sum_le (hpre.map Finset.card)

@[fun_prop]
theorem computableInPolyTime_firstPrefixGe :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => firstPrefixGe p.1 p.2)
      (encPair (encList (encList encNat)) encUnary) encUnary := by
  unfold firstPrefixGe
  have hlen1 : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => p.1.length)
      (encPair (encList (encList encNat)) encUnary) encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp (by fun_prop)
  have hrange : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => (List.range p.1.length).map (· + 1))
      (encPair (encList (encList encNat)) encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (encP := encUnary)
      (par := fun _ : List (List ℕ) × ℕ => 0)
      (list := fun p : List (List ℕ) × ℕ => List.range p.1.length)
      (f := fun q : ℕ × ℕ => q.2 + 1)
      (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
      (by fun_prop)
  have htest : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × ℕ => decide (q.1.2 ≤ (q.1.1.take q.2).flatten.length))
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encBool := by
    have htake : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.1.take q.2)
        (encPair (encPair (encList (encList encNat)) encUnary) encUnary)
        (encList (encList encNat)) :=
      ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
    have hflat : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ => (q.1.1.take q.2).flatten)
        (encPair (encPair (encList (encList encNat)) encUnary) encUnary) (encList encNat) :=
      (ComputableInPolyTime.flatten encNat).comp htake
    have hlen : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ => (q.1.1.take q.2).flatten.length)
        (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hflat
    exact ComputableInPolyTime.unary_le' (by fun_prop) hlen
  have hfilt : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => ((List.range p.1.length).map (· + 1)).filter fun q =>
        decide (p.2 ≤ (p.1.take q).flatten.length))
      (encPair (encList (encList encNat)) encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange htest
  exact ComputableInPolyTime.listHeadDWithInput hfilt
    (ComputableInPolyTime.unary_add' hlen1 (ComputableInPolyTime.const 1))

/-! ### Executable comb candidate reconstruction and validation -/

/-- Reconstruct candidate shaft parts `Cparts` from a triple `(x0, x1, xlast)`. -/
@[expose] def combCparts (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (x0 x1 xlast : ℕ) : List (List ℕ) :=
  let N0 := closedNbr G vs x0
  let N1 := closedNbr G vs x1
  let Nlast := closedNbr G vs xlast
  let C0 := critClique G vs x0
  let R0 := N0.filter fun w => !N1.contains w
  let Ctail := vs.filter fun v =>
    Nlast.all (fun w => decide (w = v) || G.adjBool v w) &&
    (closedNbr G vs v).all (fun w => N0.contains w) &&
    decide ((closedNbr G vs v).length < N0.length) &&
    R0.all (fun r => decide (v ≠ r) && !G.adjBool v r)
  let Call := vs.filter fun v => C0.contains v || Ctail.contains v
  let reps := Call.filter fun u => decide ((critClique G vs u).headD 0 = u)
  let creps := (List.range (vs.length + 1)).reverse.flatMap fun d =>
    reps.filter fun u => decide ((closedNbr G vs u).length = d)
  creps.map (critClique G vs)

/-- Candidate `Vp` reconstructed from `(x0, x1)`. -/
@[expose] def combVp (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 : ℕ) : List ℕ :=
  let N0 := closedNbr G vs x0
  let N1 := closedNbr G vs x1
  let C0 := critClique G vs x0
  let R0 := N0.filter fun w => !N1.contains w
  let r0 := R0.headD 0
  vs.filter fun w => G.adjBool r0 w && !C0.contains w && !R0.contains w

/-- Candidate tooth parts `Rparts` reconstructed from `(x0, x1, xlast)`. -/
@[expose] def combRparts (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (x0 x1 xlast : ℕ) : List (List ℕ) :=
  let Cparts := combCparts G vs x0 x1 xlast
  let Call := Cparts.flatten
  let Vp := combVp G vs x0 x1
  let l := Cparts.length
  let Rinit := (List.range (l - 1)).map fun i =>
    let ci := (Cparts.getD i []).headD 0
    let cnext := (Cparts.getD (i + 1) []).headD 0
    let Nci := closedNbr G vs ci
    let Ncnext := closedNbr G vs cnext
    Nci.filter fun w => !Ncnext.contains w
  let clast := (Cparts.getD (l - 1) []).headD 0
  let CandLast := (closedNbr G vs clast).filter fun w => !Vp.contains w && !Call.contains w
  let Rlast := CandLast.filter fun w =>
    let K := compOf G CandLast w
    isTPBool G K && K.all fun y => vs.all fun z =>
      if Vp.contains z || Call.contains z then G.adjBool y z
      else if K.contains z then true else !G.adjBool y z
  Rinit ++ [Rlast]

/-- Candidate `Vf` reconstructed from `(x0, x1, xlast)`. -/
@[expose] def combVf (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (x0 x1 xlast : ℕ) : List ℕ :=
  let Cparts := combCparts G vs x0 x1 xlast
  let Rparts := combRparts G vs x0 x1 xlast
  let Call := Cparts.flatten
  let Vp := combVp G vs x0 x1
  let clast := (Cparts.getD (Cparts.length - 1) []).headD 0
  let CandLast := (closedNbr G vs clast).filter fun w => !Vp.contains w && !Call.contains w
  let Rlast := Rparts.getD (Rparts.length - 1) []
  CandLast.filter fun w => !Rlast.contains w

theorem combCparts_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 xlast : ℕ) :
    ∀ Ci ∈ combCparts G vs x0 x1 xlast, Ci.Sublist vs := by
  intro Ci hCi
  simp only [combCparts, List.mem_map] at hCi
  rcases hCi with ⟨u, _, rfl⟩
  exact critClique_sublist G vs u

theorem combRparts_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 xlast : ℕ) :
    ∀ Ri ∈ combRparts G vs x0 x1 xlast, Ri.Sublist vs := by
  intro Ri hRi
  simp only [combRparts, List.mem_append, List.mem_map, List.mem_singleton] at hRi
  rcases hRi with ⟨i, _, rfl⟩ | rfl
  · exact List.filter_sublist.trans List.filter_sublist
  · exact List.filter_sublist.trans (List.filter_sublist.trans List.filter_sublist)

theorem combVp_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 : ℕ) :
    (combVp G vs x0 x1).Sublist vs :=
  List.filter_sublist

theorem combVf_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 xlast : ℕ) :
    (combVf G vs x0 x1 xlast).Sublist vs :=
  List.filter_sublist.trans (List.filter_sublist.trans List.filter_sublist)

theorem length_combRparts (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 xlast : ℕ) :
    (combRparts G vs x0 x1 xlast).length = (combCparts G vs x0 x1 xlast).length - 1 + 1 := by
  simp only [combRparts, List.length_append, List.length_map, List.length_range,
    List.length_singleton]

theorem getD_combRparts_of_lt (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 xlast i : ℕ)
    (hi : i < (combCparts G vs x0 x1 xlast).length - 1) :
    (combRparts G vs x0 x1 xlast).getD i [] =
      let Cparts := combCparts G vs x0 x1 xlast
      let ci := (Cparts.getD i []).headD 0
      let cnext := (Cparts.getD (i + 1) []).headD 0
      (closedNbr G vs ci).filter fun w => !(closedNbr G vs cnext).contains w := by
  have hlt : i < (combRparts G vs x0 x1 xlast).length := by rw [length_combRparts]; omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [combRparts]
  rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]

theorem getD_combRparts_last (G : Cslib.Complexity.Graph) (vs : List ℕ) (x0 x1 xlast : ℕ) :
    (combRparts G vs x0 x1 xlast).getD ((combCparts G vs x0 x1 xlast).length - 1) [] =
      let Cparts := combCparts G vs x0 x1 xlast
      let Call := Cparts.flatten
      let Vp := combVp G vs x0 x1
      let clast := (Cparts.getD (Cparts.length - 1) []).headD 0
      let CandLast := (closedNbr G vs clast).filter fun w => !Vp.contains w && !Call.contains w
      CandLast.filter fun w =>
        let K := compOf G CandLast w
        isTPBool G K && K.all fun y => vs.all fun z =>
          if Vp.contains z || Call.contains z then G.adjBool y z
          else if K.contains z then true else !G.adjBool y z := by
  have hlt : (combCparts G vs x0 x1 xlast).length - 1 < (combRparts G vs x0 x1 xlast).length := by
    rw [length_combRparts]; omega
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [combRparts]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]

/-- Executable validator checking EVERY axiom of `CombDecomp (inducedVerts G vs)` on
`(Cparts, Rparts, Vp, Vf)`. -/
@[expose] def isValidComb (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (Cparts Rparts : List (List ℕ)) (Vp Vf : List ℕ) : Bool :=
  let l := Cparts.length
  let Call := Cparts.flatten
  let Rall := Rparts.flatten
  decide (1 ≤ l) &&
  decide (Rparts.length = l) &&
  Cparts.all (fun Ci =>
    decide (1 ≤ Ci.length) &&
    let u := Ci.headD 0
    vs.contains u && vs.all fun v => decide (Ci.contains v = isTrueTwin G vs u v)) &&
  (List.range l).all (fun i => (List.range l).all fun j =>
    decide (i = j) || !(Cparts.getD i []).any fun x => (Cparts.getD j []).contains x) &&
  Call.all (fun x => Call.all fun y => decide (x = y) || G.adjBool x y) &&
  Rparts.all (fun Ri =>
    decide (1 ≤ Ri.length) && isTPBool G Ri && isModuleBool G vs Ri) &&
  (List.range l).all (fun i => (List.range l).all fun j =>
    decide (i = j) || (Rparts.getD i []).all fun x => (Rparts.getD j []).all fun y =>
      decide (x ≠ y) && !G.adjBool x y) &&
  !Call.any (fun x => Rall.contains x) &&
  (List.range l).all (fun i => (List.range l).all fun j =>
    (Cparts.getD i []).all fun x => (Rparts.getD j []).all fun y =>
      decide (G.adjBool x y = decide (i ≤ j))) &&
  !Vp.any (fun x => Vf.contains x) &&
  !Vp.any (fun x => Call.contains x || Rall.contains x) &&
  !Vf.any (fun x => Call.contains x || Rall.contains x) &&
  Call.all (fun x => vs.all fun w =>
    Call.contains w || Rall.contains w ||
    decide (G.adjBool x w = (Vp.contains w || Vf.contains w))) &&
  Rall.all (fun y => vs.all fun w =>
    Call.contains w || Rall.contains w ||
    decide (G.adjBool y w = Vp.contains w))

/-- Introduction rule for `isValidComb = true` from its 14 semantic conditions. -/
theorem isValidComb_of (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (Cparts Rparts : List (List ℕ)) (Vp Vf : List ℕ)
    (hl1 : 1 ≤ Cparts.length)
    (hRlen : Rparts.length = Cparts.length)
    (hCcrit : ∀ Ci ∈ Cparts, 1 ≤ Ci.length ∧ Ci.headD 0 ∈ vs ∧
      ∀ v ∈ vs, Ci.contains v = isTrueTwin G vs (Ci.headD 0) v)
    (hCdisj : ∀ i < Cparts.length, ∀ j < Cparts.length,
      i = j ∨ ∀ x ∈ Cparts.getD i [], x ∉ Cparts.getD j [])
    (hCclq : ∀ x ∈ Cparts.flatten, ∀ y ∈ Cparts.flatten, x = y ∨ G.toSimpleGraph.Adj x y)
    (hRprop : ∀ Ri ∈ Rparts, (1 ≤ Ri.length ∧ isTPBool G Ri = true) ∧
      isModuleBool G vs Ri = true)
    (hRdisj : ∀ i < Cparts.length, ∀ j < Cparts.length, i = j ∨
      ∀ x ∈ Rparts.getD i [], ∀ y ∈ Rparts.getD j [], x ≠ y ∧ ¬ G.toSimpleGraph.Adj x y)
    (hCRdisj : ∀ x ∈ Cparts.flatten, x ∉ Rparts.flatten)
    (hadjCR : ∀ i < Cparts.length, ∀ j < Cparts.length,
      ∀ x ∈ Cparts.getD i [], ∀ y ∈ Rparts.getD j [], G.adjBool x y = decide (i ≤ j))
    (hVpVf : ∀ x ∈ Vp, x ∉ Vf)
    (hVpCR : ∀ x ∈ Vp, x ∉ Cparts.flatten ∧ x ∉ Rparts.flatten)
    (hVfCR : ∀ x ∈ Vf, x ∉ Cparts.flatten ∧ x ∉ Rparts.flatten)
    (hextC : ∀ x ∈ Cparts.flatten, ∀ w ∈ vs,
      (w ∈ Cparts.flatten ∨ w ∈ Rparts.flatten) ∨
        G.adjBool x w = (Vp.contains w || Vf.contains w))
    (hextR : ∀ y ∈ Rparts.flatten, ∀ w ∈ vs,
      (w ∈ Cparts.flatten ∨ w ∈ Rparts.flatten) ∨ G.adjBool y w = Vp.contains w) :
    isValidComb G vs Cparts Rparts Vp Vf = true := by
  simp only [isValidComb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    not_exists, not_and, not_or, List.contains_iff_mem, Graph.adjBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hRlen⟩, hCcrit⟩, hCdisj⟩, hCclq⟩, hRprop⟩, hRdisj⟩,
    hCRdisj⟩, hadjCR⟩, hVpVf⟩, hVpCR⟩, hVfCR⟩, hextC⟩, hextR⟩

/-- Soundness of `isValidComb`: if `isValidComb` returns `true` on sublists of `vs`, we obtain a
genuine `CombDecomp (inducedVerts G vs)` with exact `Clist` and `Rlist` size lists. -/
theorem combDecomp_of_isValidComb (G : Cslib.Complexity.Graph) {vs : List ℕ} (hnd : vs.Nodup)
    {Cparts Rparts : List (List ℕ)} {Vp Vf : List ℕ}
    (hCsub : ∀ Ci ∈ Cparts, Ci.Sublist vs) (hRsub : ∀ Ri ∈ Rparts, Ri.Sublist vs)
    (hval : isValidComb G vs Cparts Rparts Vp Vf = true) :
    let Cset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Cparts.flatten}
    let Rset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Rparts.flatten}
    ∃ D : CombDecomp (inducedVerts G vs) Cset Rset,
      D.l = Cparts.length ∧
      (∀ (i : Fin D.l) (x : {v : ℕ // v ∈ vs}),
        x ∈ D.Cpart i ↔ x.1 ∈ Cparts.getD i.val []) ∧
      (∀ (i : Fin D.l) (x : {v : ℕ // v ∈ vs}),
        x ∈ D.Rpart i ↔ x.1 ∈ Rparts.getD i.val []) ∧
      Cparts.map List.length = D.Clist.map Finset.card ∧
      Rparts.map List.length = D.Rlist.map Finset.card := by
  classical
  intro Cset Rset
  simp only [isValidComb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists,
    not_and, List.contains_iff_mem, Graph.adjBool_eq_true_iff] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hRlen⟩, hCcrit⟩, hCdisj⟩, hCclq⟩, hRprop⟩, hRdisj⟩,
    hCRdisj⟩, hadjCR⟩, hVpVf⟩, hVpCR⟩, hVfCR⟩, hextC⟩, hextR⟩
  have hgetC_mem : ∀ i : Fin Cparts.length, Cparts.getD i.val [] ∈ Cparts := fun i ↦ by
    rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt
  have hgetR_mem : ∀ i : Fin Cparts.length, Rparts.getD i.val [] ∈ Rparts := fun i ↦ by
    have hi : i.val < Rparts.length := by omega
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hC_eq : Cset =
      ⋃ i : Fin Cparts.length, {x : {v : ℕ // v ∈ vs} | x.1 ∈ Cparts.getD i.val []} := by
    ext x
    simp only [Cset, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_flatten]
    constructor
    · rintro ⟨Ci, hCi, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hCi
      exact ⟨⟨i, hi⟩, by rwa [List.getD_eq_getElem _ _ hi]⟩
    · rintro ⟨i, hx⟩
      exact ⟨Cparts.getD i.val [], hgetC_mem i, hx⟩
  have hR_eq : Rset =
      ⋃ i : Fin Cparts.length, {x : {v : ℕ // v ∈ vs} | x.1 ∈ Rparts.getD i.val []} := by
    ext x
    simp only [Rset, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_flatten]
    constructor
    · rintro ⟨Ri, hRi, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hRi
      exact ⟨⟨i, by omega⟩, by rwa [List.getD_eq_getElem _ _ hi]⟩
    · rintro ⟨i, hx⟩
      exact ⟨Rparts.getD i.val [], hgetR_mem i, hx⟩
  let D : CombDecomp (inducedVerts G vs) Cset Rset := {
    l := Cparts.length
    hl := hl1
    Cpart := fun i ↦ {x : {v : ℕ // v ∈ vs} | x.1 ∈ Cparts.getD i.val []}
    Rpart := fun i ↦ {x : {v : ℕ // v ∈ vs} | x.1 ∈ Rparts.getD i.val []}
    Vp := {x : {v : ℕ // v ∈ vs} | x.1 ∈ Vp}
    Vf := {x : {v : ℕ // v ∈ vs} | x.1 ∈ Vf}
    disj_CR := Set.disjoint_left.mpr fun x hxC hxR ↦ hCRdisj x.1 hxC hxR
    C_clique := fun x hx y hy hne ↦ by
      rcases hCclq x.1 hx y.1 hy with heq | hadj
      · exact (hne (Subtype.ext heq)).elim
      · exact hadj
    Cpart_crit := fun i ↦ by
      obtain ⟨_, hu_vs, hall⟩ := hCcrit _ (hgetC_mem i)
      let u := (Cparts.getD i.val []).headD 0
      rw [isCriticalClique_iff_exists_eq]
      refine ⟨⟨u, hu_vs⟩, ?_⟩
      ext ⟨v, hv⟩
      simp only [Set.mem_ofPred_eq, mem_criticalCliqueOf]
      have h1 := hall v hv
      have h2 : (Cparts.getD i.val []).contains v = true ↔ isTrueTwin G vs u v = true := by
        rw [h1]
      rw [List.contains_iff_mem, isTrueTwin_eq_true_iff G hu_vs hv] at h2
      exact h2
    Cpart_disj := fun i j hne ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases hCdisj i.val i.isLt j.val j.isLt with heq | hno
      · exact hne (Fin.ext heq)
      · exact hno x.1 hxi hxj
    C_eq := hC_eq
    Rpart_nonempty := fun i ↦ by
      obtain ⟨⟨hpos, _⟩, _⟩ := hRprop _ (hgetR_mem i)
      cases hRi : Rparts.getD i.val [] with
      | nil => rw [hRi] at hpos; simp at hpos
      | cons a t =>
        have ha : a ∈ Rparts.getD i.val [] := hRi ▸ List.mem_cons_self
        exact ⟨⟨a, (hRsub _ (hgetR_mem i)).subset ha⟩, List.mem_cons_self⟩
    Rpart_disj := fun i j hne ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases hRdisj i.val i.isLt j.val j.isLt with heq | hno
      · exact hne (Fin.ext heq)
      · exact (hno x.1 hxi x.1 hxj).1 rfl
    Rpart_nonadj := fun {i j} hne u hu v hv hadj ↦ by
      rcases hRdisj i.val i.isLt j.val j.isLt with heq | hno
      · exact hne (Fin.ext heq)
      · exact (hno u.1 hu v.1 hv).2 hadj
    Rpart_tp := fun i ↦ by
      obtain ⟨⟨_, htp_b⟩, _⟩ := hRprop _ (hgetR_mem i)
      let hiso : inducedVerts G (Rparts.getD i.val []) ≃g
          (inducedVerts G vs).induce {x : {v : ℕ // v ∈ vs} | x.1 ∈ Rparts.getD i.val []} := {
        toFun := fun x ↦ ⟨⟨x.1, (hRsub _ (hgetR_mem i)).subset x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
      exact ((isTPBool_eq_true_iff G _).mp htp_b).of_embedding hiso.symm.toEmbedding
    Rpart_mod := fun i ↦ by
      obtain ⟨_, hmod_b⟩ := hRprop _ (hgetR_mem i)
      exact (isModuleBool_eq_true_iff G (hRsub _ (hgetR_mem i)).subset).mp hmod_b
    R_eq := hR_eq
    adj_C_R := fun i x hx j y hy ↦ by
      have h1 := hadjCR i.val i.isLt j.val j.isLt x.1 hx y.1 hy
      have h2 : G.adjBool x.1 y.1 = true ↔ decide (i.val ≤ j.val) = true := by rw [h1]
      rw [Graph.adjBool_eq_true_iff, decide_eq_true_eq] at h2
      exact h2
    disj_Vp_Vf := Set.disjoint_left.mpr fun x h1 h2 ↦ hVpVf x.1 h1 h2
    disj_Vp_CR := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have := hVpCR x.1 h1
      rcases h2 with hC | hR
      · exact this (Or.inl hC)
      · exact this (Or.inr hR)
    disj_Vf_CR := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have := hVfCR x.1 h1
      rcases h2 with hC | hR
      · exact this (Or.inl hC)
      · exact this (Or.inr hR)
    ext_C := fun x hx ↦ by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, not_or]
      constructor
      · rintro ⟨⟨hwC, hwR⟩, hxw⟩
        rcases hextC x.1 hx w.1 w.2 with (h1 | h2) | h3
        · exact (hwC h1).elim
        · exact (hwR h2).elim
        · have : G.adjBool x.1 w.1 = true := (Graph.adjBool_eq_true_iff G _ _).mpr hxw
          rw [h3] at this
          simpa [Bool.or_eq_true, List.contains_iff_mem] using this
      · rintro (hVp | hVf)
        · have hwCR : w.1 ∉ Cparts.flatten ∧ w.1 ∉ Rparts.flatten :=
            not_or.mp (hVpCR w.1 hVp)
          refine ⟨hwCR, ?_⟩
          rcases hextC x.1 hx w.1 w.2 with (h1 | h2) | h3
          · exact (hwCR.1 h1).elim
          · exact (hwCR.2 h2).elim
          · have : (Vp.contains w.1 || Vf.contains w.1) = true := by simp [hVp]
            rw [← h3] at this
            exact (Graph.adjBool_eq_true_iff G _ _).mp this
        · have hwCR : w.1 ∉ Cparts.flatten ∧ w.1 ∉ Rparts.flatten :=
            not_or.mp (hVfCR w.1 hVf)
          refine ⟨hwCR, ?_⟩
          rcases hextC x.1 hx w.1 w.2 with (h1 | h2) | h3
          · exact (hwCR.1 h1).elim
          · exact (hwCR.2 h2).elim
          · have : (Vp.contains w.1 || Vf.contains w.1) = true := by simp [hVf]
            rw [← h3] at this
            exact (Graph.adjBool_eq_true_iff G _ _).mp this
    ext_R := fun y hy ↦ by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, not_or]
      constructor
      · rintro ⟨⟨hwC, hwR⟩, hyw⟩
        rcases hextR y.1 hy w.1 w.2 with (h1 | h2) | h3
        · exact (hwC h1).elim
        · exact (hwR h2).elim
        · have : G.adjBool y.1 w.1 = true := (Graph.adjBool_eq_true_iff G _ _).mpr hyw
          rw [h3] at this
          simpa [List.contains_iff_mem] using this
      · intro hVp
        have hwCR : w.1 ∉ Cparts.flatten ∧ w.1 ∉ Rparts.flatten :=
          not_or.mp (hVpCR w.1 hVp)
        refine ⟨hwCR, ?_⟩
        rcases hextR y.1 hy w.1 w.2 with (h1 | h2) | h3
        · exact (hwCR.1 h1).elim
        · exact (hwCR.2 h2).elim
        · have : Vp.contains w.1 = true := List.contains_iff_mem.mpr hVp
          rw [← h3] at this
          exact (Graph.adjBool_eq_true_iff G _ _).mp this }
  have hCmap : Cparts.map List.length = D.Clist.map Finset.card := by
    refine List.ext_getElem
      (by rw [List.length_map, List.length_map, D.length_Clist]) fun i hi1 hi2 ↦ ?_
    have hi : i < Cparts.length := by simpa using hi1
    simp only [List.getElem_map]
    rw [D.card_getElem_Clist i (by simpa using hi2)]
    have hsubi : (Cparts.getD i []).Sublist vs := hCsub _ (hgetC_mem ⟨i, hi⟩)
    rw [show D.Cpart ⟨i, D.length_Clist ▸ (by simpa using hi2)⟩ =
        {x : {v // v ∈ vs} | x.1 ∈ Cparts.getD i []} from rfl,
      ncard_sublist_eq_length hsubi hnd, List.getD_eq_getElem _ _ hi]
  have hRmap : Rparts.map List.length = D.Rlist.map Finset.card := by
    refine List.ext_getElem
      (by rw [List.length_map, List.length_map, D.length_Rlist, hRlen]) fun i hi1 hi2 ↦ ?_
    have hi_lt : i < Cparts.length := by
      rw [List.length_map, D.length_Rlist] at hi2; exact hi2
    simp only [List.getElem_map]
    rw [D.card_getElem_Rlist i (by simpa using hi2)]
    have hsubi : (Rparts.getD i []).Sublist vs := hRsub _ (hgetR_mem ⟨i, hi_lt⟩)
    rw [show D.Rpart ⟨i, D.length_Rlist ▸ (by simpa using hi2)⟩ =
        {x : {v // v ∈ vs} | x.1 ∈ Rparts.getD i []} from rfl,
      ncard_sublist_eq_length hsubi hnd, List.getD_eq_getElem _ _ (by omega)]
  exact ⟨D, rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, hCmap, hRmap⟩


end Papers.arxiv_2306_16899

end
