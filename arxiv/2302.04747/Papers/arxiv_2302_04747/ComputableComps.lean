module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.ComputableTrace

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Weakly Connected Components and Directed Separator (Corollary 4)

This module certifies two core polynomial-time graph subroutines under
`Turing.MultiTapeTM.ComputableInPolyTime`:

1. **Weakly connected components after vertex removal (`weakCompsAfter`)**: computes the exact
   partition of `G \ S` into weakly connected components via `|V|`-round minimum-label propagation.
2. **Polynomial-time Directed Separator (`findDirectedSeparator`, Corollary 4)**: given a planar
   digraph `G`, root `r`, non-negative integer edge costs, and vertex weights, runs `multiBFS`,
   searches all vertex triples `(v₁, v₂, v₃)` via `traceBfs` and `weakCompsAfter`, and returns a
   3-shortest-path partial arborescence half-weight separator.

## Main definitions

* `Papers.arxiv_2302_04747.weakCompsAfter`: weakly connected components of `G \ S`.
* `Papers.arxiv_2302_04747.findDirectedSeparator`: polynomial-time Corollary 4 separator finder.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_weakCompsAfter`,
  `Papers.arxiv_2302_04747.weakCompsAfter_spec`: polynomial-time certificate and exact
  equivalence with `weakComponentsAfterRemoval`.
* `Papers.arxiv_2302_04747.computableInPolyTime_findDirectedSeparator`,
  `Papers.arxiv_2302_04747.findDirectedSeparator_spec`: polynomial-time Corollary 4.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Reusable Polynomial-Time Combinator Helpers -/

/-- Binary natural equality (`==`) is computable in polynomial time. -/
theorem natBeqPoly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool := by
  have h1 := ComputableInPolyTime.binary_le.comp (hf.prod hg)
  have h2 := ComputableInPolyTime.binary_le.comp (hg.prod hf)
  exact (h1.ite h2 (ComputableInPolyTime.const false)).of_enc_eq fun x => by
    by_cases h : f x = g x
    · simp [h]
    · by_cases hle : f x ≤ g x
      · have hgt : ¬ (g x ≤ f x) := fun h' => h (le_antisymm hle h')
        simp [h, hle, hgt]
      · simp [h, hle]

/-- Binary natural `min` is computable in polynomial time. -/
theorem natMinPoly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encNat := by
  have hle := ComputableInPolyTime.binary_le.comp (hf.prod hg)
  exact (hle.ite hf hg).of_enc_eq fun x => by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, le_of_not_ge h]

/-- Binary natural `max` is computable in polynomial time. -/
theorem natMaxPoly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encNat := by
  have hle := ComputableInPolyTime.binary_le.comp (hf.prod hg)
  exact (hle.ite hg hf).of_enc_eq fun x => by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, le_of_not_ge h]

/-- Boolean negation is computable in polynomial time. -/
theorem boolNotPoly {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  (hf.ite (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)).of_enc_eq fun x =>
    by cases f x <;> rfl

/-- Boolean conjunction is computable in polynomial time. -/
theorem boolAndPoly {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  (hf.ite hg (ComputableInPolyTime.const false)).of_enc_eq fun x =>
    by cases f x <;> rfl

/-! ### Weakly Connected Components After Vertex Removal (`weakCompsAfter`) -/

/-- One undirected edge relaxation step for minimum-label component propagation. -/
@[expose] def compRelaxEdge (rem lbl : List ℕ) (v cur : ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.1 == v then
    if decide (rem.idxOf e.2 < lbl.length) then min cur (lbl.getD (rem.idxOf e.2) 0) else cur
  else if e.2 == v then
    if decide (rem.idxOf e.1 < lbl.length) then min cur (lbl.getD (rem.idxOf e.1) 0) else cur
  else cur

/-- `compRelaxEdge` is computable in polynomial time. -/
theorem computableInPolyTime_compRelaxEdge :
    ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        compRelaxEdge p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat)
        (encPair encNat encNat))
      encNat := by
  unfold compRelaxEdge
  let encP := encPair (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat
  have hp := ComputableInPolyTime.fst encP (encPair encNat encNat)
  have he := ComputableInPolyTime.snd encP (encPair encNat encNat)
  have hcur := hp.snd'
  have hv := hp.fst'.snd'
  have hlbl := hp.fst'.fst'.snd'
  have hrem := hp.fst'.fst'.fst'
  have hc1 := natBeqPoly he.fst' hv
  have hc2 := natBeqPoly he.snd' hv
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hlbl)
  have hidx2 := ComputableInPolyTime.idxOfWithInput hrem he.snd'
  have hidx1 := ComputableInPolyTime.idxOfWithInput hrem he.fst'
  have hlt2 := ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.unary_to_binary.comp hidx2).prod hlen)
  have hlt1 := ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.unary_to_binary.comp hidx1).prod hlen)
  have hlu2 := ComputableInPolyTime.listGetDWithInput hlbl hidx2 0
  have hlu1 := ComputableInPolyTime.listGetDWithInput hlbl hidx1 0
  exact hc1.ite (hlt2.ite (natMinPoly hcur hlu2) hcur)
    (hc2.ite (hlt1.ite (natMinPoly hcur hlu1) hcur) hcur)

/-- One relaxation round of minimum-label component propagation across all vertices in `rem`. -/
@[expose] def compStep (rem : List ℕ) (delEdges : List (ℕ × ℕ)) (lbl : List ℕ) : List ℕ :=
  (List.range rem.length).map fun i =>
    delEdges.foldl (compRelaxEdge rem lbl (rem.getD i 0))
      (if decide (i < lbl.length) then lbl.getD i 0 else rem.getD i 0)

/-- Length of `compStep` equals `rem.length`. -/
@[simp] theorem length_compStep (rem : List ℕ) (delEdges : List (ℕ × ℕ)) (lbl : List ℕ) :
    (compStep rem delEdges lbl).length = rem.length := by
  simp [compStep]

/-- Every output of `compRelaxEdge` is either `cur` or an element of `lbl`. -/
private theorem compRelaxEdge_mem (rem lbl : List ℕ) (v cur : ℕ) (e : ℕ × ℕ) :
    compRelaxEdge rem lbl v cur e = cur ∨ compRelaxEdge rem lbl v cur e ∈ lbl := by
  dsimp only [compRelaxEdge]
  split_ifs with h1 hlt2 h2 hlt1
  · rcases min_choice cur (lbl.getD (rem.idxOf e.2) 0) with h | h
    · exact Or.inl h
    · rw [h, List.getD_eq_getElem _ _ (decide_eq_true_eq.mp hlt2)]
      exact Or.inr (List.getElem_mem (decide_eq_true_eq.mp hlt2))
  · exact Or.inl rfl
  · rcases min_choice cur (lbl.getD (rem.idxOf e.1) 0) with h | h
    · exact Or.inl h
    · rw [h, List.getD_eq_getElem _ _ (decide_eq_true_eq.mp hlt1)]
      exact Or.inr (List.getElem_mem (decide_eq_true_eq.mp hlt1))
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `compStep` is computable in polynomial time. -/
theorem computableInPolyTime_compStep :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => compStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat))
      (encList encNat) := by
  unfold compStep
  let encIn := encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat)
  have hlist : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => List.range p.1.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp
        ((ComputableInPolyTime.fst (encPair (encList encNat) (encList (encPair encNat encNat)))
          (encList encNat)).fst'))
  have hbody : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        q.1.1.2.foldl (compRelaxEdge q.1.1.1 q.1.2 (q.1.1.1.getD q.2 0))
          (if decide (q.2 < q.1.2.length) then q.1.2.getD q.2 0 else q.1.1.1.getD q.2 0))
      (encPair encIn encUnary) encNat := by
    let encQ := encPair encIn encUnary
    have hq1 := ComputableInPolyTime.fst encIn encUnary
    have hq2 := ComputableInPolyTime.snd encIn encUnary
    have hrem := hq1.fst'.fst'
    have hedges := hq1.fst'.snd'
    have hlbl := hq1.snd'
    have hv := ComputableInPolyTime.listGetDWithInput hrem hq2 0
    have hcond := ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.unary_to_binary.comp hq2).prod
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp hlbl)))
    have hinit := hcond.ite (ComputableInPolyTime.listGetDWithInput hlbl hq2 0) hv
    have hpar := (hrem.prod hlbl).prod hv
    refine ComputableInPolyTime.foldlWith
      (step := fun par cur e => compRelaxEdge par.1.1 par.1.2 par.2 cur e)
      hpar hedges hinit computableInPolyTime_compRelaxEdge
      (B := fun q => (encQ q).length + 1)
      (PolyBounded.of_forall_le 1 1 fun q => by simp only [one_mul, pow_one, encQ]; omega)
      (fun q i _ => ?_)
    have hmem : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
        l.foldl (compRelaxEdge q.1.1.1 q.1.2 (q.1.1.1.getD q.2 0)) init = init ∨
        l.foldl (compRelaxEdge q.1.1.1 q.1.2 (q.1.1.1.getD q.2 0)) init ∈ q.1.2 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro init; exact Or.inl rfl
      | append_singleton xs x ihx =>
        intro init
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases compRelaxEdge_mem q.1.1.1 q.1.2 (q.1.1.1.getD q.2 0) _ x with h | h
        · rw [h]; exact ihx init
        · exact Or.inr h
    change (encNat ((q.1.1.2.take i).foldl
      (compRelaxEdge q.1.1.1 q.1.2 (q.1.1.1.getD q.2 0))
      (if decide (q.2 < q.1.2.length) then q.1.2.getD q.2 0 else q.1.1.1.getD q.2 0))).length ≤
        (encQ q).length + 1
    have hrem_le : (encList encNat q.1.1.1).length ≤ (encQ q).length := by
      simp only [encQ, encIn, length_encPair]; omega
    have hlbl_le : (encList encNat q.1.2).length ≤ (encQ q).length := by
      simp only [encQ, encIn, length_encPair]; omega
    rcases hmem (q.1.1.2.take i) _ with heq | hlbl_mem
    · rw [heq]
      by_cases hlt : q.2 < q.1.2.length
      · simp only [hlt, decide_true, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ hlt]
        exact ((length_enc_le_of_mem_encList encNat (List.getElem_mem hlt)).trans hlbl_le).trans
          (Nat.le_succ _)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt2 : q.2 < q.1.1.1.length
        · rw [List.getD_eq_getElem _ _ hlt2]
          exact ((length_enc_le_of_mem_encList encNat (List.getElem_mem hlt2)).trans hrem_le).trans
            (Nat.le_succ _)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt2)]
          simp
    · exact ((length_enc_le_of_mem_encList encNat hlbl_mem).trans hlbl_le).trans (Nat.le_succ _)
  exact ComputableInPolyTime.mapWithInput hlist hbody

/-- `|rem|` rounds of minimum-label propagation for weakly connected components. -/
@[expose] def compLabels (rem : List ℕ) (delEdges : List (ℕ × ℕ)) : List ℕ :=
  (compStep rem delEdges)^[rem.length] rem

/-- Every entry produced by any iterate of `compStep` belongs to `rem`, and the length stays
`rem.length`. -/
private theorem compLabels_iter_mem (rem : List ℕ) (delEdges : List (ℕ × ℕ)) (k : ℕ) :
    ((compStep rem delEdges)^[k] rem).length = rem.length ∧
    ∀ x ∈ (compStep rem delEdges)^[k] rem, x ∈ rem := by
  induction k with
  | zero => exact ⟨rfl, fun _ h => h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨length_compStep _ _ _, fun x hx => ?_⟩
    simp only [compStep, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hmem : ∀ (l : List (ℕ × ℕ)) (init : ℕ), init ∈ rem →
        l.foldl (compRelaxEdge rem ((compStep rem delEdges)^[k] rem) (rem.getD i 0)) init ∈
          rem := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro init h; exact h
      | append_singleton xs y ihy =>
        intro init hinit
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases compRelaxEdge_mem rem ((compStep rem delEdges)^[k] rem) (rem.getD i 0) _ y with
          h | h
        · rw [h]; exact ihy init hinit
        · exact ih.2 _ h
    refine hmem delEdges _ ?_
    have hi' : i < ((compStep rem delEdges)^[k] rem).length := by rw [ih.1]; exact hi
    simp only [hi', decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hi']
    exact ih.2 _ (List.getElem_mem hi')

/-- `compLabels` is computable in polynomial time. -/
theorem computableInPolyTime_compLabels :
    ComputableInPolyTime
      (fun p : List ℕ × List (ℕ × ℕ) => compLabels p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encList encNat) := by
  unfold compLabels
  let encIn := encPair (encList encNat) (encList (encPair encNat encNat))
  have hcount : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => p.1.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat)))
  have hinit : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => p.1)
      encIn (encList encNat) :=
    ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))
  refine ComputableInPolyTime.iterateWith
    (encIn := encIn) (encState := encList encNat) (encPar := encIn)
    (step := fun par => compStep par.1 par.2)
    ComputableInPolyTime.id' hcount hinit computableInPolyTime_compStep
    (bound := fun p => 3 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 3 2 fun _ => le_rfl)
    (fun p k _ => ?_)
  obtain ⟨hlen, hmem⟩ := compLabels_iter_mem p.1 p.2 k
  have hrem_le : (encList encNat p.1).length ≤ (encIn p).length := by
    simp only [encIn, length_encPair]; omega
  have hlen_le : p.1.length ≤ (encIn p).length :=
    (length_le_length_encList encNat p.1).trans hrem_le
  have hL := length_encList_le_of_forall encNat ((compStep p.1 p.2)^[k] p.1) fun x hx =>
    (length_enc_le_of_mem_encList encNat (hmem x hx)).trans hrem_le
  change (encList encNat ((compStep p.1 p.2)^[k] p.1)).length ≤ 3 * ((encIn p).length + 1) ^ 2
  rw [hlen] at hL
  have hm1 : p.1.length * (2 * (encIn p).length + 1) ≤
      ((encIn p).length + 1) * (3 * ((encIn p).length + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : ((encIn p).length + 1) * (3 * ((encIn p).length + 1)) =
      3 * ((encIn p).length + 1) ^ 2 := by
    rw [pow_two, ← Nat.mul_assoc, Nat.mul_comm ((encIn p).length + 1) 3, Nat.mul_assoc]
  exact hL.trans (hm1.trans hsq.le)

/-- Partition of `verts \ S` into weakly connected components under undirected edges `edges`. -/
@[expose] def weakCompsAfter (verts : List ℕ) (edges : List (ℕ × ℕ)) (S : List ℕ) :
    List (List ℕ) :=
  let rem := verts.filter fun v => !memNat v S
  let delEdges := edges.filter fun e => !memNat e.1 S && !memNat e.2 S
  let lbl := compLabels rem delEdges
  (dedupNat lbl).map fun r => rem.filter fun v => lbl.getD (rem.idxOf v) 0 == r

/-- `weakCompsAfter` is computable in polynomial time. -/
theorem computableInPolyTime_weakCompsAfter :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => weakCompsAfter p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat))
      (encList (encList encNat)) := by
  unfold weakCompsAfter
  let encIn :=
    encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat)
  have hverts := (ComputableInPolyTime.fst _ _).fst' (encIn := encIn)
  have hedges := (ComputableInPolyTime.fst _ _).snd' (encIn := encIn)
  have hS := ComputableInPolyTime.snd (encPair (encList encNat) (encList (encPair encNat encNat)))
    (encList encNat)
  have hrem : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => p.1.1.filter fun v => !memNat v p.2)
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWithInput hverts
      (boolNotPoly (computableInPolyTime_memNat.comp
        ((ComputableInPolyTime.snd encIn encNat).prod
          (hS.comp (ComputableInPolyTime.fst encIn encNat)))))
  have hdel : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ =>
        p.1.2.filter fun e => !memNat e.1 p.2 && !memNat e.2 p.2)
      encIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.filterWithInput hedges
      (boolAndPoly
        (boolNotPoly (computableInPolyTime_memNat.comp
          (((ComputableInPolyTime.snd encIn (encPair encNat encNat)).fst').prod
            (hS.comp (ComputableInPolyTime.fst encIn (encPair encNat encNat))))))
        (boolNotPoly (computableInPolyTime_memNat.comp
          (((ComputableInPolyTime.snd encIn (encPair encNat encNat)).snd').prod
            (hS.comp (ComputableInPolyTime.fst encIn (encPair encNat encNat)))))))
  have hlbl := computableInPolyTime_compLabels.comp (hrem.prod hdel)
  have hreps := computableInPolyTime_dedupNat.comp hlbl
  have hbody : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        let rem := q.1.1.1.filter fun v => !memNat v q.1.2
        let delEdges := q.1.1.2.filter fun e => !memNat e.1 q.1.2 && !memNat e.2 q.1.2
        let lbl := compLabels rem delEdges
        rem.filter fun v => lbl.getD (rem.idxOf v) 0 == q.2)
      (encPair encIn encNat) (encList encNat) := by
    let encQ := encPair encIn encNat
    have hq1 := ComputableInPolyTime.fst encIn encNat
    have hq2 := ComputableInPolyTime.snd encIn encNat
    have hrem' := hrem.comp hq1
    have hlbl' := hlbl.comp hq1
    refine ComputableInPolyTime.filterWithInput hrem' ?_
    have hr1 := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    have hlu := ComputableInPolyTime.listGetDWithInput (hlbl'.comp hr1)
      (ComputableInPolyTime.idxOfWithInput (hrem'.comp hr1) hv) 0
    exact natBeqPoly hlu (hq2.comp hr1)
  exact ComputableInPolyTime.mapWithInput hreps hbody

/-- Helper: `idxOf` on a duplicate-free list recovers exact position. -/
private theorem idxOf_getElem_nodup {l : List ℕ} (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (hnd.getElem_inj_iff (i := l.idxOf l[i]) (j := i) (hi := hlt) (hj := hi)).mp
    (List.getElem_idxOf hlt)

/-- Length of `uwalkVertices` equals `p.length + 1`. -/
private theorem length_uwalkVertices {G : Graph} (u : ℕ) (p : List (Dart G)) :
    (uwalkVertices G u p).length = p.length + 1 := by
  induction p generalizing u with
  | nil => simp [uwalkVertices_nil]
  | cons d ds ih => simp [uwalkVertices_cons, ih]

/-- Exact correctness of `weakCompsAfter`: on any duplicate-free vertex list `verts` containing all
endpoints of `edges`, `weakCompsAfter verts edges S` produces a duplicate-free list of nonempty
duplicate-free vertex lists whose `.toFinset` images equal `weakComponentsAfterRemoval G S.toFinset`
with no duplicate components. -/
theorem weakCompsAfter_spec (verts : List ℕ) (edges : List (ℕ × ℕ)) (S : List ℕ)
    (hnd : verts.Nodup)
    (hedges : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts) :
    let G : Graph := ⟨verts, edges⟩
    let comps := weakCompsAfter verts edges S
    (∀ C ∈ comps, C.Nodup ∧ C ≠ [] ∧ C.toFinset ∈ weakComponentsAfterRemoval G S.toFinset) ∧
    (comps.map List.toFinset).Nodup ∧
    (comps.map List.toFinset).toFinset = weakComponentsAfterRemoval G S.toFinset := by
  intro G comps
  let rem := verts.filter fun v => !memNat v S
  let delEdges := edges.filter fun e => !memNat e.1 S && !memNat e.2 S
  let lbl := compLabels rem delEdges
  have hrem_nd : rem.Nodup := hnd.filter _
  have hrem_mem : ∀ v, v ∈ rem ↔ v ∈ vertexFinset G \ S.toFinset := by
    intro v
    simp only [rem, List.mem_filter, Bool.not_eq_true', Finset.mem_sdiff, mem_vertexFinset, G,
      List.mem_toFinset]
    constructor
    · rintro ⟨hv, hnot⟩
      exact ⟨hv, fun hS => by rw [(memNat_eq_true_iff v S).mpr hS] at hnot; cases hnot⟩
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, ?_⟩
      cases hb : memNat v S
      · rfl
      · exact (hnot ((memNat_eq_true_iff v S).mp hb)).elim
  have hdel_mem : ∀ e : ℕ × ℕ, e ∈ delEdges ↔
      ∃ idx : Fin G.edges.length, idx ∈ graphDelEdges G S.toFinset ∧ G.edges[idx] = e := by
    intro e
    simp only [delEdges, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨he, h1, h2⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      refine ⟨⟨k, hk⟩, mem_graphDelEdges.mpr ⟨?_, ?_⟩, rfl⟩
      · intro hS
        have hm := (memNat_eq_true_iff edges[k].1 S).mpr (List.mem_toFinset.mp hS)
        rw [hm] at h1; cases h1
      · intro hS
        have hm := (memNat_eq_true_iff edges[k].2 S).mpr (List.mem_toFinset.mp hS)
        rw [hm] at h2; cases h2
    · rintro ⟨idx, hidx_del, rfl⟩
      obtain ⟨h1, h2⟩ := mem_graphDelEdges.mp hidx_del
      refine ⟨List.getElem_mem idx.isLt, ?_, ?_⟩
      · cases hb : memNat edges[idx.val].1 S
        · rfl
        · exact (h1 (List.mem_toFinset.mpr ((memNat_eq_true_iff _ _).mp hb))).elim
      · cases hb : memNat edges[idx.val].2 S
        · rfl
        · exact (h2 (List.mem_toFinset.mpr ((memNat_eq_true_iff _ _).mp hb))).elim
  -- Helper: `compRelaxEdge` preserves reachability and decreases monotonically.
  have hrelax_le : ∀ (l : List (ℕ × ℕ)) (tbl : List ℕ) (v cur : ℕ),
      l.foldl (compRelaxEdge rem tbl v) cur ≤ cur := by
    intro l tbl v
    induction l with
    | nil => intro cur; exact le_rfl
    | cons e rest ih =>
      intro cur
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      dsimp only [compRelaxEdge]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
      · exact min_le_left _ _
      · exact le_rfl
      · exact le_rfl
  have hrelax_edge : ∀ (l : List (ℕ × ℕ)) (tbl : List ℕ) (v cur : ℕ) (e : ℕ × ℕ),
      e ∈ l →
      (e.1 = v → rem.idxOf e.2 < tbl.length →
        l.foldl (compRelaxEdge rem tbl v) cur ≤ tbl.getD (rem.idxOf e.2) 0) ∧
      (e.2 = v → rem.idxOf e.1 < tbl.length →
        l.foldl (compRelaxEdge rem tbl v) cur ≤ tbl.getD (rem.idxOf e.1) 0) := by
    intro l tbl v
    induction l with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
      intro cur e he
      rw [List.foldl_cons]
      rcases List.mem_cons.mp he with rfl | hrest
      · constructor
        · intro h1 hlt2
          refine (hrelax_le as tbl v _).trans ?_
          simp only [compRelaxEdge, h1, beq_self_eq_true, ↓reduceIte, hlt2, decide_true]
          exact min_le_right _ _
        · intro h2 hlt1
          refine (hrelax_le as tbl v _).trans ?_
          dsimp only [compRelaxEdge]
          by_cases h1 : e.1 = v
          · have h12 : e.2 = e.1 := h2.trans h1.symm
            rw [h12]
            simp only [h1, beq_self_eq_true, ↓reduceIte]
            rw [← h1]
            simp only [hlt1, decide_true, ↓reduceIte]
            exact min_le_right _ _
          · simp only [beq_iff_eq, h1, ↓reduceIte, h2, hlt1, decide_true]
            exact min_le_right _ _
      · exact ih _ e hrest
  -- Step 1: Soundness — every entry `lbl_k[i]` is weakly reachable from `rem[i]` in `G \ S`.
  have hsound : ∀ k (i : ℕ) (hi : i < rem.length),
      WeaklyReachable G (graphDelEdges G S.toFinset) rem[i]
        (((compStep rem delEdges)^[k] rem)[i]'(by
          rw [(compLabels_iter_mem rem delEdges k).1]; exact hi)) := by
    intro k
    induction k with
    | zero => intro i hi; exact WeaklyReachable.refl _ _ _
    | succ k ih =>
      intro i hi
      have hlen_k := (compLabels_iter_mem rem delEdges k).1
      set prev := (compStep rem delEdges)^[k] rem
      have hstep_eq : ((compStep rem delEdges)^[k + 1] rem)[i]'(by
          rw [(compLabels_iter_mem rem delEdges (k + 1)).1]; exact hi) =
          delEdges.foldl (compRelaxEdge rem prev rem[i]) (prev[i]'(by omega)) := by
        have hi_prev : i < prev.length := by omega
        simp only [Function.iterate_succ_apply', compStep, List.getElem_map, List.getElem_range]
        change delEdges.foldl (compRelaxEdge rem prev (rem.getD i 0))
          (if decide (i < prev.length) = true then prev.getD i 0 else rem.getD i 0) = _
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi_prev]
        simp only [hi_prev, decide_true, ↓reduceIte]
      rw [hstep_eq]
      have hfold_sound : ∀ (l : List (ℕ × ℕ)) (cur : ℕ),
          (∀ e ∈ l, e ∈ delEdges) →
          WeaklyReachable G (graphDelEdges G S.toFinset) rem[i] cur →
          WeaklyReachable G (graphDelEdges G S.toFinset) rem[i]
            (l.foldl (compRelaxEdge rem prev rem[i]) cur) := by
        intro l
        induction l using List.reverseRecOn with
        | nil => intro cur _ hcur; exact hcur
        | append_singleton xs e ihx =>
          intro cur hl hcur
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hcur' := ihx cur (fun y hy => hl y (List.mem_append_left _ hy)) hcur
          have he_del := hl e (by simp)
          obtain ⟨idx, hidx_del, hidx_eq⟩ := (hdel_mem e).mp he_del
          dsimp only [compRelaxEdge]
          split_ifs with h1 hlt2 h2 hlt1
          · rcases min_choice _ (prev.getD (rem.idxOf e.2) 0) with hm | hm
            · rwa [hm]
            · rw [hm]
              have he2_rem : e.2 ∈ rem := by
                have h2V := (hedges e (List.mem_filter.mp he_del).1).2
                have h2notS := (mem_graphDelEdges.mp hidx_del).2
                rw [hidx_eq] at h2notS
                exact (hrem_mem e.2).mpr
                  (Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr h2V, h2notS⟩)
              have hj : rem.idxOf e.2 < rem.length := List.idxOf_lt_length_iff.mpr he2_rem
              rw [List.getD_eq_getElem _ _ (by omega)]
              have hadj : WeakAdj G (graphDelEdges G S.toFinset) rem[i] e.2 := by
                rw [weakAdj_iff]
                exact ⟨idx, hidx_del, Or.inl ⟨by rw [hidx_eq]; exact beq_iff_eq.mp h1,
                  by rw [hidx_eq]⟩⟩
              have hstep_wr : WeaklyReachable G (graphDelEdges G S.toFinset) rem[i] e.2 := by
                rw [weaklyReachable_iff]; exact Relation.ReflTransGen.single hadj
              have hih : WeaklyReachable G (graphDelEdges G S.toFinset) e.2
                  (prev[rem.idxOf e.2]'(by omega)) := by
                have h := ih (rem.idxOf e.2) hj
                rwa [List.getElem_idxOf hj] at h
              exact hstep_wr.trans hih
          · exact hcur'
          · rcases min_choice _ (prev.getD (rem.idxOf e.1) 0) with hm | hm
            · rwa [hm]
            · rw [hm]
              have he1_rem : e.1 ∈ rem := by
                have h1V := (hedges e (List.mem_filter.mp he_del).1).1
                have h1notS := (mem_graphDelEdges.mp hidx_del).1
                rw [hidx_eq] at h1notS
                exact (hrem_mem e.1).mpr
                  (Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr h1V, h1notS⟩)
              have hj : rem.idxOf e.1 < rem.length := List.idxOf_lt_length_iff.mpr he1_rem
              rw [List.getD_eq_getElem _ _ (by omega)]
              have hadj : WeakAdj G (graphDelEdges G S.toFinset) rem[i] e.1 := by
                rw [weakAdj_iff]
                exact ⟨idx, hidx_del, Or.inr ⟨by rw [hidx_eq],
                  by rw [hidx_eq]; exact beq_iff_eq.mp h2⟩⟩
              have hstep_wr : WeaklyReachable G (graphDelEdges G S.toFinset) rem[i] e.1 := by
                rw [weaklyReachable_iff]; exact Relation.ReflTransGen.single hadj
              have hih : WeaklyReachable G (graphDelEdges G S.toFinset) e.1
                  (prev[rem.idxOf e.1]'(by omega)) := by
                have h := ih (rem.idxOf e.1) hj
                rwa [List.getElem_idxOf hj] at h
              exact hstep_wr.trans hih
          · exact hcur'
          · exact hcur'
      exact hfold_sound delEdges _ (fun _ h => h) (ih i hi)
  -- Step 2: Completeness — if `u` is weakly reachable from `rem[i]` in `≤ k` undirected steps,
  -- then `lbl_k[i] ≤ u`.
  have hcomp_step : ∀ k (i : ℕ) (hi : i < rem.length) (u : ℕ) (p : List (Dart G)),
      IsUWalk G (graphDelEdges G S.toFinset) rem[i] u p → p.length ≤ k →
      (((compStep rem delEdges)^[k] rem)[i]'(by
        rw [(compLabels_iter_mem rem delEdges k).1]; exact hi)) ≤ u := by
    intro k
    induction k with
    | zero =>
      intro i hi u p hp hlen0
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen0)
      subst hp0
      rw [isUWalk_nil] at hp; subst hp
      exact le_rfl
    | succ k ih =>
      intro i hi u p hp hlen
      have hlen_k := (compLabels_iter_mem rem delEdges k).1
      set prev := (compStep rem delEdges)^[k] rem
      have hprev_len : prev.length = rem.length := hlen_k
      have hstep_eq : ((compStep rem delEdges)^[k + 1] rem)[i]'(by
          rw [(compLabels_iter_mem rem delEdges (k + 1)).1]; exact hi) =
          delEdges.foldl (compRelaxEdge rem prev rem[i]) (prev[i]'(by omega)) := by
        have hi_prev : i < prev.length := by omega
        simp only [Function.iterate_succ_apply', compStep, List.getElem_map, List.getElem_range]
        change delEdges.foldl (compRelaxEdge rem prev (rem.getD i 0))
          (if decide (i < prev.length) = true then prev.getD i 0 else rem.getD i 0) = _
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi_prev]
        simp only [hi_prev, decide_true, ↓reduceIte]
      rw [hstep_eq]
      cases p with
      | nil =>
        rw [isUWalk_nil] at hp; subst hp
        exact (hrelax_le delEdges prev rem[i] _).trans (ih i hi rem[i] [] (by rw [isUWalk_nil])
          (Nat.zero_le k))
      | cons step rest =>
        rcases step with ⟨eidx, dir⟩
        rw [isUWalk_cons] at hp
        obtain ⟨he_del, hsrc, hrest⟩ := hp
        have hrest_len : rest.length ≤ k := by simp at hlen; omega
        have he_mem : G.edges[eidx] ∈ delEdges := (hdel_mem _).mpr ⟨eidx, he_del, rfl⟩
        have hstep_end := hrelax_edge delEdges prev rem[i] (prev[i]'(by omega)) G.edges[eidx]
          he_mem
        have hve := Dart.edge_eq_vertices (G := G) eidx
        have hv_f : Dart.vertex (G := G) (eidx, false) = (G.edges[eidx]).1 :=
          (congrArg Prod.fst hve).symm
        have hv_t : Dart.vertex (G := G) (eidx, true) = (G.edges[eidx]).2 :=
          (congrArg Prod.snd hve).symm
        cases dir with
        | false =>
          have h1 : (G.edges[eidx]).1 = rem[i] := hv_f.symm.trans hsrc
          have h2_mem : (G.edges[eidx]).2 ∈ rem := by
            have h2V := (hedges G.edges[eidx] (List.getElem_mem eidx.isLt)).2
            have h2notS := (mem_graphDelEdges.mp he_del).2
            exact (hrem_mem _).mpr (Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr h2V, h2notS⟩)
          have hj : rem.idxOf (G.edges[eidx]).2 < rem.length :=
            List.idxOf_lt_length_iff.mpr h2_mem
          have hle1 := hstep_end.1 h1 (by omega)
          rw [List.getD_eq_getElem _ _ (by omega)] at hle1
          have hrev : Dart.vertex (G := G) (Dart.reverse (eidx, false)) = (G.edges[eidx]).2 := by
            simpa [Dart.reverse] using hv_t
          have hih := ih _ hj u rest
            (by rw [List.getElem_idxOf hj, ← hrev]; exact hrest) hrest_len
          exact hle1.trans hih
        | true =>
          have h2 : (G.edges[eidx]).2 = rem[i] := hv_t.symm.trans hsrc
          have h1_mem : (G.edges[eidx]).1 ∈ rem := by
            have h1V := (hedges G.edges[eidx] (List.getElem_mem eidx.isLt)).1
            have h1notS := (mem_graphDelEdges.mp he_del).1
            exact (hrem_mem _).mpr (Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr h1V, h1notS⟩)
          have hj : rem.idxOf (G.edges[eidx]).1 < rem.length :=
            List.idxOf_lt_length_iff.mpr h1_mem
          have hle2 := hstep_end.2 h2 (by omega)
          rw [List.getD_eq_getElem _ _ (by omega)] at hle2
          have hrev : Dart.vertex (G := G) (Dart.reverse (eidx, true)) = (G.edges[eidx]).1 := by
            simpa [Dart.reverse] using hv_f
          have hih := ih _ hj u rest
            (by rw [List.getElem_idxOf hj, ← hrev]; exact hrest) hrest_len
          exact hle2.trans hih
  -- Step 3: At `k = rem.length`, `lbl[i] = lbl[j] ↔ WeaklyReachable rem[i] rem[j]`.
  have hlbl_len : lbl.length = rem.length := (compLabels_iter_mem rem delEdges rem.length).1
  have hlbl_min : ∀ (i : ℕ) (hi : i < rem.length) (u : ℕ),
      WeaklyReachable G (graphDelEdges G S.toFinset) rem[i] u →
      lbl[i]'(by omega) ≤ u := by
    intro i hi u hwr
    obtain ⟨p, hp⟩ := weaklyReachable_iff_exists_isUWalk.mp hwr
    obtain ⟨q, hq_upath, -, -⟩ := exists_isUPath_of_isUWalk hp
    have hq := hq_upath.isUWalk
    have hqnd := hq_upath.nodup_vertices
    have hq_len : q.length ≤ rem.length := by
      have hall : ∀ (a : ℕ) (l : List (Dart G)),
          IsUWalk G (graphDelEdges G S.toFinset) a u l → a ∈ rem →
          ∀ y ∈ uwalkVertices G a l, y ∈ rem := by
        intro a l hl ha y hy
        induction l generalizing a with
        | nil => rw [uwalkVertices_nil] at hy; exact (List.mem_singleton.mp hy) ▸ ha
        | cons s ss ihs =>
          rw [isUWalk_cons] at hl; rw [uwalkVertices_cons] at hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ha
          · have hnext : s.reverse.vertex ∈ rem := by
              have hend := hedges G.edges[s.1] (List.getElem_mem s.1.isLt)
              have hns := mem_graphDelEdges.mp hl.1
              have hve := Dart.edge_eq_vertices (G := G) s.1
              rcases s with ⟨eidx, dir⟩
              cases dir with
              | false =>
                have hr : Dart.vertex (G := G) (Dart.reverse (eidx, false)) =
                    (G.edges[eidx]).2 := by
                  simpa [Dart.reverse] using (congrArg Prod.snd hve).symm
                rw [hr]
                exact (hrem_mem _).mpr
                  (Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr hend.2, hns.2⟩)
              | true =>
                have hr : Dart.vertex (G := G) (Dart.reverse (eidx, true)) = (G.edges[eidx]).1 := by
                  simpa [Dart.reverse] using (congrArg Prod.fst hve).symm
                rw [hr]
                exact (hrem_mem _).mpr
                  (Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr hend.1, hns.1⟩)
            exact ihs _ hl.2.2 hnext hy'
      have hsub : (uwalkVertices G rem[i] q).toFinset ⊆ rem.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hall rem[i] q hq (List.getElem_mem hi) x (List.mem_toFinset.mp hx))
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hqnd, List.toFinset_card_of_nodup hrem_nd,
        length_uwalkVertices] at hcard
      omega
    exact hcomp_step rem.length i hi u q hq hq_len
  have hlbl_eq_iff : ∀ (i : ℕ) (hi : i < rem.length) (j : ℕ) (hj : j < rem.length),
      lbl[i]'(by omega) = lbl[j]'(by omega) ↔
        WeaklyReachable G (graphDelEdges G S.toFinset) rem[i] rem[j] := by
    intro i hi j hj
    constructor
    · intro heq
      have h1 : WeaklyReachable G (graphDelEdges G S.toFinset) rem[i] (lbl[i]'(by omega)) :=
        hsound rem.length i hi
      have h2 : WeaklyReachable G (graphDelEdges G S.toFinset) rem[j] (lbl[j]'(by omega)) :=
        hsound rem.length j hj
      rw [heq] at h1
      exact h1.trans h2.symm
    · intro hwr
      have h1 := hlbl_min i hi (lbl[j]'(by omega)) (hwr.trans (hsound rem.length j hj))
      have h2 := hlbl_min j hj (lbl[i]'(by omega)) (hwr.symm.trans (hsound rem.length i hi))
      omega
  -- Every `r ∈ dedupNat lbl` belongs to `rem` and has `lbl[idxOf r] = r`.
  have hrep_prop : ∀ r ∈ dedupNat lbl,
      ∃ (ir : ℕ) (hir : ir < rem.length), rem[ir] = r ∧ lbl[ir]'(by omega) = r := by
    intro r hr
    have hrlbl : r ∈ lbl := (mem_dedupNat lbl r).mp hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrlbl
    have hj_rem : j < rem.length := by omega
    have hr_rem : lbl[j] ∈ rem := (compLabels_iter_mem rem delEdges rem.length).2 _ hrlbl
    have hir : rem.idxOf lbl[j] < rem.length := List.idxOf_lt_length_iff.mpr hr_rem
    have hrem_ir : rem[rem.idxOf lbl[j]]'hir = lbl[j] := List.getElem_idxOf hir
    refine ⟨rem.idxOf lbl[j], hir, hrem_ir, ?_⟩
    have hwr : WeaklyReachable G (graphDelEdges G S.toFinset) rem[j] rem[rem.idxOf lbl[j]] := by
      rw [hrem_ir]; exact hsound rem.length j hj_rem
    have hle1 : lbl[rem.idxOf lbl[j]]'(by omega) ≤ lbl[j] :=
      hlbl_min _ hir _ (by rw [hrem_ir]; exact WeaklyReachable.refl _ _ _)
    have hle2 : lbl[j] ≤ lbl[rem.idxOf lbl[j]]'(by omega) :=
      hlbl_min j hj_rem _ (hwr.trans (hsound rem.length _ hir))
    omega
  -- For any `r ∈ dedupNat lbl`, the filtered list equals `weakCompAfterRemoval G S.toFinset r`.
  have hfilt_eq : ∀ r ∈ dedupNat lbl,
      (rem.filter fun v => lbl.getD (rem.idxOf v) 0 == r).toFinset =
        weakCompAfterRemoval G S.toFinset r := by
    intro r hr
    obtain ⟨ir, hir, hr_eq, hlbl_ir⟩ := hrep_prop r hr
    ext v
    simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, mem_weakCompAfterRemoval]
    constructor
    · rintro ⟨hv_rem, hlbl_v⟩
      have hiv : rem.idxOf v < rem.length := List.idxOf_lt_length_iff.mpr hv_rem
      rw [List.getD_eq_getElem _ _ (by omega)] at hlbl_v
      have hwr := (hlbl_eq_iff _ hir _ hiv).mp (hlbl_ir.trans hlbl_v.symm)
      rw [hr_eq, List.getElem_idxOf hiv] at hwr
      exact ⟨(hrem_mem v).mp hv_rem, hwr⟩
    · rintro ⟨hv_sdiff, hwr⟩
      have hv_rem : v ∈ rem := (hrem_mem v).mpr hv_sdiff
      have hiv : rem.idxOf v < rem.length := List.idxOf_lt_length_iff.mpr hv_rem
      refine ⟨hv_rem, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      have hwr' : WeaklyReachable G (graphDelEdges G S.toFinset) rem[ir] rem[rem.idxOf v] := by
        rw [hr_eq, List.getElem_idxOf hiv]; exact hwr
      exact ((hlbl_eq_iff _ hir _ hiv).mpr hwr').symm.trans hlbl_ir
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    simp only [comps, weakCompsAfter, List.mem_map] at hC
    obtain ⟨r, hr, rfl⟩ := hC
    obtain ⟨ir, hir, hr_eq, hlbl_ir⟩ := hrep_prop r hr
    have htoF := hfilt_eq r hr
    have hr_in : r ∈ rem.filter fun v => lbl.getD (rem.idxOf v) 0 == r := by
      rw [← List.mem_toFinset, htoF, mem_weakCompAfterRemoval]
      exact ⟨(hrem_mem r).mp (hr_eq ▸ List.getElem_mem hir), WeaklyReachable.refl _ _ _⟩
    refine ⟨hrem_nd.filter _, List.ne_nil_of_mem hr_in, ?_⟩
    rw [htoF, mem_weakComponentsAfterRemoval]
    exact ⟨r, (hrem_mem r).mp (hr_eq ▸ List.getElem_mem hir), rfl⟩
  · have hmap_eq : comps.map List.toFinset = (dedupNat lbl).map fun r =>
        (rem.filter fun v => lbl.getD (rem.idxOf v) 0 == r).toFinset := by
      simp [comps, weakCompsAfter, List.map_map, Function.comp_def, rem, delEdges, lbl]
    rw [hmap_eq, List.nodup_map_iff_inj_on (nodup_dedupNat lbl)]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [hfilt_eq r₁ hr₁, hfilt_eq r₂ hr₂] at heq
    obtain ⟨i₁, hi₁, h1eq, hlbl₁⟩ := hrep_prop r₁ hr₁
    obtain ⟨i₂, hi₂, h2eq, hlbl₂⟩ := hrep_prop r₂ hr₂
    have hr₂_in : r₂ ∈ weakCompAfterRemoval G S.toFinset r₁ := by
      rw [heq, mem_weakCompAfterRemoval]
      exact ⟨(hrem_mem r₂).mp (h2eq ▸ List.getElem_mem hi₂), WeaklyReachable.refl _ _ _⟩
    have hwr := (mem_weakCompAfterRemoval.mp hr₂_in).2
    have hwr' : WeaklyReachable G (graphDelEdges G S.toFinset) rem[i₁] rem[i₂] := by
      rwa [h1eq, h2eq]
    have hl_eq := (hlbl_eq_iff i₁ hi₁ i₂ hi₂).mpr hwr'
    rw [hlbl₁, hlbl₂] at hl_eq
    exact hl_eq
  · ext C
    simp only [comps, weakCompsAfter, List.map_map, List.mem_toFinset, List.mem_map,
      Function.comp_apply, mem_weakComponentsAfterRemoval]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [hfilt_eq r hr]
      obtain ⟨ir, hir, hr_eq, -⟩ := hrep_prop r hr
      exact ⟨r, (hrem_mem r).mp (hr_eq ▸ List.getElem_mem hir), rfl⟩
    · rintro ⟨u, hu_sdiff, rfl⟩
      have hu_rem : u ∈ rem := (hrem_mem u).mpr hu_sdiff
      have hiu : rem.idxOf u < rem.length := List.idxOf_lt_length_iff.mpr hu_rem
      let r := lbl[rem.idxOf u]'(by omega)
      have hr : r ∈ dedupNat lbl := (mem_dedupNat lbl r).mpr (List.getElem_mem (by omega))
      refine ⟨r, hr, ?_⟩
      rw [hfilt_eq r hr]
      have hwr : WeaklyReachable G (graphDelEdges G S.toFinset) u r := by
        have hsu : WeaklyReachable G (graphDelEdges G S.toFinset) rem[rem.idxOf u]
            (lbl[rem.idxOf u]'(by omega)) := hsound rem.length (rem.idxOf u) hiu
        rwa [List.getElem_idxOf hiu] at hsu
      ext w
      simp only [mem_weakCompAfterRemoval]
      exact ⟨fun ⟨hw, hrw⟩ => ⟨hw, hwr.trans hrw⟩, fun ⟨hw, huw⟩ => ⟨hw, hwr.symm.trans huw⟩⟩

/-! ### Polynomial-Time Directed Separator (Corollary 4) -/

/-- Test whether the union of the three `traceBfs` shortest paths to `(tr.1, tr.2.1, tr.2.2)` is a
half-weight separator of `(verts, edges)` under vertex weights `weights`. -/
@[expose] def isHalfSepTriple (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry)
    (weights : List ℕ) (totalW : ℕ) (tr : ℕ × (ℕ × ℕ)) : Bool :=
  let t₁ := traceBfs verts edges tbl tr.1
  let t₂ := traceBfs verts edges tbl tr.2.1
  let t₃ := traceBfs verts edges tbl tr.2.2
  let sepVerts := dedupNat (t₁.1.1 ++ (t₂.1.1 ++ t₃.1.1))
  let comps := weakCompsAfter verts (edges.map Prod.fst) sepVerts
  comps.all fun C =>
    decide (2 * (C.map fun v => weights.getD (verts.idxOf v) 0).sum ≤ totalW)

/-- `isHalfSepTriple` is computable in polynomial time. -/
theorem computableInPolyTime_isHalfSepTriple :
    ComputableInPolyTime
      (fun p : ((((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) =>
        isHalfSepTriple p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encList encNat) (encList encWorkEdge))
        (encList encBfsEntry)) (encList encNat)) encNat) (encPair encNat (encPair encNat encNat)))
      encBool := by
  unfold isHalfSepTriple
  let encG := encPair (encList encNat) (encList encWorkEdge)
  let encPar := encPair (encPair (encPair (encPair encG (encList encBfsEntry)) (encList encNat))
    encNat) (encPair encNat (encPair encNat encNat))
  have hp1 := ComputableInPolyTime.fst
    (encPair (encPair (encPair encG (encList encBfsEntry)) (encList encNat)) encNat)
    (encPair encNat (encPair encNat encNat))
  have htr := ComputableInPolyTime.snd
    (encPair (encPair (encPair encG (encList encBfsEntry)) (encList encNat)) encNat)
    (encPair encNat (encPair encNat encNat))
  have hgt := hp1.fst'.fst'
  have hverts := hgt.fst'.fst'
  have hedges := hgt.fst'.snd'
  have hweights := hp1.fst'.snd'
  have htot := hp1.snd'
  have ht₁ := computableInPolyTime_traceBfs.comp (hgt.prod htr.fst')
  have ht₂ := computableInPolyTime_traceBfs.comp (hgt.prod htr.snd'.fst')
  have ht₃ := computableInPolyTime_traceBfs.comp (hgt.prod htr.snd'.snd')
  have happ23 := (ComputableInPolyTime.listAppend encNat).comp
    (ht₂.fst'.fst'.prod ht₃.fst'.fst')
  have happ123 := (ComputableInPolyTime.listAppend encNat).comp (ht₁.fst'.fst'.prod happ23)
  have hsep := computableInPolyTime_dedupNat.comp happ123
  have hrawEdges : ComputableInPolyTime
      (fun p : ((((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) =>
        p.1.1.1.1.2.map Prod.fst) encPar (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput hedges
      ((ComputableInPolyTime.snd encPar encWorkEdge).fst')
  have hcomps := computableInPolyTime_weakCompsAfter.comp ((hverts.prod hrawEdges).prod hsep)
  refine ComputableInPolyTime.allWithInput hcomps ?_
  let encQ := encPair encPar (encList encNat)
  have hq1 := ComputableInPolyTime.fst encPar (encList encNat)
  have hC := ComputableInPolyTime.snd encPar (encList encNat)
  have hmapped : ComputableInPolyTime
      (fun q : (((((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ) ×
          (ℕ × (ℕ × ℕ))) × List ℕ =>
        q.2.map fun v => q.1.1.1.2.getD (q.1.1.1.1.1.1.idxOf v) 0)
      encQ (encList encNat) :=
    ComputableInPolyTime.mapWithInput hC
      (ComputableInPolyTime.listGetDWithInput
        ((hweights.comp hq1).comp (ComputableInPolyTime.fst encQ encNat))
        (ComputableInPolyTime.idxOfWithInput
          ((hverts.comp hq1).comp (ComputableInPolyTime.fst encQ encNat))
          (ComputableInPolyTime.snd encQ encNat)) 0)
  have hsum := ComputableInPolyTime.binary_sum.comp hmapped
  have htwo := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hsum
  exact ComputableInPolyTime.binary_le.comp (htwo.prod (htot.comp hq1))

/-- Extract `(Tverts, (TedgePos, TorigIds))` from a separator vertex triple. -/
@[expose] def extractSepTriple (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry)
    (tr : ℕ × (ℕ × ℕ)) : List ℕ × (List ℕ × List ℕ) :=
  let t₁ := traceBfs verts edges tbl tr.1
  let t₂ := traceBfs verts edges tbl tr.2.1
  let t₃ := traceBfs verts edges tbl tr.2.2
  (dedupNat (t₁.1.1 ++ (t₂.1.1 ++ t₃.1.1)),
    (dedupNat (t₁.1.2.1 ++ (t₂.1.2.1 ++ t₃.1.2.1)),
     dedupNat (t₁.1.2.2 ++ (t₂.1.2.2 ++ t₃.1.2.2))))

/-- `extractSepTriple` is computable in polynomial time. -/
private theorem computableInPolyTime_extractSepTriple :
    ComputableInPolyTime
      (fun q : ((List ℕ × List WorkEdge) × List BfsEntry) × (ℕ × (ℕ × ℕ)) =>
        extractSepTriple q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry))
        (encPair encNat (encPair encNat encNat)))
      (encPair (encList encNat) (encPair (encList encNat) (encList encNat))) := by
  unfold extractSepTriple
  let encGT := encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry)
  let encTr := encPair encNat (encPair encNat encNat)
  have hgt := ComputableInPolyTime.fst encGT encTr
  have htr := ComputableInPolyTime.snd encGT encTr
  have ht₁ := computableInPolyTime_traceBfs.comp (hgt.prod htr.fst')
  have ht₂ := computableInPolyTime_traceBfs.comp (hgt.prod htr.snd'.fst')
  have ht₃ := computableInPolyTime_traceBfs.comp (hgt.prod htr.snd'.snd')
  have hv := computableInPolyTime_dedupNat.comp
    ((ComputableInPolyTime.listAppend encNat).comp (ht₁.fst'.fst'.prod
      ((ComputableInPolyTime.listAppend encNat).comp (ht₂.fst'.fst'.prod ht₃.fst'.fst'))))
  have hp := computableInPolyTime_dedupNat.comp
    ((ComputableInPolyTime.listAppend encNat).comp (ht₁.fst'.snd'.fst'.prod
      ((ComputableInPolyTime.listAppend encNat).comp
        (ht₂.fst'.snd'.fst'.prod ht₃.fst'.snd'.fst'))))
  have ho := computableInPolyTime_dedupNat.comp
    ((ComputableInPolyTime.listAppend encNat).comp (ht₁.fst'.snd'.snd'.prod
      ((ComputableInPolyTime.listAppend encNat).comp
        (ht₂.fst'.snd'.snd'.prod ht₃.fst'.snd'.snd'))))
  exact hv.prod (hp.prod ho)

/-- All ordered triples `(v₁, (v₂, v₃))` from `verts`. -/
@[expose] def allTriples (verts : List ℕ) : List (ℕ × (ℕ × ℕ)) :=
  verts.flatMap fun v₁ => verts.flatMap fun v₂ => verts.map fun v₃ => (v₁, (v₂, v₃))

/-- Membership characterization of `allTriples`. -/
theorem mem_allTriples {verts : List ℕ} {t : ℕ × (ℕ × ℕ)} :
    t ∈ allTriples verts ↔ t.1 ∈ verts ∧ t.2.1 ∈ verts ∧ t.2.2 ∈ verts := by
  simp only [allTriples, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact ⟨ha, hb, hc⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨t.1, h1, t.2.1, h2, t.2.2, h3, rfl⟩

/-- `allTriples` is computable in polynomial time. -/
theorem computableInPolyTime_allTriples :
    ComputableInPolyTime allTriples (encList encNat)
      (encList (encPair encNat (encPair encNat encNat))) := by
  unfold allTriples
  let encL := encList encNat
  let enc1 := encPair encL encNat
  let enc2 := encPair enc1 encNat
  let encTr := encPair encNat (encPair encNat encNat)
  have h1 : ComputableInPolyTime (fun q : List ℕ × ℕ =>
      q.1.flatMap fun v₂ => q.1.map fun v₃ => (q.2, (v₂, v₃))) enc1 (encList encTr) := by
    have hL1 := ComputableInPolyTime.fst encL encNat
    have hv1 := ComputableInPolyTime.snd encL encNat
    have h2 : ComputableInPolyTime (fun r : (List ℕ × ℕ) × ℕ =>
        r.1.1.map fun v₃ => (r.1.2, (r.2, v₃))) enc2 (encList encTr) := by
      have hL2 := hL1.comp (ComputableInPolyTime.fst enc1 encNat)
      have hv1' := hv1.comp (ComputableInPolyTime.fst enc1 encNat)
      have hv2 := ComputableInPolyTime.snd enc1 encNat
      have hp3 := ComputableInPolyTime.fst enc2 encNat
      have hv3 := ComputableInPolyTime.snd enc2 encNat
      exact ComputableInPolyTime.mapWithInput hL2
        ((hv1'.comp hp3).prod ((hv2.comp hp3).prod hv3))
    exact ComputableInPolyTime.flatMapWithInput hL1 h2
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' h1

/-- Search all vertex triples from a precomputed `multiBFS` table and total vertex weight. -/
@[expose] def findSepFromTable (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry)
    (weights : List ℕ) (totalW : ℕ) : Option (List ℕ × (List ℕ × List ℕ)) :=
  ((allTriples verts).find? (isHalfSepTriple verts edges tbl weights totalW)).map
    (extractSepTriple verts edges tbl)

/-- `findSepFromTable` is computable in polynomial time. -/
private theorem computableInPolyTime_findSepFromTable :
    ComputableInPolyTime
      (fun p : (((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ =>
        findSepFromTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encNat) (encList encWorkEdge))
        (encList encBfsEntry)) (encList encNat)) encNat)
      (encOption (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))) := by
  let encG := encPair (encList encNat) (encList encWorkEdge)
  let encGT := encPair encG (encList encBfsEntry)
  let encGTW := encPair encGT (encList encNat)
  let encIn := encPair encGTW encNat
  let encTr := encPair encNat (encPair encNat encNat)
  have hgtw : ComputableInPolyTime
      (fun p : (((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ => p.1) encIn encGTW :=
    ComputableInPolyTime.fst encGTW encNat
  have hgt : ComputableInPolyTime
      (fun p : (((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ => p.1.1) encIn encGT :=
    hgtw.fst'
  have hverts : ComputableInPolyTime
      (fun p : (((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ => p.1.1.1.1)
      encIn (encList encNat) := hgt.fst'.fst'
  have htriples := computableInPolyTime_allTriples.comp hverts
  have hfound := ComputableInPolyTime.findWithInput
    (encIn := encIn) (encA := encTr)
    (test := fun p tr => isHalfSepTriple p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 tr)
    htriples computableInPolyTime_isHalfSepTriple
  have hextract0 := computableInPolyTime_extractSepTriple.comp
    ((hgt.comp (ComputableInPolyTime.fst encIn encTr)).prod
      (ComputableInPolyTime.snd encIn encTr))
  have hextract : ComputableInPolyTime
      (fun q : ((((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) =>
        extractSepTriple q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2)
      (encPair encIn encTr)
      (encPair (encList encNat) (encPair (encList encNat) (encList encNat))) := hextract0
  have hres := ComputableInPolyTime.optionMapWithInput
    (encA := encIn) (encB := encTr)
    (encC := encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
    (f := fun p tr => extractSepTriple p.1.1.1.1 p.1.1.1.2 p.1.1.2 tr)
    hfound hextract
  have heq : (fun p : (((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ =>
      findSepFromTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) =
      (fun p => ((allTriples p.1.1.1.1).find?
        (isHalfSepTriple p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)).map
        (extractSepTriple p.1.1.1.1 p.1.1.1.2 p.1.1.2)) := rfl
  rw [heq]
  exact hres

/-- Polynomial-time **Corollary 4**:
finds a 3-shortest-path partial arborescence half-weight separator `(Tverts, (TedgePos, TorigIds))`
rooted at `r` by searching all vertex triples on the `multiBFS` arborescence. -/
@[expose] def findDirectedSeparator (verts : List ℕ) (edges : List WorkEdge) (r : ℕ)
    (weights : List ℕ) : Option (List ℕ × (List ℕ × List ℕ)) :=
  let tbl := multiBFS verts edges [r]
  let totalW := (verts.map fun v => weights.getD (verts.idxOf v) 0).sum
  findSepFromTable verts edges tbl weights totalW

/-- `findDirectedSeparator` is computable in polynomial time. -/
theorem computableInPolyTime_findDirectedSeparator :
    ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ =>
        findDirectedSeparator p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encWorkEdge)) encNat) (encList encNat))
      (encOption (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))) := by
  let encG := encPair (encList encNat) (encList encWorkEdge)
  let encGR := encPair encG encNat
  let encIn := encPair encGR (encList encNat)
  have hgr : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ => p.1) encIn encGR :=
    ComputableInPolyTime.fst encGR (encList encNat)
  have hweights : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ => p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd encGR (encList encNat)
  have hg : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ => p.1.1) encIn encG := hgr.fst'
  have hr : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ => p.1.2) encIn encNat := hgr.snd'
  have hverts : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ => p.1.1.1) encIn (encList encNat) :=
    hg.fst'
  have hroots : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ => [p.1.2]) encIn (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hr.prod (ComputableInPolyTime.const []))
  have htbl : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ => multiBFS p.1.1.1 p.1.1.2 [p.1.2])
      encIn (encList encBfsEntry) :=
    computableInPolyTime_multiBFS.comp (hg.prod hroots)
  have htot : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ =>
        (p.1.1.1.map fun v => p.2.getD (p.1.1.1.idxOf v) 0).sum) encIn encNat :=
    ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput hverts
        (ComputableInPolyTime.listGetDWithInput
          (hweights.comp (ComputableInPolyTime.fst encIn encNat))
          (ComputableInPolyTime.idxOfWithInput
            (hverts.comp (ComputableInPolyTime.fst encIn encNat))
            (ComputableInPolyTime.snd encIn encNat)) 0))
  have hcomp := computableInPolyTime_findSepFromTable.comp
    (((hg.prod htbl).prod hweights).prod htot)
  have heq : (fun p : ((List ℕ × List WorkEdge) × ℕ) × List ℕ =>
      findDirectedSeparator p.1.1.1 p.1.1.2 p.1.2 p.2) =
      ((fun p : (((List ℕ × List WorkEdge) × List BfsEntry) × List ℕ) × ℕ =>
        findSepFromTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) ∘ fun a =>
        (((a.1.1, multiBFS a.1.1.1 a.1.1.2 [a.1.2]), a.2),
          (a.1.1.1.map fun v => a.2.getD (a.1.1.1.idxOf v) 0).sum)) := rfl
  rw [heq]
  exact hcomp

/-- Exact correctness of `findDirectedSeparator` (**Polynomial-Time Corollary 4**):
on any valid planar digraph `G = ⟨verts, edges.map Prod.fst⟩` with `verts.Nodup`, root `r ∈ verts`,
and all vertices reachable from `r`, `findDirectedSeparator` returns `some (Tverts, (Tpos, Tids))`
corresponding to a genuine 3-shortest-path `PartialArborescence G r` half-weight separator `T` of
cost `≤ 3 · max_{v ∈ verts} dist G c r v`. -/
theorem findDirectedSeparator_spec (verts : List ℕ) (edges : List WorkEdge) (r : ℕ)
    (weights : List ℕ)
    (hnd : verts.Nodup)
    (hedges : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.2 ∈ verts)
    (hr : r ∈ verts)
    (hP : IsPlanar ⟨verts, edges.map Prod.fst⟩)
    (hreach : ∀ v ∈ verts, Reachable ⟨verts, edges.map Prod.fst⟩ Finset.univ r v) :
    let G : Graph := ⟨verts, edges.map Prod.fst⟩
    let c : Fin G.edges.length → ℝ := fun e =>
      ((edges[e.val]'(by simpa [G] using e.isLt)).2.1 : ℝ)
    let w : ℕ → ℝ := fun v => (weights.getD (verts.idxOf v) 0 : ℝ)
    ∃ (Tverts Tpos Tids : List ℕ) (T : PartialArborescence G r) (v₁ v₂ v₃ : ℕ),
      findDirectedSeparator verts edges r weights = some (Tverts, (Tpos, Tids)) ∧
      Tverts.Nodup ∧ Tpos.Nodup ∧ Tids.Nodup ∧
      Tverts.toFinset = T.verts ∧
      (∀ idx ∈ Tpos, idx < G.edges.length) ∧
      (∀ e : Fin G.edges.length, e ∈ T.edges ↔ e.val ∈ Tpos) ∧
      (∀ id, id ∈ Tids ↔ ∃ e ∈ T.edges, (edges[e.val]'(by simpa [G] using e.isLt)).2.2 = id) ∧
      v₁ ∈ verts ∧ v₂ ∈ verts ∧ v₃ ∈ verts ∧
      (edgeSetCost c T.edges : WithTop ℝ) ≤ dist G c r v₁ + dist G c r v₂ + dist G c r v₃ ∧
      IsHalfWeightSeparator G w T.verts := by
  intro G c w
  have hG_len : G.edges.length = edges.length := by simp [G]
  have hVG : ValidGraph G := by
    rw [validGraph_iff]
    intro p hp
    simp only [G, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact hedges e he
  have hc_nn : ∀ e, 0 ≤ c e := fun _ => Nat.cast_nonneg _
  have hw_nn : ∀ v, 0 ≤ w v := fun _ => Nat.cast_nonneg _
  have hroots : ∀ x ∈ ([r] : List ℕ), x ∈ verts := fun x hx => (List.mem_singleton.mp hx) ▸ hr
  obtain ⟨A_fam, hA_verts, -, -, hA_dip⟩ :=
    multiBFS_arborescence_family verts edges [r] hnd hedges hroots
  let tbl := multiBFS verts edges [r]
  have hrR : r ∈ ([r] : List ℕ).toFinset := by simp
  let B : PartialArborescence G r := A_fam r hrR
  have hspan : ∀ v ∈ G.vertices, v ∈ B.verts := by
    intro v hv
    have hv' : v ∈ verts := hv
    have htr := traceBfs_of_reachable verts edges [r] hnd hedges hroots v hv'
      ⟨r, hrR, hreach v hv'⟩
    have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hv'
    have hspec := multiBFS_spec verts edges [r] hnd hedges hroots (verts.idxOf v) hi
    have hsome : (tbl.getD (verts.idxOf v) none).isSome = true := by
      rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)]
      cases hval : tbl[verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
      | none =>
        have hvi := List.getElem_idxOf hi
        exact ((hspec.1.mp hval) ⟨r, hrR, hvi.symm ▸ hreach v hv'⟩).elim
      | some _ => rfl
    exact (hA_verts r hrR v).mpr ⟨hv', hsome, List.mem_singleton.mp (List.mem_toFinset.mp htr.1)⟩
  -- For any vertex `v ∈ verts`, `traceBfs` recovers `B.dipath v`!
  have htrace_eq_B : ∀ (v : ℕ) (hv : v ∈ verts),
      ∃ (hlt : ∀ idx ∈ (traceBfs verts edges tbl v).1.2.1, idx < G.edges.length),
        let q : List (Fin G.edges.length) :=
          (traceBfs verts edges tbl v).1.2.1.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩
        q = B.dipath v (hspan v hv) ∧
        (traceBfs verts edges tbl v).1.1 = diwalkVertices G r q ∧
        (walkCost c q : WithTop ℝ) = dist G c r v ∧
        (traceBfs verts edges tbl v).1.2.2 =
          (traceBfs verts edges tbl v).1.2.1.map fun idx =>
            (edges.getD idx ((0, 0), (0, 0))).2.2 := by
    intro v hv
    obtain ⟨hlt, hdip, hcost⟩ := hA_dip r hrR v (hspan v hv)
    obtain ⟨hrt_mem, hlt_tr, -, -, hveq, hids_eq⟩ :=
      traceBfs_of_reachable verts edges [r] hnd hedges hroots v hv ⟨r, hrR, hreach v hv⟩
    have hrt : (traceBfs verts edges tbl v).2 = r :=
      List.mem_singleton.mp (List.mem_toFinset.mp hrt_mem)
    have hq_eq : ((traceBfs verts edges tbl v).1.2.1.attach.map fun x =>
        (⟨x.1, hlt x.1 x.2⟩ : Fin G.edges.length)) = B.dipath v (hspan v hv) :=
      B.dipath_unique hdip (B.dipath_isDipath v (hspan v hv))
    have hdist_eq : distFromSet G c ([r] : List ℕ).toFinset v = dist G c r v := by
      have hsing : ([r] : List ℕ).toFinset = {r} := by simp
      rw [hsing, distFromSet_singleton]
    refine ⟨hlt, hq_eq, ?_, hcost.trans hdist_eq, hids_eq⟩
    rw [hrt] at hveq
    exact hveq.symm
  -- Helper: `isHalfSepTriple` true ↔ `IsHalfWeightSeparator G w sepVerts.toFinset`.
  let totalW : ℕ := (verts.map fun v => weights.getD (verts.idxOf v) 0).sum
  have htot_eq : (totalW : ℝ) = ∑ v ∈ vertexFinset G, w v := by
    have hsum : totalW = ∑ v ∈ verts.toFinset, weights.getD (verts.idxOf v) 0 := by
      dsimp only [totalW]; rw [← List.sum_toFinset _ hnd]
    have hv_eq : vertexFinset G = verts.toFinset := by
      ext x; simp [mem_vertexFinset, G]
    rw [hsum, hv_eq, Nat.cast_sum]
  have hpred_iff : ∀ tr : ℕ × (ℕ × ℕ),
      isHalfSepTriple verts edges tbl weights totalW tr = true ↔
        IsHalfWeightSeparator G w
          (dedupNat ((traceBfs verts edges tbl tr.1).1.1 ++
            ((traceBfs verts edges tbl tr.2.1).1.1 ++
              (traceBfs verts edges tbl tr.2.2).1.1))).toFinset := by
    intro tr
    set sepVerts := dedupNat ((traceBfs verts edges tbl tr.1).1.1 ++
      ((traceBfs verts edges tbl tr.2.1).1.1 ++ (traceBfs verts edges tbl tr.2.2).1.1))
    have hdel_eq : Finset.univ.filter (fun e : Fin G.edges.length =>
        (G.edges[e]).1 ∉ sepVerts.toFinset ∧ (G.edges[e]).2 ∉ sepVerts.toFinset) =
        graphDelEdges G sepVerts.toFinset := by
      ext e; simp [mem_graphDelEdges]
    have hwc := weakCompsAfter_spec verts (edges.map Prod.fst) sepVerts hnd
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact hedges x hx)
    simp only [isHalfSepTriple, List.all_eq_true, decide_eq_true_eq]
    rw [isHalfWeightSeparator_iff]
    constructor
    · intro hall u hu
      classical
      obtain ⟨C', hC'_in, huC'⟩ := exists_mem_weakComponentsAfterRemoval (G := G)
        (S := sepVerts.toFinset) hu
      have hC'_mem :
          C' ∈ (weakCompsAfter verts (edges.map Prod.fst) sepVerts).map List.toFinset := by
        rw [← List.mem_toFinset, hwc.2.2]; exact hC'_in
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'_mem
      have hC_nd : C.Nodup := (hwc.1 C hC).1
      have hcomp_eq : (vertexFinset G \ sepVerts.toFinset).filter (fun v =>
          WeaklyReachable G (Finset.univ.filter fun e =>
            (G.edges[e]).1 ∉ sepVerts.toFinset ∧ (G.edges[e]).2 ∉ sepVerts.toFinset) u v) =
          C.toFinset := by
        obtain ⟨u₀, hu₀, hCeq⟩ := mem_weakComponentsAfterRemoval.mp hC'_in
        have hu_wr : WeaklyReachable G (graphDelEdges G sepVerts.toFinset) u₀ u := by
          rw [← hCeq, mem_weakCompAfterRemoval] at huC'; exact huC'.2
        rw [hdel_eq]
        ext v
        rw [← hCeq, mem_weakCompAfterRemoval, Finset.mem_filter]
        exact ⟨fun ⟨hv, huv⟩ => ⟨hv, hu_wr.trans huv⟩,
          fun ⟨hv, hu₀v⟩ => ⟨hv, hu_wr.symm.trans hu₀v⟩⟩
      rw [hcomp_eq]
      have hle_nat := hall C hC
      have hCsum : ((C.map fun v => weights.getD (verts.idxOf v) 0).sum : ℝ) =
          ∑ v ∈ C.toFinset, w v := by
        rw [← List.sum_toFinset _ hC_nd, Nat.cast_sum]
      have hle_R : (2 : ℝ) * (∑ v ∈ C.toFinset, w v) ≤ (totalW : ℝ) := by
        rw [← hCsum]; exact_mod_cast hle_nat
      rw [htot_eq] at hle_R
      linarith
    · intro hsep C hC
      classical
      have hC_nd := (hwc.1 C hC).1
      have hC_in := (hwc.1 C hC).2.2
      obtain ⟨u, hu_sdiff, hCeq⟩ := mem_weakComponentsAfterRemoval.mp hC_in
      have hle_R := hsep u hu_sdiff
      have hcomp_eq : (vertexFinset G \ sepVerts.toFinset).filter (fun v =>
          WeaklyReachable G (Finset.univ.filter fun e =>
            (G.edges[e]).1 ∉ sepVerts.toFinset ∧ (G.edges[e]).2 ∉ sepVerts.toFinset) u v) =
          C.toFinset := by
        rw [hdel_eq]
        ext v
        rw [← hCeq, mem_weakCompAfterRemoval, Finset.mem_filter]
      rw [hcomp_eq, ← htot_eq] at hle_R
      have hCsum : ((C.map fun v => weights.getD (verts.idxOf v) 0).sum : ℝ) =
          ∑ v ∈ C.toFinset, w v := by
        rw [← List.sum_toFinset _ hC_nd, Nat.cast_sum]
      rw [← hCsum] at hle_R
      have h2le : ((2 * (C.map fun v => weights.getD (verts.idxOf v) 0).sum : ℕ) : ℝ) ≤
          (totalW : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast h2le
  -- Existence of a passing triple via Theorem 3 (`thorup_planar_separator`) on `B.toSpanningTree`.
  let Tspan : SpanningTree G r := B.toSpanningTree hVG hspan
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hsep_u⟩ := thorup_planar_separator hVG hP Tspan hw_nn
  have htree_eq : ∀ (v : ℕ) (hv : v ∈ verts),
      (traceBfs verts edges tbl v).1.1.toFinset = treePathVerts Tspan r v := by
    intro v hv
    obtain ⟨hlt, hq_eq, hv_eq, -, -⟩ := htrace_eq_B v hv
    have hp := B.dipath_isDipath v (hspan v hv)
    have hup : IsUPath G Tspan.edges r v (diwalkToUWalk (B.dipath v (hspan v hv))) := by
      simpa [Tspan] using hp.toUPath
    rw [hv_eq, hq_eq, ← Tspan.uwalkVertices_eq_treePathVerts Tspan.root_mem hv hup,
      hp.isDiwalk.toUWalk.2]
  let triples := verts.flatMap fun v₁ => verts.flatMap fun v₂ => verts.map fun v₃ => (v₁, (v₂, v₃))
  have hu_mem_triples : (u₁, (u₂, u₃)) ∈ triples := by
    simp only [triples, List.mem_flatMap, List.mem_map]
    exact ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, rfl⟩
  have hu_pass : isHalfSepTriple verts edges tbl weights totalW (u₁, (u₂, u₃)) = true := by
    rw [hpred_iff]
    have hset_eq : (dedupNat ((traceBfs verts edges tbl u₁).1.1 ++
        ((traceBfs verts edges tbl u₂).1.1 ++ (traceBfs verts edges tbl u₃).1.1))).toFinset =
        treePathVerts Tspan r u₁ ∪ treePathVerts Tspan r u₂ ∪ treePathVerts Tspan r u₃ := by
      ext x
      simp only [List.mem_toFinset, mem_dedupNat, List.mem_append, Finset.mem_union]
      rw [← htree_eq u₁ hu₁, ← htree_eq u₂ hu₂, ← htree_eq u₃ hu₃]
      simp only [List.mem_toFinset]
      tauto
    rwa [hset_eq]
  cases hfind : triples.find? (isHalfSepTriple verts edges tbl weights totalW) with
  | none =>
    have hno := List.find?_eq_none.mp hfind (u₁, (u₂, u₃)) hu_mem_triples
    exact (hno hu_pass).elim
  | some tr =>
    rcases tr with ⟨v₁, v₂, v₃⟩
    have htr_mem := List.mem_of_find?_eq_some hfind
    have htr_pass := List.find?_some hfind
    simp only [triples, List.mem_flatMap, List.mem_map] at htr_mem
    obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, htr_eq⟩ := htr_mem
    cases htr_eq
    obtain ⟨hlt₁, hq₁, hv₁_eq, hcost₁, hids₁⟩ := htrace_eq_B v₁ ha₁
    obtain ⟨hlt₂, hq₂, hv₂_eq, hcost₂, hids₂⟩ := htrace_eq_B v₂ ha₂
    obtain ⟨hlt₃, hq₃, hv₃_eq, hcost₃, hids₃⟩ := htrace_eq_B v₃ ha₃
    let M : Finset ℕ := {v₁, v₂, v₃}
    have hM : ∀ m ∈ M, m ∈ B.verts := by
      intro m hm
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> exact hspan _ (by assumption)
    let T : PartialArborescence G r := B.subArborescence M hM
    let Tverts := dedupNat ((traceBfs verts edges tbl v₁).1.1 ++
      ((traceBfs verts edges tbl v₂).1.1 ++ (traceBfs verts edges tbl v₃).1.1))
    let Tpos := dedupNat ((traceBfs verts edges tbl v₁).1.2.1 ++
      ((traceBfs verts edges tbl v₂).1.2.1 ++ (traceBfs verts edges tbl v₃).1.2.1))
    let Tids := dedupNat ((traceBfs verts edges tbl v₁).1.2.2 ++
      ((traceBfs verts edges tbl v₂).1.2.2 ++ (traceBfs verts edges tbl v₃).1.2.2))
    have hTverts_eq : Tverts.toFinset = T.verts := by
      rw [B.subArborescence_verts]
      ext x
      simp only [Tverts, List.mem_toFinset, mem_dedupNat, List.mem_append, Finset.mem_insert,
        Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, M, Finset.mem_singleton]
      rw [hv₁_eq, hv₂_eq, hv₃_eq, hq₁, hq₂, hq₃]
      constructor
      · rintro (h | h | h)
        · exact Or.inr ⟨v₁, Or.inl rfl, h⟩
        · exact Or.inr ⟨v₂, Or.inr (Or.inl rfl), h⟩
        · exact Or.inr ⟨v₃, Or.inr (Or.inr rfl), h⟩
      · rintro (hx_eq | ⟨m, rfl | rfl | rfl, hm⟩)
        · rw [hx_eq]; exact Or.inl (start_mem_diwalkVertices G r _)
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr hm)
    have hTpos_lt : ∀ idx ∈ Tpos, idx < G.edges.length := by
      intro idx hidx
      rw [mem_dedupNat] at hidx
      rcases List.mem_append.mp hidx with h | h
      · exact hlt₁ idx h
      · rcases List.mem_append.mp h with h | h
        · exact hlt₂ idx h
        · exact hlt₃ idx h
    have hTedges_iff : ∀ e : Fin G.edges.length, e ∈ T.edges ↔ e.val ∈ Tpos := by
      intro e
      rw [B.subArborescence_edges]
      simp only [Tpos, mem_dedupNat, List.mem_append, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Subtype.exists, M, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
      have hmem_q : ∀ (xs : List ℕ) (hlt : ∀ idx ∈ xs, idx < G.edges.length),
          e ∈ xs.attach.map (fun x => (⟨x.1, hlt x.1 x.2⟩ : Fin G.edges.length)) ↔ e.val ∈ xs := by
        intro xs hlt
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨a, ha, hfa⟩ => by cases hfa; exact ha,
          fun he => ⟨e.val, he, Fin.ext rfl⟩⟩
      constructor
      · rintro ⟨m, rfl | rfl | rfl, hm⟩
        · exact Or.inl ((hmem_q _ hlt₁).mp (hq₁ ▸ hm))
        · exact Or.inr (Or.inl ((hmem_q _ hlt₂).mp (hq₂ ▸ hm)))
        · exact Or.inr (Or.inr ((hmem_q _ hlt₃).mp (hq₃ ▸ hm)))
      · rintro (h | h | h)
        · exact ⟨v₁, Or.inl rfl, hq₁ ▸ (hmem_q _ hlt₁).mpr h⟩
        · exact ⟨v₂, Or.inr (Or.inl rfl), hq₂ ▸ (hmem_q _ hlt₂).mpr h⟩
        · exact ⟨v₃, Or.inr (Or.inr rfl), hq₃ ▸ (hmem_q _ hlt₃).mpr h⟩
    have hTids_iff : ∀ id, id ∈ Tids ↔
        ∃ e ∈ T.edges, (edges[e.val]'(by simpa [G] using e.isLt)).2.2 = id := by
      intro id
      simp only [Tids, mem_dedupNat, List.mem_append, hids₁, hids₂, hids₃, List.mem_map]
      constructor
      · rintro (⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩)
        · have hlt := hlt₁ idx hidx
          refine ⟨⟨idx, hlt⟩, (hTedges_iff ⟨idx, hlt⟩).mpr (by simp [Tpos, mem_dedupNat, hidx]), ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [← hG_len]; exact hlt)]
        · have hlt := hlt₂ idx hidx
          refine ⟨⟨idx, hlt⟩, (hTedges_iff ⟨idx, hlt⟩).mpr (by simp [Tpos, mem_dedupNat, hidx]), ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [← hG_len]; exact hlt)]
        · have hlt := hlt₃ idx hidx
          refine ⟨⟨idx, hlt⟩, (hTedges_iff ⟨idx, hlt⟩).mpr (by simp [Tpos, mem_dedupNat, hidx]), ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [← hG_len]; exact hlt)]
      · rintro ⟨e, he, rfl⟩
        have he_pos := (hTedges_iff e).mp he
        simp only [Tpos, mem_dedupNat, List.mem_append] at he_pos
        have he_lt : e.val < edges.length := by rw [← hG_len]; exact e.isLt
        rcases he_pos with h | h | h
        · exact Or.inl ⟨e.val, h, by rw [List.getD_eq_getElem _ _ he_lt]⟩
        · exact Or.inr (Or.inl ⟨e.val, h, by rw [List.getD_eq_getElem _ _ he_lt]⟩)
        · exact Or.inr (Or.inr ⟨e.val, h, by rw [List.getD_eq_getElem _ _ he_lt]⟩)
    have hTcost : (edgeSetCost c T.edges : WithTop ℝ) ≤
        dist G c r v₁ + dist G c r v₂ + dist G c r v₃ := by
      rw [← hcost₁, ← hcost₂, ← hcost₃, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      have hTsub : T.edges =
          (B.dipath v₁ (hspan v₁ ha₁)).toFinset ∪ (B.dipath v₂ (hspan v₂ ha₂)).toFinset ∪
            (B.dipath v₃ (hspan v₃ ha₃)).toFinset := by
        rw [B.subArborescence_edges]
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, M,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        constructor
        · rintro ⟨m, rfl | rfl | rfl, hm⟩
          · exact Or.inl (Or.inl hm)
          · exact Or.inl (Or.inr hm)
          · exact Or.inr hm
        · rintro ((h | h) | h)
          · exact ⟨v₁, Or.inl rfl, h⟩
          · exact ⟨v₂, Or.inr (Or.inl rfl), h⟩
          · exact ⟨v₃, Or.inr (Or.inr rfl), h⟩
      rw [hTsub, hq₁, hq₂, hq₃]
      have h1 := edgeSetCost_union_le hc_nn ((B.dipath v₁ (hspan v₁ ha₁)).toFinset ∪
        (B.dipath v₂ (hspan v₂ ha₂)).toFinset) (B.dipath v₃ (hspan v₃ ha₃)).toFinset
      have h2 := edgeSetCost_union_le hc_nn (B.dipath v₁ (hspan v₁ ha₁)).toFinset
        (B.dipath v₂ (hspan v₂ ha₂)).toFinset
      rw [← (B.dipath_isDipath v₁ (hspan v₁ ha₁)).walkCost_eq_edgeSetCost,
          ← (B.dipath_isDipath v₂ (hspan v₂ ha₂)).walkCost_eq_edgeSetCost] at h2
      rw [← (B.dipath_isDipath v₃ (hspan v₃ ha₃)).walkCost_eq_edgeSetCost] at h1
      linarith
    have hsepT : IsHalfWeightSeparator G w T.verts := by
      rw [← hTverts_eq]
      exact (hpred_iff (v₁, (v₂, v₃))).mp htr_pass
    have hret : findDirectedSeparator verts edges r weights = some (Tverts, (Tpos, Tids)) := by
      change (triples.find? (isHalfSepTriple verts edges tbl weights totalW)).map _ = _
      rw [hfind]
      rfl
    exact ⟨Tverts, Tpos, Tids, T, v₁, v₂, v₃, hret, nodup_dedupNat _, nodup_dedupNat _,
      nodup_dedupNat _, hTverts_eq, hTpos_lt, hTedges_iff, hTids_iff, ha₁, ha₂, ha₃, hTcost, hsepT⟩

end Papers.arxiv_2302_04747
