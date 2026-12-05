module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MinimalBa3

import Mathlib.Tactic.FinCases

/-!
# Edge-Minimal Order-8 and Order-9 Witnesses (Section 4 of arXiv:2304.11021)

This module verifies the explicit finite graph witnesses in Section 4 of
G. Erskine, T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits*
(`arXiv:2304.11021`):

1. **Figure `fig:minimal_8`**:
   - `minimalOrder8_a_iso_gammaGraph` and `minimalOrder8_a_props` ($\Gamma(0,2,2,2)$, $\xi = 2$,
     non-regular, avoidance index `2`).
   - `minimalOrder8_b_props` ($\xi = 4$, non-regular, avoidance index `2`).
2. **Figure `fig:n9e12`**:
   - `order9Excess3_a_props` and `order9Excess3_b_props` (bipartite order-9 graphs, $\xi = 3$,
     avoidance index `2`).

## Main declarations

- `Papers.arxiv_2304_11021.minimalOrder8_a_iso_gammaGraph`,
  `Papers.arxiv_2304_11021.minimalOrder8_a_props`,
  `Papers.arxiv_2304_11021.minimalOrder8_b_props`,
  `Papers.arxiv_2304_11021.order9Excess3_a_props`,
  `Papers.arxiv_2304_11021.order9Excess3_b_props`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 4, lines 460–583):
- Figure `\label{fig:minimal_8}`: `minimalOrder8_a_iso_gammaGraph`, `minimalOrder8_a_props`,
  `minimalOrder8_b_props`.
- Figure `\label{fig:n9e12}`: `order9Excess3_a_props`, `order9Excess3_b_props`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Small finite graph witnesses (`fig:minimal_8`, `fig:n9e12`) -/

section SmallWitnesses

private def adjChain {V : Type*} (adj : V → V → Bool) : V → List V → Bool
  | _, [] => true
  | u, v :: vs => adj u v && adjChain adj v vs

private lemma adjChain_to_hadj {V : Type*} {G : SimpleGraph V} (adj : V → V → Bool)
    (hadj_iff : ∀ a b, adj a b = true → G.Adj a b) :
    ∀ (u : V) (vs : List V), adjChain adj u vs = true →
      ∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi)
  | _, [], _ => fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
  | u, v :: vs, h => by
    simp only [adjChain, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact hadj_iff u v h.1
    | succ i' => exact adjChain_to_hadj adj hadj_iff v vs h.2 i' (Nat.lt_of_succ_lt_succ hi)

private def listAvoiding {V : Type*} (avoid : V → V → Bool) : List V → List V → Bool
  | [_], [_] => true
  | a :: as, b :: bs => avoid a b && listAvoiding avoid as bs
  | _, _ => false

private lemma listAvoiding_spec {V : Type*} (avoid : V → V → Bool) :
    ∀ (l₁ l₂ : List V), listAvoiding avoid l₁ l₂ = true →
      l₁.length = l₂.length ∧
        ∀ j (hj₁ : j + 1 < l₁.length) (hj₂ : j < l₂.length),
          avoid (l₁[j]'(by omega)) (l₂[j]'hj₂) = true
  | [_], [_], _ => ⟨rfl, fun j hj₁ _ ↦ by simp at hj₁⟩
  | a :: x :: as, b :: y :: bs, h => by
    simp only [listAvoiding, Bool.and_eq_true] at h
    obtain ⟨hlen, hrest⟩ := listAvoiding_spec avoid (x :: as) (y :: bs) h.2
    refine ⟨by simp [hlen], fun j hj₁ hj₂ ↦ ?_⟩
    cases j with
    | zero => exact h.1
    | succ j' =>
      exact hrest j' (by simp only [List.length_cons] at hj₁ ⊢; omega)
        (by simp only [List.length_cons] at hj₂ ⊢; omega)
  | [], [], h => by simp [listAvoiding] at h
  | [], _ :: _, h => by simp [listAvoiding] at h
  | _ :: _, [], h => by simp [listAvoiding] at h
  | [_], _ :: _ :: _, h => by simp [listAvoiding] at h
  | _ :: _ :: _, [_], h => by simp [listAvoiding] at h

private lemma isAvoidingPair_walkFromList {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (u : Fin n) (vs₁ vs₂ : List (Fin n))
    (hc₁ : adjChain (fun a b ↦ decide (G.Adj a b)) u vs₁ = true)
    (hc₂ : adjChain (fun a b ↦ decide (G.Adj a b)) u vs₂ = true)
    (hlast₁ : vs₁.getLastD u = u) (hlast₂ : vs₂.getLastD u = u)
    (hlen₁ : vs₁.length = G.edgeFinset.card) (hlen₂ : vs₂.length = G.edgeFinset.card)
    (hnd₁ : (((u :: vs₁).zip vs₁).map (fun p ↦ s(p.1, p.2))).Nodup)
    (hnd₂ : (((u :: vs₂).zip vs₂).map (fun p ↦ s(p.1, p.2))).Nodup)
    (hav : listAvoiding (fun a b ↦ decide (a ≠ b ∧ ¬ G.Adj a b)) vs₁ vs₂ = true) :
    ∃ C₁ C₂ : G.Walk u u, G.IsAvoidingPair C₁ C₂ := by
  have hadj₁ := adjChain_to_hadj _ (fun _ _ h ↦ of_decide_eq_true h) u vs₁ hc₁
  have hadj₂ := adjChain_to_hadj _ (fun _ _ h ↦ of_decide_eq_true h) u vs₂ hc₂
  let C₁ : G.Walk u u := (walkFromList vs₁ u hadj₁).copy rfl hlast₁
  let C₂ : G.Walk u u := (walkFromList vs₂ u hadj₂).copy rfl hlast₂
  have mk_eul : ∀ (vs : List (Fin n))
      (hadj : ∀ i (hi : i < vs.length), G.Adj ((u :: vs)[i]'(by simp; omega)) (vs[i]'hi))
      (hlast : vs.getLastD u = u) (hlen : vs.length = G.edgeFinset.card)
      (hnd : (((u :: vs).zip vs).map (fun p ↦ s(p.1, p.2))).Nodup),
      ((walkFromList vs u hadj).copy rfl hlast).IsEulerian := by
    intro vs hadj hlast hlen hnd
    have hnd_e : (walkFromList vs u hadj).edges.Nodup := by
      rwa [walkFromList_edges u vs hadj]
    have htr : (walkFromList vs u hadj).IsTrail := ⟨hnd_e⟩
    have hsub : htr.edgesFinset ⊆ G.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr ((walkFromList vs u hadj).edges_subset_edgeSet (by simpa using he))
    have hcard : G.edgeFinset.card ≤ htr.edgesFinset.card := by
      have hcard_tr : htr.edgesFinset.card = G.edgeFinset.card := by
        rw [Finset.card_mk, Multiset.coe_card, Walk.length_edges, walkFromList_length, hlen]
      exact hcard_tr.ge
    have heq : htr.edgesFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard
    have heul := htr.isEulerian_of_forall_mem fun e he ↦ by
      have : e ∈ htr.edgesFinset := heq ▸ mem_edgeFinset.mpr he
      simpa using this
    have hcopy : ∀ {w₁ w₂ : Fin n} (hw : w₁ = w₂) (p : G.Walk u w₁),
        p.IsEulerian → (p.copy rfl hw).IsEulerian := fun hw p hp ↦ by subst hw; exact hp
    exact hcopy hlast _ heul
  obtain ⟨hlen_vs, hspec⟩ := listAvoiding_spec _ vs₁ vs₂ hav
  refine ⟨C₁, C₂, mk_eul vs₁ hadj₁ hlast₁ hlen₁ hnd₁, mk_eul vs₂ hadj₂ hlast₂ hlen₂ hnd₂,
    by simp [C₁, C₂, hlen_vs], fun i hi1 hi2 ↦ ?_⟩
  simp only [C₁, Walk.length_copy, walkFromList_length] at hi2
  have h1 : C₁.getVert i = vs₁[i - 1]'(by omega) := by
    rw [Walk.getVert_copy, walkFromList_getVert u vs₁ hadj₁ i (by omega)]
    cases i with | zero => omega | succ j => simp
  have h2 : C₂.getVert i = vs₂[i - 1]'(by omega) := by
    rw [Walk.getVert_copy, walkFromList_getVert u vs₂ hadj₂ i (by omega)]
    cases i with | zero => omega | succ j => simp
  rw [h1, h2]
  exact of_decide_eq_true (hspec (i - 1) (by omega) (by omega))

/-- Decidable adjacency instance for `minimalOrder8_a`. -/
local instance instMinimalOrder8AAdj : DecidableRel minimalOrder8_a.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `minimalOrder8_b`. -/
local instance instMinimalOrder8BAdj : DecidableRel minimalOrder8_b.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `order9Excess3_a`. -/
local instance instOrder9Excess3AAdj : DecidableRel order9Excess3_a.Adj := by
  change DecidableRel (graphFromPairs 9 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `order9Excess3_b`. -/
local instance instOrder9Excess3BAdj : DecidableRel order9Excess3_b.Adj := by
  change DecidableRel (graphFromPairs 9 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Isomorphism between `minimalOrder8_a` (`fig:minimal_8` (a)) and `gammaGraph 0 2 2 2`. -/
theorem minimalOrder8_a_iso_gammaGraph : Nonempty (minimalOrder8_a ≃g gammaGraph 0 2 2 2) := by
  let toFun : Fin 8 → GammaVertex 0 2 2 2
    | 0 => .onB 0
    | 1 => .onC 0
    | 2 => .onD 0
    | 3 => .onB 1
    | 4 => .onC 1
    | 5 => .onD 1
    | 6 => .u
    | 7 => .v
  let invFun : GammaVertex 0 2 2 2 → Fin 8
    | .u => 6
    | .v => 7
    | .onA i => Fin.elim0 i
    | .onB 0 => 0
    | .onB 1 => 3
    | .onC 0 => 1
    | .onC 1 => 4
    | .onD 0 => 2
    | .onD 1 => 5
  have hleft : ∀ x : Fin 8, invFun (toFun x) = x := fun x ↦ by fin_cases x <;> rfl
  have hright : ∀ y : GammaVertex 0 2 2 2, toFun (invFun y) = y := fun y ↦ by
    cases y with
    | u => rfl
    | v => rfl
    | onA i => exact Fin.elim0 i
    | onB i => fin_cases i <;> rfl
    | onC i => fin_cases i <;> rfl
    | onD i => fin_cases i <;> rfl
  let adjA : Fin 8 → Fin 8 → Bool
    | 0, 3 | 3, 0 | 0, 6 | 6, 0 | 1, 4 | 4, 1 | 1, 6 | 6, 1 | 2, 5 | 5, 2 => true
    | 2, 6 | 6, 2 | 3, 7 | 7, 3 | 4, 7 | 7, 4 | 5, 7 | 7, 5 | 6, 7 | 7, 6 => true
    | _, _ => false
  have hm_iff : ∀ x y : Fin 8, minimalOrder8_a.Adj x y ↔ adjA x y = true := by decide
  have hg_iff : ∀ x y : Fin 8,
      (gammaGraph 0 2 2 2).Adj (toFun x) (toFun y) ↔ adjA x y = true := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> decide
  exact ⟨⟨⟨toFun, invFun, hleft, hright⟩, fun {a b} ↦ (hg_iff a b).trans (hm_iff a b).symm⟩⟩

/-- Figure `fig:minimal_8` (a) (`ind2_8a.tex`): `minimalOrder8_a` is bipartite, Eulerian with
edge excess `2`, doubly Eulerian, has avoidance index `2`, and is non-regular. -/
theorem minimalOrder8_a_props :
    minimalOrder8_a.IsEulerianGraph ∧
    minimalOrder8_a.edgeExcess = 2 ∧
    minimalOrder8_a.IsDoublyEulerian ∧
    minimalOrder8_a.avoidanceIndex = 2 ∧
    ¬ ∃ d : ℕ, minimalOrder8_a.IsRegularOfDegree d := by
  obtain ⟨φ⟩ := minimalOrder8_a_iso_gammaGraph
  have heul : minimalOrder8_a.IsEulerianGraph :=
    φ.isEulerianGraph_iff.mpr
      (gammaGraph_isEulerianGraph (a := 0) (b := 2) (c := 2) (d := 2)
        (by decide) (by decide) (by decide))
  have hcard : minimalOrder8_a.edgeFinset.card = 10 := by decide
  have hxs : minimalOrder8_a.edgeExcess = 2 := by rw [edgeExcess_def, hcard]; decide
  have hbip : (gammaGraph 0 2 2 2).IsBipartite :=
    (theorem_a0_isBipartite_iff 2 2 2).mpr ⟨even_two, even_two, even_two⟩
  have hav : minimalOrder8_a.avoidanceIndex = 2 := by
    rw [φ.avoidanceIndex_eq]
    exact (theorem_a0 (b := 2) (c := 2) (d := 2)
      (by decide) (by decide) (by decide) (by decide)).mpr hbip
  have hne : minimalOrder8_a.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hdoub : minimalOrder8_a.IsDoublyEulerian :=
    (isDoublyEulerian_iff_two_le_avoidanceIndex hne).mpr ⟨heul, by omega⟩
  have hnreg : ¬ ∃ d : ℕ, minimalOrder8_a.IsRegularOfDegree d := by
    rintro ⟨d, hd⟩
    have h6 := hd 6; have h0 := hd 0
    have hd6 : minimalOrder8_a.degree 6 = 4 := by decide
    have hd0 : minimalOrder8_a.degree 0 = 2 := by decide
    omega
  exact ⟨heul, hxs, hdoub, hav, hnreg⟩

/-- Figure `fig:minimal_8` (b) (`ind2_8b.tex`): `minimalOrder8_b` is non-regular, Eulerian with
edge excess `4`, doubly Eulerian, and has avoidance index `2`. -/
theorem minimalOrder8_b_props :
    minimalOrder8_b.IsEulerianGraph ∧
    minimalOrder8_b.edgeExcess = 4 ∧
    minimalOrder8_b.IsDoublyEulerian ∧
    minimalOrder8_b.avoidanceIndex = 2 ∧
    ¬ ∃ d : ℕ, minimalOrder8_b.IsRegularOfDegree d := by
  have hconn : minimalOrder8_b.Connected := by
    have hreach : ∀ v : Fin 8, minimalOrder8_b.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.rfl
      · exact (by decide : minimalOrder8_b.Adj 0 6).reachable.trans
          (by decide : minimalOrder8_b.Adj 6 1).reachable
      · exact (by decide : minimalOrder8_b.Adj 0 6).reachable.trans
          (by decide : minimalOrder8_b.Adj 6 2).reachable
      · exact (by decide : minimalOrder8_b.Adj 0 6).reachable.trans
          (by decide : minimalOrder8_b.Adj 6 3).reachable
      · exact (by decide : minimalOrder8_b.Adj 0 4).reachable
      · exact (by decide : minimalOrder8_b.Adj 0 5).reachable
      · exact (by decide : minimalOrder8_b.Adj 0 6).reachable
      · exact (by decide : minimalOrder8_b.Adj 0 7).reachable
    exact Connected.mk (fun a b ↦ (hreach a).symm.trans (hreach b))
  have heul : minimalOrder8_b.IsEulerianGraph :=
    isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by fin_cases v <;> decide⟩
  have hcard : minimalOrder8_b.edgeFinset.card = 12 := by decide
  have hxs : minimalOrder8_b.edgeExcess = 4 := by rw [edgeExcess_def, hcard]; decide
  have hdoub : minimalOrder8_b.IsDoublyEulerian := by
    refine isDoublyEulerian_iff.mpr ⟨heul, fun v ↦ ?_⟩
    fin_cases v
    · exact isAvoidingPair_walkFromList 0
        [6,3,7,1,5,0,7,2,6,1,4,0] [4,1,5,0,7,1,6,3,7,2,6,0]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 1
        [5,0,7,1,6,3,7,2,6,0,4,1] [7,2,6,0,4,1,5,0,7,3,6,1]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 2
        [6,1,4,0,5,1,7,0,6,3,7,2] [7,0,5,1,4,0,6,3,7,1,6,2]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 3
        [6,0,7,2,6,1,5,0,4,1,7,3] [7,1,4,0,7,2,6,1,5,0,6,3]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 4
        [1,5,0,6,1,7,3,6,2,7,0,4] [0,6,1,7,3,6,2,7,0,5,1,4]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 5
        [0,7,3,6,2,7,1,6,0,4,1,5] [1,4,0,7,1,6,2,7,3,6,0,5]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 6
        [3,7,1,6,0,5,1,4,0,7,2,6] [1,4,0,7,2,6,3,7,1,5,0,6]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 7
        [3,6,1,7,0,4,1,5,0,6,2,7] [1,4,0,6,2,7,3,6,1,5,0,7]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
  have hne : minimalOrder8_b.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hle : minimalOrder8_b.avoidanceIndex ≤ 2 :=
    (minimalOrder8_b.avoidanceIndex_le_vertexAvoidanceIndex 2).trans
      ((vertexAvoidanceIndex_le_degree hne 2).trans (by decide))
  have hav : minimalOrder8_b.avoidanceIndex = 2 :=
    le_antisymm hle (hdoub.two_le_avoidanceIndex hne)
  have hnreg : ¬ ∃ d : ℕ, minimalOrder8_b.IsRegularOfDegree d := by
    rintro ⟨d, hd⟩
    have h0 := hd 0; have h2 := hd 2
    have hd0 : minimalOrder8_b.degree 0 = 4 := by decide
    have hd2 : minimalOrder8_b.degree 2 = 2 := by decide
    omega
  exact ⟨heul, hxs, hdoub, hav, hnreg⟩

/-- Figure `fig:n9e12` (a) (`ind2_9_12a.tex`): `order9Excess3_a` is bipartite, Eulerian with
edge excess `3`, doubly Eulerian, and has avoidance index `2`. -/
theorem order9Excess3_a_props :
    order9Excess3_a.IsBipartite ∧
    order9Excess3_a.IsEulerianGraph ∧
    order9Excess3_a.edgeExcess = 3 ∧
    order9Excess3_a.IsDoublyEulerian ∧
    order9Excess3_a.avoidanceIndex = 2 := by
  have hbip : order9Excess3_a.IsBipartite := by
    refine ⟨fun v : Fin 9 ↦ if v.val < 6 then (0 : Fin 2) else 1, ?_⟩
    decide
  have hconn : order9Excess3_a.Connected := by
    have hreach : ∀ v : Fin 9, order9Excess3_a.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.rfl
      · exact (by decide : order9Excess3_a.Adj 0 6).reachable.trans
          (by decide : order9Excess3_a.Adj 6 1).reachable
      · exact (by decide : order9Excess3_a.Adj 0 6).reachable.trans
          (by decide : order9Excess3_a.Adj 6 2).reachable
      · exact (by decide : order9Excess3_a.Adj 0 6).reachable.trans
          (by decide : order9Excess3_a.Adj 6 3).reachable
      · exact (by decide : order9Excess3_a.Adj 0 7).reachable.trans
          (by decide : order9Excess3_a.Adj 7 4).reachable
      · exact (by decide : order9Excess3_a.Adj 0 7).reachable.trans
          (by decide : order9Excess3_a.Adj 7 5).reachable
      · exact (by decide : order9Excess3_a.Adj 0 6).reachable
      · exact (by decide : order9Excess3_a.Adj 0 7).reachable
      · exact ((by decide : order9Excess3_a.Adj 0 7).reachable.trans
          (by decide : order9Excess3_a.Adj 7 4).reachable).trans
          (by decide : order9Excess3_a.Adj 4 8).reachable
    exact Connected.mk (fun a b ↦ (hreach a).symm.trans (hreach b))
  have heul : order9Excess3_a.IsEulerianGraph :=
    isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by fin_cases v <;> decide⟩
  have hcard : order9Excess3_a.edgeFinset.card = 12 := by decide
  have hxs : order9Excess3_a.edgeExcess = 3 := by rw [edgeExcess_def, hcard]; decide
  have hdoub : order9Excess3_a.IsDoublyEulerian := by
    refine isDoublyEulerian_iff.mpr ⟨heul, fun v ↦ ?_⟩
    fin_cases v
    · exact isAvoidingPair_walkFromList 0
        [6,1,7,4,8,2,6,3,8,5,7,0] [7,4,8,2,6,3,8,5,7,1,6,0]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 1
        [7,0,6,3,8,5,7,4,8,2,6,1] [6,2,8,5,7,4,8,3,6,0,7,1]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 2
        [6,3,8,5,7,0,6,1,7,4,8,2] [8,4,7,0,6,1,7,5,8,3,6,2]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 3
        [8,2,6,0,7,4,8,5,7,1,6,3] [6,0,7,4,8,5,7,1,6,2,8,3]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 4
        [7,1,6,2,8,3,6,0,7,5,8,4] [8,5,7,0,6,2,8,3,6,1,7,4]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 5
        [8,4,7,0,6,2,8,3,6,1,7,5] [7,0,6,2,8,3,6,1,7,4,8,5]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 6
        [3,8,4,7,1,6,2,8,5,7,0,6] [0,7,1,6,2,8,5,7,4,8,3,6]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 7
        [0,6,1,7,5,8,3,6,2,8,4,7] [4,8,2,6,0,7,5,8,3,6,1,7]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 8
        [2,6,0,7,5,8,3,6,1,7,4,8] [4,7,1,6,0,7,5,8,2,6,3,8]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
  have hne : order9Excess3_a.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hle : order9Excess3_a.avoidanceIndex ≤ 2 :=
    (order9Excess3_a.avoidanceIndex_le_vertexAvoidanceIndex 0).trans
      ((vertexAvoidanceIndex_le_degree hne 0).trans (by decide))
  exact ⟨hbip, heul, hxs, hdoub, le_antisymm hle (hdoub.two_le_avoidanceIndex hne)⟩

/-- Figure `fig:n9e12` (b) (`ind2_9_12b.tex`): `order9Excess3_b` is bipartite, Eulerian with
edge excess `3`, doubly Eulerian, and has avoidance index `2`. -/
theorem order9Excess3_b_props :
    order9Excess3_b.IsBipartite ∧
    order9Excess3_b.IsEulerianGraph ∧
    order9Excess3_b.edgeExcess = 3 ∧
    order9Excess3_b.IsDoublyEulerian ∧
    order9Excess3_b.avoidanceIndex = 2 := by
  have hbip : order9Excess3_b.IsBipartite := by
    refine ⟨fun v : Fin 9 ↦ if v.val < 4 ∨ v.val = 8 then (0 : Fin 2) else 1, ?_⟩
    decide
  have hconn : order9Excess3_b.Connected := by
    have hreach : ∀ v : Fin 9, order9Excess3_b.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.rfl
      · exact (((by decide : order9Excess3_b.Adj 0 4).reachable.trans
          (by decide : order9Excess3_b.Adj 4 8).reachable).trans
          (by decide : order9Excess3_b.Adj 8 5).reachable).trans
          (by decide : order9Excess3_b.Adj 5 1).reachable
      · exact (by decide : order9Excess3_b.Adj 0 6).reachable.trans
          (by decide : order9Excess3_b.Adj 6 2).reachable
      · exact (by decide : order9Excess3_b.Adj 0 6).reachable.trans
          (by decide : order9Excess3_b.Adj 6 3).reachable
      · exact (by decide : order9Excess3_b.Adj 0 4).reachable
      · exact ((by decide : order9Excess3_b.Adj 0 4).reachable.trans
          (by decide : order9Excess3_b.Adj 4 8).reachable).trans
          (by decide : order9Excess3_b.Adj 8 5).reachable
      · exact (by decide : order9Excess3_b.Adj 0 6).reachable
      · exact ((by decide : order9Excess3_b.Adj 0 6).reachable.trans
          (by decide : order9Excess3_b.Adj 6 2).reachable).trans
          (by decide : order9Excess3_b.Adj 2 7).reachable
      · exact (by decide : order9Excess3_b.Adj 0 4).reachable.trans
          (by decide : order9Excess3_b.Adj 4 8).reachable
    exact Connected.mk (fun a b ↦ (hreach a).symm.trans (hreach b))
  have heul : order9Excess3_b.IsEulerianGraph :=
    isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ by fin_cases v <;> decide⟩
  have hcard : order9Excess3_b.edgeFinset.card = 12 := by decide
  have hxs : order9Excess3_b.edgeExcess = 3 := by rw [edgeExcess_def, hcard]; decide
  have hdoub : order9Excess3_b.IsDoublyEulerian := by
    refine isDoublyEulerian_iff.mpr ⟨heul, fun v ↦ ?_⟩
    fin_cases v
    · exact isAvoidingPair_walkFromList 0
        [4,8,6,2,7,8,5,1,7,3,6,0] [6,2,7,8,5,1,7,3,6,8,4,0]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 1
        [7,3,6,2,7,8,6,0,4,8,5,1] [5,8,4,0,6,2,7,8,6,3,7,1]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 2
        [6,8,4,0,6,3,7,8,5,1,7,2] [7,1,5,8,4,0,6,3,7,8,6,2]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 3
        [6,0,4,8,5,1,7,2,6,8,7,3] [7,8,5,1,7,2,6,8,4,0,6,3]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 4
        [8,5,1,7,2,6,8,7,3,6,0,4] [0,6,8,5,1,7,3,6,2,7,8,4]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 5
        [1,7,3,6,8,7,2,6,0,4,8,5] [8,6,2,7,3,6,0,4,8,7,1,5]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 6
        [3,7,1,5,8,7,2,6,8,4,0,6] [0,4,8,7,2,6,3,7,1,5,8,6]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 7
        [3,6,8,7,2,6,0,4,8,5,1,7] [8,4,0,6,8,5,1,7,2,6,3,7]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
    · exact isAvoidingPair_walkFromList 8
        [4,0,6,3,7,2,6,8,7,1,5,8] [5,1,7,2,6,8,4,0,6,3,7,8]
        (by decide) (by decide) (by decide) (by decide) hcard.symm hcard.symm
        (by decide) (by decide) (by decide)
  have hne : order9Excess3_b.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hle : order9Excess3_b.avoidanceIndex ≤ 2 :=
    (order9Excess3_b.avoidanceIndex_le_vertexAvoidanceIndex 0).trans
      ((vertexAvoidanceIndex_le_degree hne 0).trans (by decide))
  exact ⟨hbip, heul, hxs, hdoub, le_antisymm hle (hdoub.two_le_avoidanceIndex hne)⟩

end SmallWitnesses

end Papers.arxiv_2304_11021
