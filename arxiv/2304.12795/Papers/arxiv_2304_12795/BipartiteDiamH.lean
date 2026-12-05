/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Carme Alvarez, Arnau Messegué,
   "The Diameter of Sum Basic Equilibria Games", arXiv:2304.12795,
   https://arxiv.org/abs/2304.12795v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2304_12795.BipartiteLocalSwap

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 2): Induced Diameter Bound on 2-Edge-Connected Components

Completes the local swap averaging argument from Section 2 of Aida Abiad, Carme Alvarez, and
Arnau Messegué, *The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795`):

- Diameter bound `≤ 2` for every `2`-edge-connected component `H` of a bipartite sum basic
  equilibrium:
  `IsSumBasicEquilibrium.diam_induce_le_two_of_isBipartite_of_isTwoEdgeComp`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
Theorem .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph PaperLib.SimpleGraph Set

section DiamHTheorem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H : Set V}

private lemma deltaMinusFinset_nonempty_of_notMem_branchComponent (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) {w u : V} (hu : u ∈ H) (hw : w ∉ branchComponent G H u) :
    (deltaMinusFinset G H w u).Nonempty := by
  obtain ⟨t, htH, hwt⟩ := exists_mem_branchComponent_of_connected hG hH.nonempty w
  have hut : u ≠ t := fun h ↦ hw (h ▸ hwt)
  obtain ⟨p, -, hlen⟩ := hH.connected_induce.exists_path_of_dist ⟨u, hu⟩ ⟨t, htH⟩
  cases p with
  | nil => exact (hut rfl).elim
  | @cons _ v _ huv q =>
    have hvH : v.1 ∈ H := v.2
    have hadj : G.Adj u v.1 := huv
    have hd_uv : G.dist t v.1 + 1 = G.dist t u := by
      have hq_dist : (G.induce H).dist v ⟨t, htH⟩ ≤ q.length := dist_le q
      have hle_ind : (G.induce H).dist v ⟨t, htH⟩ + 1 ≤
          (G.induce H).dist ⟨u, hu⟩ ⟨t, htH⟩ := by
        simp only [Walk.length_cons] at hlen; omega
      have htri : (G.induce H).dist ⟨u, hu⟩ ⟨t, htH⟩ ≤
          (G.induce H).dist ⟨u, hu⟩ v + (G.induce H).dist v ⟨t, htH⟩ :=
        hH.connected_induce.dist_triangle
      have h1 : (G.induce H).dist ⟨u, hu⟩ v = 1 := dist_eq_one_iff_adj.mpr huv
      rw [h1] at htri
      have heq_ind : (G.induce H).dist v ⟨t, htH⟩ + 1 =
          (G.induce H).dist ⟨u, hu⟩ ⟨t, htH⟩ := by
        omega
      rwa [hH.dist_induce_eq v ⟨t, htH⟩, hH.dist_induce_eq ⟨u, hu⟩ ⟨t, htH⟩,
        SimpleGraph.dist_comm (u := v.1) (v := t),
        SimpleGraph.dist_comm (u := u) (v := t)] at heq_ind
    have hwt_v := hH.hasNoExternalBypass.dist_eq_add_of_mem hG htH hwt hvH
    have hwt_u := hH.hasNoExternalBypass.dist_eq_add_of_mem hG htH hwt hu
    refine ⟨v.1, mem_deltaMinusFinset.mpr ⟨hvH, hadj, ?_⟩⟩
    omega

private lemma sum_neighborFinsetIn_deltaAt (hbip : G.IsBipartite) (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) {w u : V} (hu : u ∈ H) :
    (∑ v ∈ neighborFinsetIn G H u, deltaAt G H w u v) =
      (by
        classical
        exact if (deltaMinusFinset G H w u).card = 1 then
          ∑ v ∈ deltaMinusFinset G H w u,
            (((deltaPlusFinset G H w v).card : ℚ) - 1) / (((neighborFinsetIn G H v).card : ℚ) - 1)
        else 0) -
        ∑ v ∈ deltaMinusFinset G H w u,
          ((deltaMinusFinset G H w v).card : ℚ) / (((neighborFinsetIn G H v).card : ℚ) - 1) := by
  classical
  have hsub : deltaMinusFinset G H w u ⊆ neighborFinsetIn G H u := fun v hv ↦ by
    obtain ⟨hvH, huv, _⟩ := mem_deltaMinusFinset.mp hv
    exact mem_neighborFinsetIn.mpr ⟨hvH, huv⟩
  have hrewrite :
      (∑ v ∈ neighborFinsetIn G H u, deltaAt G H w u v) =
        ∑ v ∈ deltaMinusFinset G H w u,
          ((if (deltaMinusFinset G H w u).card = 1 then
              (((deltaPlusFinset G H w v).card : ℚ) - 1) /
                (((neighborFinsetIn G H v).card : ℚ) - 1)
            else 0) -
            ((deltaMinusFinset G H w v).card : ℚ) /
              (((neighborFinsetIn G H v).card : ℚ) - 1)) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨hvH, huv, _⟩ := mem_deltaMinusFinset.mp hv
      have hcases := deltaAt_eq hbip hG hH hu hvH huv w
      by_cases h1 : (deltaMinusFinset G H w u).card = 1
      · simp only [h1, ↓reduceIte]
        rw [hcases.1 h1 hv]
        ring
      · have hgt1 : 1 < (deltaMinusFinset G H w u).card := by
          have hpos : 0 < (deltaMinusFinset G H w u).card := Finset.card_pos.mpr ⟨v, hv⟩
          omega
        simp only [h1, ↓reduceIte, zero_sub]
        rw [hcases.2.1 hgt1 hv]
        ring
    · intro v hv hvnot
      obtain ⟨hvH, huv⟩ := mem_neighborFinsetIn.mp hv
      exact (deltaAt_eq hbip hG hH hu hvH huv w).2.2 hvnot
  rw [hrewrite, Finset.sum_sub_distrib]
  congr 1
  split_ifs with h1
  · rfl
  · simp

private lemma deltaAtSum_le_sum_sub_sum (hbip : G.IsBipartite) (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial) (w : V) :
    let Hfin : Finset V := by classical exact Finset.univ.filter (· ∈ H)
    let H1 : Finset V := Hfin.filter fun u ↦ (deltaMinusFinset G H w u).card = 1
    let Zw : Finset V :=
      Hfin.filter fun z ↦ (deltaMinusFinset G H w z).Nonempty ∧ (deltaPlusFinset G H w z).Nonempty
    deltaAtSum G H w ≤
      (∑ u ∈ H1,
        ∑ v ∈ deltaMinusFinset G H w u,
          (((deltaPlusFinset G H w v).card : ℚ) - 1) /
            (((neighborFinsetIn G H v).card : ℚ) - 1)) -
        (Zw.card : ℚ) := by
  classical
  intro Hfin H1 Zw
  have hsum : deltaAtSum G H w =
      (∑ u ∈ H1,
        ∑ v ∈ deltaMinusFinset G H w u,
          (((deltaPlusFinset G H w v).card : ℚ) - 1) /
            (((neighborFinsetIn G H v).card : ℚ) - 1)) -
        ∑ u ∈ Hfin, ∑ v ∈ deltaMinusFinset G H w u,
          ((deltaMinusFinset G H w v).card : ℚ) /
            (((neighborFinsetIn G H v).card : ℚ) - 1) := by
    rw [deltaAtSum_def]
    have hcongr :
        (∑ u ∈ Hfin, ∑ v ∈ neighborFinsetIn G H u, deltaAt G H w u v) =
          ∑ u ∈ Hfin,
            ((if (deltaMinusFinset G H w u).card = 1 then
                ∑ v ∈ deltaMinusFinset G H w u,
                  (((deltaPlusFinset G H w v).card : ℚ) - 1) /
                    (((neighborFinsetIn G H v).card : ℚ) - 1)
              else 0) -
              ∑ v ∈ deltaMinusFinset G H w u,
                ((deltaMinusFinset G H w v).card : ℚ) /
                  (((neighborFinsetIn G H v).card : ℚ) - 1)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      convert sum_neighborFinsetIn_deltaAt hbip hG hH (Finset.mem_filter.mp hu).2
    change (∑ u ∈ Hfin, ∑ v ∈ neighborFinsetIn G H u, deltaAt G H w u v) = _
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hswap :
      (∑ u ∈ Hfin, ∑ v ∈ deltaMinusFinset G H w u,
          ((deltaMinusFinset G H w v).card : ℚ) /
            (((neighborFinsetIn G H v).card : ℚ) - 1)) =
        ∑ v ∈ Hfin,
          ((deltaPlusFinset G H w v).card : ℚ) * ((deltaMinusFinset G H w v).card : ℚ) /
            (((neighborFinsetIn G H v).card : ℚ) - 1) := by
    have h1 :
        (∑ u ∈ Hfin, ∑ v ∈ deltaMinusFinset G H w u,
            ((deltaMinusFinset G H w v).card : ℚ) /
              (((neighborFinsetIn G H v).card : ℚ) - 1)) =
          ∑ u ∈ Hfin, ∑ v ∈ Hfin,
            if v ∈ deltaMinusFinset G H w u then
              ((deltaMinusFinset G H w v).card : ℚ) /
                (((neighborFinsetIn G H v).card : ℚ) - 1)
            else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.inter_eq_left.mpr]
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mem_deltaMinusFinset.mp hv).1⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvH : v ∈ H := (Finset.mem_filter.mp hv).2
    have hcongr2 :
        (∑ u ∈ Hfin,
            if v ∈ deltaMinusFinset G H w u then
              ((deltaMinusFinset G H w v).card : ℚ) /
                (((neighborFinsetIn G H v).card : ℚ) - 1)
            else 0) =
          ∑ u ∈ Hfin,
            if u ∈ deltaPlusFinset G H w v then
              ((deltaMinusFinset G H w v).card : ℚ) /
                (((neighborFinsetIn G H v).card : ℚ) - 1)
            else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [mem_deltaMinusFinset_iff_mem_deltaPlusFinset (Finset.mem_filter.mp hu).2 hvH]
    rw [hcongr2, Finset.sum_ite_mem, Finset.inter_comm, Finset.inter_eq_left.mpr (fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (mem_deltaPlusFinset.mp hu).1⟩),
      Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
  have hZw : (Zw.card : ℚ) ≤
      ∑ v ∈ Hfin,
        ((deltaPlusFinset G H w v).card : ℚ) * ((deltaMinusFinset G H w v).card : ℚ) /
          (((neighborFinsetIn G H v).card : ℚ) - 1) := by
    have hZw_sub : Zw ⊆ Hfin := Finset.filter_subset _ Hfin
    calc (Zw.card : ℚ) = ∑ _ ∈ Zw, (1 : ℚ) := by simp
      _ ≤ ∑ v ∈ Zw,
            ((deltaPlusFinset G H w v).card : ℚ) * ((deltaMinusFinset G H w v).card : ℚ) /
              (((neighborFinsetIn G H v).card : ℚ) - 1) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [Finset.mem_filter] at hv
          have hvH : v ∈ H := (Finset.mem_filter.mp hv.1).2
          have hdeg : 2 ≤ (neighborFinsetIn G H v).card :=
            two_le_card_neighborFinsetIn hH hnt hvH
          have hsum_card := card_deltaMinusFinset_add_card_deltaPlusFinset hbip hG H w v
          have hm : 1 ≤ (deltaMinusFinset G H w v).card := Finset.card_pos.mpr hv.2.1
          have hp : 1 ≤ (deltaPlusFinset G H w v).card := Finset.card_pos.mpr hv.2.2
          have hnn : (0 : ℤ) ≤
              (((deltaPlusFinset G H w v).card : ℤ) - 1) *
                (((deltaMinusFinset G H w v).card : ℤ) - 1) :=
            mul_nonneg (by omega) (by omega)
          have hmul_int : ((neighborFinsetIn G H v).card : ℤ) - 1 ≤
              ((deltaPlusFinset G H w v).card : ℤ) * ((deltaMinusFinset G H w v).card : ℤ) := by
            have hsum_int : ((deltaMinusFinset G H w v).card : ℤ) +
                ((deltaPlusFinset G H w v).card : ℤ) = ((neighborFinsetIn G H v).card : ℤ) := by
              exact_mod_cast hsum_card
            nlinarith
          have hden : (0 : ℚ) < ((neighborFinsetIn G H v).card : ℚ) - 1 := by
            have : (2 : ℚ) ≤ (neighborFinsetIn G H v).card := by exact_mod_cast hdeg
            linarith
          rw [le_div_iff₀ hden, one_mul]
          exact_mod_cast hmul_int
      _ ≤ ∑ v ∈ Hfin,
            ((deltaPlusFinset G H w v).card : ℚ) * ((deltaMinusFinset G H w v).card : ℚ) /
              (((neighborFinsetIn G H v).card : ℚ) - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hZw_sub fun v hv _ ↦ ?_
          have hvH : v ∈ H := (Finset.mem_filter.mp hv).2
          have hdeg : 2 ≤ (neighborFinsetIn G H v).card :=
            two_le_card_neighborFinsetIn hH hnt hvH
          have hden : (0 : ℚ) ≤ ((neighborFinsetIn G H v).card : ℚ) - 1 := by
            have : (2 : ℚ) ≤ (neighborFinsetIn G H v).card := by exact_mod_cast hdeg
            linarith
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hden
  linarith [hsum, hswap, hZw]

private lemma term_deltaPlus_le_one (hbip : G.IsBipartite) (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial) {w u v : V}
    (hv : v ∈ deltaMinusFinset G H w u) :
    (((deltaPlusFinset G H w v).card : ℚ) - 1) / (((neighborFinsetIn G H v).card : ℚ) - 1) ≤ 1 := by
  have hvH : v ∈ H := (mem_deltaMinusFinset.mp hv).1
  have hdeg : 2 ≤ (neighborFinsetIn G H v).card := two_le_card_neighborFinsetIn hH hnt hvH
  have hsum_card := card_deltaMinusFinset_add_card_deltaPlusFinset hbip hG H w v
  have hden : (0 : ℚ) < ((neighborFinsetIn G H v).card : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (neighborFinsetIn G H v).card := by exact_mod_cast hdeg
    linarith
  rw [div_le_one hden]
  have hle : (deltaPlusFinset G H w v).card ≤ (neighborFinsetIn G H v).card := by omega
  have hle' : ((deltaPlusFinset G H w v).card : ℚ) ≤ (neighborFinsetIn G H v).card := by
    exact_mod_cast hle
  linarith

private lemma term_deltaPlus_lt_one_of_not_adj (hbip : G.IsBipartite) (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial) {w t u v : V} (ht : t ∈ H)
    (hw : w ∈ branchComponent G H t) (hv : v ∈ deltaMinusFinset G H w u) (hntu : ¬G.Adj t u) :
    (((deltaPlusFinset G H w v).card : ℚ) - 1) / (((neighborFinsetIn G H v).card : ℚ) - 1) < 1 := by
  obtain ⟨hvH, huv, _⟩ := mem_deltaMinusFinset.mp hv
  have hdeg : 2 ≤ (neighborFinsetIn G H v).card := two_le_card_neighborFinsetIn hH hnt hvH
  have hsum_card := card_deltaMinusFinset_add_card_deltaPlusFinset hbip hG H w v
  have hvt : v ≠ t := fun h ↦ hntu (h ▸ huv.symm)
  have hw_not : w ∉ branchComponent G H v := fun hmem ↦
    hvt (hH.hasNoExternalBypass.eq_of_mem_branchComponent hvH ht hmem hw)
  have hne : (deltaMinusFinset G H w v).Nonempty :=
    deltaMinusFinset_nonempty_of_notMem_branchComponent hG hH hvH hw_not
  have hpos : 1 ≤ (deltaMinusFinset G H w v).card := Finset.card_pos.mpr hne
  have hden : (0 : ℚ) < ((neighborFinsetIn G H v).card : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (neighborFinsetIn G H v).card := by exact_mod_cast hdeg
    linarith
  rw [div_lt_one hden]
  have hlt : (deltaPlusFinset G H w v).card < (neighborFinsetIn G H v).card := by omega
  have hlt' : ((deltaPlusFinset G H w v).card : ℚ) < (neighborFinsetIn G H v).card := by
    exact_mod_cast hlt
  linarith

private lemma deltaAtSum_nonpos (hbip : G.IsBipartite) (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial) (w : V) :
    deltaAtSum G H w ≤ 0 := by
  classical
  let Hfin : Finset V := Finset.univ.filter (· ∈ H)
  let H1 : Finset V := Hfin.filter fun u ↦ (deltaMinusFinset G H w u).card = 1
  let Zw : Finset V :=
    Hfin.filter fun z ↦ (deltaMinusFinset G H w z).Nonempty ∧ (deltaPlusFinset G H w z).Nonempty
  have hbound := deltaAtSum_le_sum_sub_sum hbip hG hH hnt w
  dsimp only at hbound
  have h1_le :
      (∑ u ∈ H1, ∑ v ∈ deltaMinusFinset G H w u,
          (((deltaPlusFinset G H w v).card : ℚ) - 1) /
            (((neighborFinsetIn G H v).card : ℚ) - 1)) ≤ H1.card := by
    calc (∑ u ∈ H1, ∑ v ∈ deltaMinusFinset G H w u,
            (((deltaPlusFinset G H w v).card : ℚ) - 1) /
              (((neighborFinsetIn G H v).card : ℚ) - 1))
        ≤ ∑ u ∈ H1, (1 : ℚ) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.mem_filter] at hu
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hu.2
          rw [hv_eq, Finset.sum_singleton]
          exact term_deltaPlus_le_one hbip hG hH hnt (hv_eq ▸ Finset.mem_singleton_self v)
      _ = H1.card := by simp
  have hsub : H1 ⊆ Zw := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, Finset.card_pos.mp (by omega), Finset.card_pos.mp ?_⟩
    have hdeg := two_le_card_neighborFinsetIn hH hnt (Finset.mem_filter.mp hu.1).2
    have hsum_card := card_deltaMinusFinset_add_card_deltaPlusFinset hbip hG H w u
    omega
  have hcard : (H1.card : ℚ) ≤ Zw.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

private lemma dist_getVert_eq_of_length_eq_dist {α : Type*} {K : SimpleGraph α}
    (hK : K.Connected) :
    ∀ {a b : α} (p : K.Walk a b), p.length = K.dist a b →
      ∀ k, k ≤ p.length → K.dist a (p.getVert k) = k := by
  have key : ∀ {x y : α} (q : K.Walk x y) (i : ℕ), i ≤ q.length →
      K.dist x (q.getVert i) ≤ i ∧ K.dist (q.getVert i) y ≤ q.length - i := by
    intro x y q
    induction q with
    | nil =>
      intro i hi
      have : i = 0 := by simpa using hi
      subst this
      simp
    | @cons x z y hxz r ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [Walk.getVert_zero, dist_self, zero_le, Walk.length_cons, Nat.sub_zero,
          true_and]
        exact dist_le (Walk.cons hxz r)
      | succ i' =>
        simp only [Walk.length_cons] at hi
        obtain ⟨h1, h2⟩ := ih i' (by omega)
        have htri : K.dist x (r.getVert i') ≤ K.dist x z + K.dist z (r.getVert i') :=
          hK.dist_triangle
        rw [dist_eq_one_iff_adj.mpr hxz] at htri
        change K.dist x (r.getVert i') ≤ i' + 1 ∧ K.dist (r.getVert i') y ≤ r.length + 1 - (i' + 1)
        exact ⟨by omega, by omega⟩
  intro a b p hlen k hk
  obtain ⟨h1, h2⟩ := key p k hk
  have htri : K.dist a b ≤ K.dist a (p.getVert k) + K.dist (p.getVert k) b := hK.dist_triangle
  omega

private lemma deltaAtSum_lt_zero_of_two_lt_diam (hbip : G.IsBipartite) (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial) (hdiam : 2 < (G.induce H).diam) :
    ∃ w : V, deltaAtSum G H w < 0 := by
  classical
  have : Nonempty H := ⟨⟨hH.nonempty.some, hH.nonempty.some_mem⟩⟩
  obtain ⟨a, b, hab⟩ := (G.induce H).exists_dist_eq_diam
  have h3 : 3 ≤ (G.induce H).dist a b := by omega
  obtain ⟨p, _, hlen⟩ := hH.connected_induce.exists_path_of_dist a b
  let x₁ : V := a.1
  let x₂ : V := (p.getVert 1).1
  let x₃ : V := (p.getVert 2).1
  let x₄ : V := (p.getVert 3).1
  have hx₁H : x₁ ∈ H := a.2
  have hx₂H : x₂ ∈ H := (p.getVert 1).2
  have hx₃H : x₃ ∈ H := (p.getVert 2).2
  have hx₄H : x₄ ∈ H := (p.getVert 3).2
  have hd1 : (G.induce H).dist a (p.getVert 1) = 1 :=
    dist_getVert_eq_of_length_eq_dist hH.connected_induce p hlen 1 (by omega)
  have hd2 : (G.induce H).dist a (p.getVert 2) = 2 :=
    dist_getVert_eq_of_length_eq_dist hH.connected_induce p hlen 2 (by omega)
  have hd3 : (G.induce H).dist a (p.getVert 3) = 3 :=
    dist_getVert_eq_of_length_eq_dist hH.connected_induce p hlen 3 (by omega)
  have hGd1 : G.dist x₁ x₂ = 1 := (hH.dist_induce_eq a (p.getVert 1)).symm.trans hd1
  have hGd2 : G.dist x₁ x₃ = 2 := (hH.dist_induce_eq a (p.getVert 2)).symm.trans hd2
  have hGd3 : G.dist x₁ x₄ = 3 := (hH.dist_induce_eq a (p.getVert 3)).symm.trans hd3
  have hadj23 : G.Adj x₃ x₂ := ((p.adj_getVert_succ (i := 1) (by omega)).symm : _)
  have hadj34 : G.Adj x₃ x₄ := (p.adj_getVert_succ (i := 2) (by omega) : _)
  have hx₂_mem : x₂ ∈ deltaMinusFinset G H x₁ x₃ :=
    mem_deltaMinusFinset.mpr ⟨hx₂H, hadj23, by omega⟩
  have hx₄_mem : x₄ ∈ deltaPlusFinset G H x₁ x₃ :=
    mem_deltaPlusFinset.mpr ⟨hx₄H, hadj34, by omega⟩
  have hnadj13 : ¬G.Adj x₁ x₃ := fun h ↦ by
    have := dist_eq_one_iff_adj.mpr h
    omega
  refine ⟨x₁, ?_⟩
  let Hfin : Finset V := Finset.univ.filter (· ∈ H)
  let H1 : Finset V := Hfin.filter fun u ↦ (deltaMinusFinset G H x₁ u).card = 1
  let Zw : Finset V :=
    Hfin.filter fun z ↦
      (deltaMinusFinset G H x₁ z).Nonempty ∧ (deltaPlusFinset G H x₁ z).Nonempty
  have hbound := deltaAtSum_le_sum_sub_sum hbip hG hH hnt x₁
  dsimp only at hbound
  have hx₃_Zw : x₃ ∈ Zw :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₃, hx₃H⟩,
      ⟨x₂, hx₂_mem⟩, ⟨x₄, hx₄_mem⟩⟩
  have hsub : H1 ⊆ Zw := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, Finset.card_pos.mp (by omega), Finset.card_pos.mp ?_⟩
    have hdeg := two_le_card_neighborFinsetIn hH hnt (Finset.mem_filter.mp hu.1).2
    have hsum_card := card_deltaMinusFinset_add_card_deltaPlusFinset hbip hG H x₁ u
    omega
  by_cases hx₃_H1 : x₃ ∈ H1
  · have h1_lt :
        (∑ u ∈ H1, ∑ v ∈ deltaMinusFinset G H x₁ u,
            (((deltaPlusFinset G H x₁ v).card : ℚ) - 1) /
              (((neighborFinsetIn G H v).card : ℚ) - 1)) < H1.card := by
      have hle_fn (u : V) (hu : u ∈ H1) :
          (∑ v ∈ deltaMinusFinset G H x₁ u,
              (((deltaPlusFinset G H x₁ v).card : ℚ) - 1) /
                (((neighborFinsetIn G H v).card : ℚ) - 1)) ≤ (1 : ℚ) := by
        rw [Finset.mem_filter] at hu
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hu.2
        rw [hv_eq, Finset.sum_singleton]
        exact term_deltaPlus_le_one hbip hG hH hnt (hv_eq ▸ Finset.mem_singleton_self v)
      have hlt_x₃ :
          (∑ v ∈ deltaMinusFinset G H x₁ x₃,
              (((deltaPlusFinset G H x₁ v).card : ℚ) - 1) /
                (((neighborFinsetIn G H v).card : ℚ) - 1)) < (1 : ℚ) := by
        have hx₃_card : (deltaMinusFinset G H x₁ x₃).card = 1 := (Finset.mem_filter.mp hx₃_H1).2
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hx₃_card
        rw [hv_eq, Finset.sum_singleton]
        exact term_deltaPlus_lt_one_of_not_adj hbip hG hH hnt hx₁H
          (self_mem_branchComponent G H x₁) (hv_eq ▸ Finset.mem_singleton_self v) hnadj13
      have hsum_lt := Finset.sum_lt_sum hle_fn ⟨x₃, hx₃_H1, hlt_x₃⟩
      simpa using hsum_lt
    have hcard : (H1.card : ℚ) ≤ Zw.card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  · have h1_le :
        (∑ u ∈ H1, ∑ v ∈ deltaMinusFinset G H x₁ u,
            (((deltaPlusFinset G H x₁ v).card : ℚ) - 1) /
              (((neighborFinsetIn G H v).card : ℚ) - 1)) ≤ H1.card := by
      calc (∑ u ∈ H1, ∑ v ∈ deltaMinusFinset G H x₁ u,
              (((deltaPlusFinset G H x₁ v).card : ℚ) - 1) /
                (((neighborFinsetIn G H v).card : ℚ) - 1))
          ≤ ∑ u ∈ H1, (1 : ℚ) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            rw [Finset.mem_filter] at hu
            obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hu.2
            rw [hv_eq, Finset.sum_singleton]
            exact term_deltaPlus_le_one hbip hG hH hnt (hv_eq ▸ Finset.mem_singleton_self v)
        _ = H1.card := by simp
    have hssub : H1 ⊂ Zw := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hx₃_H1 (heq ▸ hx₃_Zw)⟩
    have hcard_lt : (H1.card : ℚ) < Zw.card := by
      exact_mod_cast Finset.card_lt_card hssub
    linarith

/-- **Theorem.** Every `2`-edge-connected component `H` of a bipartite sum
basic equilibrium graph has induced diameter at most `2`. -/
theorem IsSumBasicEquilibrium.diam_induce_le_two_of_isBipartite_of_isTwoEdgeComp
    (hG : IsSumBasicEquilibrium G) (hbip : G.IsBipartite) {H : Set V}
    (hH : IsTwoEdgeComp G H) : (G.induce H).diam ≤ 2 := by
  by_cases hnt : H.Nontrivial
  · by_contra! hdiam
    obtain ⟨w, hw⟩ := deltaAtSum_lt_zero_of_two_lt_diam hbip hG.connected hH hnt hdiam
    have hle_zero (z : V) : deltaAtSum G H z ≤ 0 :=
      deltaAtSum_nonpos hbip hG.connected hH hnt z
    have htot_lt : bipartiteSwapTotal G H < 0 := by
      rw [bipartiteSwapTotal_eq_sum_deltaAtSum G H]
      have hsum_lt := Finset.sum_lt_sum (fun z _ ↦ hle_zero z) ⟨w, Finset.mem_univ w, hw⟩
      simpa using hsum_lt
    exact htot_lt.not_ge (hG.bipartiteSwapTotal_nonneg hH hnt)
  · rw [Set.not_nontrivial_iff] at hnt
    have : Subsingleton H := ⟨fun a b ↦ Subtype.ext (hnt a.2 b.2)⟩
    rw [diam, ediam_eq_zero_of_subsingleton]
    simp

end DiamHTheorem

end Papers.arxiv_2304_12795
