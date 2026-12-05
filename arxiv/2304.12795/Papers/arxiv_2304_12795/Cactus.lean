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

public import Papers.arxiv_2304_12795.Block
public import Papers.arxiv_2304_12795.CactusCycle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 3 (Part 2): Cactus Graphs in Sum Basic Equilibria

Formalizes the cactus-graph portion of Section 3 of Aida Abiad, Carme Alvarez, and Arnau
Messegué, *The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795`):

- **Cycle length and branch-balance lemma**:
  `IsSumBasicEquilibrium.cycle_length_le_five_and_ncard_branchComponent_eq`, showing that every
  simple cycle `c` in a cactus sum basic equilibrium `G` has length at most `5`, and when
  `c.length = 4` or `c.length = 5`, all vertices of its cycle block `H = {x | x ∈ c.support}`
  have equal branch-component cardinalities `|W_H(x)| = |W_H(y)|`.
- **At most one cycle of length `> 3`**:
  `IsSumBasicEquilibrium.toSubgraph_eq_of_isCactus_of_three_lt_length`.
- **Main cactus diameter theorem**:
  `IsSumBasicEquilibrium.diam_le_two_of_isCactus`, proving `G.diam ≤ 2` for every cactus sum
  basic equilibrium graph `G`.
- **Concrete witnesses**: `cycleGraph_five_witness` (`C_5` is a non-bipartite, non-block-graph
  cactus sum basic equilibrium of diameter `2`) and `cycleGraph_six_cactus_not_equilibrium`
  (`C_6` is a cactus graph of diameter `3` that fails equilibrium stability).

## Source correspondence

Corresponds to `main.tex`, Section 3:
Lemma , Corollary , and the final unlabelled cactus
diameter theorem.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph PaperLib.SimpleGraph Set

section CactusEquilibria

/-- **Lemma.** Let `c` be a simple cycle in a cactus sum basic equilibrium
graph `G` and let `H = {x | x ∈ c.support}` be the cycle block that `c` defines. Then
`c.length ≤ 5`, and when `c.length = 4` or `c.length = 5`, all vertices of `H` have equal
branch-component cardinalities `(G.branchComponent H x).ncard = (G.branchComponent H y).ncard`. -/
theorem IsSumBasicEquilibrium.cycle_length_le_five_and_ncard_branchComponent_eq {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : IsSumBasicEquilibrium G) (hCac : G.IsCactus)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.length ≤ 5 ∧
      ((c.length = 4 ∨ c.length = 5) →
        ∀ x ∈ ({z : V | z ∈ c.support} : Set V), ∀ y ∈ ({z : V | z ∈ c.support} : Set V),
          (branchComponent G {z : V | z ∈ c.support} x).ncard =
            (branchComponent G {z : V | z ∈ c.support} y).ncard) := by
  classical
  open scoped Fin.CommRing in
  let H : Set V := {z : V | z ∈ c.support}
  have hl3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  let ufn : Fin c.length → V := fun k ↦ c.getVert k.val
  have hufn_surj : ∀ z ∈ H, ∃ k : Fin c.length, ufn k = z := fun z hz ↦ by
    refine ⟨(IsCactus.cycleGraphIsoSupport hCac hc).symm ⟨z, hz⟩, ?_⟩
    have h := congrArg Subtype.val
      ((IsCactus.cycleGraphIsoSupport hCac hc).apply_symm_apply ⟨z, hz⟩)
    rw [IsCactus.cycleGraphIsoSupport_apply hCac hc] at h
    exact h
  by_cases hl4 : 4 ≤ c.length
  · let Wsize : Fin c.length → ℤ := fun k ↦ ((branchComponent G H (ufn k)).ncard : ℤ)
    have hcycle_swap_bound (i : Fin c.length) :
        (0 : ℤ) ≤ Wsize (i + 1) - Wsize (i + 2) - (if 5 < c.length then Wsize (i + 3) else 0) :=
      cycle_swap_bound hG hCac hc hl4 i
    have hshift (k : Fin c.length) :
        ∑ i : Fin c.length, Wsize (i + k) = ∑ i : Fin c.length, Wsize i :=
      Equiv.sum_comp (Equiv.addRight k) Wsize
    have hl5 : c.length ≤ 5 := by
      by_contra! hl6
      have hsum_nn : 0 ≤ ∑ i : Fin c.length, (Wsize (i + 1) - Wsize (i + 2) - Wsize (i + 3)) := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hb := hcycle_swap_bound i
        simpa [hl6] using hb
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift 1, hshift 2, hshift 3] at hsum_nn
      have hpos : 0 < ∑ i : Fin c.length, Wsize i := by
        refine Finset.sum_pos (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
        have hnc := (branchComponent_nonempty G H (ufn i)).ncard_pos (Set.toFinite _)
        change (0 : ℤ) < ((branchComponent G H (ufn i)).ncard : ℤ)
        exact_mod_cast hnc
      omega
    refine ⟨hl5, fun _ x hx y hy ↦ ?_⟩
    have hnot5 : ¬(5 < c.length) := by omega
    have hsum_zero : ∑ i : Fin c.length, (Wsize (i + 1) - Wsize (i + 2)) = 0 := by
      rw [Finset.sum_sub_distrib, hshift 1, hshift 2, sub_self]
    have hnn_all :
        ∀ i ∈ (Finset.univ : Finset (Fin c.length)), 0 ≤ Wsize (i + 1) - Wsize (i + 2) :=
      fun i _ ↦ by
        have hb := hcycle_swap_bound i
        simpa [hnot5] using hb
    have heq_step (i : Fin c.length) : Wsize (i + 1) = Wsize (i + 2) := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn_all).mp hsum_zero i (Finset.mem_univ i)
      omega
    have heq_succ (k : Fin c.length) : Wsize k = Wsize (k + 1) := by
      have h := heq_step (k - 1)
      have h1 : (k - 1) + 1 = k := sub_add_cancel k 1
      have h2 : (k - 1) + 2 = k + 1 := by ring
      rwa [h1, h2] at h
    have heq_all (a b : Fin c.length) : Wsize a = Wsize b := by
      have step : ∀ m : ℕ, Wsize a = Wsize (a + (m : Fin c.length)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hadd : a + ((m + 1 : ℕ) : Fin c.length) = (a + (m : Fin c.length)) + 1 := by
            push_cast; ring
          rw [hadd]
          exact ih.trans (heq_succ _)
      have hcast : ((b - a).val : Fin c.length) = b - a :=
        Fin.ext (by simp)
      have hab : a + ((b - a).val : Fin c.length) = b := by
        rw [hcast]
        ring
      rw [step (b - a).val, hab]
    obtain ⟨kx, hkx⟩ := hufn_surj x hx
    obtain ⟨ky, hky⟩ := hufn_surj y hy
    have hxy := heq_all kx ky
    dsimp only [Wsize] at hxy
    rw [hkx, hky] at hxy
    exact Int.ofNat.inj hxy
  · exact ⟨by omega, fun h ↦ by omega⟩

/-- **Corollary.** Any finite cactus sum basic equilibrium graph contains
at most one simple cycle of length strictly greater than `3` (up to trace subgraph equality). -/
theorem IsSumBasicEquilibrium.toSubgraph_eq_of_isCactus_of_three_lt_length {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : IsSumBasicEquilibrium G) (hCac : G.IsCactus)
    {u v : V} {c₁ : G.Walk u u} {c₂ : G.Walk v v} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hl₁ : 3 < c₁.length) (hl₂ : 3 < c₂.length) :
    c₁.toSubgraph = c₂.toSubgraph := by
  by_contra hne
  let H := {x : V | x ∈ c₁.support}
  let H' := {x : V | x ∈ c₂.support}
  have hB : G.IsBlock H := IsCactus.isBlock_support_of_isCycle hCac hc₁
  have hB' : G.IsBlock H' := IsCactus.isBlock_support_of_isCycle hCac hc₂
  have hHne : H ≠ H' := by
    intro heq
    have hinter := (isCactus_iff_forall_cycle_inter_subsingleton.mp hCac).2 hc₁ hc₂ hne
    have hcard := PaperLib.SimpleGraph.Walk.IsCycle.ncard_support_eq_length hc₁
    have hsub : H.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite H)).mpr (by
      have : H = H ∩ H' := by rw [← heq, Set.inter_self]
      rw [this]; exact hinter)
    dsimp only [H] at hsub
    omega
  obtain ⟨u₀, hu₀, hsubH'⟩ :=
    IsBlock.subset_branchComponent_of_ne hG.connected hB hB' hHne.symm
  obtain ⟨u'₀, hu'₀, hsubH⟩ :=
    IsBlock.subset_branchComponent_of_ne hG.connected hB' hB hHne
  have hH_nt : H.Nontrivial := by
    rw [← Set.one_lt_ncard_iff_nontrivial]
    rw [PaperLib.SimpleGraph.Walk.IsCycle.ncard_support_eq_length hc₁]
    omega
  have hH'_nt : H'.Nontrivial := by
    rw [← Set.one_lt_ncard_iff_nontrivial]
    rw [PaperLib.SimpleGraph.Walk.IsCycle.ncard_support_eq_length hc₂]
    omega
  obtain ⟨v₀, hv₀, hv₀u₀⟩ := hH_nt.exists_ne u₀
  obtain ⟨v'₀, hv'₀, hv'₀u'₀⟩ := hH'_nt.exists_ne u'₀
  have hlt1 : (branchComponent G H v₀).ncard < (branchComponent G H' u'₀).ncard :=
    IsBlock.ncard_branchComponent_lt_of_ne hB hu₀ hsubH' hu'₀ hsubH hv₀ hv₀u₀
  have hlt2 : (branchComponent G H' v'₀).ncard < (branchComponent G H u₀).ncard :=
    IsBlock.ncard_branchComponent_lt_of_ne hB' hu'₀ hsubH hu₀ hsubH' hv'₀ hv'₀u'₀
  obtain ⟨hl1_le, hconst1⟩ := hG.cycle_length_le_five_and_ncard_branchComponent_eq hCac hc₁
  obtain ⟨hl2_le, hconst2⟩ := hG.cycle_length_le_five_and_ncard_branchComponent_eq hCac hc₂
  have heq1 := hconst1 (by omega) v₀ hv₀ u₀ hu₀
  have heq2 := hconst2 (by omega) v'₀ hv'₀ u'₀ hu'₀
  dsimp only [H, H'] at hlt1 hlt2
  omega

/-- **Main Cactus Diameter Theorem.** Every finite cactus graph that is a sum basic equilibrium
has diameter at most `2`. -/
theorem IsSumBasicEquilibrium.diam_le_two_of_isCactus {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsSumBasicEquilibrium G) (hCac : G.IsCactus) : G.diam ≤ 2 := by
  by_cases htri : ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → c.length ≤ 3
  · exact hG.diam_le_two_of_isBlockGraph
      (IsCactus.isBlockGraph_of_forall_cycle_length_le_three hCac htri)
  · push Not at htri
    obtain ⟨u, c, hc, hlen3⟩ := htri
    obtain ⟨hlen5, hconst⟩ := hG.cycle_length_le_five_and_ncard_branchComponent_eq hCac hc
    let H := {x : V | x ∈ c.support}
    have hB : G.IsBlock H := IsCactus.isBlock_support_of_isCycle hCac hc
    have hl4 : 4 ≤ c.length := by omega
    have : NeZero c.length := ⟨by omega⟩
    have h_one (x : V) (hx : x ∈ H) : (branchComponent G H x).ncard = 1 := by
      let i : Fin c.length := (IsCactus.cycleGraphIsoSupport hCac hc).symm ⟨x, hx⟩
      have hix : c.getVert i.val = x := by
        have h := congrArg Subtype.val
          ((IsCactus.cycleGraphIsoSupport hCac hc).apply_symm_apply ⟨x, hx⟩)
        rw [IsCactus.cycleGraphIsoSupport_apply hCac hc] at h
        exact h
      let j : Fin c.length := i + 1
      have hj : c.getVert j.val ∈ H := c.getVert_mem_support j.val
      have hadj : G.Adj x (c.getVert j.val) := by
        rw [← hix]
        exact (IsCactus.adj_getVert_iff_of_isCycle hCac hc i j).mpr
          (TauCeti.cycleGraph_adj_add_one (by omega) i)
      have heq_w := hconst (by omega) x hx (c.getVert j.val) hj
      rcases hG.ncard_branchComponent_eq_one_or_of_isBlock_of_adj hB hx hj hadj with h | h
      · exact h
      · exact heq_w.trans h
    have hH_univ : H = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
      obtain ⟨x, hx, hzx⟩ := exists_mem_branchComponent_of_connected hG.connected hB.nonempty z
      have h1 := h_one x hx
      have hsub : (branchComponent G H x).Subsingleton :=
        (Set.ncard_le_one (Set.toFinite _)).mp h1.le
      have hzx_eq : z = x := hsub hzx (self_mem_branchComponent G H x)
      exact hzx_eq ▸ hx
    have : Nonempty V := hG.connected.nonempty
    have hmin_le : ∀ {m : ℕ}, (m = 4 ∨ m = 5) → ∀ a b : Fin m,
        min (b - a).val (a - b).val ≤ 2 := by
      rintro m (rfl | rfl) a b <;> fin_cases a <;> fin_cases b <;> decide
    have hdiam_bound : ∀ a b : V, G.dist a b ≤ 2 := by
      intro a b
      have haH : a ∈ H := hH_univ ▸ Set.mem_univ a
      have hbH : b ∈ H := hH_univ ▸ Set.mem_univ b
      let i : Fin c.length := (IsCactus.cycleGraphIsoSupport hCac hc).symm ⟨a, haH⟩
      let j : Fin c.length := (IsCactus.cycleGraphIsoSupport hCac hc).symm ⟨b, hbH⟩
      have hia : c.getVert i.val = a := by
        have h := congrArg Subtype.val
          ((IsCactus.cycleGraphIsoSupport hCac hc).apply_symm_apply ⟨a, haH⟩)
        rw [IsCactus.cycleGraphIsoSupport_apply hCac hc] at h
        exact h
      have hjb : c.getVert j.val = b := by
        have h := congrArg Subtype.val
          ((IsCactus.cycleGraphIsoSupport hCac hc).apply_symm_apply ⟨b, hbH⟩)
        rw [IsCactus.cycleGraphIsoSupport_apply hCac hc] at h
        exact h
      rw [← hia, ← hjb, IsCactus.dist_getVert_of_isCycle hCac hc i j,
        cycleGraph_dist_eq_min (by omega)]
      exact hmin_le (by omega) i j
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    have := hdiam_bound a b
    omega

end CactusEquilibria

section ConcreteWitnesses

/-- `cycleGraph 5` is a non-bipartite, non-block-graph cactus sum basic equilibrium of diameter
`2`. -/
theorem cycleGraph_five_witness :
    (cycleGraph 5).IsCactus ∧ ¬(cycleGraph 5).IsBipartite ∧ ¬IsBlockGraph (cycleGraph 5) ∧
      IsSumBasicEquilibrium (cycleGraph 5) ∧ (cycleGraph 5).diam = 2 := by
  have hCac : (cycleGraph 5).IsCactus := isCactus_cycleGraph (by omega)
  have hnotBip : ¬(cycleGraph 5).IsBipartite := by
    rintro ⟨c⟩
    have h01 := c.valid (by decide : (cycleGraph 5).Adj 0 1)
    have h12 := c.valid (by decide : (cycleGraph 5).Adj 1 2)
    have h23 := c.valid (by decide : (cycleGraph 5).Adj 2 3)
    have h34 := c.valid (by decide : (cycleGraph 5).Adj 3 4)
    have h40 := c.valid (by decide : (cycleGraph 5).Adj 4 0)
    have htwo (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    rcases htwo (c 0) with hc0 | hc0 <;> rcases htwo (c 1) with hc1 | hc1 <;>
      rcases htwo (c 2) with hc2 | hc2 <;> rcases htwo (c 3) with hc3 | hc3 <;>
      rcases htwo (c 4) with hc4 | hc4 <;> simp_all
  have hnotBG : ¬IsBlockGraph (cycleGraph 5) := by
    intro hBG
    have hB : (cycleGraph 5).IsBlock Set.univ := (isBlock_cycleGraph_iff (by omega)).mpr rfl
    have hadj : (cycleGraph 5).Adj 0 2 :=
      hBG.isClique_of_isBlock hB (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
    exact (by decide : ¬(cycleGraph 5).Adj 0 2) hadj
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  have hed_eq (u v : Fin 5) : (cycleGraph 5).edist u v = ((cycleGraph 5).dist u v : ℕ∞) :=
    ((hconn u v).coe_dist_eq_edist).symm
  have hEq : IsSumBasicEquilibrium (cycleGraph 5) := by
    refine ⟨hconn, fun u v v' huv hv'u hv'v ↦ ?_⟩
    have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    have htot6 : totalEDist (cycleGraph 5) u = 6 := by
      rw [totalEDist_def]
      have hcongr : ∀ x : Fin 5,
          (cycleGraph 5).edist u x = ((min (x - u).val (u - x).val : ℕ) : ℕ∞) := fun x ↦ by
        rw [hed_eq, cycleGraph_dist_eq_min (by omega)]
      simp only [hcongr]
      fin_cases u <;> decide
    have hdeg : ∀ s : Finset (Fin 5), (∀ z ∈ s, (cycleGraph 5).Adj u z) → s.card ≤ 2 := by
      intro s hs
      have hsub : s ⊆ {u - 1, u + 1} := fun z hz ↦ by
        have hadj := hs z hz
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
        · simp
        · simp [eq_sub_of_add_eq h.symm]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    exact totalEDist_le_swapEdge_of_card_five (cycleGraph 5) hcard huv htot6 hdeg
  refine ⟨hCac, hnotBip, hnotBG, hEq, ?_⟩
  have hle : (cycleGraph 5).diam ≤ 2 := hEq.diam_le_two_of_isCactus hCac
  have hge : 2 ≤ (cycleGraph 5).diam := by
    have hne_top : (cycleGraph 5).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    have h2 : (cycleGraph 5).dist 0 2 = 2 := by
      rw [cycleGraph_dist_eq_min (by omega)]
      decide
    have hle' := (cycleGraph 5).dist_le_diam hne_top (u := 0) (v := 2)
    omega
  omega

/-- `cycleGraph 6` is a cactus graph of diameter `3` and is not a sum basic equilibrium. -/
theorem cycleGraph_six_cactus_not_equilibrium :
    (cycleGraph 6).IsCactus ∧ ¬IsSumBasicEquilibrium (cycleGraph 6) := by
  refine ⟨isCactus_cycleGraph (by omega), fun hEq ↦ ?_⟩
  have hlen :=
    (hEq.cycle_length_le_five_and_ncard_branchComponent_eq (isCactus_cycleGraph (by omega))
      (cycleGraph.isCycle_cycle (n := 3))).1
  rw [cycleGraph.length_cycle] at hlen
  omega

end ConcreteWitnesses

end Papers.arxiv_2304_12795
