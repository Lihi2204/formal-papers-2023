module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H.A. Kierstead, E.R. Ren, "Improved upper
   bounds on longest-path and maximal-subdivision transversals", arXiv:2305.05045,
   https://arxiv.org/abs/2305.05045, DOI: https://doi.org/10.1016/j.disc.2023.113514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05045/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2305_05045.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_05045.Claim3
import Papers.arxiv_2305_05045.ClaimsBase
import Papers.arxiv_2305_05045.CycleLemmas
import Papers.arxiv_2305_05045.PairwiseIntersecting

/-!
# Main Transversal Upper Bounds, Gallai Number Bound, and Connectivity Corollaries

This module assembles the proof of the main theorem of Kierstead and Ren, "Improved upper bounds
on longest-path and maximal-subdivision transversals", together with the folklore intersecting
property of maximum paths, the improved `5 * |V|^(2/3)` upper bound on the Gallai number
`\mathrm{Gal}(G)`, vertex-connectivity corollaries for maximal `M`-subdivisions and longest cycles
(`C1Graph`-subdivisions), and concrete joint non-vacuity checks.

## Main declarations

* `Papers.arxiv_2305_05045.main`: if `M` is connected with finitely many edges,
  `maxSubdivisionSet M G` is pairwise intersecting, and `|E(M)|^3 < |V|`, then
  `τ(M, G) ≤ max (5 * |V|^(2/3)) (2 * |E(M)|^2 * |V|^(1/3))`.
* `Papers.arxiv_2305_05045.main_of_card_ge_pow_six`: in particular, when `|E(M)|^6 ≤ |V|`,
  `τ(M, G) ≤ 5 * |V|^(2/3)`.
* `Papers.arxiv_2305_05045.isPairwiseIntersecting_maxPathSubgraph`,
  `Papers.arxiv_2305_05045.isPairwiseIntersecting_maxSubdivisionSet_K2Graph`,
  `Papers.arxiv_2305_05045.gallaiNumber_le_five_mul_rpow`: every two maximum paths in a
  connected graph meet, and every finite connected graph satisfies `Gal(G) ≤ 5 * |V|^(2/3)`.
* `Papers.arxiv_2305_05045.isPairwiseIntersecting_of_vertexConnectivity_gt`,
  `Papers.arxiv_2305_05045.isPairwiseIntersecting_of_isVertexConnected`,
  `Papers.arxiv_2305_05045.main_of_isVertexConnected`,
  `Papers.arxiv_2305_05045.transversalNum_C1Graph_le_five_mul_rpow`: sufficient
  vertex-connectivity conditions ensuring `maxSubdivisionSet M G` is pairwise intersecting and
  yielding the transversal upper bounds, including `τ(C₁, G) ≤ 5 * |V|^(2/3)` for finite
  `2`-vertex-connected graphs.

## Source correspondence

* `main`, `main_of_card_ge_pow_six`: Section 1 (`Main`) and end of Section 2.
* `isPairwiseIntersecting_maxPathSubgraph`, `gallaiNumber_le_five_mul_rpow`: Section 1 (folklore
  maximum-path intersection property and `\mathrm{Gal}(G) \le 5 |G|^{2/3}`).
* `isPairwiseIntersecting_of_vertexConnectivity_gt`, `main_of_isVertexConnected`,
  `transversalNum_C1Graph_le_five_mul_rpow`: Section 1 (`prop:I` corollaries and `C₁`).
-/

public section

open SimpleGraph Graph Set

namespace Papers.arxiv_2305_05045

section MainTheorem

private lemma singletonSubgraph_mem_maxSubdivisionSet_of_edgeSet_empty {W F V : Type*}
    {M : Graph W F} {G : SimpleGraph V} (hM : M.Connected) (hE : E(M) = ∅) (v : V) :
    G.singletonSubgraph v ∈ maxSubdivisionSet M G := by
  obtain ⟨x₀, hx₀⟩ := hM.nonempty
  have hV_eq : ∀ x ∈ V(M), x = x₀ := by
    intro x hx
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (hM.reachable hx₀ hx)
    cases p with
    | nil => rfl
    | cons e he _ => exact False.elim (by simpa [hE] using he.edge_mem)
  have hw : SubdivisionWitness M G (G.singletonSubgraph v) :=
    { branch := fun _ => v
      branch_inj := fun a ha b hb _ => (hV_eq a ha).trans (hV_eq b hb).symm
      branch_mem := fun _ _ => by simp
      ep := fun _ => (x₀, x₀)
      ep_isLink := fun e he => False.elim (by simp [hE] at he)
      edgeWalk := fun e he => False.elim (by simp [hE] at he)
      edgeWalk_isPath_or_isCycle := fun e he => False.elim (by simp [hE] at he)
      edgeWalk_branch := fun e he => False.elim (by simp [hE] at he)
      edgeWalk_internal_disjoint := fun e he => False.elim (by simp [hE] at he)
      edgeWalk_edge_disjoint := fun e he => False.elim (by simp [hE] at he)
      subgraph_eq := by
        refine le_antisymm ?_ ?_
        · exact le_trans
            (le_iSup (fun _ : V(M) => G.singletonSubgraph v) ⟨x₀, hx₀⟩) le_sup_left
        · refine sup_le (iSup_le fun _ => le_rfl) (iSup_le fun e => ?_)
          rcases e with ⟨e, he⟩
          exact False.elim (by simp [hE] at he) }
  refine ⟨⟨hw⟩, fun Q' hQ' => ?_⟩
  obtain ⟨w'⟩ := hQ'
  have hQ'_empty : Q'.edgeSet = ∅ := by
    rw [w'.edgeSet_eq]
    refine Set.iUnion_eq_empty.mpr fun e => ?_
    rcases e with ⟨e, he⟩
    exact False.elim (by simp [hE] at he)
  simp [hQ'_empty]

private lemma isCycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.length ≤ Fintype.card V := by
  classical
  rw [← IsCycle.verts_ncard_eq_length hc]
  let S : Finset V := (Set.toFinite c.toSubgraph.verts).toFinset
  have hS : (S : Set V) = c.toSubgraph.verts := by simp [S]
  rw [← hS, Set.ncard_coe_finset]
  exact Finset.card_le_univ S

/-- If `M` is a connected multigraph with finitely many edges, `maxSubdivisionSet M G` is
pairwise intersecting on a finite graph `G`, and `E(M).ncard ^ 3 < Nat.card V`, then
`transversalNum M G ≤ max (5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ))
(2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ))`. -/
theorem main {W F V : Type*} [Finite V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hEfin : E(M).Finite)
    (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    (hm3 : E(M).ncard ^ 3 < Nat.card V) :
    (transversalNum M G : ℝ) ≤
      max (5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ))
        (2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hm3 ⊢
  set n := Fintype.card V
  set m := E(M).ncard
  have hn : 1 ≤ n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hm3
    omega
  by_cases hE : E(M).Nonempty
  · obtain ⟨X, Y, hmax⟩ := exists_isMaxPretransversal M G
    by_cases hX : X = Finset.univ
    · have hpre_univ : IsPretransversal M G Finset.univ Y :=
        hX ▸ IsMaxPretransversal.isPretransversal hmax
      have htrans_Y : IsTransversal (maxSubdivisionSet M G) (Y : Set V) :=
        isTransversal_of_isPretransversal_univ hM hpre_univ
      have htau_le_Y : (transversalNum M G : ℝ) ≤ (Y.card : ℝ) :=
        Nat.cast_le.mpr (transversalNum_le_of_isTransversal htrans_Y)
      have hY_le := IsMaxPretransversal.card_snd_le_rpow hmax
      have hn23 : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      have h5 : (transversalNum M G : ℝ) ≤ 5 * (n : ℝ) ^ (2 / 3 : ℝ) := by linarith
      exact le_trans h5 (le_max_left _ _)
    · let H := G.induce (X : Set V)ᶜ
      have htauH : (transversalNum M H : ℝ) ≤
          max ((m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) ((4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
        by_contra hcontra
        push Not at hcontra
        have hcontra1 : (m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) < (transversalNum M H : ℝ) :=
          lt_of_le_of_lt (le_max_left _ _) hcontra
        have hcontra2 : (4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) < (transversalNum M H : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hcontra
        obtain ⟨u₀, c₀, hc₀, hc₀_len⟩ :=
          claim_base hM hE hEfin hn hinter hmax hX hcontra1
        let lens : Finset ℕ := (Finset.Icc 0 (Fintype.card ↥((X : Set V)ᶜ))).filter fun l =>
          ∃ (u : ↥((X : Set V)ᶜ)) (c : H.Walk u u), c.IsCycle ∧ c.length = l
        have hc₀_mem : c₀.length ∈ lens := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, isCycle_length_le_card hc₀⟩,
            u₀, c₀, hc₀, rfl⟩
        obtain ⟨l₁, hl₁_mem, hl₁_max⟩ :=
          lens.exists_max_image id ⟨c₀.length, hc₀_mem⟩
        obtain ⟨u₁, c₁, hc₁, hl₁_eq⟩ := (Finset.mem_filter.mp hl₁_mem).2
        have hc₁_ge : c₀.length ≤ c₁.length := by
          have := hl₁_max c₀.length hc₀_mem
          simpa [hl₁_eq] using this
        have hc₁_gt : (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) < (c₁.length : ℝ) :=
          lt_of_lt_of_le hc₀_len (Nat.cast_le.mpr hc₁_ge)
        have hc₁_trans : IsTransversal (maxSubdivisionSet M H) c₁.toSubgraph.verts := by
          by_contra hnot
          obtain ⟨v', c', hc', hc'_gt⟩ :=
            claim_nottr_one hM hE hEfin hn hinter hmax hX hcontra1 hc₁ hnot hc₁_gt
          have hc'_mem : c'.length ∈ lens := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, isCycle_length_le_card hc'⟩,
              v', c', hc', rfl⟩
          have hc'_le := hl₁_max c'.length hc'_mem
          change c'.length ≤ l₁ at hc'_le
          omega
        let transLens : Finset ℕ := (Finset.Icc 0 (Fintype.card ↥((X : Set V)ᶜ))).filter fun l =>
          ∃ (u : ↥((X : Set V)ᶜ)) (c : H.Walk u u),
            c.IsCycle ∧ IsTransversal (maxSubdivisionSet M H) c.toSubgraph.verts ∧ c.length = l
        have hc₁_tmem : c₁.length ∈ transLens := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, isCycle_length_le_card hc₁⟩,
            u₁, c₁, hc₁, hc₁_trans, rfl⟩
        obtain ⟨l, hl_mem, hl_min⟩ :=
          transLens.exists_min_image id ⟨c₁.length, hc₁_tmem⟩
        obtain ⟨u, c, hc, hc_trans, hl_eq⟩ := (Finset.mem_filter.mp hl_mem).2
        have htau_le_c : transversalNum M H ≤ c.length := by
          let S : Finset ↥((X : Set V)ᶜ) := (Set.toFinite c.toSubgraph.verts).toFinset
          have hS_trans : IsTransversal (maxSubdivisionSet M H) (S : Set ↥((X : Set V)ᶜ)) := by
            simpa [S] using hc_trans
          have hle := transversalNum_le_of_isTransversal hS_trans
          have hS_card : S.card = c.length := by
            rw [← Set.ncard_coe_finset]
            simpa [S] using IsCycle.verts_ncard_eq_length hc
          omega
        have hc_len4 : (4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) < (c.length : ℝ) :=
          lt_of_lt_of_le hcontra2 (Nat.cast_le.mpr htau_le_c)
        obtain ⟨v, c', hc', hc'_low, hc'_high⟩ :=
          claim_small hM hinter hmax hX hn hc hc_len4
        have hc'_len2 : (2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) < (c'.length : ℝ) := by
          have h2 : (c.length : ℝ) < 2 * (c'.length : ℝ) := by exact_mod_cast hc'_low
          linarith
        have hc'_trans : IsTransversal (maxSubdivisionSet M H) c'.toSubgraph.verts := by
          by_contra hnot
          have hle2 := claim_nottr_two hM hE hEfin hn hm3 hinter hmax hX hcontra2 hc' hnot
          linarith
        have hc'_tmem : c'.length ∈ transLens := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, isCycle_length_le_card hc'⟩,
            v, c', hc', hc'_trans, rfl⟩
        have hc_le_c' := hl_min c'.length hc'_tmem
        change l ≤ c'.length at hc_le_c'
        omega
      have hadd : (transversalNum M G : ℝ) ≤ (transversalNum M H : ℝ) + (Y.card : ℝ) := by
        exact_mod_cast IsMaxPretransversal.transversalNum_add_card hM hmax
      have hY_le := IsMaxPretransversal.card_snd_le_rpow hmax
      have hn23 : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      rcases le_total ((m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ))
          ((4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) with hcase | hcase
      · have htauH' : (transversalNum M H : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) :=
          le_trans htauH (max_le hcase le_rfl)
        have h5 : (transversalNum M G : ℝ) ≤ 5 * (n : ℝ) ^ (2 / 3 : ℝ) := by linarith
        exact le_trans h5 (le_max_left _ _)
      · have htauH' : (transversalNum M H : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) :=
          le_trans htauH (max_le le_rfl hcase)
        have hY_le' : (Y.card : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by linarith
        have h2 : (transversalNum M G : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
          linarith
        exact le_trans h2 (le_max_right _ _)
  · have hE_empty : E(M) = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    have hsub : Subsingleton V := by
      refine ⟨fun u v => ?_⟩
      have hu := singletonSubgraph_mem_maxSubdivisionSet_of_edgeSet_empty (G := G) hM hE_empty u
      have hv := singletonSubgraph_mem_maxSubdivisionSet_of_edgeSet_empty (G := G) hM hE_empty v
      obtain ⟨z, hzu, hzv⟩ := hinter _ hu _ hv
      simp only [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at hzu hzv
      exact hzu.symm.trans hzv
    have hn_le : n ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hn_eq : n = 1 := le_antisymm hn_le hn
    have htau_le : transversalNum M G ≤ 1 := by
      have h := transversalNum_le_card (G := G) hM
      omega
    have htau_r : (transversalNum M G : ℝ) ≤ 1 := by exact_mod_cast htau_le
    have h5 : (transversalNum M G : ℝ) ≤ 5 * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hn_eq, Nat.cast_one, Real.one_rpow, mul_one]
      linarith
    exact le_trans h5 (le_max_left _ _)

/-- Corollary of `main`: if `M` is connected with finitely many edges, `maxSubdivisionSet M G`
is pairwise intersecting on a finite graph `G`, and `E(M).ncard ^ 6 ≤ Nat.card V`, then
`transversalNum M G ≤ 5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem main_of_card_ge_pow_six {W F V : Type*} [Finite V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hEfin : E(M).Finite)
    (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    (hm6 : E(M).ncard ^ 6 ≤ Nat.card V) :
    (transversalNum M G : ℝ) ≤ 5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hn1 : Nat.card V ≤ 1
  · have htau : transversalNum M G ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact transversalNum_le_card hM
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with hn0 | hn1'
    · have htau0 : transversalNum M G = 0 := by omega
      rw [htau0, Nat.cast_zero]
      positivity
    · have htau1 : transversalNum M G ≤ 1 := by omega
      have htau_r : (transversalNum M G : ℝ) ≤ 1 := by exact_mod_cast htau1
      rw [hn1', Nat.cast_one, Real.one_rpow, mul_one]
      linarith
  · have hn2 : 2 ≤ Nat.card V := by omega
    have hm3 : E(M).ncard ^ 3 < Nat.card V := by
      by_cases hm1 : E(M).ncard ≤ 1
      · have hpow : E(M).ncard ^ 3 ≤ 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
          · simp [h0]
          · simp [h1]
        omega
      · have hm2 : 2 ≤ E(M).ncard := by omega
        have hlt : E(M).ncard ^ 3 < E(M).ncard ^ 6 :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        exact lt_of_lt_of_le hlt hm6
    have hmain := main hM hEfin hinter hm3
    have hn_pos : (0 : ℝ) < (Nat.card V : ℝ) := by
      have : 0 < Nat.card V := by omega
      exact_mod_cast this
    have hm2_le : (E(M).ncard : ℝ) ^ 2 ≤ (Nat.card V : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow : ((Nat.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (Nat.card V : ℝ) := by
        rw [← Real.rpow_natCast ((Nat.card V : ℝ) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul hn_pos.le]
        norm_num
      have h3 : ((E(M).ncard : ℝ) ^ 2) ^ 3 ≤ ((Nat.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [hpow]
        have hpow6 : ((E(M).ncard : ℝ) ^ 2) ^ 3 = (E(M).ncard : ℝ) ^ 6 := by ring
        rw [hpow6]
        exact_mod_cast hm6
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp h3
    have hn13_nn : (0 : ℝ) ≤ (Nat.card V : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hmul : 2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ) := by
      have h23 : (Nat.card V : ℝ) ^ (2 / 3 : ℝ) =
          (Nat.card V : ℝ) ^ (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      calc
        2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ)
          ≤ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ (1 / 3 : ℝ) := by gcongr
        _ = 2 * ((Nat.card V : ℝ) ^ (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = 2 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ) := by rw [h23]
    have h5 : 2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ) ≤
        5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ) := by
      have hn23 : (0 : ℝ) ≤ (Nat.card V : ℝ) ^ (2 / 3 : ℝ) := by positivity
      linarith
    exact le_trans hmain (max_le le_rfl h5)

end MainTheorem

section GallaiAndFolklore

private lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z ∈ p.support, z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_append]
  refine ⟨hp, hq.tail, fun z hzp hzq => ?_⟩
  have hzv := hinter z hzp (List.mem_of_mem_tail hzq)
  subst hzv
  exact hq.start_notMem_tail_support hzq

private lemma exists_half_walk_to {V : Type*} {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support) :
    ∃ (u' : V) (P : G.Walk u' x), P.IsPath ∧ p.length ≤ 2 * P.length ∧
      ∀ z ∈ P.support, z ∈ p.support := by
  classical
  let a := p.takeUntil x hx
  let b := p.dropUntil x hx
  have hp_eq : a.append b = p := p.take_spec hx
  have ha_path : a.IsPath := (hp_eq ▸ hp).of_append_left
  have hb_path : b.IsPath := (hp_eq ▸ hp).of_append_right
  have hlen : a.length + b.length = p.length := by
    simpa [SimpleGraph.Walk.length_append] using congrArg SimpleGraph.Walk.length hp_eq
  by_cases hab : b.length ≤ a.length
  · refine ⟨u, a, ha_path, by omega, fun z hz => ?_⟩
    exact p.support_takeUntil_subset_support hx hz
  · refine ⟨v, b.reverse, hb_path.reverse, ?_, fun z hz => ?_⟩
    · rw [SimpleGraph.Walk.length_reverse]
      omega
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact p.support_dropUntil_subset_support hx hz

private lemma exists_half_walk_from {V : Type*} {G : SimpleGraph V} {u v y : V}
    {p : G.Walk u v} (hp : p.IsPath) (hy : y ∈ p.support) :
    ∃ (v' : V) (P : G.Walk y v'), P.IsPath ∧ p.length ≤ 2 * P.length ∧
      ∀ z ∈ P.support, z ∈ p.support := by
  have hy_rev : y ∈ p.reverse.support := by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact hy
  obtain ⟨v', P, hP_path, hP_len, hP_supp⟩ := exists_half_walk_to hp.reverse hy_rev
  refine ⟨v', P.reverse, hP_path.reverse, ?_, fun z hz => ?_⟩
  · simpa [SimpleGraph.Walk.length_reverse] using hP_len
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    have h := hP_supp z hz
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h

/-- In any connected simple graph, every two maximum-length path subgraphs share at least one
vertex. -/
theorem isPairwiseIntersecting_maxPathSubgraph {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) :
    IsPairwiseIntersecting {Q | isMaxPathSubgraph G Q} := by
  classical
  rintro Q₁ ⟨u₁, v₁, p₁, hp₁, rfl, hp₁_max⟩ Q₂ ⟨u₂, v₂, p₂, hp₂, rfl, hp₂_max⟩
  by_contra hnot
  have hdisj : ∀ z, z ∈ p₁.support → z ∉ p₂.support := by
    intro z hz₁ hz₂
    exact hnot ⟨z, p₁.mem_verts_toSubgraph.mpr hz₁, p₂.mem_verts_toSubgraph.mpr hz₂⟩
  have hlen_eq : p₁.length = p₂.length :=
    le_antisymm (hp₂_max u₁ v₁ p₁ hp₁) (hp₁_max u₂ v₂ p₂ hp₂)
  let HasConnPath (k : ℕ) : Prop :=
    ∃ x ∈ p₁.support, ∃ y ∈ p₂.support, ∃ r : G.Walk x y, r.IsPath ∧ r.length = k
  have hex : ∃ k, HasConnPath k := by
    obtain ⟨w⟩ := hG.preconnected u₁ u₂
    exact ⟨w.bypass.length, u₁, p₁.start_mem_support, u₂, p₂.start_mem_support,
      w.bypass, w.bypass_isPath, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨x, hx, y, hy, r, hr_path, hr_len⟩ := Nat.find_spec hex
  have hxy : x ≠ y := fun heq => hdisj x hx (heq ▸ hy)
  have hr_pos : 1 ≤ r.length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hxy)
  have hr_p₁ : ∀ z ∈ r.support, z ∈ p₁.support → z = x := by
    intro z hzr hzp₁
    by_contra hzx
    let r₁ := r.takeUntil z hzr
    let r₂ := r.dropUntil z hzr
    have hr_eq : r₁.append r₂ = r := r.take_spec hzr
    have hr₂_path : r₂.IsPath := (hr_eq ▸ hr_path).of_append_right
    have hr₁_pos : 1 ≤ r₁.length :=
      SimpleGraph.Walk.not_nil_iff_lt_length.mp
        (SimpleGraph.Walk.not_nil_of_ne (fun h => hzx h.symm))
    have hsum : r₁.length + r₂.length = r.length := by
      simpa [SimpleGraph.Walk.length_append] using congrArg SimpleGraph.Walk.length hr_eq
    have hlt : r₂.length < k₀ := by omega
    exact Nat.find_min hex hlt ⟨z, hzp₁, y, hy, r₂, hr₂_path, rfl⟩
  have hr_p₂ : ∀ z ∈ r.support, z ∈ p₂.support → z = y := by
    intro z hzr hzp₂
    by_contra hzy
    let r₁ := r.takeUntil z hzr
    let r₂ := r.dropUntil z hzr
    have hr_eq : r₁.append r₂ = r := r.take_spec hzr
    have hr₁_path : r₁.IsPath := (hr_eq ▸ hr_path).of_append_left
    have hr₂_pos : 1 ≤ r₂.length :=
      SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hzy)
    have hsum : r₁.length + r₂.length = r.length := by
      simpa [SimpleGraph.Walk.length_append] using congrArg SimpleGraph.Walk.length hr_eq
    have hlt : r₁.length < k₀ := by omega
    exact Nat.find_min hex hlt ⟨x, hx, z, hzp₂, r₁, hr₁_path, rfl⟩
  obtain ⟨u'₁, P₁, hP₁_path, hP₁_len, hP₁_supp⟩ := exists_half_walk_to hp₁ hx
  obtain ⟨v'₂, P₂, hP₂_path, hP₂_len, hP₂_supp⟩ := exists_half_walk_from hp₂ hy
  have hrP₂_path : (r.append P₂).IsPath := by
    refine isPath_append_of_inter_eq hr_path hP₂_path fun z hzr hzP₂ => ?_
    exact hr_p₂ z hzr (hP₂_supp z hzP₂)
  have hP_path : (P₁.append (r.append P₂)).IsPath := by
    refine isPath_append_of_inter_eq hP₁_path hrP₂_path fun z hzP₁ hzrP₂ => ?_
    have hzp₁ := hP₁_supp z hzP₁
    rw [SimpleGraph.Walk.mem_support_append_iff] at hzrP₂
    rcases hzrP₂ with hzr | hzP₂
    · exact hr_p₁ z hzr hzp₁
    · exact (hdisj z hzp₁ (hP₂_supp z hzP₂)).elim
  have hP_le : (P₁.append (r.append P₂)).length ≤ p₁.length :=
    hp₁_max u'₁ v'₂ (P₁.append (r.append P₂)) hP_path
  have hP_len : (P₁.append (r.append P₂)).length = P₁.length + r.length + P₂.length := by
    simp only [SimpleGraph.Walk.length_append]
    omega
  omega

private lemma walk_isPath_edgeSet_ncard {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    p.edgeSet.ncard = p.length := by
  classical
  rw [← p.length_edges, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
  have heq : p.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
    ext x
    simp [SimpleGraph.Walk.mem_edgeSet]
  rw [heq, Set.ncard_coe_finset]

/-- In any connected simple graph (on a vertex type of arbitrary cardinality), the family of
maximum `K2Graph`-subdivisions is pairwise intersecting. -/
theorem isPairwiseIntersecting_maxSubdivisionSet_K2Graph {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) :
    IsPairwiseIntersecting (maxSubdivisionSet K2Graph G) := by
  by_cases hsub : Subsingleton V
  · have hempty : maxSubdivisionSet K2Graph G = ∅ := by
      ext Q
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hQ
      obtain ⟨u, v, p, hp, hnil, -⟩ := isSubdivision_K2Graph_iff.mp hQ.1
      exact hnil (hp.nil_iff_eq.mpr (Subsingleton.elim u v))
    rw [hempty]
    intro Q hQ
    exact False.elim hQ
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨u₀, hadj₀⟩ := hG.preconnected.exists_adj_of_nontrivial v₀
    let p₀ : G.Walk v₀ u₀ := SimpleGraph.Walk.cons hadj₀ SimpleGraph.Walk.nil
    have hp₀ : p₀.IsPath := hadj₀.isPath_toWalk
    have hlen₀ : p₀.length = 1 := rfl
    have hset : maxSubdivisionSet K2Graph G = {Q | isMaxPathSubgraph G Q} := by
      ext Q
      rw [mem_maxSubdivisionSet_iff, isMaxSubdivision_def, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hsub, hle⟩
        obtain ⟨u, v, p, hp, -, hQ⟩ := isSubdivision_K2Graph_iff.mp hsub
        refine ⟨u, v, p, hp, hQ, fun u' v' p' hp' => ?_⟩
        by_cases hnil' : p'.Nil
        · rw [SimpleGraph.Walk.length_eq_zero_iff.mpr hnil']
          exact Nat.zero_le _
        · have hle' :=
            hle p'.toSubgraph (isSubdivision_K2Graph_iff.mpr ⟨u', v', p', hp', hnil', rfl⟩)
          rw [hQ, SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph,
            walk_isPath_edgeSet_ncard hp', walk_isPath_edgeSet_ncard hp] at hle'
          exact hle'
      · rintro ⟨u, v, p, hp, hQ, hmax⟩
        have h1 : 1 ≤ p.length := hlen₀ ▸ hmax v₀ u₀ p₀ hp₀
        have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
        refine ⟨isSubdivision_K2Graph_iff.mpr ⟨u, v, p, hp, hnil, hQ⟩, fun Q' hQ'sub => ?_⟩
        obtain ⟨u', v', p', hp', _, hQ'⟩ := isSubdivision_K2Graph_iff.mp hQ'sub
        rw [hQ, hQ', SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph,
          walk_isPath_edgeSet_ncard hp', walk_isPath_edgeSet_ncard hp]
        exact hmax u' v' p' hp'
    rw [hset]
    exact isPairwiseIntersecting_maxPathSubgraph hG

/-- Every finite connected simple graph `G` satisfies `gallaiNumber G ≤ 5 * |V|^(2/3)`. -/
theorem gallaiNumber_le_five_mul_rpow {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (gallaiNumber G : ℝ) ≤ 5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hG.nonempty
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  by_cases hcard : 2 ≤ Nat.card V
  · rw [← transversalNum_K2Graph_eq_gallaiNumber hG hcard]
    have hm6 : E(K2Graph).ncard ^ 6 ≤ Nat.card V := by
      rw [K2Graph_edgeSet_ncard]
      omega
    exact main_of_card_ge_pow_six K2Graph_connected (Set.toFinite _)
      (isPairwiseIntersecting_maxSubdivisionSet_K2Graph hG) hm6
  · have hn1 : Nat.card V = 1 := by omega
    have huniv_trans : IsTransversal {Q | isMaxPathSubgraph G Q} (Finset.univ : Finset V) := by
      rintro Q ⟨u, -, p, -, rfl, -⟩
      exact ⟨u, p.start_mem_verts_toSubgraph, Finset.mem_coe.mpr (Finset.mem_univ u)⟩
    have hgal_le : gallaiNumber G ≤ (Finset.univ : Finset V).card :=
      Nat.sInf_le ⟨Finset.univ, huniv_trans, rfl⟩
    have hle1 : gallaiNumber G ≤ 1 := by
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, hn1] at hgal_le
    have hgal_r : (gallaiNumber G : ℝ) ≤ 1 := by exact_mod_cast hle1
    rw [hn1, Nat.cast_one, Real.one_rpow, mul_one]
    linarith

end GallaiAndFolklore

section ConnectivityCorollaries

/-- If `M` is connected with nonempty edge set and `G.vertexConnectivity` strictly exceeds
`E(M).ncard ^ 2 - M.bridgeSet.ncard * E(M).ncard + M.bridgeSet.ncard.choose 2`, then
`maxSubdivisionSet M G` is pairwise intersecting. -/
theorem isPairwiseIntersecting_of_vertexConnectivity_gt {W F V : Type*} [Finite V]
    {M : Graph W F} {G : SimpleGraph V} (hM : M.Connected) (hE : E(M).Nonempty)
    (hconn : ((E(M).ncard ^ 2 - M.bridgeSet.ncard * E(M).ncard +
      M.bridgeSet.ncard.choose 2 : ℕ) : ℕ∞) < G.vertexConnectivity) :
    IsPairwiseIntersecting (maxSubdivisionSet M G) := by
  by_contra hnot
  exact absurd (proposition_pairwiseIntersecting hM hE hnot) (not_le_of_gt hconn)

/-- If `M` is connected with finitely many nonempty edges and `G` is `(E(M).ncard ^ 2 + 1)`-
vertex-connected, then `maxSubdivisionSet M G` is pairwise intersecting. -/
theorem isPairwiseIntersecting_of_isVertexConnected {W F V : Type*} [Finite V]
    {M : Graph W F} {G : SimpleGraph V} (hM : M.Connected) (hE : E(M).Nonempty)
    (hEfin : E(M).Finite) (hG : G.IsVertexConnected (E(M).ncard ^ 2 + 1)) :
    IsPairwiseIntersecting (maxSubdivisionSet M G) := by
  have : Nonempty V := hG.nonempty
  have hle_conn : ((E(M).ncard ^ 2 + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity :=
    (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (E(M).ncard ^ 2 + 1)).mp hG
  set m := E(M).ncard
  set c := M.bridgeSet.ncard
  have hc_le_m : c ≤ m := Set.ncard_le_ncard (Graph.bridgeSet_subset_edgeSet M) hEfin
  have hcm : c * m ≤ m ^ 2 := by nlinarith
  have hchoose : c.choose 2 ≤ c * m := by
    rw [Nat.choose_two_right]
    have hmul : c * (c - 1) ≤ 2 * (c * m) := by
      have hsub : c - 1 ≤ c := Nat.sub_le c 1
      nlinarith
    omega
  have hlt : m ^ 2 - c * m + c.choose 2 < m ^ 2 + 1 := by omega
  have hlt_conn : ((m ^ 2 - c * m + c.choose 2 : ℕ) : ℕ∞) < G.vertexConnectivity :=
    lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hle_conn
  exact isPairwiseIntersecting_of_vertexConnectivity_gt hM hE hlt_conn

/-- If `M` is connected with finitely many nonempty edges, `G` is `(E(M).ncard ^ 2 + 1)`-
vertex-connected, and `E(M).ncard ^ 3 < Nat.card V`, then `transversalNum M G ≤
max (5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ))
(2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ))`. -/
theorem main_of_isVertexConnected {W F V : Type*} [Finite V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hE : E(M).Nonempty) (hEfin : E(M).Finite)
    (hG : G.IsVertexConnected (E(M).ncard ^ 2 + 1))
    (hm3 : E(M).ncard ^ 3 < Nat.card V) :
    (transversalNum M G : ℝ) ≤
      max (5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ))
        (2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card V : ℝ) ^ (1 / 3 : ℝ)) :=
  main hM hEfin (isPairwiseIntersecting_of_isVertexConnected hM hE hEfin hG) hm3

/-- In any finite `2`-vertex-connected simple graph `G`, the longest-cycle transversal number
`transversalNum C1Graph G` is at most `5 * |V|^(2/3)`. -/
theorem transversalNum_C1Graph_le_five_mul_rpow {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) :
    (transversalNum C1Graph G : ℝ) ≤ 5 * (Nat.card V : ℝ) ^ (2 / 3 : ℝ) := by
  have : Nonempty V := hG.nonempty
  have hle_conn : (2 : ℕ∞) ≤ G.vertexConnectivity :=
    (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 2).mp hG
  have hE : E(C1Graph).Nonempty := Set.univ_nonempty
  have hbound : ((E(C1Graph).ncard ^ 2 - C1Graph.bridgeSet.ncard * E(C1Graph).ncard +
      C1Graph.bridgeSet.ncard.choose 2 : ℕ) : ℕ∞) < G.vertexConnectivity := by
    rw [C1Graph_edgeSet_ncard, C1Graph_bridgeSet_ncard]
    exact lt_of_lt_of_le (by norm_num) hle_conn
  have hinter : IsPairwiseIntersecting (maxSubdivisionSet C1Graph G) :=
    isPairwiseIntersecting_of_vertexConnectivity_gt C1Graph_connected hE hbound
  have hm6 : E(C1Graph).ncard ^ 6 ≤ Nat.card V := by
    rw [C1Graph_edgeSet_ncard]
    have hcard := hG.add_one_le_natCard
    omega
  exact main_of_card_ge_pow_six C1Graph_connected (Set.toFinite _) hinter hm6

end ConnectivityCorollaries

section NonVacuityExamples

/-- Deleting any single vertex `x : Fin 4` from `SimpleGraph.cycleGraph 4` leaves every other
vertex reachable from `x + 2`. -/
private lemma cycleGraph_four_induce_compl_reachable (x : Fin 4) {s : Set (Fin 4)}
    (hs : s = {x}) (u : ↥(sᶜ)) :
    ((SimpleGraph.cycleGraph 4).induce sᶜ).Reachable
      ⟨x + 2, by subst hs; fin_cases x <;> decide⟩ u := by
  subst hs
  rcases u with ⟨a, ha⟩
  have h2_1 : (SimpleGraph.cycleGraph 4).Adj (x + 2) (x + 1) := by
    fin_cases x <;> decide
  have h2_3 : (SimpleGraph.cycleGraph 4).Adj (x + 2) (x + 3) := by
    fin_cases x <;> decide
  have hx1 : x + 1 ∉ ({x} : Set (Fin 4)) := by
    fin_cases x <;> decide
  have hx2 : x + 2 ∉ ({x} : Set (Fin 4)) := by
    fin_cases x <;> decide
  have hx3 : x + 3 ∉ ({x} : Set (Fin 4)) := by
    fin_cases x <;> decide
  have ha_cases : a = x + 1 ∨ a = x + 2 ∨ a = x + 3 := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha
    revert ha
    fin_cases x <;> fin_cases a <;> decide
  rcases ha_cases with rfl | rfl | rfl
  · exact SimpleGraph.Adj.reachable h2_1
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable h2_3

/-- The 4-cycle graph `SimpleGraph.cycleGraph 4` is `2`-vertex-connected. -/
theorem cycleGraph_four_isVertexConnected_two :
    (SimpleGraph.cycleGraph 4).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · have hs1 : s.encard ≤ 1 := ENat.lt_two_iff.mp hs
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hs1
    rcases s.eq_empty_or_nonempty with hs_empty | ⟨x, hx⟩
    · obtain ⟨w⟩ := (SimpleGraph.connected_cycleGraph_add_one (n := 3)).preconnected a b
      exact ⟨w.induce sᶜ fun z _ => by simp [hs_empty]⟩
    · have hsx : s = {x} := hsub.eq_singleton_of_mem hx
      exact (cycleGraph_four_induce_compl_reachable x hsx ⟨a, ha⟩).symm.trans
        (cycleGraph_four_induce_compl_reachable x hsx ⟨b, hb⟩)

/-- Joint non-vacuity check on `SimpleGraph.cycleGraph 4`: both `K2Graph` and `C1Graph` admit
subdivisions in `cycleGraph 4`, `cycleGraph 4` is `2`-vertex-connected, and both
`gallaiNumber_le_five_mul_rpow` and `transversalNum_C1Graph_le_five_mul_rpow` apply. -/
theorem cycleGraph_four_nonvacuity :
    (maxSubdivisionSet K2Graph (SimpleGraph.cycleGraph 4)).Nonempty ∧
    (maxSubdivisionSet C1Graph (SimpleGraph.cycleGraph 4)).Nonempty ∧
    (SimpleGraph.cycleGraph 4).IsVertexConnected 2 ∧
    (gallaiNumber (SimpleGraph.cycleGraph 4) : ℝ) ≤ 5 * (Nat.card (Fin 4) : ℝ) ^ (2 / 3 : ℝ) ∧
    (transversalNum C1Graph (SimpleGraph.cycleGraph 4) : ℝ) ≤
      5 * (Nat.card (Fin 4) : ℝ) ^ (2 / 3 : ℝ) := by
  have h2conn := cycleGraph_four_isVertexConnected_two
  have hconn : (SimpleGraph.cycleGraph 4).Connected := h2conn.connected (by decide)
  let p : (SimpleGraph.cycleGraph 4).Walk 0 1 :=
    SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1) SimpleGraph.Walk.nil
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by decide)
  have hK2 : (maxSubdivisionSet K2Graph (SimpleGraph.cycleGraph 4)).Nonempty :=
    exists_maxSubdivision ⟨p.toSubgraph,
      isSubdivision_K2Graph_iff.mpr ⟨0, 1, p, hp, by decide, rfl⟩⟩
  have hC1 : (maxSubdivisionSet C1Graph (SimpleGraph.cycleGraph 4)).Nonempty :=
    exists_maxSubdivision ⟨(SimpleGraph.cycleGraph.cycle 1).toSubgraph,
      isSubdivision_C1Graph_iff.mpr
        ⟨0, SimpleGraph.cycleGraph.cycle 1, SimpleGraph.cycleGraph.isCycle_cycle, rfl⟩⟩
  exact ⟨hK2, hC1, h2conn, gallaiNumber_le_five_mul_rpow hconn,
    transversalNum_C1Graph_le_five_mul_rpow h2conn⟩

/-- Joint non-vacuity check on a genuine non-simple 2-parallel-edge multigraph
`M = Graph.banana (0 : Fin 2) (1 : Fin 2) (Set.univ : Set Bool)` and the complete graph
`G = ⊤ : SimpleGraph (Fin 9)`: all hypotheses of `main` and `main_of_isVertexConnected` hold
simultaneously, `maxSubdivisionSet M G` is nonempty, and both bounds hold. -/
theorem banana_fin9_nonvacuity :
    let M : Graph (Fin 2) Bool := Graph.banana (0 : Fin 2) (1 : Fin 2) Set.univ
    let G : SimpleGraph (Fin 9) := ⊤
    M.Connected ∧ E(M).Finite ∧ E(M).Nonempty ∧ E(M).ncard = 2 ∧
    G.IsVertexConnected (E(M).ncard ^ 2 + 1) ∧ E(M).ncard ^ 3 < Nat.card (Fin 9) ∧
    (maxSubdivisionSet M G).Nonempty ∧
    IsPairwiseIntersecting (maxSubdivisionSet M G) ∧
    (transversalNum M G : ℝ) ≤
      max (5 * (Nat.card (Fin 9) : ℝ) ^ (2 / 3 : ℝ))
        (2 * (E(M).ncard : ℝ) ^ 2 * (Nat.card (Fin 9) : ℝ) ^ (1 / 3 : ℝ)) := by
  intro M G
  have hM : M.Connected :=
    Graph.componentCount_eq_one_iff.mp
      (Graph.componentCount_banana (Set.univ_nonempty : (Set.univ : Set Bool).Nonempty))
  have hEfin : E(M).Finite := Set.toFinite _
  have hE : E(M).Nonempty := Set.univ_nonempty
  have hm : E(M).ncard = 2 := by
    rw [Graph.edgeSet_banana, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hG : G.IsVertexConnected (E(M).ncard ^ 2 + 1) := by
    rw [hm]
    refine SimpleGraph.isVertexConnected_top_iff.mpr ?_
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have hm3 : E(M).ncard ^ 3 < Nat.card (Fin 9) := by
    rw [hm, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  let pFalse : G.Walk (0 : Fin 9) 1 :=
    SimpleGraph.Walk.cons (by decide : G.Adj 0 1) SimpleGraph.Walk.nil
  let pTrue : G.Walk (0 : Fin 9) 1 :=
    SimpleGraph.Walk.cons (by decide : G.Adj 0 2)
      (SimpleGraph.Walk.cons (by decide : G.Adj 2 1) SimpleGraph.Walk.nil)
  have hpFalse : pFalse.IsPath := SimpleGraph.Walk.IsPath.mk' (by decide)
  have hpTrue : pTrue.IsPath := SimpleGraph.Walk.IsPath.mk' (by decide)
  let br : Fin 2 → Fin 9 := fun i => if i = 0 then 0 else 1
  let w : SubdivisionWitness M G (pFalse.toSubgraph ⊔ pTrue.toSubgraph) :=
    { branch := br
      branch_inj := fun a _ b _ hab => by
        fin_cases a <;> fin_cases b <;> simp [br] at hab ⊢
      branch_mem := fun a _ => by
        fin_cases a <;> simp [br, pFalse]
      ep := fun _ => (0, 1)
      ep_isLink := fun _ _ => by simp [M]
      edgeWalk := fun e _ => if e then pTrue else pFalse
      edgeWalk_isPath_or_isCycle := fun e _ => by
        refine ⟨fun _ => ?_, fun h => by simp at h⟩
        cases e <;> simpa using (by first | exact hpTrue | exact hpFalse)
      edgeWalk_branch := fun e _ x _ hx => by
        cases e <;> fin_cases x <;> simp [pFalse, pTrue, br] at hx ⊢
      edgeWalk_internal_disjoint := fun e₁ _ e₂ _ hne z hz₁ hz₂ => by
        cases e₁ <;> cases e₂
        · exact absurd rfl hne
        · have hz₁' : z = 0 ∨ z = 1 := by simpa [pFalse, br] using hz₁
          rcases hz₁' with rfl | rfl <;> simp [br]
        · have hz₂' : z = 0 ∨ z = 1 := by simpa [pFalse, br] using hz₂
          rcases hz₂' with rfl | rfl <;> simp [br]
        · exact absurd rfl hne
      edgeWalk_edge_disjoint := fun e₁ _ e₂ _ hne => by
        cases e₁ <;> cases e₂
        · exact absurd rfl hne
        · rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph,
            Set.disjoint_left]
          intro ed hed₁ hed₂
          have hed₁' : ed = s((0 : Fin 9), 1) := by simpa [pFalse, br] using hed₁
          subst hed₁'
          have hed₂' : s((0 : Fin 9), 1) ∈ pTrue.edges := by simpa [br] using hed₂
          exact absurd hed₂' (by decide)
        · rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph,
            Set.disjoint_left]
          intro ed hed₁ hed₂
          have hed₂' : ed = s((0 : Fin 9), 1) := by simpa [pFalse, br] using hed₂
          subst hed₂'
          have hed₁' : s((0 : Fin 9), 1) ∈ pTrue.edges := by simpa [br] using hed₁
          exact absurd hed₁' (by decide)
        · exact absurd rfl hne
      subgraph_eq := by
        refine le_antisymm ?_ ?_
        · refine sup_le ?_ ?_
          · exact le_trans (le_iSup (fun e : E(M) =>
              ((if e.1 then pTrue else pFalse) : G.Walk (br 0) (br 1)).toSubgraph)
              ⟨false, Set.mem_univ false⟩) le_sup_right
          · exact le_trans (le_iSup (fun e : E(M) =>
              ((if e.1 then pTrue else pFalse) : G.Walk (br 0) (br 1)).toSubgraph)
              ⟨true, Set.mem_univ true⟩) le_sup_right
        · refine sup_le (iSup_le fun x => ?_) (iSup_le fun e => ?_)
          · rw [SimpleGraph.singletonSubgraph_le_iff]
            left
            rcases x with ⟨x, _⟩
            fin_cases x <;> simp [br, pFalse]
          · cases e.1 <;> simp [le_sup_left, le_sup_right] }
  have hmax_ne : (maxSubdivisionSet M G).Nonempty :=
    exists_maxSubdivision ⟨pFalse.toSubgraph ⊔ pTrue.toSubgraph, ⟨w⟩⟩
  have hinter : IsPairwiseIntersecting (maxSubdivisionSet M G) :=
    isPairwiseIntersecting_of_isVertexConnected hM hE hEfin hG
  exact ⟨hM, hEfin, hE, hm, hG, hm3, hmax_ne, hinter,
    main_of_isVertexConnected hM hE hEfin hG hm3⟩

end NonVacuityExamples

end Papers.arxiv_2305_05045
