module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15635.FourCycleFreeCore

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2303_15635.TemplatePathLemmas

/-!
# Spectral Extremal Uniqueness for `C_4` and `P_4` (`arXiv:2303.15635`)

This module proves under standard Lean axioms:
1. Spectral extremal uniqueness for the four-cycle (`SPEX(n, C_4) = {F_{n,1}}`): for every finite
   `C_4`-free graph `G` on `10000 ≤ Fintype.card V` vertices satisfying
   `(fnkGraph n 1).adjSpectralRadius ≤ G.adjSpectralRadius`, `G` is isomorphic to `fnkGraph n 1`.
2. Spectral extremal uniqueness for the four-vertex path (`SPEX(n, P_4) = {S_{n,1}}` for `6 ≤ n`)
   and the `κ = 1` connected-subgraph characterization for `intersectingEvenCycle (fun _ ↦ 2)`.

## Main declarations

- `nonempty_iso_fnkGraph_one_of_free_cycleGraph_four`
- `adjSpectralRadius_snkGraph_one`
- `free_pathGraph_four_snkGraph_one`
- `nonempty_iso_snkGraph_one_of_connected_free_pathGraph_four`
- `nonempty_iso_snkGraph_one_of_free_pathGraph_four`
- `isSpexExtremal_pathGraph_four_iff`
- `intersectingEvenCycle_const_two_one_iso_cycleGraph_four`
- `nonempty_iso_pathGraph_four_of_connected_isContained_iec_one`
- `isSpexExtremal_iff_of_connected_isContained_iec_one`
- `isSpexExtremal_iec_const_two_one_perron_hub`

## Source correspondence

Supports the `t = 1, k_1 = 2` (`C_4` and `P_4`, `κ = 1`) cases of
`\label{theorem small subgraph of intersecting even cycle}`, and
`\label{lemma:LM}` in `main.tex` (`lines 181–184, 359–361, 410`).

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix

private lemma c4_spex_lam_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 10000 ≤ Fintype.card V) (hfree : (cycleGraph 4).Free G)
    (hrho : (fnkGraph (Fintype.card V) 1).adjSpectralRadius ≤ G.adjSpectralRadius) :
    Real.sqrt (Fintype.card V : ℝ) < G.adjSpectralRadius ∧
      (100 : ℝ) < G.adjSpectralRadius ∧
      G.adjSpectralRadius ≤ Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) ∧
      (Fintype.card V : ℝ) - 1 - 1 / G.adjSpectralRadius ≤
        G.adjSpectralRadius ^ 2 - G.adjSpectralRadius := by
  set n : ℕ := Fintype.card V
  set lam : ℝ := G.adjSpectralRadius
  have hn3 : 3 ≤ n := by omega
  have hlam_gt_sqrt : Real.sqrt (n : ℝ) < lam :=
    (sqrt_lt_adjSpectralRadius_fnkGraph_one hn3).trans_le hrho
  have hsqrt_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h100 : (100 : ℝ) = Real.sqrt (10000 : ℝ) := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h100]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hlam_gt100 : (100 : ℝ) < lam := lt_of_le_of_lt hsqrt_ge100 hlam_gt_sqrt
  have hlam_lt_sqrt2 : lam ≤ Real.sqrt (2 * ((n : ℝ) - 1)) :=
    Real.le_sqrt_of_sq_le (adjSpectralRadius_sq_le_two_mul_card_sub_one_of_free_c4 hfree
      (by omega))
  have hlam_sq_sub_ge : (n : ℝ) - 1 - 1 / lam ≤ lam ^ 2 - lam := by
    set lam0 := (fnkGraph n 1).adjSpectralRadius
    have h1 := adjSpectralRadius_sq_sub_adjSpectralRadius_fnkGraph_one hn3
    change (n : ℝ) - 1 - 1 / lam0 ≤ lam0 ^ 2 - lam0 at h1
    have hlam0_gt1 : 1 < lam0 := by
      have h1' : 1 < Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
      exact h1'.trans (sqrt_lt_adjSpectralRadius_fnkGraph_one hn3)
    have hlam0_pos : 0 < lam0 := by linarith
    have hlam_pos : 0 < lam := by linarith
    have hdiff_id : lam ^ 2 - lam + 1 / lam - (lam0 ^ 2 - lam0 + 1 / lam0) =
        (lam - lam0) * (lam + lam0 - 1 - 1 / (lam * lam0)) := by
      field_simp [hlam_pos.ne', hlam0_pos.ne']; ring
    have hfac1 : 0 ≤ lam - lam0 := sub_nonneg.mpr hrho
    have hinv_le1 : 1 / (lam * lam0) < 1 := by
      rw [div_lt_one (mul_pos hlam_pos hlam0_pos)]; nlinarith
    have hmono : lam0 ^ 2 - lam0 + 1 / lam0 ≤ lam ^ 2 - lam + 1 / lam :=
      sub_nonneg.mp (hdiff_id ▸ mul_nonneg hfac1 (by linarith))
    linarith
  exact ⟨hlam_gt_sqrt, hlam_gt100, hlam_lt_sqrt2, hlam_sq_sub_ge⟩

private lemma c4_spex_layer_deficit_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {y : V} {E : ℝ} (hE_lt1 : E < 1)
    (hE : (Fintype.card V : ℝ) - 1 - E ≤
      (G.adjSpectralRadius ^ 2 - G.adjSpectralRadius) * x y) :
    (Finset.univ \ insert y (G.neighborFinset y ∪ distLayer G y 2) = ∅) ∧
    (∀ v : V, v = y ∨ v ∈ G.neighborFinset y ∨ v ∈ distLayer G y 2) ∧
    ∑ w ∈ distLayer G y 2, (1 - x w) ≤ E := by
  have hdef := c4_free_layer_deficit_le hfree hx_le hx_eig y hE
  dsimp only at hdef
  have h1 : 0 ≤ ∑ u ∈ (G.neighborFinset y).filter
      (fun u ↦ #(G.neighborFinset y ∩ G.neighborFinset u) = 0), x u :=
    Finset.sum_nonneg fun u _ ↦ hx_nn u
  have h2 : 0 ≤ ∑ w ∈ distLayer G y 2, (1 - x w) :=
    Finset.sum_nonneg fun w _ ↦ sub_nonneg.mpr (hx_le w)
  have h0 : #(Finset.univ \ insert y (G.neighborFinset y ∪ distLayer G y 2)) = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤
        (#(Finset.univ \ insert y (G.neighborFinset y ∪ distLayer G y 2)) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    linarith
  have hemp := Finset.card_eq_zero.mp h0
  refine ⟨hemp, fun v ↦ ?_, by linarith⟩
  by_contra hno
  have hv3 : v ∈ Finset.univ \ insert y (G.neighborFinset y ∪ distLayer G y 2) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hno⟩
  exact Finset.notMem_empty v (hemp ▸ hv3)

private lemma c4_spex_cov_of_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hlam_gt1 : 1 < G.adjSpectralRadius)
    (hsq_ge : (Fintype.card V : ℝ) - 1 - 1 / G.adjSpectralRadius ≤
      G.adjSpectralRadius ^ 2 - G.adjSpectralRadius)
    {y : V} (hy : x y = 1) :
    (∀ v : V, v = y ∨ v ∈ G.neighborFinset y ∨ v ∈ distLayer G y 2) ∧
    ∑ w ∈ distLayer G y 2, (1 - x w) ≤ 1 / G.adjSpectralRadius := by
  classical
  have h := c4_spex_layer_deficit_bounds hfree hx_nn hx_le hx_eig
    ((div_lt_one (by linarith)).mpr hlam_gt1) (by rw [hy, mul_one]; exact hsq_ge)
  exact ⟨h.2.1, h.2.2⟩

private lemma neighborFinset_eq_insert_distLayer_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {y u : V} (hyu : G.Adj y u) :
    G.neighborFinset u = insert y ((G.neighborFinset y ∩ G.neighborFinset u) ∪
      (distLayer G y 2 ∩ G.neighborFinset u)) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset,
    mem_distLayer]
  refine ⟨fun huw ↦ ?_, fun h ↦ by
    rcases h with rfl | ⟨_, huw⟩ | ⟨_, huw⟩ <;> [exact hyu.symm; exact huw; exact huw]⟩
  by_cases hwy : w = y
  · exact Or.inl hwy
  · by_cases hyw : G.Adj y w
    · exact Or.inr (Or.inl ⟨hyw, huw⟩)
    · refine Or.inr (Or.inr ⟨?_, huw⟩)
      have hle : G.edist y w ≤ 2 := by
        have := (Walk.cons hyu (Walk.cons huw .nil)).edist_le; simpa using this
      have h0 : G.edist y w ≠ 0 := by rwa [ne_eq, edist_eq_zero_iff, eq_comm]
      have h1 : G.edist y w ≠ 1 := by rwa [ne_eq, edist_eq_one_iff_adj]
      cases hed : G.edist y w with
      | top => rw [hed] at hle; simp at hle
      | coe d =>
        have hd : d ≤ 2 := by simpa [hed] using hle
        have hd0 : d ≠ 0 := fun h ↦ h0 (by simp [hed, h])
        have hd1 : d ≠ 1 := fun h ↦ h1 (by simp [hed, h])
        exact congrArg Nat.cast (by omega : d = 2)

private lemma pairwiseDisjoint_of_subset_neighborFinset_free_c4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 4).Free G) {w₀ : V} {S : Finset V} (hS : S ⊆ G.neighborFinset w₀)
    {f : V → Finset V} (hf : ∀ y ∈ S, f y ⊆ G.neighborFinset y ∧ w₀ ∉ f y) :
    Set.PairwiseDisjoint (S : Set V) f := by
  classical
  intro y₁ hy₁ y₂ hy₂ hne
  change Disjoint (f y₁) (f y₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have hvw₀ : v ≠ w₀ := fun h ↦ (hf y₁ hy₁).2 (h ▸ hv₁)
  have hpair : ({w₀, v} : Finset V) ⊆ G.neighborFinset y₁ ∩ G.neighborFinset y₂ := by
    intro q hq; rcases Finset.mem_insert.mp hq with hqw | hq
    · rw [hqw]; exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset y₁ w₀).mpr ((G.mem_neighborFinset w₀ y₁).mp (hS hy₁)).symm,
         (G.mem_neighborFinset y₂ w₀).mpr ((G.mem_neighborFinset w₀ y₂).mp (hS hy₂)).symm⟩
    · rw [Finset.mem_singleton.mp hq]
      exact Finset.mem_inter.mpr ⟨(hf y₁ hy₁).1 hv₁, (hf y₂ hy₂).1 hv₂⟩
  have := (Finset.card_le_card hpair).trans (card_inter_neighborFinset_le_one_of_free_c4 hfree hne)
  rw [Finset.card_pair hvw₀.symm] at this; omega

private lemma c4_spex_N1_iso_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    {z : V} (hz : x z = 1) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hlam_gt1 : 1 < G.adjSpectralRadius)
    (hsq_ge : (Fintype.card V : ℝ) - 1 - 1 / G.adjSpectralRadius ≤
      G.adjSpectralRadius ^ 2 - G.adjSpectralRadius)
    (hne_N2 : distLayer G z 2 ≠ ∅) :
    (G.neighborFinset z).filter
      (fun u ↦ #(G.neighborFinset z ∩ G.neighborFinset u) = 0) = ∅ := by
  set lam := G.adjSpectralRadius
  have hlam_pos : 0 < lam := by linarith
  set N₁ := G.neighborFinset z
  set N₁_iso := N₁.filter fun u ↦ #(N₁ ∩ G.neighborFinset u) = 0
  set N₂ := distLayer G z 2
  have hdef_z := c4_free_layer_deficit_le hfree hx_le hx_eig z (E := 1 / lam)
    (by rw [hz, mul_one]; exact hsq_ge)
  dsimp only at hdef_z
  have hV_cov := (c4_spex_cov_of_one hfree hx_nn hx_le hx_eig hlam_gt1 hsq_ge hz).1
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u₀ hu₀
  have hu₀N₁ : u₀ ∈ N₁ := (Finset.mem_filter.mp hu₀).1
  have hu₀_iso : #(N₁ ∩ G.neighborFinset u₀) = 0 := (Finset.mem_filter.mp hu₀).2
  have hzu₀ : G.Adj z u₀ := (G.mem_neighborFinset z u₀).mp hu₀N₁
  have hxu₀_ge : 1 / lam ≤ x u₀ := by
    have hrow := adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig u₀
    have hz_in : z ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ z).mpr hzu₀.symm
    have hge1 : 1 ≤ lam * x u₀ := by
      rw [hrow, ← hz]
      exact Finset.single_le_sum (fun w _ ↦ hx_nn w) hz_in
    exact (div_le_iff₀ hlam_pos).mpr (by linarith)
  have hx_single : x u₀ ≤ ∑ u ∈ N₁_iso, x u :=
    Finset.single_le_sum (fun u _ ↦ hx_nn u) hu₀
  have hsum_N2_nn : 0 ≤ ∑ w ∈ N₂, (1 - x w) :=
    Finset.sum_nonneg fun w _ ↦ sub_nonneg.mpr (hx_le w)
  have hN2_zero : ∑ w ∈ N₂, (1 - x w) = 0 := by linarith
  have hN2_one : ∀ w ∈ N₂, x w = 1 := fun w hw ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      sub_nonneg.mpr (hx_le w)).mp hN2_zero w hw
    linarith
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne_N2
  have hxu₀_le : x u₀ ≤ 1 / lam := by linarith
  have hno_nb_N2 : ∀ w ∈ N₂, ¬ G.Adj u₀ w := fun w hw hadj ↦ by
    have hrow := adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig u₀
    have hpair : ({z, w} : Finset V) ⊆ G.neighborFinset u₀ := by
      intro q hq
      rcases Finset.mem_insert.mp hq with hqz | hq
      · rw [hqz]; exact (G.mem_neighborFinset u₀ z).mpr hzu₀.symm
      · rw [Finset.mem_singleton.mp hq]; exact (G.mem_neighborFinset u₀ w).mpr hadj
    have hne_zw : z ≠ w := fun h ↦ by subst h; simp [N₂] at hw
    have hge2 : 2 ≤ lam * x u₀ := by
      rw [hrow]
      calc (2 : ℝ) = x z + x w := by rw [hz, hN2_one w hw]; norm_num
        _ = ∑ q ∈ ({z, w} : Finset V), x q := (Finset.sum_pair hne_zw).symm
        _ ≤ ∑ q ∈ G.neighborFinset u₀, x q :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ ↦ hx_nn _
    have hle1 : lam * x u₀ ≤ 1 := by
      calc lam * x u₀ ≤ lam * (1 / lam) := mul_le_mul_of_nonneg_left hxu₀_le hlam_pos.le
        _ = 1 := mul_one_div_cancel hlam_pos.ne'
    linarith
  have hnb_u₀ : G.neighborFinset u₀ = {z} := by
    ext q; rw [G.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun huq ↦ ?_, fun hq ↦ hq ▸ hzu₀.symm⟩
    rcases hV_cov q with rfl | hq1 | hq2
    · rfl
    · exfalso
      have hmem : q ∈ N₁ ∩ G.neighborFinset u₀ :=
        Finset.mem_inter.mpr ⟨hq1, (G.mem_neighborFinset u₀ q).mpr huq⟩
      rw [Finset.card_eq_zero.mp hu₀_iso] at hmem; exact Finset.notMem_empty q hmem
    · exact absurd huq (hno_nb_N2 q hq2)
  rcases (c4_spex_cov_of_one hfree hx_nn hx_le hx_eig hlam_gt1 hsq_ge (hN2_one w₀ hw₀)).1 u₀
    with rfl | hadj | hed2
  · have hdisj : Disjoint N₁ N₂ := by
      dsimp only [N₁, N₂]; rw [← distLayer_one_eq_neighborFinset]
      exact pairwise_disjoint_distLayer G z (by decide : 1 ≠ 2)
    exact Finset.disjoint_left.mp hdisj hu₀N₁ hw₀
  · exact hno_nb_N2 w₀ hw₀ ((G.mem_neighborFinset w₀ u₀).mp hadj).symm
  · have h1 := card_inter_neighborFinset_distLayer_two_eq_one_of_free_c4 hfree hed2
    rw [hnb_u₀] at h1
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset w₀ ∩ {z}))
    have hzw := edist_eq_one_iff_adj.mpr
      ((G.mem_neighborFinset w₀ z).mp ((Finset.mem_singleton.mp (Finset.mem_inter.mp hq).2) ▸
        (Finset.mem_inter.mp hq).1)).symm
    rw [mem_distLayer] at hw₀; rw [hw₀] at hzw; revert hzw; decide

private lemma c4_spex_N2_card_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {x : V → ℝ} (hx_le : ∀ v, x v ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {z : V} (hlam_pos : 0 < G.adjSpectralRadius) (hlam_ge4 : 4 ≤ G.adjSpectralRadius)
    (hV_cov : ∀ v : V, v = z ∨ v ∈ G.neighborFinset z ∨ v ∈ distLayer G z 2)
    (hN2_sum_le : ∑ w ∈ distLayer G z 2, (1 - x w) ≤ 1 / G.adjSpectralRadius)
    (hne_N2 : distLayer G z 2 ≠ ∅) :
    (G.adjSpectralRadius - 2) * (G.adjSpectralRadius - 3) + 1 ≤
      (#(distLayer G z 2) : ℝ) := by
  classical
  set lam := G.adjSpectralRadius
  set N₁ := G.neighborFinset z
  set N₂ := distLayer G z 2
  have h_N2_deg_ge : ∀ w ∈ N₂, lam - 2 ≤ (#(N₂ ∩ G.neighborFinset w) : ℝ) := by
    intro w hw
    have hxw_ge : 1 - 1 / lam ≤ x w := by
      have hle : 1 - x w ≤ ∑ v ∈ N₂, (1 - x v) :=
        Finset.single_le_sum (fun v _ ↦ sub_nonneg.mpr (hx_le v)) hw
      linarith
    have hsub_nb : G.neighborFinset w ⊆
        (N₁ ∩ G.neighborFinset w) ∪ (N₂ ∩ G.neighborFinset w) := by
      intro q hq
      rcases hV_cov q with hqz | hq1 | hq2
      · exfalso
        have hq' : q ∈ G.neighborFinset w := hq
        rw [hqz, G.mem_neighborFinset] at hq'
        have hwz := edist_eq_one_iff_adj.mpr hq'.symm
        rw [mem_distLayer] at hw; rw [hw] at hwz; revert hwz; decide
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq1, hq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq2, hq⟩)
    have hcard_le : G.degree w ≤ 1 + #(N₂ ∩ G.neighborFinset w) := by
      rw [← G.card_neighborFinset_eq_degree w]
      calc #(G.neighborFinset w)
          ≤ #((N₁ ∩ G.neighborFinset w) ∪ (N₂ ∩ G.neighborFinset w)) :=
            Finset.card_le_card hsub_nb
        _ ≤ #(N₁ ∩ G.neighborFinset w) + #(N₂ ∩ G.neighborFinset w) := Finset.card_union_le _ _
        _ = 1 + #(N₂ ∩ G.neighborFinset w) := by
            rw [card_inter_neighborFinset_distLayer_two_eq_one_of_free_c4 hfree hw]
    have hdeg_ge : lam - 1 ≤ (G.degree w : ℝ) := by
      have hrow := adjSpectralRadius_mul_apply_le_degree hx_le hx_eig w
      have h1 : lam - 1 ≤ lam * x w := by
        have := mul_le_mul_of_nonneg_left hxw_ge hlam_pos.le
        have hid : lam * (1 - 1 / lam) = lam - 1 := by field_simp [hlam_pos.ne']
        linarith
      linarith
    have hcardR : (G.degree w : ℝ) ≤ 1 + (#(N₂ ∩ G.neighborFinset w) : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne_N2
  let S₀ := N₂ ∩ G.neighborFinset w₀
  have hS₀_card : (lam - 2 : ℝ) ≤ (#S₀ : ℝ) := h_N2_deg_ge w₀ hw₀
  let B : V → Finset V := fun y ↦ (N₂ \ insert w₀ S₀) ∩ G.neighborFinset y
  have hB_disj : Set.PairwiseDisjoint (S₀ : Set V) B :=
    pairwiseDisjoint_of_subset_neighborFinset_free_c4 hfree Finset.inter_subset_right
      fun y _ ↦ ⟨Finset.inter_subset_right, fun h ↦ by simp [B] at h⟩
  have hB_card : ∀ y ∈ S₀, lam - 4 ≤ (#(B y) : ℝ) := fun y hy ↦ by
    have hyN₂ : y ∈ N₂ := (Finset.mem_inter.mp hy).1
    have hwy : G.Adj w₀ y := (G.mem_neighborFinset w₀ y).mp (Finset.mem_inter.mp hy).2
    have hS₀_y : #(S₀ ∩ G.neighborFinset y) ≤ 1 := by
      have hsub : S₀ ∩ G.neighborFinset y ⊆ G.neighborFinset w₀ ∩ G.neighborFinset y :=
        Finset.inter_subset_inter_right Finset.inter_subset_right
      exact (Finset.card_le_card hsub).trans
        (card_inter_neighborFinset_le_one_of_free_c4 hfree hwy.ne)
    have hcov_y : N₂ ∩ G.neighborFinset y ⊆
        insert w₀ (S₀ ∩ G.neighborFinset y) ∪ B y := by
      intro v hv
      obtain ⟨hvN₂, hvy⟩ := Finset.mem_inter.mp hv
      by_cases hvw₀ : v = w₀
      · rw [hvw₀]; exact Finset.mem_union_left _ (Finset.mem_insert_self w₀ _)
      · by_cases hvS₀ : v ∈ S₀
        · exact Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvS₀, hvy⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvN₂, by simp [hvw₀, hvS₀]⟩, hvy⟩)
    have hle_y : #(N₂ ∩ G.neighborFinset y) ≤ 2 + #(B y) := by
      have hins := Finset.card_insert_le w₀ (S₀ ∩ G.neighborFinset y)
      calc #(N₂ ∩ G.neighborFinset y)
          ≤ #(insert w₀ (S₀ ∩ G.neighborFinset y) ∪ B y) := Finset.card_le_card hcov_y
        _ ≤ #(insert w₀ (S₀ ∩ G.neighborFinset y)) + #(B y) := Finset.card_union_le _ _
        _ ≤ 2 + #(B y) := by omega
    have hle_R : (#(N₂ ∩ G.neighborFinset y) : ℝ) ≤ 2 + (#(B y) : ℝ) := by exact_mod_cast hle_y
    linarith [h_N2_deg_ge y hyN₂]
  have hsub_N2 : insert w₀ S₀ ∪ S₀.biUnion B ⊆ N₂ := by
    refine Finset.union_subset (Finset.insert_subset hw₀ Finset.inter_subset_left) ?_
    intro v hv
    obtain ⟨y, _, hvy⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvy).1).1
  have hdisj_w₀ : Disjoint (insert w₀ S₀) (S₀.biUnion B) := by
    rw [Finset.disjoint_right]
    intro v hv
    obtain ⟨y, _, hvy⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvy).1).2
  have hw₀_not_S₀ : w₀ ∉ S₀ := fun h ↦
    G.loopless.irrefl w₀ ((G.mem_neighborFinset w₀ w₀).mp (Finset.mem_inter.mp h).2)
  have hcard_nat : 1 + #S₀ + ∑ y ∈ S₀, #(B y) ≤ #N₂ := by
    calc 1 + #S₀ + ∑ y ∈ S₀, #(B y)
        = #(insert w₀ S₀) + #(S₀.biUnion B) := by
          rw [Finset.card_insert_of_notMem hw₀_not_S₀, Finset.card_biUnion hB_disj, add_comm 1]
      _ = #(insert w₀ S₀ ∪ S₀.biUnion B) := (Finset.card_union_of_disjoint hdisj_w₀).symm
      _ ≤ #N₂ := Finset.card_le_card hsub_N2
  have hcard_R : 1 + (#S₀ : ℝ) + ∑ y ∈ S₀, (#(B y) : ℝ) ≤ (#N₂ : ℝ) := by exact_mod_cast hcard_nat
  have hsum_B : (#S₀ : ℝ) * (lam - 4) ≤ ∑ y ∈ S₀, (#(B y) : ℝ) := by
    calc (#S₀ : ℝ) * (lam - 4) = ∑ _y ∈ S₀, (lam - 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S₀, (#(B y) : ℝ) := Finset.sum_le_sum fun y hy ↦ hB_card y hy
  nlinarith [hS₀_card, hcard_R, hsum_B, hlam_ge4]

private lemma c4_spex_Whi_props {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 10000 ≤ Fintype.card V)
    (hfree : (cycleGraph 4).Free G)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hlam_gt100 : 100 < G.adjSpectralRadius)
    (hlam_lt_sqrt2 : G.adjSpectralRadius ≤ Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)))
    (hsq_ge : (Fintype.card V : ℝ) - 1 - 1 / G.adjSpectralRadius ≤
      G.adjSpectralRadius ^ 2 - G.adjSpectralRadius)
    {z : V} (hm_ge : (Fintype.card V : ℝ) * (2 / 3 : ℝ) ≤ (#(distLayer G z 2) : ℝ))
    (hN2_sum_le : ∑ w ∈ distLayer G z 2, (1 - x w) ≤ 1 / G.adjSpectralRadius) :
    let m : ℝ := (#(distLayer G z 2) : ℝ)
    let W_hi := (distLayer G z 2).filter fun w ↦ 1 - x w ≤ 2 / (m * G.adjSpectralRadius)
    m / 2 < (#W_hi : ℝ) ∧ ∑ v : V, (1 - x v) ≤ 8 / G.adjSpectralRadius := by
  classical
  intro m W_hi
  set n := Fintype.card V
  set lam := G.adjSpectralRadius
  set N₂ := distLayer G z 2
  have hlam_pos : 0 < lam := by linarith
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : 0 < m := by linarith
  have hWhi_gt : m / 2 < (#W_hi : ℝ) := by
    by_cases hemp : N₂ \ W_hi = ∅
    · have heq : W_hi = N₂ := Finset.Subset.antisymm (Finset.filter_subset _ _)
        (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [heq]; linarith
    · have hne' : (N₂ \ W_hi).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hgt_sum : (#(N₂ \ W_hi) : ℝ) * (2 / (m * lam)) < ∑ w ∈ N₂ \ W_hi, (1 - x w) := by
        calc (#(N₂ \ W_hi) : ℝ) * (2 / (m * lam)) = ∑ _w ∈ N₂ \ W_hi, (2 / (m * lam)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ w ∈ N₂ \ W_hi, (1 - x w) := Finset.sum_lt_sum_of_nonempty hne' fun w hw ↦ by
              by_contra! hle
              exact (Finset.mem_sdiff.mp hw).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hle⟩)
      have hle_1 : ∑ w ∈ N₂ \ W_hi, (1 - x w) ≤ 1 / lam :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun w _ _ ↦ sub_nonneg.mpr (hx_le w)).trans hN2_sum_le
      have hlt_half : (#(N₂ \ W_hi) : ℝ) < m / 2 := by
        have this := hgt_sum.trans_le hle_1
        have hmul := mul_lt_mul_of_pos_right this (div_pos (mul_pos hm_pos hlam_pos) two_pos)
        field_simp [hm_pos.ne', hlam_pos.ne'] at hmul ⊢
        linarith
      have hpart : (#W_hi : ℝ) + (#(N₂ \ W_hi) : ℝ) = m := by
        exact_mod_cast
          (by rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ N₂)])
      linarith
  have hWhi_props : ∀ w₀ ∈ W_hi,
      (∀ v : V, v = w₀ ∨ v ∈ G.neighborFinset w₀ ∨ v ∈ distLayer G w₀ 2) ∧
      ∑ v ∈ distLayer G w₀ 2, (1 - x v) ≤ 4 / lam := by
    intro w₀ hw₀
    have hw₀_diff : 1 - x w₀ ≤ 2 / (m * lam) := (Finset.mem_filter.mp hw₀).2
    have hxw₀_ge : 1 - 2 / (m * lam) ≤ x w₀ := by linarith
    have hE_bound : (n : ℝ) - 1 - 4 / lam ≤ (lam ^ 2 - lam) * x w₀ := by
      have hsq_pos : 0 ≤ lam ^ 2 - lam := by nlinarith [hlam_gt100]
      have hmul2 : ((n : ℝ) - 1 - 1 / lam) * (1 - 2 / (m * lam)) ≤ (lam ^ 2 - lam) * x w₀ :=
        mul_le_mul hsq_ge hxw₀_ge (by
          have : 2 / (m * lam) ≤ 1 := by
            rw [div_le_one (mul_pos hm_pos hlam_pos)]; nlinarith
          linarith) hsq_pos
      have h2nm : 2 * ((n : ℝ) - 1) / (m * lam) ≤ 3 / lam := by
        rw [div_le_div_iff₀ (mul_pos hm_pos hlam_pos) hlam_pos]; nlinarith
      have hnonneg : 0 ≤ 2 / (m * lam ^ 2) := by positivity
      have hexp : ((n : ℝ) - 1 - 1 / lam) * (1 - 2 / (m * lam)) =
          (n : ℝ) - 1 - 1 / lam - 2 * ((n : ℝ) - 1) / (m * lam) + 2 / (m * lam ^ 2) := by
        field_simp [hm_pos.ne', hlam_pos.ne']; ring
      linarith [show 1 / lam + 3 / lam = 4 / lam by ring]
    have h := c4_spex_layer_deficit_bounds hfree hx_nn hx_le hx_eig
      ((div_lt_one hlam_pos).mpr (by linarith)) hE_bound
    exact ⟨h.2.1, h.2.2⟩
  have h_nb_Whi_le : ∀ v : V, (#(W_hi ∩ G.neighborFinset v) : ℝ) ≤ lam + 2 := fun v ↦ by
    have hsum1 : (#(W_hi ∩ G.neighborFinset v) : ℝ) * (1 - 2 / (m * lam)) ≤ lam := by
      calc (#(W_hi ∩ G.neighborFinset v) : ℝ) * (1 - 2 / (m * lam))
          = ∑ _w ∈ W_hi ∩ G.neighborFinset v, (1 - 2 / (m * lam)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W_hi ∩ G.neighborFinset v, x w := Finset.sum_le_sum fun w hw ↦ by
            linarith [(Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2]
        _ ≤ ∑ w ∈ G.neighborFinset v, x w :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun w _ _ ↦ hx_nn w
        _ = lam * x v := (adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v).symm
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left (hx_le v) hlam_pos.le
        _ = lam := mul_one lam
    have hpos_fac : 0 < 1 - 2 / (m * lam) := by
      have : 2 / (m * lam) < 1 := (div_lt_one (mul_pos hm_pos hlam_pos)).mpr (by nlinarith)
      linarith
    have hprod : (#(W_hi ∩ G.neighborFinset v) : ℝ) * (1 - 2 / (m * lam)) ≤
        (lam + 2) * (1 - 2 / (m * lam)) := by
      have hid : (lam + 2) * (1 - 2 / (m * lam)) = lam + 2 - 2 / m - 4 / (m * lam) := by
        field_simp [hm_pos.ne', hlam_pos.ne']; ring
      have h2m : 2 / m ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
      have h4 : 4 / (m * lam) ≤ 1 := (div_le_one (mul_pos hm_pos hlam_pos)).mpr (by nlinarith)
      linarith
    exact le_of_mul_le_mul_right hprod hpos_fac
  have hlam_add3_le_half : lam + 3 ≤ (#W_hi : ℝ) / 2 := by
    have hlam_sq : lam ^ 2 ≤ 2 * (n : ℝ) := by
      have := pow_le_pow_left₀ (by linarith) hlam_lt_sqrt2 2
      rw [Real.sq_sqrt (by linarith)] at this; linarith
    have hlam_ub : lam ≤ (n : ℝ) / 10 := by nlinarith
    linarith
  have hsum_all : ∑ v : V, (1 - x v) ≤ 8 / lam := by
    have h1 : ∀ v : V, (#W_hi : ℝ) / 2 ≤
        (#(W_hi.filter fun w ↦ v ∈ distLayer G w 2) : ℝ) := fun v ↦ by
      have hsub : W_hi \ insert v (W_hi ∩ G.neighborFinset v) ⊆
          W_hi.filter fun w ↦ v ∈ distLayer G w 2 := by
        intro w hw
        obtain ⟨hwWhi, hw_not⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_filter.mpr ⟨hwWhi, ?_⟩
        rcases (hWhi_props w hwWhi).1 v with rfl | hvw | hv2
        · exact False.elim (hw_not (Finset.mem_insert_self _ _))
        · exact False.elim (hw_not (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hwWhi,
            (G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp hvw).symm⟩)))
        · exact hv2
      have hle_diff : (#W_hi : ℝ) - (1 + (#(W_hi ∩ G.neighborFinset v) : ℝ)) ≤
          (#(W_hi \ insert v (W_hi ∩ G.neighborFinset v)) : ℝ) := by
        have hcard_sdiff := Finset.card_le_card_sdiff_add_card (s := W_hi)
          (t := insert v (W_hi ∩ G.neighborFinset v))
        have hins := Finset.card_insert_le v (W_hi ∩ G.neighborFinset v)
        have hnat : #W_hi ≤ #(W_hi \ insert v (W_hi ∩ G.neighborFinset v)) +
            (1 + #(W_hi ∩ G.neighborFinset v)) := by omega
        have hreal : (#W_hi : ℝ) ≤ (#(W_hi \ insert v (W_hi ∩ G.neighborFinset v)) : ℝ) +
            (1 + (#(W_hi ∩ G.neighborFinset v) : ℝ)) := by exact_mod_cast hnat
        linarith
      have hcard_sub : (#(W_hi \ insert v (W_hi ∩ G.neighborFinset v)) : ℝ) ≤
          (#(W_hi.filter fun w ↦ v ∈ distLayer G w 2) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith [h_nb_Whi_le v]
    have hleft : (#W_hi : ℝ) / 2 * ∑ v : V, (1 - x v) ≤
        ∑ v : V, ∑ w ∈ W_hi, (if v ∈ distLayer G w 2 then 1 - x v else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hinner : ∑ w ∈ W_hi, (if v ∈ distLayer G w 2 then 1 - x v else 0) =
          (#(W_hi.filter fun w ↦ v ∈ distLayer G w 2) : ℝ) * (1 - x v) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hinner]
      exact mul_le_mul_of_nonneg_right (h1 v) (sub_nonneg.mpr (hx_le v))
    have hright : ∑ v : V, ∑ w ∈ W_hi, (if v ∈ distLayer G w 2 then 1 - x v else 0) ≤
        (#W_hi : ℝ) * (4 / lam) := by
      rw [Finset.sum_comm]
      calc ∑ w ∈ W_hi, ∑ v : V, (if v ∈ distLayer G w 2 then 1 - x v else 0)
          = ∑ w ∈ W_hi, ∑ v ∈ distLayer G w 2, (1 - x v) := Finset.sum_congr rfl fun w _ ↦ by
              rw [← Finset.sum_filter]; congr 1; ext v; simp
        _ ≤ ∑ _w ∈ W_hi, (4 / lam) := Finset.sum_le_sum fun w hw ↦ (hWhi_props w hw).2
        _ = (#W_hi : ℝ) * (4 / lam) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : (#W_hi : ℝ) / 2 * ∑ v : V, (1 - x v) ≤ (#W_hi : ℝ) / 2 * (8 / lam) :=
      hleft.trans (hright.trans_eq (by ring))
    exact le_of_mul_le_mul_left hmul (by linarith)
  exact ⟨hWhi_gt, hsum_all⟩

private lemma c4_spex_r_zero_false {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    (hrho : (fnkGraph (Fintype.card V) 1).adjSpectralRadius ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    {z : V} (hz : x z = 1) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hV_cov : ∀ v : V, v = z ∨ v ∈ G.neighborFinset z ∨ v ∈ distLayer G z 2)
    {k : ℕ} (hk3 : 3 ≤ k) (hlam_le_k : G.adjSpectralRadius ≤ (k : ℝ))
    (hdeg_le_k : ∀ v : V, G.degree v ≤ k) (hn_eq : Fintype.card V = k ^ 2 - k + 1) : False := by
  classical
  set lam := G.adjSpectralRadius
  have hlam0_eq_k : (fnkGraph (Fintype.card V) 1).adjSpectralRadius = (k : ℝ) :=
    adjSpectralRadius_fnkGraph_one_eq_of_moore hk3 hn_eq
  have hlam_eq_k : lam = (k : ℝ) := le_antisymm hlam_le_k (hlam0_eq_k ▸ hrho)
  have hreg : G.IsRegularOfDegree k := by
    have hconn : G.Connected := by
      rw [connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨z⟩⟩
      have hreach_z : ∀ w : V, G.Reachable w z := fun w ↦ by
        rcases hV_cov w with hwz | hw1 | hw2
        · rw [hwz]
        · exact (Adj.reachable ((G.mem_neighborFinset z w).mp hw1)).symm
        · obtain ⟨p, _⟩ := exists_walk_of_edist_eq_coe (k := 2) (by
            simpa using (mem_distLayer.mp hw2))
          exact p.reachable.symm
      exact (hreach_z u).trans (hreach_z v).symm
    have hx_pos : ∀ v : V, 0 < x v :=
      hconn.pos_of_adjMatrix_mulVec_eq_smul hx_nn (Function.ne_iff.mpr ⟨z, hz ▸ one_ne_zero⟩)
        hx_eig
    have hsum_k : ∑ v : V, ((k : ℝ) - (G.degree v : ℝ)) * x v = 0 := by
      have h1 : ∑ v : V, (k : ℝ) * x v = ∑ v : V, ∑ u ∈ G.neighborFinset v, x u := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← hlam_eq_k, adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v]
      have h2 : ∑ v : V, ∑ u ∈ G.neighborFinset v, x u = ∑ u : V, (G.degree u : ℝ) * x u := by
        simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp_rw [G.adj_comm]
        rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
          G.card_neighborFinset_eq_degree u, nsmul_eq_mul]
      have hsub : ∑ v : V, (k : ℝ) * x v - ∑ u : V, (G.degree u : ℝ) * x u = 0 := by linarith
      simpa [sub_mul, Finset.sum_sub_distrib] using hsub
    intro v
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hdeg_le_k w))) (hx_nn w)).mp
      hsum_k v (Finset.mem_univ v)
    have hsub0 : (k : ℝ) - (G.degree v : ℝ) = 0 := (mul_eq_zero.mp h0).resolve_right (hx_pos v).ne'
    exact_mod_cast (by linarith : (G.degree v : ℝ) = (k : ℝ))
  exact no_k_regular_moore_c4_free hfree hk3 hreg hn_eq

private lemma c4_spex_r_pos_false {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 10000 ≤ Fintype.card V)
    (hfree : (cycleGraph 4).Free G) {x : V → ℝ} (hx_le : ∀ v, x v ≤ 1)
    {z : V} (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hlam_gt100 : 100 < G.adjSpectralRadius)
    (hlam_lt_sqrt2 : G.adjSpectralRadius ≤ Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)))
    (hsq_ge : (Fintype.card V : ℝ) - 1 - 1 / G.adjSpectralRadius ≤
      G.adjSpectralRadius ^ 2 - G.adjSpectralRadius)
    (hV_cov : ∀ v : V, v = z ∨ v ∈ G.neighborFinset z ∨ v ∈ distLayer G z 2)
    (hN2_sum_le : ∑ w ∈ distLayer G z 2, (1 - x w) ≤ 1 / G.adjSpectralRadius)
    {W_hi : Finset V} (hWhi_gt : (Fintype.card V : ℝ) / 3 < (#W_hi : ℝ))
    {k : ℕ} (hk_def : k = G.degree z) (hlam_le_k : G.adjSpectralRadius ≤ (k : ℝ))
    (hdeg_le_k : ∀ v : V, G.degree v ≤ k)
    (hn_le_k : Fintype.card V ≤ k ^ 2 - k + 1)
    {r : ℕ} (hr_def : r = k ^ 2 - k + 1 - Fintype.card V)
    (hr_sum : r = ∑ u ∈ G.neighborFinset z, (k - G.degree u))
    (hr1 : 1 ≤ r) (hr_le : r ≤ 15) : False := by
  classical
  set n := Fintype.card V
  set lam := G.adjSpectralRadius
  set N₁ := G.neighborFinset z
  set N₂ := distLayer G z 2
  have hlam_pos : 0 < lam := by linarith
  have hk_r : (100 : ℝ) < (k : ℝ) := lt_of_lt_of_le hlam_gt100 hlam_le_k
  have hk_ge3 : 3 ≤ k := by
    rcases Nat.lt_or_ge k 3 with hlt | hge
    · have : (k : ℝ) ≤ 2 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)
      linarith
    · exact hge
  have hlam_gt_k_half : (k : ℝ) - 1 / 2 < lam := by
    have hn_eq_r : (n : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) + 1 - (r : ℝ) := by
      have hk_le : k ≤ k ^ 2 := by nlinarith
      have hsub := congrArg (Nat.cast (R := ℝ)) hr_def
      rw [Nat.cast_sub hn_le_k, Nat.cast_add, Nat.cast_sub hk_le, Nat.cast_pow,
        Nat.cast_one] at hsub
      linarith
    have hsq_lt : ((k : ℝ) - 1 / 2) ^ 2 - ((k : ℝ) - 1 / 2) < lam ^ 2 - lam := by
      have hr_r : (r : ℝ) ≤ 15 := by exact_mod_cast hr_le
      have hinv : 1 / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith)
      nlinarith [hsq_ge, hn_eq_r]
    have : (0 : ℝ) < (lam - ((k : ℝ) - 1 / 2)) * (lam + ((k : ℝ) - 1 / 2) - 1) := by linarith
    have hpos_sum : 0 < lam + ((k : ℝ) - 1 / 2) - 1 := by linarith
    linarith [pos_of_mul_pos_left this hpos_sum.le]
  let B := Finset.univ.filter fun v : V ↦ G.degree v ≤ k - 1
  have hB_N1 : #(B ∩ N₁) ≤ r := by
    calc #(B ∩ N₁)
        = ∑ _u ∈ B ∩ N₁, 1 := by simp
      _ ≤ ∑ u ∈ B ∩ N₁, (k - G.degree u) := Finset.sum_le_sum fun u hu ↦ by
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2; omega
      _ ≤ ∑ u ∈ N₁, (k - G.degree u) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
      _ = r := hr_sum.symm
  have hB_N2 : #(B ∩ N₂) ≤ 1 := by
    by_contra hgt1
    have h2 : 2 ≤ #(B ∩ N₂) := by omega
    have h_each : ∀ w ∈ B ∩ N₂, 1 / (2 * lam) < 1 - x w := fun w hw ↦ by
      have hdeg_w : (G.degree w : ℝ) ≤ (k : ℝ) - 1 := by
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ k)]
        exact Nat.cast_le.mpr this
      have hxw_le := apply_le_degree_div_adjSpectralRadius hlam_pos hx_le hx_eig w
      have h1 : 1 - ((k : ℝ) - 1) / lam ≤ 1 - x w := by
        have : x w ≤ ((k : ℝ) - 1) / lam :=
          hxw_le.trans (div_le_div_of_nonneg_right hdeg_w hlam_pos.le)
        linarith
      have h2' : 1 / (2 * lam) < 1 - ((k : ℝ) - 1) / lam := by
        rw [lt_sub_iff_add_lt]
        have : (2 * (k : ℝ) - 1) / (2 * lam) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        have hid : 1 / (2 * lam) + ((k : ℝ) - 1) / lam = (2 * (k : ℝ) - 1) / (2 * lam) := by
          field_simp [hlam_pos.ne']; ring
        linarith
      linarith
    have hsum_gt : (#(B ∩ N₂) : ℝ) * (1 / (2 * lam)) < ∑ w ∈ B ∩ N₂, (1 - x w) := by
      calc (#(B ∩ N₂) : ℝ) * (1 / (2 * lam)) = ∑ _w ∈ B ∩ N₂, (1 / (2 * lam)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ w ∈ B ∩ N₂, (1 - x w) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) h_each
    have hsum_le : ∑ w ∈ B ∩ N₂, (1 - x w) ≤ 1 / lam :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun w _ _ ↦ sub_nonneg.mpr (hx_le w)).trans hN2_sum_le
    have h2R : (2 : ℝ) ≤ (#(B ∩ N₂) : ℝ) := by exact_mod_cast h2
    have hmul : 1 / lam ≤ (#(B ∩ N₂) : ℝ) * (1 / (2 * lam)) := by
      calc 1 / lam = 2 * (1 / (2 * lam)) := by field_simp [hlam_pos.ne']
        _ ≤ (#(B ∩ N₂) : ℝ) * (1 / (2 * lam)) := mul_le_mul_of_nonneg_right h2R (by positivity)
    linarith
  have hB_card : #B ≤ 16 := by
    have hB_sub : B ⊆ (B ∩ N₁) ∪ (B ∩ N₂) := fun v hv ↦ by
      rcases hV_cov v with rfl | hv1 | hv2
      · exfalso
        have hzB := (Finset.mem_filter.mp hv).2
        omega
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hv1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hv2⟩)
    exact (Finset.card_le_card hB_sub).trans ((Finset.card_union_le _ _).trans (by omega))
  let closedB := B ∪ B.biUnion (fun b ↦ G.neighborFinset b)
  have hclosedB_card : #closedB ≤ 16 * (k + 1) := by
    calc #closedB ≤ #B + #(B.biUnion (fun b ↦ G.neighborFinset b)) := Finset.card_union_le _ _
      _ ≤ #B + ∑ b ∈ B, #(G.neighborFinset b) := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ #B + ∑ _b ∈ B, k := Nat.add_le_add_left (Finset.sum_le_sum fun b _ ↦ by
          rw [G.card_neighborFinset_eq_degree]; exact hdeg_le_k b) _
      _ = #B * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ 16 * (k + 1) := Nat.mul_le_mul_right _ hB_card
  have hclosedB_lt_Whi : #closedB < #W_hi := by
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt2 : Real.sqrt (2 * ((n : ℝ) - 1)) ≤ (n : ℝ) / 70 := by
      have hsq : Real.sqrt (2 * ((n : ℝ) - 1)) ^ 2 ≤ ((n : ℝ) / 70) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hk_ub : (k : ℝ) ≤ (n : ℝ) / 70 + 1 := by
      have : 8 / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith)
      linarith
    have hclosedR : (#closedB : ℝ) ≤ 16 * ((k : ℝ) + 1) := by exact_mod_cast hclosedB_card
    exact_mod_cast (show (#closedB : ℝ) < (#W_hi : ℝ) by linarith)
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by
    have hsub := Finset.card_le_card_sdiff_add_card (s := W_hi) (t := closedB)
    omega : 0 < #(W_hi \ closedB))
  have hw₀_not : w₀ ∉ closedB := (Finset.mem_sdiff.mp hw₀).2
  have hw₀_deg : G.degree w₀ = k := by
    have hw₀_notB : w₀ ∉ B := fun h ↦ hw₀_not (Finset.mem_union_left _ h)
    have hgt : k - 1 < G.degree w₀ := by
      by_contra! hle
      exact hw₀_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    exact le_antisymm (hdeg_le_k w₀) (by omega)
  have hnb_w₀_deg : ∀ y ∈ G.neighborFinset w₀, G.degree y = k := fun y hy ↦ by
    have hy_notB : y ∉ B := fun h ↦ hw₀_not (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨y, h, (G.mem_neighborFinset y w₀).mpr
        ((G.mem_neighborFinset w₀ y).mp hy).symm⟩))
    have hgt : k - 1 < G.degree y := by
      by_contra! hle
      exact hy_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    exact le_antisymm (hdeg_le_k y) (by omega)
  set N₁w := G.neighborFinset w₀
  set N₂w := distLayer G w₀ 2
  let C : V → Finset V := fun y ↦ N₂w ∩ G.neighborFinset y
  have hC_disj : Set.PairwiseDisjoint (N₁w : Set V) C :=
    pairwiseDisjoint_of_subset_neighborFinset_free_c4 hfree Finset.Subset.rfl
      fun y _ ↦ ⟨Finset.inter_subset_right, fun h ↦ by simp [C, N₂w] at h⟩
  have hC_card : ∀ y ∈ N₁w, k - 2 ≤ #(C y) := fun y hy ↦ by
    have hwy : G.Adj w₀ y := (G.mem_neighborFinset w₀ y).mp hy
    have hy_iso : #(N₁w ∩ G.neighborFinset y) ≤ 1 :=
      card_inter_neighborFinset_le_one_of_free_c4 hfree hwy.ne
    have hcard_y : G.degree y = #(insert w₀ ((N₁w ∩ G.neighborFinset y) ∪ C y)) := by
      rw [← G.card_neighborFinset_eq_degree y]
      exact congrArg Finset.card (neighborFinset_eq_insert_distLayer_two hwy)
    have h1 := Finset.card_insert_le w₀ ((N₁w ∩ G.neighborFinset y) ∪ C y)
    have h2 := Finset.card_union_le (N₁w ∩ G.neighborFinset y) (C y)
    have h3 := hnb_w₀_deg y hy
    omega
  have hN2w_ge : k * (k - 2) ≤ #N₂w := by
    have hsub : N₁w.biUnion C ⊆ N₂w := fun v hv ↦ by
      obtain ⟨y, _, hvy⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp hvy).1
    calc k * (k - 2) = ∑ _y ∈ N₁w, (k - 2) := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree w₀, hw₀_deg, smul_eq_mul]
      _ ≤ ∑ y ∈ N₁w, #(C y) := Finset.sum_le_sum fun y hy ↦ hC_card y hy
      _ = #(N₁w.biUnion C) := (Finset.card_biUnion hC_disj).symm
      _ ≤ #N₂w := Finset.card_le_card hsub
  have hn_ge : k ^ 2 - k + 1 ≤ n := by
    have hdisj : Disjoint N₁w N₂w := by
      dsimp only [N₁w, N₂w]; rw [← distLayer_one_eq_neighborFinset]
      exact pairwise_disjoint_distLayer G w₀ (by decide : 1 ≠ 2)
    have hcard_le := Finset.card_le_card (Finset.subset_univ (insert w₀ (N₁w ∪ N₂w)))
    rw [Finset.card_insert_of_notMem (by simp [N₁w, N₂w]), Finset.card_union_of_disjoint hdisj,
      G.card_neighborFinset_eq_degree w₀, hw₀_deg, Finset.card_univ] at hcard_le
    have hmul_eq : 1 + k + k * (k - 2) = k ^ 2 - k + 1 := by
      zify [hk_ge3, (by omega : 2 ≤ k), (by nlinarith : k ≤ k ^ 2)]; ring
    omega
  omega

private lemma c4_spex_N2_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 10000 ≤ Fintype.card V)
    (hfree : (cycleGraph 4).Free G)
    (hrho : (fnkGraph (Fintype.card V) 1).adjSpectralRadius ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    {z : V} (hz : x z = 1) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    distLayer G z 2 = ∅ := by
  classical
  by_contra hne_N2
  set n : ℕ := Fintype.card V
  set lam : ℝ := G.adjSpectralRadius
  obtain ⟨hlam_gt_sqrt, hlam_gt100, hlam_lt_sqrt2, hsq_ge⟩ := c4_spex_lam_bounds hn hfree hrho
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  set N₁ := G.neighborFinset z
  set N₂ := distLayer G z 2
  set N₁_iso := N₁.filter fun u ↦ #(N₁ ∩ G.neighborFinset u) = 0
  obtain ⟨hV_cov, hN2_sum_le⟩ := c4_spex_cov_of_one hfree hx_nn hx_le hx_eig hlam_gt1 hsq_ge hz
  have hN1_iso_empty : N₁_iso = ∅ :=
    c4_spex_N1_iso_empty hfree hx_nn hx_le hz hx_eig hlam_gt1 hsq_ge hne_N2
  have hm_ge := c4_spex_N2_card_ge hfree hx_le hx_eig hlam_pos (by linarith) hV_cov hN2_sum_le
    hne_N2
  have hm_gt_half : (n : ℝ) * (2 / 3 : ℝ) ≤ (#N₂ : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [show (100 : ℝ) = Real.sqrt 10000 by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hnR
    have h1 : (n : ℝ) - 5 * Real.sqrt (n : ℝ) + 7 ≤ (lam - 2) * (lam - 3) + 1 := by
      have : (Real.sqrt (n : ℝ) - 2) * (Real.sqrt (n : ℝ) - 3) + 1 ≤
          (lam - 2) * (lam - 3) + 1 := by nlinarith
      nlinarith [hsq]
    have h2 : 5 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 3 := by nlinarith [hsq, hsqrt_ge100]
    linarith
  obtain ⟨hWhi_gt, hsum_all⟩ :=
    c4_spex_Whi_props hn hfree hx_nn hx_le hx_eig hlam_gt100 hlam_lt_sqrt2 hsq_ge hm_gt_half
      hN2_sum_le
  set W_hi := N₂.filter fun w ↦ 1 - x w ≤ 2 / ((#N₂ : ℝ) * lam)
  have hWhi_gt' : (n : ℝ) / 3 < (#W_hi : ℝ) := by linarith
  have hN1_deg1 : ∀ u ∈ N₁, #(N₁ ∩ G.neighborFinset u) = 1 := fun u hu ↦ by
    have hle : #(N₁ ∩ G.neighborFinset u) ≤ 1 := card_inter_neighborFinset_le_one_of_free_c4 hfree
      (G.ne_of_adj ((G.mem_neighborFinset z u).mp hu))
    have hne0 : #(N₁ ∩ G.neighborFinset u) ≠ 0 := fun h0 ↦
      Finset.notMem_empty u (hN1_iso_empty ▸ Finset.mem_filter.mpr ⟨hu, h0⟩)
    omega
  set k : ℕ := G.degree z
  have hlam_le_k : lam ≤ (k : ℝ) := by
    simpa [hz] using adjSpectralRadius_mul_apply_le_degree hx_le hx_eig z
  have hk_le_lam : (k : ℝ) ≤ lam + 8 / lam := by
    have hrow := adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig z
    rw [hz, mul_one] at hrow
    have hk_sub : (k : ℝ) - lam = ∑ u ∈ N₁, (1 - x u) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree z,
        nsmul_eq_mul, mul_one, ← hrow]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N₁)
      fun v _ _ ↦ sub_nonneg.mpr (hx_le v)
    linarith
  have hdeg_le_k : ∀ v : V, G.degree v ≤ k := fun v ↦ by
    have hrow := adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v
    have h1 : (G.degree v : ℝ) - lam * x v = ∑ u ∈ G.neighborFinset v, (1 - x u) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree v,
        nsmul_eq_mul, mul_one, ← hrow]
    have h2 : ∑ u ∈ G.neighborFinset v, (1 - x u) ≤ 8 / lam :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun w _ _ ↦ sub_nonneg.mpr (hx_le w)).trans hsum_all
    have hlt1 : (G.degree v : ℝ) < (k : ℝ) + 1 := by
      have : lam * x v ≤ lam := mul_le_of_le_one_right hlam_pos.le (hx_le v)
      have : 8 / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith)
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt1)
  have hk_ge3 : 3 ≤ k := by
    exact_mod_cast (show (3 : ℝ) ≤ (k : ℝ) by linarith [lt_of_lt_of_le hlam_gt100 hlam_le_k])
  have hdisj12 : Disjoint N₁ N₂ := by
    dsimp only [N₁, N₂]; rw [← distLayer_one_eq_neighborFinset]
    exact pairwise_disjoint_distLayer G z (by decide : 1 ≠ 2)
  have hN1_deg_eq2 : ∀ u ∈ N₁, #(N₂ ∩ G.neighborFinset u) = G.degree u - 2 := fun u hu ↦ by
    have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp hu
    have hcard_u : G.degree u =
        #(insert z ((N₁ ∩ G.neighborFinset u) ∪ (N₂ ∩ G.neighborFinset u))) := by
      rw [← G.card_neighborFinset_eq_degree u]
      exact congrArg Finset.card (neighborFinset_eq_insert_distLayer_two hzu)
    rw [Finset.card_insert_of_notMem (by simp [N₁, N₂]), Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj12),
      hN1_deg1 u hu] at hcard_u
    omega
  have hN2_sum_deg : #N₂ = ∑ u ∈ N₁, (G.degree u - 2) := by
    have hswap : ∑ u ∈ N₁, #(N₂ ∩ G.neighborFinset u) =
        ∑ w ∈ N₂, #(N₁ ∩ G.neighborFinset w) := by
      simp_rw [Finset.card_eq_sum_ones]
      have hL : ∀ u ∈ N₁, ∑ _x ∈ N₂ ∩ G.neighborFinset u, 1 =
          ∑ w ∈ N₂, if G.Adj u w then 1 else 0 := fun u _ ↦ by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext w; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
      have hR : ∀ w ∈ N₂, ∑ _x ∈ N₁ ∩ G.neighborFinset w, 1 =
          ∑ u ∈ N₁, if G.Adj u w then 1 else 0 := fun w _ ↦ by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext u; simp [G.mem_neighborFinset, G.adj_comm]) fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun u hu ↦ (hN1_deg_eq2 u hu).symm), hswap,
      Finset.sum_congr rfl fun w hw ↦
        card_inter_neighborFinset_distLayer_two_eq_one_of_free_c4 hfree hw,
      Finset.sum_const, smul_eq_mul, mul_one]
  have h2_le_deg : ∀ u ∈ N₁, 2 ≤ G.degree u := fun u hu ↦ by
    have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp hu
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hN1_deg1 u hu]; decide :
      0 < #(N₁ ∩ G.neighborFinset u))
    have huv := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv).2
    have hzv : G.Adj z v := (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hv).1
    have hsub : ({z, v} : Finset V) ⊆ G.neighborFinset u :=
      Finset.insert_subset ((G.mem_neighborFinset u z).mpr hzu.symm)
        (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u v).mpr huv))
    rw [← G.card_neighborFinset_eq_degree u]
    exact (Finset.card_pair (G.ne_of_adj hzv)).symm ▸ Finset.card_le_card hsub
  have hcard_eq : n = 1 + k + #N₂ := by
    have huniv : insert z (N₁ ∪ N₂) = Finset.univ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      exact hV_cov v
    have h1 := Finset.card_insert_of_notMem (by simp [N₁, N₂] : z ∉ N₁ ∪ N₂)
    rw [huniv, Finset.card_univ, Finset.card_union_of_disjoint hdisj12,
      G.card_neighborFinset_eq_degree z] at h1
    omega
  have hmul_eq : 1 + k + k * (k - 2) = k ^ 2 - k + 1 := by
    zify [hk_ge3, (by omega : 2 ≤ k), (by nlinarith : k ≤ k ^ 2)]; ring
  have hn_le_k : n ≤ k ^ 2 - k + 1 := by
    have hN2_le : #N₂ ≤ k * (k - 2) := by
      rw [hN2_sum_deg]
      calc ∑ u ∈ N₁, (G.degree u - 2)
          ≤ ∑ _u ∈ N₁, (k - 2) := Finset.sum_le_sum fun u _ ↦ Nat.sub_le_sub_right (hdeg_le_k u) 2
        _ = k * (k - 2) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree z, smul_eq_mul]
    omega
  set r : ℕ := k ^ 2 - k + 1 - n
  have hr_sum : r = ∑ u ∈ N₁, (k - G.degree u) := by
    have hsum_add : ∑ u ∈ N₁, (k - G.degree u) + #N₂ = k * (k - 2) := by
      rw [hN2_sum_deg, ← Finset.sum_add_distrib]
      have heq : ∀ u ∈ N₁, (k - G.degree u) + (G.degree u - 2) = k - 2 := fun u hu ↦ by
        have := hdeg_le_k u; have := h2_le_deg u hu; omega
      rw [Finset.sum_congr rfl heq, Finset.sum_const, G.card_neighborFinset_eq_degree z,
        smul_eq_mul]
    omega
  have hr_le : r ≤ 15 := by
    have hid_z := c4_free_eigenvector_sq_sub_eq hfree hx_eig z
    rw [hz, mul_one] at hid_z
    change lam ^ 2 - lam = (k : ℝ) * 1 - ∑ u ∈ N₁_iso, x u + ∑ w ∈ N₂, x w at hid_z
    rw [mul_one, hN1_iso_empty, Finset.sum_empty, sub_zero] at hid_z
    have hlam_sq_le : lam ^ 2 - lam ≤ (n : ℝ) - 1 := by
      have hsum_le : ∑ w ∈ N₂, x w ≤ (#N₂ : ℝ) :=
        (Finset.sum_le_sum fun w _ ↦ hx_le w).trans_eq (by simp)
      have hcast : (n : ℝ) = 1 + (k : ℝ) + (#N₂ : ℝ) := by exact_mod_cast hcard_eq
      linarith
    have hk_sq_sub : (k : ℝ) ^ 2 - (k : ℝ) < (n : ℝ) - 1 + 16 := by
      have hd : (k : ℝ) - lam ≤ 8 / lam := by linarith
      have hd_nn : 0 ≤ (k : ℝ) - lam := by linarith
      have hsq_d : ((k : ℝ) - lam) ^ 2 ≤ (8 / lam) ^ 2 := pow_le_pow_left₀ hd_nn hd 2
      have hlin : (2 * lam - 1) * ((k : ℝ) - lam) ≤ (2 * lam - 1) * (8 / lam) :=
        mul_le_mul_of_nonneg_left hd (by linarith)
      have hid_k : (k : ℝ) ^ 2 - (k : ℝ) =
          (lam ^ 2 - lam) + (2 * lam - 1) * ((k : ℝ) - lam) + ((k : ℝ) - lam) ^ 2 := by ring
      have herr : (2 * lam - 1) * (8 / lam) + (8 / lam) ^ 2 = 16 - 8 / lam + 64 / lam ^ 2 := by
        field_simp [hlam_pos.ne']; ring
      have hneg : 64 / lam ^ 2 < 8 / lam := by
        rw [div_lt_div_iff₀ (pow_pos hlam_pos 2) hlam_pos]; nlinarith [hlam_gt100]
      linarith
    have hr_cast : (r : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) + 1 - (n : ℝ) := by
      have hk_le : k ≤ k ^ 2 := by nlinarith
      rw [Nat.cast_sub hn_le_k, Nat.cast_add, Nat.cast_sub hk_le, Nat.cast_pow, Nat.cast_one]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (r : ℝ) < 16))
  by_cases hr0 : r = 0
  · exact c4_spex_r_zero_false hfree hrho hx_nn hz hx_eig hV_cov hk_ge3 hlam_le_k
      hdeg_le_k (by omega)
  · exact c4_spex_r_pos_false hn hfree hx_le hx_eig hlam_gt100 hlam_lt_sqrt2 hsq_ge hV_cov
      hN2_sum_le hWhi_gt' rfl hlam_le_k hdeg_le_k hn_le_k rfl hr_sum
      (Nat.pos_of_ne_zero hr0) hr_le

/-- Spectral extremal uniqueness for `SPEX(n, C_4) = {F_{n,1}}` under standard Lean axioms: for
any finite `C_4`-free graph `G` on `10000 ≤ |V|` vertices with
`(fnkGraph |V| 1).adjSpectralRadius ≤ G.adjSpectralRadius`, `G` is isomorphic to `fnkGraph |V| 1`.
-/
theorem nonempty_iso_fnkGraph_one_of_free_cycleGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 10000 ≤ Fintype.card V)
    (hfree : (cycleGraph 4).Free G)
    (hrho : (fnkGraph (Fintype.card V) 1).adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g fnkGraph (Fintype.card V) 1) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_prop, ⟨z, hz⟩, hx_eig⟩ := G.exists_maxUnit_nonneg_eigenvector_adjSpectralRadius
  have hx_nn : ∀ v, 0 ≤ x v := fun v ↦ (hx_prop v).1
  have hx_le : ∀ v, x v ≤ 1 := fun v ↦ (hx_prop v).2
  have hN2 : distLayer G z 2 = ∅ := c4_spex_N2_empty hn hfree hrho hx_nn hx_le hz hx_eig
  obtain ⟨_, hlam_gt100, _, hsq_ge⟩ := c4_spex_lam_bounds hn hfree hrho
  have hV_cov := (c4_spex_cov_of_one hfree hx_nn hx_le hx_eig (by linarith) hsq_ge hz).1
  have hcov : insert z (G.neighborFinset z) = Finset.univ := by
    ext v; simpa [hN2] using hV_cov v
  have hdeg_z : G.degree z = Fintype.card V - 1 := by
    have h1 := Finset.card_insert_of_notMem (by simp : z ∉ G.neighborFinset z)
    rw [hcov, Finset.card_univ, G.card_neighborFinset_eq_degree z] at h1
    omega
  exact exists_iso_fnkGraph_one_of_degree_eq_card_sub_one hfree hdeg_z hrho

/-! ### Spectral Extremal Uniqueness for `P_4` (`SPEX(n, P_4) = {S_{n,1}}`) -/

section PathFourSpex

/-- Exact spectral radius `√(n - 1)` of the star `snkGraph n 1` for `1 ≤ n`. -/
theorem adjSpectralRadius_snkGraph_one {n : ℕ} (hn : 1 ≤ n) :
    (snkGraph n 1).adjSpectralRadius = Real.sqrt ((n : ℝ) - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hbot : snkGraph 1 1 = ⊥ := by
      ext a b; rcases a with a | b' <;> rcases b with a' | b''
      · simp [Subsingleton.elim a a']
      · exact Fin.elim0 b''
      · exact Fin.elim0 b'
      · exact Fin.elim0 b'
    have hiso : snkGraph 1 1 ≃g (⊥ : SimpleGraph (Fin 1 ⊕ Fin (1 - 1))) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := @fun a b ↦ by
          change (⊥ : SimpleGraph (Fin 1 ⊕ Fin (1 - 1))).Adj a b ↔ (snkGraph 1 1).Adj a b
          rw [← hbot] }
    rw [hiso.adjSpectralRadius_eq, adjSpectralRadius_bot]; norm_num
  · have hn2 : 2 ≤ n := by omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    set s := Real.sqrt ((n : ℝ) - 1)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s * s = (n : ℝ) - 1 := Real.mul_self_sqrt (by linarith)
    let v : Fin 1 ⊕ Fin (n - 1) → ℝ := Sum.elim (fun _ ↦ s) (fun _ ↦ 1)
    have hv_nn : ∀ i, 0 ≤ v i := fun | .inl _ => hs_pos.le | .inr _ => zero_le_one
    have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨.inl 0, hs_pos.ne'⟩
    have heig : (snkGraph n 1).adjMatrix ℝ *ᵥ v = s • v := by
      ext i; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      rcases i with a | b
      · rw [Subsingleton.elim a 0]
        have hnb : (snkGraph n 1).neighborFinset (.inl 0) =
            (Finset.univ : Finset (Fin (n - 1))).image Sum.inr := by
          ext w; rcases w with a' | b'
          · simp [Subsingleton.elim a' 0]
          · simp [mem_neighborFinset]
        rw [hnb, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        simp only [v, Sum.elim_inr, Sum.elim_inl, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one, hs_sq]
      · have hnb : (snkGraph n 1).neighborFinset (.inr b) = {.inl 0} := by
          ext w; rcases w with a' | b'
          · simp [Subsingleton.elim a' 0, mem_neighborFinset]
          · simp [mem_neighborFinset]
        rw [hnb, Finset.sum_singleton]; simp [v]
    exact ((connected_snkGraph (le_refl 1)).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
      hv_nn hv_ne heig).symm

/-- The star `snkGraph n 1` is `(pathGraph 4)`-free for every `n : ℕ`. -/
theorem free_pathGraph_four_snkGraph_one (n : ℕ) :
    (pathGraph 4).Free (snkGraph n 1) := by
  rintro ⟨f⟩
  have hleft : ∀ {u v : Fin 4}, (snkGraph n 1).Adj (f u) (f v) →
      f u = .inl 0 ∨ f v = .inl 0 := by
    intro u v huv
    rcases hfu : f u with a | b <;> rcases hfv : f v with a' | b'
    · exact Or.inl (congrArg Sum.inl (Subsingleton.elim a 0))
    · exact Or.inl (congrArg Sum.inl (Subsingleton.elim a 0))
    · exact Or.inr (congrArg Sum.inl (Subsingleton.elim a' 0))
    · rw [hfu, hfv] at huv; exact False.elim (not_snkGraph_adj_inr_inr huv)
  have hadj01 : (snkGraph n 1).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have hadj23 : (snkGraph n 1).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  rcases hleft hadj01 with h01 | h01 <;> rcases hleft hadj23 with h23 | h23 <;>
    exact absurd (f.injective (h01.trans h23.symm)) (by decide)

private lemma pathGraph_four_isContained_of_adj {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃) :
    pathGraph 4 ⊑ G := by
  let f : Fin 4 → V := ![v₀, v₁, v₂, v₃]
  have hne01 := G.ne_of_adj h01; have hne12 := G.ne_of_adj h12; have hne23 := G.ne_of_adj h23
  refine ⟨⟨f, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · rw [pathGraph_adj] at hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [f] <;>
      first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
  · fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> first | rfl | exact False.elim (by tauto)

/-- Every connected `(pathGraph 4)`-free graph on `4 ≤ |V|` vertices is isomorphic to the star
`snkGraph |V| 1`. -/
theorem nonempty_iso_snkGraph_one_of_connected_free_pathGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 4 ≤ Fintype.card V) (hconn : G.Connected)
    (hfree : (pathGraph 4).Free G) :
    Nonempty (G ≃g snkGraph (Fintype.card V) 1) := by
  classical
  obtain ⟨z, _, hz_max⟩ := Finset.exists_max_image Finset.univ (fun v ↦ G.degree v)
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
  have hz_deg2 : 2 ≤ G.degree z := by
    obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    have hTe := hT.card_edgeFinset
    have hGe : T.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card (edgeFinset_mono hTG)
    have hsum : ∑ v : V, G.degree v ≤ Fintype.card V * G.degree z := by
      calc ∑ v : V, G.degree v ≤ ∑ _v : V, G.degree z :=
            Finset.sum_le_sum fun v _ ↦ hz_max v (Finset.mem_univ v)
        _ = Fintype.card V * G.degree z := by simp
    have h2e := G.sum_degrees_eq_twice_card_edges
    by_contra hlt
    have hmul : Fintype.card V * G.degree z ≤ Fintype.card V * 1 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hdom : ∀ v : V, v ≠ z → G.Adj z v := by
    have hclosed : ∀ {x y : V}, (x = z ∨ G.Adj z x) → G.Adj x y → (y = z ∨ G.Adj z y) := by
      intro x y hx hxy
      rcases hx with rfl | hzx
      · exact Or.inr hxy
      · by_cases hy : y = z ∨ G.Adj z y
        · exact hy
        · push Not at hy; rcases hy with ⟨hyz, hnzy⟩
          have hx_mem : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).mpr hzx
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hx_mem, G.card_neighborFinset_eq_degree]; omega :
            0 < #((G.neighborFinset z).erase x))
          obtain ⟨hcx, hzc⟩ := Finset.mem_erase.mp hc
          have hzc_adj : G.Adj z c := (G.mem_neighborFinset z c).mp hzc
          exact False.elim (hfree (pathGraph_four_isContained_of_adj
            hxy.symm hzx.symm hzc_adj hyz (fun h ↦ hnzy (h ▸ hzc_adj)) hcx.symm))
    have hwalk : ∀ {x y : V} (p : G.Walk x y), (x = z ∨ G.Adj z x) → (y = z ∨ G.Adj z y) := by
      intro x y p; induction p with
      | nil => exact id
      | @cons _ _ _ hadj _ ih => exact fun hx ↦ ih (hclosed hx hadj)
    exact fun v hvz ↦ (hwalk (hconn z v).some (Or.inl rfl)).resolve_left hvz
  have hindep : ∀ a b : V, a ≠ z → b ≠ z → ¬ G.Adj a b := by
    intro a b haz hbz hab
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
      have h3 : #({z, a, b} : Finset V) ≤ 3 := Finset.card_le_three
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({z, a, b} : Finset V))
      rw [Finset.card_univ] at hadd; omega : 0 < #(Finset.univ \ ({z, a, b} : Finset V)))
    have hc_not := (Finset.mem_sdiff.mp hc).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
    rcases hc_not with ⟨hcz, hca, hcb⟩
    exact hfree (pathGraph_four_isContained_of_adj hab.symm (hdom a haz).symm (hdom c hcz)
      hbz (Ne.symm hcb) (Ne.symm hca))
  let U : Finset V := Finset.univ.erase z
  let eU : U ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ])
  let toF : V → Fin 1 ⊕ Fin (Fintype.card V - 1) := fun v ↦
    if hv : v = z then .inl 0 else .inr (eU ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩)
  let invF : Fin 1 ⊕ Fin (Fintype.card V - 1) → V := Sum.elim (fun _ ↦ z) (fun b ↦ (eU.symm b).1)
  let eV : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) :=
    { toFun := toF, invFun := invF
      left_inv := fun v ↦ by
        by_cases hv : v = z <;> simp [toF, invF, hv]
      right_inv := fun
        | .inl a => by simp [toF, invF, Subsingleton.elim a 0]
        | .inr b => by
          have hnez : (eU.symm b).1 ≠ z := (Finset.mem_erase.mp (eU.symm b).2).1
          simp [toF, invF, hnez] }
  refine ⟨{ toEquiv := eV, map_rel_iff' := @fun u v ↦ ?_ }⟩
  change (snkGraph (Fintype.card V) 1).Adj (toF u) (toF v) ↔ G.Adj u v
  by_cases huz : u = z <;> by_cases hvz : v = z
  · subst huz hvz; simp [toF]
  · subst huz; simp [toF, hvz, hdom v hvz]
  · subst hvz; simp [toF, huz, (hdom u huz).symm]
  · simp [toF, huz, hvz, hindep u v huz hvz]

/-- Spectral extremal uniqueness for `P_4` (`6 ≤ |V|`): every `(pathGraph 4)`-free graph `G` on
`6 ≤ |V|` vertices with `(snkGraph |V| 1).adjSpectralRadius ≤ G.adjSpectralRadius` is isomorphic
to `snkGraph |V| 1`. -/
theorem nonempty_iso_snkGraph_one_of_free_pathGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hfree : (pathGraph 4).Free G)
    (hrho : (snkGraph (Fintype.card V) 1).adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g snkGraph (Fintype.card V) 1) := by
  classical
  set n := Fintype.card V
  have hrho_snk : (snkGraph n 1).adjSpectralRadius = Real.sqrt ((n : ℝ) - 1) :=
    adjSpectralRadius_snkGraph_one (by omega)
  have hgt2 : (2 : ℝ) < G.adjSpectralRadius := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : (2 : ℝ) < Real.sqrt ((n : ℝ) - 1) := by
      rw [h4]; refine Real.sqrt_lt_sqrt (by norm_num) ?_
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith [hrho_snk, hrho]
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_prop, ⟨z₀, hz₀⟩, hx_eig⟩ := G.exists_maxUnit_nonneg_eigenvector_adjSpectralRadius
  let C : Set V := (G.connectedComponentMk z₀).supp
  have hdeg_z0 : 3 ≤ G.degree z₀ := by
    have hle := adjSpectralRadius_mul_apply_le_degree (fun v ↦ (hx_prop v).2) hx_eig z₀
    rw [hz₀, mul_one] at hle
    have h2 : 2 < G.degree z₀ := by exact_mod_cast (hgt2.trans_le hle)
    omega
  have hC_ge4 : 4 ≤ Fintype.card C := by
    have hsub : insert z₀ (G.neighborFinset z₀) ⊆ Finset.univ.filter (· ∈ C) := fun u hu ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ u, ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hunb
      · rfl
      · exact ConnectedComponent.eq.mpr (Adj.reachable ((G.mem_neighborFinset z₀ u).mp hunb)).symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
      ← Fintype.card_subtype] at hcard
    exact le_trans (by omega) hcard
  have hC_conn : (G.induce C).Connected := by
    have : Nonempty ↥C := ⟨⟨z₀, rfl⟩⟩
    have hwalk : ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ C) (hv : v ∈ C),
        (G.induce C).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v p; induction p with
      | @nil u => intro hu _; exact Reachable.refl (⟨u, hu⟩ : C)
      | @cons u w v hadj _ ih =>
        intro hu hv
        have hw : w ∈ C := (ConnectedComponent.eq.mpr (Adj.reachable hadj).symm).trans hu
        have hadjC : (G.induce C).Adj ⟨u, hu⟩ ⟨w, hw⟩ := hadj
        exact hadjC.reachable.trans (ih hw hv)
    refine ⟨fun a b ↦ hwalk (ConnectedComponent.eq.mp (a.2.trans b.2.symm)).some a.2 b.2⟩
  have hC_free : (pathGraph 4).Free (G.induce C) := fun ⟨c⟩ ↦
    hfree ⟨⟨Subtype.val ∘ c, fun hab ↦ c.toHom.map_adj hab⟩, Subtype.val_injective.comp c.injective⟩
  obtain ⟨φ⟩ := nonempty_iso_snkGraph_one_of_connected_free_pathGraph_four hC_ge4 hC_conn hC_free
  have hrho_C : (G.induce C).adjSpectralRadius = G.adjSpectralRadius :=
    G.adjSpectralRadius_induce_eq_of_component (fun v ↦ (hx_prop v).1) hz₀ hx_eig
  have hsqrt_le : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt ((Fintype.card C : ℝ) - 1) := by
    have h1 := φ.adjSpectralRadius_eq
    rw [adjSpectralRadius_snkGraph_one (by omega)] at h1
    linarith [hrho_snk, hrho, hrho_C, h1]
  have hn_le_C : n ≤ Fintype.card C := by
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hC1_nn : (0 : ℝ) ≤ (Fintype.card C : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Fintype.card C : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card C)
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt hn1_nn, Real.sq_sqrt hC1_nn] at hsq
    exact_mod_cast (by linarith : (n : ℝ) ≤ (Fintype.card C : ℝ))
  have hC_eq_n : Fintype.card C = n := le_antisymm (Fintype.card_subtype_le _) hn_le_C
  let eC : G.induce C ≃g G :=
    { toEquiv := Equiv.ofBijective Subtype.val
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hC_eq_n⟩)
      map_rel_iff' := Iff.rfl }
  have hiso : G ≃g snkGraph (Fintype.card C) 1 := eC.symm.trans φ
  rw [hC_eq_n] at hiso
  exact ⟨hiso⟩

/-- Complete characterization `SPEX(n, P_4) = {S_{n,1}}` for `6 ≤ |V|`. -/
theorem isSpexExtremal_pathGraph_four_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V) :
    G.IsSpexExtremal (pathGraph 4) ↔ Nonempty (G ≃g snkGraph (Fintype.card V) 1) := by
  classical
  set n := Fintype.card V
  constructor
  · intro hG
    let e : V ≃ Fin 1 ⊕ Fin (n - 1) := (Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega)).symm
    let G₀ : SimpleGraph V := (snkGraph n 1).comap e.toEmbedding
    have hiso₀ : G₀ ≃g snkGraph n 1 := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hfree₀ : (pathGraph 4).Free G₀ := fun ⟨c⟩ ↦ free_pathGraph_four_snkGraph_one n
      ⟨⟨hiso₀ ∘ c, fun hab ↦ hiso₀.map_rel_iff.mpr (c.toHom.map_adj hab)⟩,
        hiso₀.injective.comp c.injective⟩
    have hrho : (snkGraph n 1).adjSpectralRadius ≤ G.adjSpectralRadius := by
      simpa [hiso₀.adjSpectralRadius_eq] using hG.adjSpectralRadius_le (G' := G₀) hfree₀
    exact nonempty_iso_snkGraph_one_of_free_pathGraph_four hn hG.free hrho
  · rintro ⟨φ⟩
    rw [isSpexExtremal_iff]
    refine ⟨fun ⟨c⟩ ↦ free_pathGraph_four_snkGraph_one n
      ⟨⟨φ ∘ c, fun hab ↦ φ.map_rel_iff.mpr (c.toHom.map_adj hab)⟩,
        φ.injective.comp c.injective⟩, fun G' _ hfree' ↦ ?_⟩
    rw [φ.adjSpectralRadius_eq]
    rcases le_total G'.adjSpectralRadius (snkGraph n 1).adjSpectralRadius with hle | hge
    · exact hle
    · obtain ⟨ψ⟩ := nonempty_iso_snkGraph_one_of_free_pathGraph_four hn hfree' hge
      exact ψ.adjSpectralRadius_eq.le

/-- `intersectingEvenCycle (fun _ : Fin 1 ↦ 2)` is isomorphic to `cycleGraph 4`. -/
def intersectingEvenCycle_const_two_one_iso_cycleGraph_four :
    intersectingEvenCycle (fun _ : Fin 1 ↦ 2) ≃g cycleGraph 4 where
  toEquiv :=
    { toFun := fun | none => 0 | some ⟨_, j⟩ => ⟨j.1 + 1, by have := j.2; omega⟩
      invFun := fun i ↦ if hi : i.1 = 0 then none else some ⟨0, ⟨i.1 - 1, by have := i.2; omega⟩⟩
      left_inv := fun
        | none => rfl
        | some ⟨i, j⟩ => by
          rw [Subsingleton.elim i 0]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
          exact Fin.ext rfl
      right_inv := fun i ↦ by
        by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceDIte]
        · exact Fin.ext hi.symm
        · exact Fin.ext (by dsimp; omega) }
  map_rel_iff' := @fun u v ↦ by
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · decide
    · rw [Subsingleton.elim i₂ 0]; fin_cases j₂ <;> decide
    · rw [Subsingleton.elim i₁ 0]; fin_cases j₁ <;> decide
    · rw [Subsingleton.elim i₁ 0, Subsingleton.elim i₂ 0]; fin_cases j₁ <;> fin_cases j₂ <;> decide

/-- Every connected subgraph `H` of `intersectingEvenCycle (fun _ : Fin 1 ↦ 2)` with smallest
color class of size `2` and `H ⊑ snkPlusGraph n₀ 1` is isomorphic to `pathGraph 4`. -/
theorem nonempty_iso_pathGraph_four_of_connected_isContained_iec_one {W : Type*}
    {H : SimpleGraph W} (hconn : H.Connected)
    (hsub : H ⊑ intersectingEvenCycle (fun _ : Fin 1 ↦ 2))
    (hbip : ∃ X Y : Finset W, H.IsBipartiteWith (X : Set W) (Y : Set W) ∧
      (X : Set W) ∪ (Y : Set W) = Set.univ ∧ min #X #Y = 2)
    {n₀ : ℕ} (hplus : H ⊑ snkPlusGraph n₀ 1) :
    Nonempty (H ≃g pathGraph 4) := by
  classical
  obtain ⟨ψ⟩ : H ⊑ cycleGraph 4 :=
    hsub.trans ⟨intersectingEvenCycle_const_two_one_iso_cycleGraph_four.toHom,
      intersectingEvenCycle_const_two_one_iso_cycleGraph_four.injective⟩
  have : Finite W := Finite.of_injective ψ ψ.injective
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨X, Y, hXY_bip, hXY_cov, hXY_min⟩ := hbip
  have hcard_eq : Fintype.card W = Fintype.card (Fin 4) := by
    have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hXY_bip.disjoint
    have huniv : X ∪ Y = Finset.univ := by ext w; simpa using Set.ext_iff.mp hXY_cov w
    have hsum : #X + #Y = Fintype.card W := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
    have hle4 : Fintype.card W ≤ 4 := by simpa using Fintype.card_le_of_injective ψ ψ.injective
    simp; omega
  let eW : W ≃ Fin 4 := Equiv.ofBijective ψ
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨ψ.injective, hcard_eq⟩)
  let H₄ : SimpleGraph (Fin 4) := H.map eW.toEmbedding
  have eH₄ : H ≃g H₄ := Iso.map eW H
  have hH₄_le : H₄ ≤ cycleGraph 4 := fun a b hab ↦ by
    rw [map_adj] at hab; obtain ⟨u, v, huv, rfl, rfl⟩ := hab; exact ψ.toHom.map_adj huv
  have hH₄_ne : H₄ ≠ cycleGraph 4 := fun heq ↦ by
    obtain ⟨φ⟩ := hplus
    have hfnk : H ⊑ fnkGraph n₀ 1 :=
      ⟨(Hom.ofLE (snkPlusGraph_le_fnkGraph n₀ 1)).comp φ.toHom, φ.injective⟩
    have hc4_H : cycleGraph 4 ⊑ H :=
      ⟨⟨eH₄.symm, fun hab ↦ eH₄.symm.map_rel_iff.mpr (by rwa [heq])⟩,
        eH₄.symm.injective⟩
    exact free_cycleGraph_four_fnkGraph_one n₀ (hc4_H.trans hfnk)
  obtain ⟨u, v, hc4_uv, hnH₄_uv⟩ : ∃ u v : Fin 4, (cycleGraph 4).Adj u v ∧ ¬ H₄.Adj u v := by
    by_contra! hall; exact hH₄_ne (le_antisymm hH₄_le fun a b hab ↦ hall a b hab)
  obtain ⟨r, hr⟩ : ∃ r : Fin 4, ¬ H₄.Adj (r + 3) (r + 0) := by
    have hc4' : u + 1 = v ∨ v + 1 = u := by
      fin_cases u <;> fin_cases v <;> revert hc4_uv <;> decide
    rcases hc4' with rfl | rfl
    · refine ⟨u + 1, ?_⟩
      have h3 : u + 1 + 3 = u := by fin_cases u <;> decide
      rwa [h3, add_zero]
    · refine ⟨v + 1, ?_⟩
      have h3 : v + 1 + 3 = v := by fin_cases v <;> decide
      rw [h3, add_zero]; exact fun h ↦ hnH₄_uv h.symm
  let H' : SimpleGraph (Fin 4) := H₄.comap (Equiv.addLeft r).toEmbedding
  have eH' : H' ≃g H₄ := { toEquiv := Equiv.addLeft r, map_rel_iff' := Iff.rfl }
  have eTot : H ≃g H' := eH₄.trans eH'.symm
  have hconn' : H'.Connected := ⟨fun a b ↦ by
    obtain ⟨p⟩ := hconn (eTot.symm a) (eTot.symm b)
    exact ⟨(p.map eTot.toHom).copy (eTot.apply_symm_apply a) (eTot.apply_symm_apply b)⟩⟩
  have hH'_le_p4 : H' ≤ pathGraph 4 := fun a b hab ↦ by
    have hc4_ab : (cycleGraph 4).Adj (r + a) (r + b) := hH₄_le hab
    rw [cycleGraph_adj, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
      ← cycleGraph_adj] at hc4_ab
    have hne30 : ¬ (a = 3 ∧ b = 0) := fun ⟨ha, hb⟩ ↦ hr (ha ▸ hb ▸ hab)
    have hne03 : ¬ (a = 0 ∧ b = 3) := fun ⟨ha, hb⟩ ↦ hr (ha ▸ hb ▸ hab.symm)
    fin_cases a <;> fin_cases b <;> revert hc4_ab hne30 hne03 <;> decide
  obtain ⟨T, hTH', hT⟩ := hconn'.exists_isTree_le
  have hcard_H' : 3 ≤ H'.edgeFinset.card := by
    have hT3 : T.edgeFinset.card = 3 := by have := hT.card_edgeFinset; simp at this; omega
    have hle := Finset.card_le_card (edgeFinset_mono hTH')
    omega
  have hcard_p4 : (pathGraph 4).edgeFinset.card = 3 := by decide
  have hH'_eq : H' = pathGraph 4 := edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le
    (edgeFinset_mono hH'_le_p4) (by omega))
  exact ⟨eTot.trans (hH'_eq ▸ Iso.refl)⟩

/-- For `6 ≤ |V|` and any connected subgraph `H` of `intersectingEvenCycle (fun _ : Fin 1 ↦ 2)`
whose smallest color class has size `2` and satisfies `H ⊑ snkPlusGraph n₀ 1`,
`G.IsSpexExtremal H ↔ Nonempty (G ≃g snkGraph |V| 1)`. -/
theorem isSpexExtremal_iff_of_connected_isContained_iec_one {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    {H : SimpleGraph W} (hconn : H.Connected)
    (hsub : H ⊑ intersectingEvenCycle (fun _ : Fin 1 ↦ 2))
    (hbip : ∃ X Y : Finset W, H.IsBipartiteWith (X : Set W) (Y : Set W) ∧
      (X : Set W) ∪ (Y : Set W) = Set.univ ∧ min #X #Y = 2)
    {n₀ : ℕ} (hplus : H ⊑ snkPlusGraph n₀ 1) :
    G.IsSpexExtremal H ↔ Nonempty (G ≃g snkGraph (Fintype.card V) 1) := by
  obtain ⟨eH⟩ := nonempty_iso_pathGraph_four_of_connected_isContained_iec_one hconn hsub hbip hplus
  exact (isSpexExtremal_congr_right G eH).trans (isSpexExtremal_pathGraph_four_iff hn)

end PathFourSpex

/-- For `κ = 1` (`1 ≤ t`, `∀ i, 2 ≤ k i`, `kappaVal k = 1`) and any `0 < η`, every sufficiently
large `(intersectingEvenCycle k)`-extremal graph `G` with a nonnegative eigenvector `x ≤ 1` for
`G.adjSpectralRadius` has a unique universal hub `h` of degree `|V| - 1` such that every other
vertex has degree at most `2` and weight strictly less than `min η 1`, `veryLargeWeightSet x η ⊆
{h}`, `commonRSet G {h} = Finset.univ.erase h`, and if `∃ z, x z = 1` then `x h = 1` (and when
`η ≤ 1`, `veryLargeWeightSet x η = {h}` and `exceptionalSet G x η = ∅`). -/
theorem isSpexExtremal_iec_const_two_one_perron_hub {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hκ1 : kappaVal k = 1) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 10000 ≤ N₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
        ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          ∃ h : V,
            (∀ u ≠ h, G.Adj h u) ∧
            G.degree h = Fintype.card V - 1 ∧
            (∀ u ≠ h, G.degree u ≤ 2) ∧
            Real.sqrt (Fintype.card V : ℝ) < G.adjSpectralRadius ∧
            (∀ u ≠ h, x u < η ∧ x u < 1) ∧
            veryLargeWeightSet x η ⊆ {h} ∧
            commonRSet G {h} = Finset.univ.erase h ∧
            ((∃ z, x z = 1) →
              x h = 1 ∧ (η ≤ 1 → veryLargeWeightSet x η = {h} ∧ exceptionalSet G x η = ∅)) := by
  have ht1 : t = 1 := by have := le_kappaVal_of_two_le hk; omega
  subst ht1
  have hk_eq : k = fun _ : Fin 1 ↦ 2 := by
    funext i; rw [Subsingleton.elim i 0]
    have hsum : kappaVal k = k 0 - 1 := by rw [kappaVal_def, Fin.sum_univ_one]
    have := hk 0; omega
  subst hk_eq
  refine ⟨max 10000 (Nat.ceil ((2 / η) ^ 2) + 1), le_max_left _ _,
    fun {V} _ _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hn10k : 10000 ≤ n := le_trans (le_max_left _ _) hn
  have hcard : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e : V ≃ Fin 1 ⊕ Fin (n - 1) := (Fintype.equivOfCardEq hcard).symm
  let G₀ : SimpleGraph V := (fnkGraph n 1).comap e.toEmbedding
  have hiso₀ : G₀ ≃g fnkGraph n 1 := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hfree₀ : (intersectingEvenCycle (fun _ : Fin 1 ↦ 2)).Free G₀ := fun ⟨c⟩ ↦
    free_intersectingEvenCycle_fnkGraph_const_two n le_rfl
      ⟨⟨hiso₀ ∘ c, fun hab ↦ hiso₀.map_rel_iff.mpr (c.toHom.map_adj hab)⟩,
        hiso₀.injective.comp c.injective⟩
  have hrho : (fnkGraph n 1).adjSpectralRadius ≤ G.adjSpectralRadius := by
    simpa [hiso₀.adjSpectralRadius_eq] using hG.adjSpectralRadius_le (G' := G₀) hfree₀
  have hsub_c4 : intersectingEvenCycle (fun _ : Fin 1 ↦ 2) ⊑ cycleGraph 4 :=
    ⟨intersectingEvenCycle_const_two_one_iso_cycleGraph_four.toHom,
      intersectingEvenCycle_const_two_one_iso_cycleGraph_four.injective⟩
  have hc4_free : (cycleGraph 4).Free G := fun hcont ↦ hG.free (hsub_c4.trans hcont)
  obtain ⟨φ⟩ := nonempty_iso_fnkGraph_one_of_free_cycleGraph_four hn10k hc4_free hrho
  let h : V := φ.symm (.inl 0)
  have hsqrt_lt : Real.sqrt (n : ℝ) < G.adjSpectralRadius :=
    (sqrt_lt_adjSpectralRadius_fnkGraph_one (by omega)).trans_le hrho
  have hlam_pos : 0 < G.adjSpectralRadius := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
  have hadj : ∀ u ≠ h, G.Adj h u := fun u hu ↦ by
    have hne : φ u ≠ .inl 0 := fun heq ↦ hu (φ.symm_apply_eq.mpr heq.symm).symm
    rcases hφu : φ u with a | b
    · exact absurd (hφu.trans (congrArg Sum.inl (Subsingleton.elim a 0))) hne
    · rw [← φ.map_rel_iff]; simp only [h, φ.apply_symm_apply, hφu, fnkGraph_adj_inl_inr]
  have hnb_h : G.neighborFinset h = Finset.univ.erase h := by
    ext u; simp only [G.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hau ↦ (G.ne_of_adj hau).symm, fun hne ↦ hadj u hne⟩
  have hdeg_h : G.degree h = n - 1 := by
    rw [← G.card_neighborFinset_eq_degree, hnb_h, Finset.card_erase_of_mem (Finset.mem_univ h),
      Finset.card_univ]
  have hdeg_le2 : ∀ u ≠ h, G.degree u ≤ 2 := fun u hu ↦ by
    have hne : φ u ≠ .inl 0 := fun heq ↦ hu (φ.symm_apply_eq.mpr heq.symm).symm
    rcases hφu : φ u with a | b
    · exact absurd (hφu.trans (congrArg Sum.inl (Subsingleton.elim a 0))) hne
    · rw [← φ.degree_eq u, hφu, ← (fnkGraph n 1).card_neighborFinset_eq_degree]
      let partner : ℕ := if b.1 % 2 = 0 then min (b.1 + 1) (n - 1 - 1) else b.1 - 1
      have hpartner : partner < n - 1 := by
        dsimp [partner]; split_ifs
        · exact min_lt_of_right_lt (Nat.sub_lt b.pos one_pos)
        · omega
      have hsub : (fnkGraph n 1).neighborFinset (.inr b) ⊆
          ({.inl 0, .inr ⟨partner, hpartner⟩} : Finset (Fin 1 ⊕ Fin (n - 1))) := by
        intro w hw; rw [mem_neighborFinset] at hw
        rcases w with a' | b'
        · rw [Subsingleton.elim a' 0]; exact Finset.mem_insert_self _ _
        · rw [fnkGraph_adj_inr_inr] at hw
          refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
          congr 1; apply Fin.ext; dsimp [partner]; split_ifs <;> omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hx_lt : ∀ u ≠ h, x u < η ∧ x u < 1 := fun u hu ↦ by
    have hle_deg := adjSpectralRadius_mul_apply_le_degree (fun w ↦ (hx_prop w).2) hx_eig u
    have hdeg2 : (G.degree u : ℝ) ≤ 2 := by exact_mod_cast hdeg_le2 u hu
    have h2_div : x u ≤ 2 / G.adjSpectralRadius :=
      (le_div_iff₀ hlam_pos).mpr (by linarith [mul_comm (x u) G.adjSpectralRadius])
    have hlt_n : (2 / η) ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil ((2 / η) ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (2 / η) ^ 2 ≤ (Nat.ceil ((2 / η) ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((2 / η) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have h2η_lt : 2 / η < G.adjSpectralRadius :=
      (Real.lt_sqrt_of_sq_lt hlt_n).trans hsqrt_lt
    have hlt_η : 2 / G.adjSpectralRadius < η := by
      rw [div_lt_iff₀ hlam_pos]
      have hmul := mul_lt_mul_of_pos_right h2η_lt hη
      rwa [div_mul_cancel₀ _ hη.ne', mul_comm] at hmul
    have h100_lt : (100 : ℝ) < G.adjSpectralRadius := by
      have h100 : (100 : ℝ) = Real.sqrt 10000 := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h100_le : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [h100]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn10k)
      exact h100_le.trans_lt hsqrt_lt
    have hlt_1 : 2 / G.adjSpectralRadius < 1 := (div_lt_one hlam_pos).mpr (by linarith)
    exact ⟨h2_div.trans_lt hlt_η, h2_div.trans_lt hlt_1⟩
  have hL'_sub : veryLargeWeightSet x η ⊆ {h} := fun u hu ↦ by
    rw [Finset.mem_singleton]; by_contra hne
    exact absurd (mem_veryLargeWeightSet.mp hu) (not_le_of_gt (hx_lt u hne).1)
  have hR_eq : commonRSet G {h} = Finset.univ.erase h := by
    ext u; simp only [mem_commonRSet, Finset.mem_singleton, forall_eq, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun hau ↦ (G.ne_of_adj hau).symm, fun hne ↦ hadj u hne⟩
  refine ⟨h, hadj, hdeg_h, hdeg_le2, hsqrt_lt, hx_lt, hL'_sub, hR_eq, ?_⟩
  rintro ⟨z, hz⟩
  have hzh : z = h := by
    by_contra hne; linarith [(hx_lt z hne).2, hz]
  have hxh : x h = 1 := hzh ▸ hz
  refine ⟨hxh, fun hη1 ↦ ?_⟩
  have hL'_eq : veryLargeWeightSet x η = {h} :=
    Finset.Subset.antisymm hL'_sub
      (Finset.singleton_subset_iff.mpr (mem_veryLargeWeightSet.mpr (hxh.symm ▸ hη1)))
  have hE_eq : exceptionalSet G x η = ∅ := by
    rw [exceptionalSet_def, hL'_eq, hR_eq]
    ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase, true_and, and_true, Finset.notMem_empty, iff_false, not_not]
    exact em (u = h)
  exact ⟨hL'_eq, hE_eq⟩

end Papers.arxiv_2303_15635
