module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.RegularCycleCase

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Appendix B.2 (`d = 4`) and Theorem 4.1 (No Anti-Crossing for Regular Bipartite MaxCut)

This module resolves the `d = 4` case of Appendix B.2 and combines Lemma 4.2,
Case `d = 2` (`RegularCycleCase`), and Case `d = 4` to prove **Theorem 4.1** of
Braida–Martiel–Todinca (`arXiv:2304.12872`).

## Main definitions

* `Papers.arxiv_2304_12872.c4ChainGraph`: the Appendix B.2 `C_4`-chain family (`3k + 4` vertices,
  `4(k + 1)` edges, `d_max = 4` for `k ≥ 1`, `d_avg = 8(k + 1) / (3k + 4) = 2 + 2k / (3k + 4)`).

## Main results

* `Papers.arxiv_2304_12872.degree_le_two_of_adj_degree_four_regular_four`: in any connected
  `4`-regular bipartite graph, every neighbor in `G_loc` of a degree-`4` vertex has degree `≤ 2`.
* `Papers.arxiv_2304_12872.case_regular_four_no_ac`: every connected `4`-regular bipartite graph
  satisfies `λ₀(G_loc) ≤ 3 < (n - 1) · α_T < n · α_T`.
* `Papers.arxiv_2304_12872.appendixB2_c4ChainGraph_stats`: exact order, edge count, average
  degree, maximum degree, and spectral bound `ρ(c4ChainGraph k) ≤ √8 < 4`.
* `Papers.arxiv_2304_12872.theorem4_regular_bipartite_no_ac`: **Theorem 4.1**:
  for every finite connected `d`-regular bipartite graph (`d ≥ 1`), `λ₀(G_loc) < n · α_T` (and
  `λ₀(G_loc) < (n - 1) · α_T` whenever `d ≠ 2`, giving the full Theorem 3.1 NO-AC crossing
  conclusion).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2304_12872

private lemma card_filter_add_not_local {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

/-! ### Appendix B.2: Case `d = 4` (General Proof and Explicit `C_4`-Chain Family) -/

section CaseRegularFour

/-- Core structural step for `d = 4`: if `x` has `4` uncut edges all inside `K_{2,2}` on
`{a₁, a₂} ⊆ s` and `{b₁, b₂} ⊆ t`, then flipping `a₁` yields a configuration `x'` whose flippable
vertices are contained in `{a₁, a₂}` (at most `2`). -/
private lemma flippableVerts_subset_after_flip_K22 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    {x : V → Bool} (huncut : uncutCard G x = 4)
    {a₁ a₂ b₁ b₂ : V} (ha_ne : a₁ ≠ a₂) (hb_ne : b₁ ≠ b₂)
    (halle : ∀ e ∈ uncutEdges G x, ∃ a ∈ ({a₁, a₂} : Finset V), ∃ b ∈ ({b₁, b₂} : Finset V),
      e = s(a, b)) :
    flippableVerts G (Function.update x a₁ (!x a₁)) ⊆ {a₁, a₂} := by
  classical
  let pairSet : Finset (Sym2 V) :=
    (({a₁, a₂} : Finset V) ×ˢ ({b₁, b₂} : Finset V)).image fun p ↦ s(p.1, p.2)
  have hsub : uncutEdges G x ⊆ pairSet := by
    intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := halle e he
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hcard_pair : pairSet.card ≤ 4 := by
    calc
      pairSet.card ≤ (({a₁, a₂} : Finset V) ×ˢ ({b₁, b₂} : Finset V)).card := Finset.card_image_le
      _ = ({a₁, a₂} : Finset V).card * ({b₁, b₂} : Finset V).card := Finset.card_product _ _
      _ = 2 * 2 := by rw [Finset.card_pair ha_ne, Finset.card_pair hb_ne]
      _ = 4 := rfl
  have hEq : uncutEdges G x = pairSet :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← uncutCard_eq, huncut]; exact hcard_pair)
  have hb₁_uncut : b₁ ∈ uncutNeighbors G x a₁ := by
    have hmem : s(a₁, b₁) ∈ uncutEdges G x := by
      rw [hEq]
      exact Finset.mem_image.mpr ⟨(a₁, b₁), Finset.mem_product.mpr ⟨by simp, by simp⟩, rfl⟩
    rw [mem_uncutEdges_iff, mem_edgeFinset] at hmem
    rw [mem_uncutNeighbors_iff]
    exact ⟨hmem.1, ((isCutEdge_eq_false_iff x a₁ b₁).mp hmem.2).symm⟩
  have hb₂_uncut : b₂ ∈ uncutNeighbors G x a₁ := by
    have hmem : s(a₁, b₂) ∈ uncutEdges G x := by
      rw [hEq]
      exact Finset.mem_image.mpr ⟨(a₁, b₂), Finset.mem_product.mpr ⟨by simp, by simp⟩, rfl⟩
    rw [mem_uncutEdges_iff, mem_edgeFinset] at hmem
    rw [mem_uncutNeighbors_iff]
    exact ⟨hmem.1, ((isCutEdge_eq_false_iff x a₁ b₂).mp hmem.2).symm⟩
  set x' := Function.update x a₁ (!x a₁)
  intro v hv
  rw [mem_flippableVerts_iff, hreg v] at hv
  have hv_deg : uncutDeg G x' v = 2 := by omega
  by_contra hv_not
  simp only [mem_insert, mem_singleton, not_or] at hv_not
  have hv_a₁ : v ≠ a₁ := hv_not.1
  have hv_a₂ : v ≠ a₂ := hv_not.2
  have hun_sub : uncutNeighbors G x' v ⊆ {a₁, a₂} := by
    intro w hw
    rw [mem_uncutNeighbors_iff] at hw
    by_cases hwa : w = a₁
    · exact mem_insert.mpr (Or.inl hwa)
    · have hxw : x' w = x w := Function.update_of_ne hwa _ _
      have hxv : x' v = x v := Function.update_of_ne hv_a₁ _ _
      have he_old : s(v, w) ∈ uncutEdges G x := by
        rw [mem_uncutEdges_iff, mem_edgeFinset]
        exact ⟨hw.1, (isCutEdge_eq_false_iff x v w).mpr (by rw [← hxv, ← hxw, hw.2])⟩
      obtain ⟨a, ha, b, hb, hab⟩ := halle _ he_old
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> contradiction
      · exact ha
  have hnot_both : ¬ (a₁ ∈ uncutNeighbors G x' v ∧ a₂ ∈ uncutNeighbors G x' v) := by
    rintro ⟨h1, h2⟩
    rw [mem_uncutNeighbors_iff] at h1 h2
    have hx_ne : x a₁ ≠ x v := by
      have h1' := h1.2
      simp only [x', Function.update_self, Function.update_of_ne hv_a₁] at h1'
      intro heq; rw [heq] at h1'; exact Bool.not_ne_self _ h1'
    have he2 : s(v, a₂) ∈ uncutEdges G x := by
      rw [mem_uncutEdges_iff, mem_edgeFinset]
      have h2' := h2.2
      simp only [x', Function.update_of_ne hv_a₁, Function.update_of_ne ha_ne.symm] at h2'
      exact ⟨h2.1, (isCutEdge_eq_false_iff x v a₂).mpr h2'.symm⟩
    obtain ⟨a, ha, b, hb, hab⟩ := halle _ he2
    have hv_b : v = b₁ ∨ v = b₂ := by
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> contradiction
      · simpa only [mem_insert, mem_singleton] using hb
    rcases hv_b with rfl | rfl
    · exact hx_ne ((mem_uncutNeighbors_iff G x a₁ v).mp hb₁_uncut).2.symm
    · exact hx_ne ((mem_uncutNeighbors_iff G x a₁ v).mp hb₂_uncut).2.symm
  have hcard_le1 : (uncutNeighbors G x' v).card ≤ 1 := by
    by_cases h1 : a₁ ∈ uncutNeighbors G x' v
    · have h2 : a₂ ∉ uncutNeighbors G x' v := fun h2 ↦ hnot_both ⟨h1, h2⟩
      have hsub1 : uncutNeighbors G x' v ⊆ {a₁} := by
        intro w hw
        have := hun_sub hw
        simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · rfl
        · exact (h2 hw).elim
      exact (Finset.card_le_card hsub1).trans (by simp)
    · have hsub2 : uncutNeighbors G x' v ⊆ {a₂} := by
        intro w hw
        have := hun_sub hw
        simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · exact (h1 hw).elim
        · rfl
      exact (Finset.card_le_card hsub2).trans (by simp)
  rw [uncutDeg_eq] at hv_deg
  omega

/-- **Appendix B.2 structural degree-separation theorem for `d = 4`**: in ANY finite `4`-regular
bipartite graph `G` with pinned vertex `v₀`, every neighbor in `G_loc` of a degree-`4` vertex has
degree at most `2`. -/
theorem degree_le_two_of_adj_degree_four_regular_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hbip : G.IsBipartite) (v₀ : V)
    [Fintype (locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G))]
    [DecidableRel (maxCutLocGraph G v₀).Adj]
    {y z : locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)}
    (hadj : (maxCutLocGraph G v₀).Adj y z)
    (hdeg : (maxCutLocGraph G v₀).degree y = 4) :
    (maxCutLocGraph G v₀).degree z ≤ 2 := by
  classical
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hy_uncut : uncutCard G (extendFixed v₀ y.1) = firstExcitedGap G :=
    (mem_maxCutLocSet_iff G v₀ y.1).mp y.2
  have hstr := flippableVerts_structure_regular_bipartite (by omega) hreg hst hy_uncut
  have hle_flip := degree_maxCutLocGraph_le_card_flippable G v₀ y
  have hcard4 : (flippableVerts G (extendFixed v₀ y.1)).card = 4 := by omega
  obtain ⟨_, a₁, a₂, b₁, b₂, ha_ne, hb_ne, _, _, _, _, hF_eq, halle⟩ := hstr.2 hcard4
  have hgap4 : firstExcitedGap G = 4 := by
    have ha₁_flip : a₁ ∈ flippableVerts G (extendFixed v₀ y.1) := by rw [hF_eq]; simp
    exact (claim2_of_exists_flippable (by omega) hreg hbip hy_uncut ha₁_flip).2
  have hy_uncut4 : uncutCard G (extendFixed v₀ y.1) = 4 := by rw [hy_uncut, hgap4]
  rw [maxCutLocGraph_adj, indexedHypercubeGraph_adj_iff_exists_update_not] at hadj
  obtain ⟨w, hw⟩ := hadj
  have hz_ext : extendFixed v₀ z.1 =
      Function.update (extendFixed v₀ y.1) w.1 (!(extendFixed v₀ y.1 w.1)) := by
    rw [hw]; exact extendFixed_update_not v₀ y.1 w
  have hw_flip : w.1 ∈ flippableVerts G (extendFixed v₀ y.1) := by
    rw [mem_flippableVerts_iff, ← uncutCard_update_not_eq_iff, ← hz_ext,
      (mem_maxCutLocSet_iff G v₀ z.1).mp z.2, hy_uncut]
  rw [hF_eq] at hw_flip
  simp only [mem_insert, mem_singleton] at hw_flip
  have hsub2 : (flippableVerts G (extendFixed v₀ z.1)).card ≤ 2 := by
    rw [hz_ext]
    rcases hw_flip with h | h | h | h
    · rw [h]
      exact (Finset.card_le_card (flippableVerts_subset_after_flip_K22 hreg hy_uncut4
        ha_ne hb_ne halle)).trans Finset.card_le_two
    · rw [h]
      have halle' : ∀ e ∈ uncutEdges G (extendFixed v₀ y.1),
          ∃ a ∈ ({a₂, a₁} : Finset V), ∃ b ∈ ({b₁, b₂} : Finset V), e = s(a, b) := by
        intro e he
        obtain ⟨a, ha, b, hb, rfl⟩ := halle e he
        exact ⟨a, by simpa [Finset.pair_comm] using ha, b, hb, rfl⟩
      exact (Finset.card_le_card (flippableVerts_subset_after_flip_K22 hreg hy_uncut4
        ha_ne.symm hb_ne halle')).trans Finset.card_le_two
    · rw [h]
      have halle' : ∀ e ∈ uncutEdges G (extendFixed v₀ y.1),
          ∃ b ∈ ({b₁, b₂} : Finset V), ∃ a ∈ ({a₁, a₂} : Finset V), e = s(b, a) := by
        intro e he
        obtain ⟨a, ha, b, hb, rfl⟩ := halle e he
        exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
      exact (Finset.card_le_card (flippableVerts_subset_after_flip_K22 hreg hy_uncut4
        hb_ne ha_ne halle')).trans Finset.card_le_two
    · rw [h]
      have halle' : ∀ e ∈ uncutEdges G (extendFixed v₀ y.1),
          ∃ b ∈ ({b₂, b₁} : Finset V), ∃ a ∈ ({a₁, a₂} : Finset V), e = s(b, a) := by
        intro e he
        obtain ⟨a, ha, b, hb, rfl⟩ := halle e he
        exact ⟨b, by simpa [Finset.pair_comm] using hb, a, ha, Sym2.eq_swap⟩
      exact (Finset.card_le_card (flippableVerts_subset_after_flip_K22 hreg hy_uncut4
        hb_ne.symm ha_ne halle')).trans Finset.card_le_two
  exact (degree_maxCutLocGraph_le_card_flippable G v₀ z).trans hsub2

/-- **Appendix B.2 general `d = 4` theorem**: for EVERY finite connected `4`-regular bipartite graph
`G` with pinned vertex `v₀` and unique ground state `y_gs`:
1. `λ₀(G_loc) ≤ 3`.
2. `λ₀(G_loc) < n · α_T` and even `λ₀(G_loc) < (n - 1) · α_T` (NO-AC regime on both `n` and
   `n - 1` qubits). -/
theorem case_regular_four_no_ac {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) (hbip : G.IsBipartite)
    (v₀ : V) {y_gs : FixedConfig v₀} (hgs : uncutCard G (extendFixed v₀ y_gs) = 0) :
    lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) ≤ 3 ∧
    lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) <
      (Fintype.card V : ℝ) *
        alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) ∧
    lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) <
      ((Fintype.card V - 1 : ℕ) : ℝ) *
        alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) := by
  classical
  have hmax_le4 : locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) ≤ 4 :=
    (lemma_noac_maxDegree_lt_four (by omega) hconn hreg hbip v₀ hgs).1
  have hdeg_le4 : ∀ u : locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G),
      (maxCutLocGraph G v₀).degree u ≤ 4 := by
    intro u
    rw [locMaxDegree_eq_maxDegree] at hmax_le4
    exact ((maxCutLocGraph G v₀).degree_le_maxDegree u).trans hmax_le4
  have hlam_le3 : lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) ≤ 3 := by
    rw [lambdaLoc_eq_adjSpectralRadius]
    apply adjSpectralRadius_le_of_sum_degree_neighborFinset_le (maxCutLocGraph G v₀) (by norm_num)
    intro u
    have hdu := hdeg_le4 u
    have hsum_nat :
        ∑ v ∈ (maxCutLocGraph G v₀).neighborFinset u, (maxCutLocGraph G v₀).degree v ≤ 9 := by
      by_cases h4 : (maxCutLocGraph G v₀).degree u = 4
      · calc
          ∑ v ∈ (maxCutLocGraph G v₀).neighborFinset u, (maxCutLocGraph G v₀).degree v
              ≤ ∑ _v ∈ (maxCutLocGraph G v₀).neighborFinset u, 2 :=
            Finset.sum_le_sum fun v hv ↦
              degree_le_two_of_adj_degree_four_regular_four hreg hbip v₀
                ((mem_neighborFinset _ _ _).mp hv) h4
          _ = (maxCutLocGraph G v₀).degree u * 2 := by
            rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
          _ ≤ 9 := by omega
      · by_cases h3 : (maxCutLocGraph G v₀).degree u = 3
        · calc
            ∑ v ∈ (maxCutLocGraph G v₀).neighborFinset u, (maxCutLocGraph G v₀).degree v
                ≤ ∑ _v ∈ (maxCutLocGraph G v₀).neighborFinset u, 3 :=
              Finset.sum_le_sum fun v hv ↦ by
                have hv4 := hdeg_le4 v
                by_contra hgt
                have hv_eq4 : (maxCutLocGraph G v₀).degree v = 4 := by omega
                have hu_le2 := degree_le_two_of_adj_degree_four_regular_four hreg hbip v₀
                  ((mem_neighborFinset _ _ _).mp hv).symm hv_eq4
                omega
            _ = (maxCutLocGraph G v₀).degree u * 3 := by
              rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
            _ ≤ 9 := by omega
        · calc
            ∑ v ∈ (maxCutLocGraph G v₀).neighborFinset u, (maxCutLocGraph G v₀).degree v
                ≤ ∑ _v ∈ (maxCutLocGraph G v₀).neighborFinset u, 4 :=
              Finset.sum_le_sum fun v _ ↦ hdeg_le4 v
            _ = (maxCutLocGraph G v₀).degree u * 4 := by
              rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
            _ ≤ 9 := by omega
    rw [show (3 : ℝ) ^ 2 = ((9 : ℕ) : ℝ) by norm_num, ← Nat.cast_sum]
    exact_mod_cast hsum_nat
  have ⟨hl_pos, _, hnaT⟩ := claim1_regular_bipartite_n_mul_alphaT (by omega) hconn hreg hbip v₀ hgs
  have hn_ge8 : 8 ≤ Fintype.card V :=
    (even_card_and_two_mul_le_of_regular_bipartite (by omega) hreg hbip).2 hconn.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := by omega
    positivity
  have halpha_pos : 0 < alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) := by
    have h4l : (0 : ℝ) < 4 * (firstExcitedGap G : ℝ) / (4 : ℝ) := by positivity
    nlinarith [hnaT]
  by_cases hzero : locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) = 0
  · have hlam0 : lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) = 0 := by
      have hnn := lambdaLoc_nonneg (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)
      have hle_max : lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) ≤
          (locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) : ℝ) := by
        rw [lambdaLoc_eq_adjSpectralRadius, locMaxDegree_eq_maxDegree]
        exact adjSpectralRadius_le_maxDegree _
      rw [hzero, Nat.cast_zero] at hle_max
      linarith
    refine ⟨hlam_le3, ?_, ?_⟩
    · rw [hlam0, hnaT]; positivity
    · rw [hlam0]
      have hn1_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
        have : 1 ≤ Fintype.card V - 1 := by omega
        positivity
      exact mul_pos hn1_pos halpha_pos
  · have hpos_deg : 0 < locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) :=
      Nat.pos_of_ne_zero hzero
    have ⟨_, _, h4⟩ :=
      claim2_regular_bipartite_gap_eq_degree (by omega) hconn hreg hbip v₀ hgs hpos_deg
    have halpha_eq : alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) =
        4 / (Fintype.card V : ℝ) := by
      rw [eq_div_iff hn_pos.ne', mul_comm]; exact h4
    have hsub_cast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hn8_R : (8 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_ge8
    have hgt3 : (3 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) *
        alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) := by
      rw [hsub_cast, halpha_eq, mul_div_assoc', lt_div_iff₀ hn_pos]
      linarith
    exact ⟨hlam_le3, by rw [h4]; linarith, by linarith⟩

/-- **Appendix B.2 explicit `C_4`-chain graph** (`3k + 4` vertices, `4(k + 1)` edges): a chain of
`k + 1` four-cycles glued vertex-to-vertex at `k` cut-vertices of degree `4` (Fig. 13, L538–L542).
Left vertices `Sum.inl j` (`Fin (k + 2)`) are the spine vertices (`0` and `k + 1` of degree `2`;
`1, ..., k` of degree `4`); right vertices `Sum.inr (i, b)` (`Fin (k + 1) × Bool`) are the
`2(k + 1)` degree-`2` side vertices. -/
def c4ChainGraph (k : ℕ) : SimpleGraph (Fin (k + 2) ⊕ (Fin (k + 1) × Bool)) where
  Adj u v :=
    match u, v with
    | Sum.inl j, Sum.inr (i, _) => j.1 = i.1 ∨ j.1 = i.1 + 1
    | Sum.inr (i, _), Sum.inl j => j.1 = i.1 ∨ j.1 = i.1 + 1
    | _, _ => False
  symm := ⟨by rintro (j₁ | ⟨i₁, b₁⟩) (j₂ | ⟨i₂, b₂⟩) h <;> exact h⟩
  loopless := ⟨by rintro (j | ⟨i, b⟩) h <;> exact h⟩

/-- Semantic adjacency characterization of `c4ChainGraph k`. -/
theorem c4ChainGraph_adj {k : ℕ} {u v : Fin (k + 2) ⊕ (Fin (k + 1) × Bool)} :
    (c4ChainGraph k).Adj u v ↔
      match u, v with
      | Sum.inl j, Sum.inr (i, _) => j.1 = i.1 ∨ j.1 = i.1 + 1
      | Sum.inr (i, _), Sum.inl j => j.1 = i.1 ∨ j.1 = i.1 + 1
      | _, _ => False := by rfl

instance instDecidableRelC4ChainGraph (k : ℕ) : DecidableRel (c4ChainGraph k).Adj :=
  fun u v ↦ by
    rw [c4ChainGraph_adj]
    cases u <;> cases v <;> dsimp <;> infer_instance

/-- **Appendix B.2 (`\label{app:case}`, L538–L542) statistics for `c4ChainGraph k`**:
1. `|V| = 3k + 4`.
2. `|E| = 4(k + 1)` and average degree `8(k + 1) / (3k + 4) = 2 + 2k / (3k + 4)`.
3. For `1 ≤ k`, `maxDegree = 4`.
4. `adjSpectralRadius ≤ √8 < 4` (strictly below the NO-AC threshold `4`). -/
theorem appendixB2_c4ChainGraph_stats (k : ℕ) :
    Fintype.card (Fin (k + 2) ⊕ (Fin (k + 1) × Bool)) = 3 * k + 4 ∧
    (c4ChainGraph k).edgeFinset.card = 4 * (k + 1) ∧
    (2 * ((c4ChainGraph k).edgeFinset.card : ℝ)) /
        (Fintype.card (Fin (k + 2) ⊕ (Fin (k + 1) × Bool)) : ℝ) =
      2 + 2 * (k : ℝ) / (3 * (k : ℝ) + 4) ∧
    (1 ≤ k → (c4ChainGraph k).maxDegree = 4) ∧
    (c4ChainGraph k).adjSpectralRadius ≤ Real.sqrt 8 ∧
    (c4ChainGraph k).adjSpectralRadius < 4 := by
  have hcard : Fintype.card (Fin (k + 2) ⊕ (Fin (k + 1) × Bool)) = 3 * k + 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hdeg_inr : ∀ p : Fin (k + 1) × Bool, (c4ChainGraph k).degree (Sum.inr p) = 2 := by
    rintro ⟨i, b⟩
    rw [← card_neighborFinset_eq_degree]
    have hnb : (c4ChainGraph k).neighborFinset (Sum.inr (i, b)) =
        {Sum.inl ⟨i.1, by omega⟩, Sum.inl ⟨i.1 + 1, by omega⟩} := by
      ext u
      cases u with
      | inl j =>
        simp only [mem_neighborFinset, c4ChainGraph_adj, mem_insert, mem_singleton,
          Sum.inl.injEq, Fin.ext_iff]
      | inr q =>
        simp [mem_neighborFinset, c4ChainGraph_adj]
    rw [hnb, Finset.card_pair]
    intro h
    have := congrArg Fin.val (Sum.inl.inj h)
    dsimp at this; omega
  have hdeg_inl : ∀ j : Fin (k + 2),
      (c4ChainGraph k).degree (Sum.inl j) =
        if j.1 = 0 ∨ j.1 = k + 1 then 2 else 4 := by
    intro j
    rw [← card_neighborFinset_eq_degree]
    have hcard_bij : ((c4ChainGraph k).neighborFinset (Sum.inl j)).card =
        (Finset.univ.filter fun p : Fin (k + 1) × Bool ↦ j.1 = p.1.1 ∨ j.1 = p.1.1 + 1).card := by
      refine Finset.card_bij
        (fun u _ ↦ match u with | Sum.inr p => p | Sum.inl _ => (⟨0, by omega⟩, false)) ?_ ?_ ?_
      · intro u hu
        cases u with
        | inl _ => simp [mem_neighborFinset, c4ChainGraph_adj] at hu
        | inr p =>
          rw [mem_neighborFinset, c4ChainGraph_adj] at hu
          exact mem_filter.mpr ⟨mem_univ _, hu⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        cases u₁ with
        | inl _ => simp [mem_neighborFinset, c4ChainGraph_adj] at hu₁
        | inr p₁ =>
          cases u₂ with
          | inl _ => simp [mem_neighborFinset, c4ChainGraph_adj] at hu₂
          | inr p₂ => exact congrArg Sum.inr heq
      · intro p hp
        refine ⟨Sum.inr p, (mem_neighborFinset _ _ _).mpr (mem_filter.mp hp).2, rfl⟩
    rw [hcard_bij]
    have hprod : (Finset.univ.filter fun p : Fin (k + 1) × Bool ↦ j.1 = p.1.1 ∨ j.1 = p.1.1 + 1) =
        (Finset.univ.filter fun i : Fin (k + 1) ↦ j.1 = i.1 ∨ j.1 = i.1 + 1) ×ˢ Finset.univ := by
      ext ⟨i, b⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    split_ifs with hbd
    · rcases hbd with hj0 | hjk
      · have hs : (Finset.univ.filter fun i : Fin (k + 1) ↦ j.1 = i.1 ∨ j.1 = i.1 + 1) =
            {⟨0, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hs, Finset.card_singleton]
      · have hs : (Finset.univ.filter fun i : Fin (k + 1) ↦ j.1 = i.1 ∨ j.1 = i.1 + 1) =
            {⟨k, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hs, Finset.card_singleton]
    · push Not at hbd
      have hs : (Finset.univ.filter fun i : Fin (k + 1) ↦ j.1 = i.1 ∨ j.1 = i.1 + 1) =
          {⟨j.1, by omega⟩, ⟨j.1 - 1, by omega⟩} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
        omega
      rw [hs, Finset.card_pair]
      intro h
      have := congrArg Fin.val h; dsimp at this; omega
  have hsum_deg : ∑ u : Fin (k + 2) ⊕ (Fin (k + 1) × Bool), (c4ChainGraph k).degree u =
      8 * (k + 1) := by
    rw [Fintype.sum_sum_type]
    have hR : ∑ p : Fin (k + 1) × Bool, (c4ChainGraph k).degree (Sum.inr p) = 4 * (k + 1) := by
      simp only [hdeg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul]
      omega
    have hL : ∑ j : Fin (k + 2), (c4ChainGraph k).degree (Sum.inl j) = 4 * (k + 1) := by
      simp_rw [hdeg_inl]
      have hbd_card :
          (Finset.univ.filter fun j : Fin (k + 2) ↦ j.1 = 0 ∨ j.1 = k + 1).card = 2 := by
        have hs : (Finset.univ.filter fun j : Fin (k + 2) ↦ j.1 = 0 ∨ j.1 = k + 1) =
            {⟨0, by omega⟩, ⟨k + 1, by omega⟩} := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
        rw [hs, Finset.card_pair]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hsplit : ∑ j : Fin (k + 2), (if j.1 = 0 ∨ j.1 = k + 1 then 2 else 4) =
          (Finset.univ.filter fun j : Fin (k + 2) ↦ j.1 = 0 ∨ j.1 = k + 1).card * 2 +
          (Finset.univ.filter fun j : Fin (k + 2) ↦ ¬ (j.1 = 0 ∨ j.1 = k + 1)).card * 4 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (k + 2) ↦ j.1 = 0 ∨ j.1 = k + 1)]
        congr 1
        · rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun j hj ↦ by
              simp only [(mem_filter.mp hj).2, ↓reduceIte],
            Finset.sum_const, smul_eq_mul]
        · rw [Finset.sum_congr rfl (g := fun _ ↦ 4) fun j hj ↦ by
              simp only [(mem_filter.mp hj).2, ↓reduceIte],
            Finset.sum_const, smul_eq_mul]
      have htot := card_filter_add_not_local
        (Finset.univ : Finset (Fin (k + 2)))
        (fun j : Fin (k + 2) ↦ j.1 = 0 ∨ j.1 = k + 1)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      omega
    omega
  have hE : (c4ChainGraph k).edgeFinset.card = 4 * (k + 1) := by
    have hhs := (c4ChainGraph k).sum_degrees_eq_twice_card_edges
    omega
  have havg : (2 * ((c4ChainGraph k).edgeFinset.card : ℝ)) /
      (Fintype.card (Fin (k + 2) ⊕ (Fin (k + 1) × Bool)) : ℝ) =
      2 + 2 * (k : ℝ) / (3 * (k : ℝ) + 4) := by
    rw [hE, hcard]
    push_cast
    have hden : 3 * (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hmax_le4 : ∀ u, (c4ChainGraph k).degree u ≤ 4 := by
    rintro (j | p)
    · rw [hdeg_inl]; split_ifs <;> omega
    · rw [hdeg_inr]; omega
  have hmax : 1 ≤ k → (c4ChainGraph k).maxDegree = 4 := by
    intro hk
    apply le_antisymm (maxDegree_le_of_forall_degree_le _ _ hmax_le4)
    let j1 : Fin (k + 2) := Fin.mk 1 (by omega)
    have h1 : (c4ChainGraph k).degree (Sum.inl j1) = 4 := by
      rw [hdeg_inl]
      have hj1 : j1.1 = 1 := rfl
      have hnot : ¬ (j1.1 = 0 ∨ j1.1 = k + 1) := by rw [hj1]; omega
      simp only [hnot, ↓reduceIte]
    rw [← h1]
    exact (c4ChainGraph k).degree_le_maxDegree _
  have hrho_le : (c4ChainGraph k).adjSpectralRadius ≤ Real.sqrt 8 := by
    apply adjSpectralRadius_le_of_sum_degree_neighborFinset_le (c4ChainGraph k) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    intro u
    have hnat : ∑ v ∈ (c4ChainGraph k).neighborFinset u, (c4ChainGraph k).degree v ≤ 8 := by
      cases u with
      | inl j =>
        calc
          ∑ v ∈ (c4ChainGraph k).neighborFinset (Sum.inl j), (c4ChainGraph k).degree v
              ≤ ∑ _v ∈ (c4ChainGraph k).neighborFinset (Sum.inl j), 2 :=
            Finset.sum_le_sum fun v hv ↦ by
              cases v with
              | inl _ => simp [mem_neighborFinset, c4ChainGraph_adj] at hv
              | inr p => rw [hdeg_inr p]
          _ = (c4ChainGraph k).degree (Sum.inl j) * 2 := by
            rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
          _ ≤ 8 := by have := hmax_le4 (Sum.inl j); omega
      | inr p =>
        calc
          ∑ v ∈ (c4ChainGraph k).neighborFinset (Sum.inr p), (c4ChainGraph k).degree v
              ≤ ∑ _v ∈ (c4ChainGraph k).neighborFinset (Sum.inr p), 4 :=
            Finset.sum_le_sum fun v _ ↦ hmax_le4 v
          _ = (c4ChainGraph k).degree (Sum.inr p) * 4 := by
            rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
          _ ≤ 8 := by rw [hdeg_inr p]
    have hcast : ((∑ v ∈ (c4ChainGraph k).neighborFinset u,
        (c4ChainGraph k).degree v : ℕ) : ℝ) ≤ (8 : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sum] using hcast
  have hsqrt8_lt4 : Real.sqrt 8 < 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hcard, hE, havg, hmax, hrho_le, lt_of_le_of_lt hrho_le hsqrt8_lt4⟩

end CaseRegularFour

/-! ### Theorem 4.1: No Anti-Crossing for Regular Bipartite MaxCut -/

section Theorem4

/-- **Theorem 4.1**: For EVERY finite connected `d`-regular bipartite graph `G`
(`d ≥ 1`) with pinned vertex `v₀` and unique symmetry-broken ground state `y_gs`:
1. `λ₀(G_loc) < n · α_T` (where `n = |V|`), so the anti-crossing condition `λ₀(G_loc) > n · α_T`
   of Theorem 3.1 is **never** satisfied.
2. Whenever `d ≠ 2`, the strictly tighter `(n - 1)`-qubit inequality `λ₀(G_loc) < (n - 1) · α_T`
   also holds (accounting for the single pinned qubit `v₀`).
3. Consequently, whenever `d ≠ 2` and `IsUniqueGroundAndFirstExcited` holds on `FixedConfig v₀`,
   Theorem 3.1 yields the full NO-AC crossing conclusion `s_lg < s_dg` and
   `∀ s ∈ [0, s_dg], E_deloc(s) < E_loc(s)`. -/
theorem theorem4_regular_bipartite_no_ac {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) (v₀ : V) {y_gs : FixedConfig v₀}
    (hgs : uncutCard G (extendFixed v₀ y_gs) = 0) :
    let E := maxCutFixedEnergy G v₀
    let E_fs := maxCutFirstExcitedEnergy G
    lambdaLoc E E_fs < (Fintype.card V : ℝ) * alphaT E y_gs E_fs ∧
    (d ≠ 2 → lambdaLoc E E_fs < ((Fintype.card V - 1 : ℕ) : ℝ) * alphaT E y_gs E_fs) ∧
    (d ≠ 2 → IsUniqueGroundAndFirstExcited E y_gs E_fs →
      sLG E y_gs E_fs < sDG E y_gs ∧
      ∀ s ∈ Set.Icc 0 (sDG E y_gs), eDeloc E s < eLoc E E_fs s) := by
  let E := maxCutFixedEnergy G v₀
  let E_fs := maxCutFirstExcitedEnergy G
  have h1_and_2 : lambdaLoc E E_fs < (Fintype.card V : ℝ) * alphaT E y_gs E_fs ∧
      (d ≠ 2 → lambdaLoc E E_fs < ((Fintype.card V - 1 : ℕ) : ℝ) * alphaT E y_gs E_fs) := by
    by_cases hd2 : d = 2
    · subst hd2
      exact ⟨(case_regular_two_no_ac hconn hreg hbip v₀ hgs).1, fun h ↦ (h rfl).elim⟩
    · by_cases hd4 : d = 4
      · subst hd4
        have h4 := case_regular_four_no_ac hconn hreg hbip v₀ hgs
        exact ⟨h4.2.1, fun _ ↦ h4.2.2⟩
      · have hlem := (lemma_noac_maxDegree_lt_four hd hconn hreg hbip v₀ hgs).2 hd2 hd4
        have hlam_le_max : lambdaLoc E E_fs ≤ (locMaxDegree E E_fs : ℝ) := by
          classical
          rw [lambdaLoc_eq_adjSpectralRadius, locMaxDegree_eq_maxDegree]
          exact adjSpectralRadius_le_maxDegree _
        exact ⟨lt_of_le_of_lt hlam_le_max hlem.2.1,
          fun _ ↦ lt_of_le_of_lt hlam_le_max hlem.2.2⟩
  refine ⟨h1_and_2.1, h1_and_2.2, fun hd2 hspec ↦ ?_⟩
  have hcard_sub : Fintype.card {v : V // v ≠ v₀} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hlt : lambdaLoc E E_fs < (Fintype.card {v : V // v ≠ v₀} : ℝ) * alphaT E y_gs E_fs := by
    rw [hcard_sub]
    exact h1_and_2.2 hd2
  have hmain := theorem_main_crossing hspec
  exact ⟨hmain.2.1.mp hlt, hmain.2.2.2.1 hlt⟩

end Theorem4

end Papers.arxiv_2304_12872
