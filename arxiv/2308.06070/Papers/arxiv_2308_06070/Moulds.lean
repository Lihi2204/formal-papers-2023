module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "The next case of Andrásfai's conjecture", arXiv:2308.06070,
   https://arxiv.org/abs/2308.06070, DOI: https://doi.org/10.1016/j.jctb.2024.12.010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06070.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Moulds and Imprints of Andrásfai Graphs

Edge-counting bounds from moulds and upgrading imprints to moulds via iterated generalised Zykov
symmetrisation for Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *The next case of
Andrásfai's conjecture* (`arXiv:2308.06070`), using standard Lean axioms:
- `ramseyTuranNumber_le_andrasfaiQuad_four_of_mould`: any extremal graph in the range
  `4 n < 11 s` and `8 s < 3 n` containing an `andrasfaiGraph 3`-mould satisfies
  `ramseyTuranNumber 3 n s ≤ andrasfaiQuad 4 n s`;
- `exists_mould_of_imprint`: for `n / 3 < s ≤ n / 2` and `1 ≤ k`, an imprint of
  `andrasfaiGraph k` in an extremal graph can be upgraded to a mould in some extremal graph on
  the same vertex set;
- `ramseyTuranNumber_le_andrasfaiQuad_four_of_imprint`: consequence for imprints of
  `andrasfaiGraph 3`.
-/

public section

namespace Papers.arxiv_2308_06070

open Finset SimpleGraph PaperLib

/-! ### Edge Counting from a `Γ₃`-Mould -/

/-- Double counting of edges between two finite vertex sets `A` and `B`. -/
private theorem sum_card_neighborFinset_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∀ a : V, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro a
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext b
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ b : V, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj b a then 1 else 0 := by
    intro b
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext a
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp [G.adj_comm]

/-- For a bipartition `(W, Wᶜ)`, the degree of every vertex splits as the sum of its neighbours
in `W` and in `Wᶜ`. -/
private theorem card_neighborFinset_inter_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    (G.neighborFinset v ∩ W).card + (G.neighborFinset v ∩ Wᶜ).card = G.degree v := by
  have hdisj : Disjoint (G.neighborFinset v ∩ W) (G.neighborFinset v ∩ Wᶜ) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu2).2) (Finset.mem_inter.mp hu1).2
  have hunion : (G.neighborFinset v ∩ W) ∪ (G.neighborFinset v ∩ Wᶜ) = G.neighborFinset v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]

/-- In a triangle-free graph, the neighbourhood of any vertex inside a finite vertex subset `U`
is an independent set. -/
private theorem isIndepSet_neighborFinset_inter_of_cliqueFree_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (U : Finset V) (v : V) :
    G.IsIndepSet ((G.neighborFinset v ∩ U : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
  have htri : G.IsNClique 3 ({v, x, y} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hx.1
      · exact hy.1
      · exact hx.1.symm
      · exact absurd rfl hab
      · exact hadj
      · exact hy.1.symm
      · exact hadj.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxy]
      · simp [hx.1.ne, hy.1.ne]
  exact hcf {v, x, y} htri

/-- Strengthening of Mantel's theorem in degree-sum form: in a triangle-free graph, the sum of
internal degrees on `U` is at most `2 * Δ * (U.card - Δ)`, where `Δ` is the maximum internal
degree on `U`. -/
private theorem sum_card_neighborFinset_inter_le_two_mul_max_mul_sub {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (U : Finset V) :
    let Δ : ℕ := U.sup fun u ↦ (G.neighborFinset u ∩ U).card
    ∑ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 2 * (Δ * (U.card - Δ)) := by
  intro Δ
  by_cases hU : U.Nonempty
  · obtain ⟨v, hvU, hvmax⟩ := Finset.exists_mem_eq_sup U hU (fun u ↦ (G.neighborFinset u ∩ U).card)
    let A : Finset V := G.neighborFinset v ∩ U
    let B : Finset V := U \ A
    have hAU : A ⊆ U := Finset.inter_subset_right
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hunion : A ∪ B = U := Finset.union_sdiff_of_subset hAU
    have hA_card : A.card = Δ := hvmax.symm
    have hB_card : B.card = U.card - Δ := by
      rw [Finset.card_sdiff_of_subset hAU, hA_card]
    have hA_ind : G.IsIndepSet (A : Set V) :=
      isIndepSet_neighborFinset_inter_of_cliqueFree_three hcf U v
    have hsplit : ∑ u ∈ U, (G.neighborFinset u ∩ U).card =
        ∑ u ∈ A, (G.neighborFinset u ∩ U).card + ∑ u ∈ B, (G.neighborFinset u ∩ U).card := by
      rw [← hunion, Finset.sum_union hdisj]
    have hA_eq : ∑ u ∈ A, (G.neighborFinset u ∩ U).card =
        ∑ u ∈ A, (G.neighborFinset u ∩ B).card := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      congr 1
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, B, Finset.mem_sdiff]
      constructor
      · rintro ⟨huw, hwU⟩
        refine ⟨huw, hwU, fun hwA ↦ ?_⟩
        exact hA_ind hu hwA huw.ne huw
      · rintro ⟨huw, hwU, -⟩
        exact ⟨huw, hwU⟩
    have hA_le_B : ∑ u ∈ A, (G.neighborFinset u ∩ U).card ≤
        ∑ u ∈ B, (G.neighborFinset u ∩ U).card := by
      rw [hA_eq, sum_card_neighborFinset_inter_comm]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      exact Finset.card_le_card (Finset.inter_subset_inter_left hAU)
    have hB_le : ∑ u ∈ B, (G.neighborFinset u ∩ U).card ≤ B.card * Δ := by
      calc ∑ u ∈ B, (G.neighborFinset u ∩ U).card
          ≤ ∑ _u ∈ B, Δ :=
            Finset.sum_le_sum fun u hu ↦
              Finset.le_sup (f := fun x ↦ (G.neighborFinset x ∩ U).card) (Finset.sdiff_subset hu)
        _ = B.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    rw [hB_card] at hB_le
    have hle : ∑ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 2 * ((U.card - Δ) * Δ) := by omega
    simpa [Nat.mul_comm] using hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    subst hU
    simp

/-- If `4 * |V| < 11 * s`, `8 * s < 3 * |V|`, and an extremal triangle-free graph `G` with
independence number at most `s` admits an `andrasfaiGraph 3`-mould, then the Ramsey–Turán number
`ramseyTuranNumber 3 |V| s` is at most `andrasfaiQuad 4 |V| s`. -/
theorem ramseyTuranNumber_le_andrasfaiQuad_four_of_mould {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hlo : 4 * Fintype.card V < 11 * s) (hhi : 8 * s < 3 * Fintype.card V)
    (hG : G.IsRamseyTuranExtremal 3 s) (M : Mould G s (SimpleGraph.andrasfaiGraph 3)) :
    (SimpleGraph.ramseyTuranNumber 3 (Fintype.card V) s : ℤ) ≤
      SimpleGraph.andrasfaiQuad 4 (Fintype.card V) s := by
  classical
  set n : ℕ := Fintype.card V
  set m : ℕ := 3 * s - n
  set t : ℕ := 3 * n - 8 * s
  have h3s : n < 3 * s := by omega
  have hm_pos : 0 < m := by omega
  have ht_pos : 0 < t := by omega
  have h8m3t : 8 * m + 3 * t = n := by omega
  have h3mt : 3 * m + t = s := by omega
  obtain ⟨hcf, hind, hedges⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  set W : Finset V := Finset.univ.biUnion M.ψ
  set Wbar : Finset V := Wᶜ
  have hdisj_ψ : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 8)) M.ψ := by
    intro i _ j _ hij
    exact M.disjoint_ψ hcf hind hij
  have hW_card : W.card = 8 * m := by
    rw [Finset.card_biUnion hdisj_ψ]
    have hconst : ∀ i ∈ (Finset.univ : Finset (Fin 8)), (M.ψ i).card = m :=
      fun i _ ↦ (M.ψ_isNIndepSet i).card_eq
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hWbar_card : Wbar.card = 3 * t := by
    have hsum : W.card + Wbar.card = n := Finset.card_add_card_compl W
    omega
  have hdegW_in_W : ∀ w ∈ W, (G.neighborFinset w ∩ W).card = 3 * m := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    have hnbr : G.neighborFinset w ∩ W =
        ((SimpleGraph.andrasfaiGraph 3).neighborFinset i).biUnion M.ψ := by
      ext u
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, huW⟩
        obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp huW
        refine Finset.mem_biUnion.mpr ⟨j, ?_, huj⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact (M.adj_of_mem_ψ_iff hcf hind h3s hwi huj).mp hadj
      · intro hu
        obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu
        rw [SimpleGraph.mem_neighborFinset] at hj
        exact ⟨(M.adj_of_mem_ψ_iff hcf hind h3s hwi huj).mpr hj,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, huj⟩⟩
    rw [hnbr, Finset.card_biUnion (hdisj_ψ.subset (Finset.subset_univ _))]
    have hconst : ∀ j ∈ (SimpleGraph.andrasfaiGraph 3).neighborFinset i, (M.ψ j).card = m :=
      fun j _ ↦ (M.ψ_isNIndepSet j).card_eq
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.degree_andrasfaiGraph (by omega : 1 ≤ 3) i]
  have hdegW_total : ∀ w ∈ W, G.degree w = s := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    rw [← SimpleGraph.card_neighborFinset_eq_degree, M.neighborFinset_eq_φ hcf hind hwi,
      (M.φ i).2.card_eq]
  have hdegW_in_Wbar : ∀ w ∈ W, (G.neighborFinset w ∩ Wbar).card = t := by
    intro w hw
    have hadd : (G.neighborFinset w ∩ W).card + (G.neighborFinset w ∩ Wbar).card = G.degree w :=
      card_neighborFinset_inter_add_compl G W w
    rw [hdegW_in_W w hw, hdegW_total w hw] at hadd
    omega
  have hsum_WW : ∑ w ∈ W, (G.neighborFinset w ∩ W).card = 24 * m ^ 2 := by
    rw [Finset.sum_congr rfl hdegW_in_W, Finset.sum_const, smul_eq_mul, hW_card]
    ring
  have hcut : ∑ w ∈ W, (G.neighborFinset w ∩ Wbar).card = 8 * m * t := by
    rw [Finset.sum_congr rfl hdegW_in_Wbar, Finset.sum_const, smul_eq_mul, hW_card]
  have hcut_rev : ∑ v ∈ Wbar, (G.neighborFinset v ∩ W).card = 8 * m * t := by
    rw [← sum_card_neighborFinset_inter_comm, hcut]
  have hsum_Wbar : ∑ v ∈ Wbar, (G.neighborFinset v ∩ Wbar).card ≤ 4 * t ^ 2 := by
    let Δ : ℕ := Wbar.sup fun u ↦ (G.neighborFinset u ∩ Wbar).card
    have hΔ_le_card : Δ ≤ 3 * t := by
      rw [← hWbar_card]
      exact Finset.sup_le fun v _ ↦ Finset.card_le_card Finset.inter_subset_right
    by_cases hΔ : 2 * t ≤ Δ
    · have hmantel : ∑ u ∈ Wbar, (G.neighborFinset u ∩ Wbar).card ≤ 2 * (Δ * (Wbar.card - Δ)) :=
        sum_card_neighborFinset_inter_le_two_mul_max_mul_sub hcf Wbar
      rw [hWbar_card] at hmantel
      have hquad : Δ * (3 * t - Δ) ≤ 2 * t ^ 2 := by
        zify [hΔ_le_card]
        nlinarith
      omega
    · push Not at hΔ
      let I : V → Finset (Fin 8) := fun v ↦ Finset.univ.filter fun i ↦ v ∈ (M.φ i).1
      have hdeg_in_W : ∀ v : V, (G.neighborFinset v ∩ W).card = (I v).card * m := by
        intro v
        have hnbr : G.neighborFinset v ∩ W = (I v).biUnion M.ψ := by
          ext u
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hadj, huW⟩
            obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huW
            refine Finset.mem_biUnion.mpr ⟨i, ?_, hui⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ i, ?_⟩
            rw [← M.neighborFinset_eq_φ hcf hind hui, SimpleGraph.mem_neighborFinset]
            exact hadj.symm
          · intro hu
            obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu
            rw [Finset.mem_filter] at hi
            exact ⟨M.adj_φ_ψ i v hi.2 u hui,
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hui⟩⟩
        rw [hnbr, Finset.card_biUnion (hdisj_ψ.subset (Finset.subset_univ _))]
        have hconst : ∀ i ∈ I v, (M.ψ i).card = m := fun i _ ↦ (M.ψ_isNIndepSet i).card_eq
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hI_le : ∀ v : V, (I v).card ≤ 3 := by
        intro v
        have hI_ind : (SimpleGraph.andrasfaiGraph 3).IsIndepSet ((I v : Finset (Fin 8)) : Set _) :=
          by
          intro i hi j hj _ hadj
          rw [Finset.mem_coe, Finset.mem_filter] at hi hj
          have hdisj_ij : Disjoint (M.φ i).1 (M.φ j).1 :=
            (fortress_adj.mp (M.φ.map_adj_iff.mpr hadj)).2
          exact Finset.disjoint_left.mp hdisj_ij hi.2 hj.2
        exact SimpleGraph.card_le_of_isIndepSet_andrasfaiGraph (by omega : 1 ≤ 3) hI_ind
      let heavy : Finset V := Wbar.filter fun v ↦ (I v).card = 3
      let light : Finset V := Wbar.filter fun v ↦ ¬ (I v).card = 3
      let a : ℕ := heavy.card
      have hcard_split : a + light.card = 3 * t := by
        have h1 := Finset.sum_filter_add_sum_filter_not Wbar (fun v ↦ (I v).card = 3)
          (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
        rw [hWbar_card] at h1
        exact h1
      have ha_le : a ≤ 3 * t := by omega
      have hcut_upper : ∑ v ∈ Wbar, (G.neighborFinset v ∩ W).card ≤ m * (6 * t + a) := by
        have hsplit := Finset.sum_filter_add_sum_filter_not Wbar (fun v ↦ (I v).card = 3)
          (fun v ↦ (G.neighborFinset v ∩ W).card)
        have h1 : ∑ v ∈ heavy, (G.neighborFinset v ∩ W).card = a * (3 * m) := by
          have hconst : ∀ v ∈ heavy, (G.neighborFinset v ∩ W).card = 3 * m := by
            intro v hv
            rw [hdeg_in_W v, (Finset.mem_filter.mp hv).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have h2 : ∑ v ∈ light, (G.neighborFinset v ∩ W).card ≤ light.card * (2 * m) := by
          calc ∑ v ∈ light, (G.neighborFinset v ∩ W).card
              ≤ ∑ _v ∈ light, 2 * m := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                have hne : (I v).card ≠ 3 := (Finset.mem_filter.mp hv).2
                have hle3 : (I v).card ≤ 3 := hI_le v
                rw [hdeg_in_W v]
                exact Nat.mul_le_mul_right m (by omega)
            _ = light.card * (2 * m) := by rw [Finset.sum_const, smul_eq_mul]
        have hlin : a * (3 * m) + light.card * (2 * m) = m * (6 * t + a) := by
          have hl : light.card = 3 * t - a := by omega
          rw [hl]
          zify [ha_le]
          ring
        change ∑ v ∈ heavy, (G.neighborFinset v ∩ W).card +
            ∑ v ∈ light, (G.neighborFinset v ∩ W).card = _ at hsplit
        omega
      have ha_ge : 2 * t ≤ a := by
        rw [hcut_rev] at hcut_upper
        have h8 : 8 * t ≤ 6 * t + a := by
          have hmul : m * (8 * t) ≤ m * (6 * t + a) := by
            simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcut_upper
          exact Nat.le_of_mul_le_mul_left hmul hm_pos
        omega
      have hsplit := Finset.sum_filter_add_sum_filter_not Wbar (fun v ↦ (I v).card = 3)
        (fun v ↦ (G.neighborFinset v ∩ Wbar).card)
      have h1 : ∑ v ∈ heavy, (G.neighborFinset v ∩ Wbar).card ≤ a * t := by
        calc ∑ v ∈ heavy, (G.neighborFinset v ∩ Wbar).card
            ≤ ∑ _v ∈ heavy, t := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hdeg_le : G.degree v ≤ s := (hcf.degree_le_indepNum v).trans hind
              have hadd : (G.neighborFinset v ∩ W).card + (G.neighborFinset v ∩ Wbar).card =
                  G.degree v := card_neighborFinset_inter_add_compl G W v
              have hW_v : (G.neighborFinset v ∩ W).card = 3 * m := by
                rw [hdeg_in_W v, (Finset.mem_filter.mp hv).2]
              omega
          _ = a * t := by rw [Finset.sum_const, smul_eq_mul]
      have h2 : ∑ v ∈ light, (G.neighborFinset v ∩ Wbar).card ≤ light.card * (2 * t) := by
        calc ∑ v ∈ light, (G.neighborFinset v ∩ Wbar).card
            ≤ ∑ _v ∈ light, 2 * t := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hvWbar : v ∈ Wbar := (Finset.mem_filter.mp hv).1
              have hleΔ : (G.neighborFinset v ∩ Wbar).card ≤ Δ :=
                Finset.le_sup (f := fun x ↦ (G.neighborFinset x ∩ Wbar).card) hvWbar
              omega
          _ = light.card * (2 * t) := by rw [Finset.sum_const, smul_eq_mul]
      have hbound : a * t + light.card * (2 * t) ≤ 4 * t ^ 2 := by
        have hl : light.card = 3 * t - a := by omega
        rw [hl]
        zify [ha_le]
        nlinarith
      change ∑ v ∈ heavy, (G.neighborFinset v ∩ Wbar).card +
          ∑ v ∈ light, (G.neighborFinset v ∩ Wbar).card = _ at hsplit
      omega
  have h2edges : 2 * #G.edgeFinset =
      ∑ w ∈ W, (G.neighborFinset w ∩ W).card +
      ∑ w ∈ W, (G.neighborFinset w ∩ Wbar).card +
      ∑ v ∈ Wbar, (G.neighborFinset v ∩ W).card +
      ∑ v ∈ Wbar, (G.neighborFinset v ∩ Wbar).card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hpart : ∑ v : V, G.degree v = ∑ w ∈ W, G.degree w + ∑ v ∈ Wbar, G.degree v := by
      have hunion : W ∪ Wbar = Finset.univ := Finset.union_compl W
      rw [← hunion, Finset.sum_union disjoint_compl_right]
    rw [hpart]
    have hW_split : ∑ w ∈ W, G.degree w =
        ∑ w ∈ W, (G.neighborFinset w ∩ W).card + ∑ w ∈ W, (G.neighborFinset w ∩ Wbar).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ (card_neighborFinset_inter_add_compl G W w).symm
    have hWbar_split : ∑ v ∈ Wbar, G.degree v =
        ∑ v ∈ Wbar, (G.neighborFinset v ∩ W).card +
        ∑ v ∈ Wbar, (G.neighborFinset v ∩ Wbar).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (card_neighborFinset_inter_add_compl G W v).symm
    rw [hW_split, hWbar_split]
    omega
  have htotal : #G.edgeFinset ≤ 8 * m * t + 12 * m ^ 2 + 2 * t ^ 2 := by
    omega
  rw [hedges] at htotal
  rw [andrasfaiQuad_four n s]
  have htotal_z : (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) ≤
      8 * (m : ℤ) * (t : ℤ) + 12 * (m : ℤ) ^ 2 + 2 * (t : ℤ) ^ 2 := by
    exact_mod_cast htotal
  have hm_z : (m : ℤ) = 3 * (s : ℤ) - (n : ℤ) := by
    have hmn : m + n = 3 * s := by omega
    have hmn_z : (m : ℤ) + (n : ℤ) = 3 * (s : ℤ) := by exact_mod_cast hmn
    linarith
  have ht_z : (t : ℤ) = 3 * (n : ℤ) - 8 * (s : ℤ) := by
    have htn : t + 8 * s = 3 * n := by omega
    have htn_z : (t : ℤ) + 8 * (s : ℤ) = 3 * (n : ℤ) := by exact_mod_cast htn
    linarith
  rw [hm_z, ht_z] at htotal_z
  linarith

/-! ### Upgrading Imprints to Moulds via Iterated Generalised Zykov Symmetrisation -/

/-- Modular distance arithmetic helper for shifts in `Fin (3 * k - 1)`. -/
private theorem andrasfaiGraph_adj_shift {k : ℕ} (hk : 1 ≤ k) (u : Fin (3 * k - 1))
    {d : ℕ} (hd1 : k ≤ d) (hd2 : d ≤ 2 * k - 1) :
    (SimpleGraph.andrasfaiGraph k).Adj u
      ⟨(u.val + d) % (3 * k - 1), Nat.mod_lt _ (by omega)⟩ := by
  rw [SimpleGraph.andrasfaiGraph_adj_iff_mod]
  have hu : u.val < 3 * k - 1 := u.isLt
  have hmod : ((u.val + d) % (3 * k - 1) + (3 * k - 1) - u.val) % (3 * k - 1) = d := by
    by_cases h : u.val + d < 3 * k - 1
    · rw [Nat.mod_eq_of_lt h]
      have hsub : u.val + d + (3 * k - 1) - u.val = d + (3 * k - 1) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hge : 3 * k - 1 ≤ u.val + d := by omega
      have hlt2 : u.val + d - (3 * k - 1) < 3 * k - 1 := by omega
      have hmod1 : (u.val + d) % (3 * k - 1) = u.val + d - (3 * k - 1) := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod1]
      have hsub : u.val + d - (3 * k - 1) + (3 * k - 1) - u.val = d := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hmod]
  exact ⟨hd1, hd2⟩

/-- Modular cyclic distance from `u` to a shifted vertex `⟨(v + d) % N, _⟩`. -/
private theorem mod_dist_shift {N : ℕ} {u v : Fin N} (d : ℕ) :
    ((v.val + d) % N + N - u.val) % N = ((v.val + N - u.val) % N + d) % N := by
  have hle : u.val ≤ N := u.isLt.le
  have h1 : ((v.val + d) % N + N - u.val) % N = (v.val + d + (N - u.val)) % N := by
    rw [Nat.add_sub_assoc hle, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : ((v.val + N - u.val) % N + d) % N = (v.val + (N - u.val) + d) % N := by
    rw [Nat.add_sub_assoc hle, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2]
  congr 1
  omega

/-- Distinct vertices in `Fin N` have nonzero modular cyclic distance. -/
private theorem mod_dist_ne_zero {N : ℕ} {u v : Fin N} (hne : v ≠ u) :
    (v.val + N - u.val) % N ≠ 0 := by
  intro h0
  have hu : u.val < N := u.isLt
  have hv : v.val < N := v.isLt
  apply hne
  ext
  by_cases huv : u.val ≤ v.val
  · have hsub : v.val + N - u.val = (v.val - u.val) + N := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega

/-- Every non-neighbour `j ≠ i₀` of `i₀` in `andrasfaiGraph k` shares a common neighbour `j'`
with `i₀`. -/
private theorem exists_common_neighbor_andrasfaiGraph {k : ℕ} (hk : 1 ≤ k)
    {i₀ j : Fin (3 * k - 1)} (hne : j ≠ i₀) (hnadj : ¬ (SimpleGraph.andrasfaiGraph k).Adj i₀ j) :
    ∃ j' : Fin (3 * k - 1),
      (SimpleGraph.andrasfaiGraph k).Adj i₀ j' ∧ (SimpleGraph.andrasfaiGraph k).Adj j j' := by
  have hN : 0 < 3 * k - 1 := by omega
  set d : ℕ := (j.val + (3 * k - 1) - i₀.val) % (3 * k - 1) with hd_def
  have hd_lt : d < 3 * k - 1 := Nat.mod_lt _ hN
  have hd_ne : d ≠ 0 := mod_dist_ne_zero hne
  rw [SimpleGraph.andrasfaiGraph_adj_iff_mod] at hnadj
  by_cases hd_small : d < k
  · refine ⟨⟨(j.val + k) % (3 * k - 1), Nat.mod_lt _ hN⟩, ?_,
      andrasfaiGraph_adj_shift hk j (by omega) (by omega)⟩
    rw [SimpleGraph.andrasfaiGraph_adj_iff_mod]
    dsimp only
    rw [mod_dist_shift, ← hd_def, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hd_big : 2 * k ≤ d := by omega
    refine ⟨⟨(j.val + (2 * k - 1)) % (3 * k - 1), Nat.mod_lt _ hN⟩, ?_,
      andrasfaiGraph_adj_shift hk j (by omega) (by omega)⟩
    rw [SimpleGraph.andrasfaiGraph_adj_iff_mod]
    dsimp only
    rw [mod_dist_shift, ← hd_def]
    have hge : 3 * k - 1 ≤ d + (2 * k - 1) := by omega
    have hlt2 : d + (2 * k - 1) - (3 * k - 1) < 3 * k - 1 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    omega

/-- Any two distinct vertices `ℓ ≠ i₀` of `andrasfaiGraph k` have a vertex `j` adjacent to `ℓ`
but not to `i₀`. -/
private theorem exists_neighbor_not_neighbor_andrasfaiGraph {k : ℕ} (hk : 1 ≤ k)
    {ℓ i₀ : Fin (3 * k - 1)} (hne : ℓ ≠ i₀) :
    ∃ j : Fin (3 * k - 1),
      (SimpleGraph.andrasfaiGraph k).Adj ℓ j ∧ ¬ (SimpleGraph.andrasfaiGraph k).Adj i₀ j := by
  have hN : 0 < 3 * k - 1 := by omega
  set d : ℕ := (ℓ.val + (3 * k - 1) - i₀.val) % (3 * k - 1) with hd_def
  have hd_lt : d < 3 * k - 1 := Nat.mod_lt _ hN
  have hd_ne : d ≠ 0 := mod_dist_ne_zero hne
  by_cases hd_le : d ≤ 2 * k - 1
  · refine ⟨⟨(ℓ.val + (2 * k - 1)) % (3 * k - 1), Nat.mod_lt _ hN⟩,
      andrasfaiGraph_adj_shift hk ℓ (by omega) (by omega), ?_⟩
    rw [SimpleGraph.andrasfaiGraph_adj_iff_mod]
    dsimp only
    rw [mod_dist_shift, ← hd_def]
    by_cases hdk : d < k
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hge : 3 * k - 1 ≤ d + (2 * k - 1) := by omega
      have hlt2 : d + (2 * k - 1) - (3 * k - 1) < 3 * k - 1 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      omega
  · refine ⟨⟨(ℓ.val + k) % (3 * k - 1), Nat.mod_lt _ hN⟩,
      andrasfaiGraph_adj_shift hk ℓ (by omega) (by omega), ?_⟩
    rw [SimpleGraph.andrasfaiGraph_adj_iff_mod]
    dsimp only
    rw [mod_dist_shift, ← hd_def]
    have hge : 3 * k - 1 ≤ d + k := by omega
    have hlt2 : d + k - (3 * k - 1) < 3 * k - 1 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    omega

/-- If `|V| < 3 * s`, `2 * s ≤ |V|`, `1 ≤ k`, and some extremal graph in `𝔈(|V|, s)` contains an
imprint of `andrasfaiGraph k`, then some extremal graph in `𝔈(|V|, s)` admits an
`andrasfaiGraph k`-mould. -/
theorem exists_mould_of_imprint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s k : ℕ}
    (h3s : Fintype.card V < 3 * s) (h2s : 2 * s ≤ Fintype.card V) (hk : 1 ≤ k)
    (hG : G.IsRamseyTuranExtremal 3 s) (φ : Imprint G s (SimpleGraph.andrasfaiGraph k)) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G'.IsRamseyTuranExtremal 3 s ∧ Nonempty (Mould G' s (SimpleGraph.andrasfaiGraph k)) := by
  classical
  have hs_pos : 0 < s := by omega
  let Nice : ℕ → Prop := fun r ↦
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj)
      (A : Fin (3 * k - 1) → Finset V) (B : Fin (3 * k - 1) → Finset V),
      G'.IsRamseyTuranExtremal 3 s ∧
      (∀ i, G'.IsNIndepSet s (A i)) ∧
      (∀ i j, (SimpleGraph.andrasfaiGraph k).Adj i j ↔ Disjoint (A i) (A j)) ∧
      (∀ ℓ : Fin (3 * k - 1), ℓ.val < r →
        G'.IsNIndepSet (3 * s - Fintype.card V) (B ℓ) ∧
        (∀ j, (SimpleGraph.andrasfaiGraph k).Adj ℓ j → B ℓ ⊆ A j) ∧
        (∀ a ∈ A ℓ, ∀ b ∈ B ℓ, G'.Adj a b))
  have hNice : ∀ r ≤ 3 * k - 1, Nice r := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨G, inferInstance, fun i ↦ (φ i).1, fun _ ↦ ∅, hG, fun i ↦ (φ i).2, ?_, ?_⟩
      · intro i j
        rw [← φ.map_adj_iff, fortress_adj_iff_disjoint hs_pos]
      · intro ℓ hℓ
        omega
    | succ r ih =>
      intro hr
      obtain ⟨G', dG', A, B, hG', hA, hAdj, hB⟩ := ih (by omega)
      let i₀ : Fin (3 * k - 1) := ⟨r, by omega⟩
      let j₀ : Fin (3 * k - 1) := ⟨(i₀.val + k) % (3 * k - 1), Nat.mod_lt _ (by omega)⟩
      have hi₀j₀ : (SimpleGraph.andrasfaiGraph k).Adj i₀ j₀ :=
        andrasfaiGraph_adj_shift hk i₀ (by omega) (by omega)
      have hdisj_i₀j₀ : Disjoint (A i₀) (A j₀) := (hAdj i₀ j₀).mp hi₀j₀
      obtain ⟨B_new, hB_sub, hB_card, hG1_all⟩ :=
        exists_genZykovSymm_extremal h2s hG' hdisj_i₀j₀ (hA i₀) (hA j₀)
      set G1 : SimpleGraph V := G'.genZykovSymm (A i₀ : Set V) (B_new : Set V)
      have hG1 : G1.IsRamseyTuranExtremal 3 s := hG1_all
      obtain ⟨_, hind1, -⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG1
      have hAB_disj : Disjoint (A i₀) B_new := hdisj_i₀j₀.mono_right hB_sub
      have hAB_coe : Disjoint (A i₀ : Set V) (B_new : Set V) := Finset.disjoint_coe.mpr hAB_disj
      have hAj_ind_of_adj : ∀ j : Fin (3 * k - 1), (SimpleGraph.andrasfaiGraph k).Adj i₀ j →
          G1.IsIndepSet (A j : Set V) := by
        intro j hij u hu v hv hne hadj
        have hdisj_j : Disjoint (A i₀) (A j) := (hAdj i₀ j).mp hij
        rw [SimpleGraph.genZykovSymm_adj_of_disjoint hAB_coe] at hadj
        rcases hadj with ⟨_, _, hadj'⟩ | ⟨huA, _⟩ | ⟨_, hvA⟩
        · exact (hA j).1 hu hv hne hadj'
        · exact Finset.disjoint_left.mp hdisj_j huA hu
        · exact Finset.disjoint_left.mp hdisj_j hvA hv
      have hStepA : ∀ j : Fin (3 * k - 1), (SimpleGraph.andrasfaiGraph k).Adj i₀ j →
          B_new ⊆ A j := by
        intro j hij
        have hdisj_j : Disjoint (A i₀) (A j) := (hAdj i₀ j).mp hij
        have hunion_ind : G1.IsIndepSet ((B_new ∪ A j : Finset V) : Set V) := by
          intro u hu v hv hne hadj
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
          rcases hu with huB | huA <;> rcases hv with hvB | hvA
          · exact G'.isIndepSet_genZykovSymm_right hAB_coe huB hvB hne hadj
          · have hv_mem : v ∈ G1.neighborSet u := hadj
            rw [SimpleGraph.neighborSet_genZykovSymm_of_mem_right hAB_coe huB,
              Finset.mem_coe] at hv_mem
            exact Finset.disjoint_left.mp hdisj_j hv_mem hvA
          · have hu_mem : u ∈ G1.neighborSet v := hadj.symm
            rw [SimpleGraph.neighborSet_genZykovSymm_of_mem_right hAB_coe hvB,
              Finset.mem_coe] at hu_mem
            exact Finset.disjoint_left.mp hdisj_j hu_mem huA
          · exact hAj_ind_of_adj j hij huA hvA hne hadj
        have hcard_le : (B_new ∪ A j).card ≤ (A j).card := by
          rw [(hA j).card_eq]
          exact hunion_ind.card_le_indepNum.trans hind1
        have heq : A j = B_new ∪ A j :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard_le
        intro b hb
        rw [heq]
        exact Finset.mem_union_left (A j) hb
      have hStepB : ∀ j : Fin (3 * k - 1), ¬ (SimpleGraph.andrasfaiGraph k).Adj i₀ j →
          Disjoint B_new (A j) := by
        intro j hnadj
        by_cases hji : j = i₀
        · subst hji
          exact hAB_disj.symm
        · obtain ⟨j', hij', hjj'⟩ := exists_common_neighbor_andrasfaiGraph hk hji hnadj
          have hsub : B_new ⊆ A j' := hStepA j' hij'
          have hdisj_jj' : Disjoint (A j') (A j) := ((hAdj j j').mp hjj').symm
          exact hdisj_jj'.mono_left hsub
      have hStepC : ∀ j : Fin (3 * k - 1), G1.IsNIndepSet s (A j) := by
        intro j
        refine ⟨?_, (hA j).card_eq⟩
        by_cases hij : (SimpleGraph.andrasfaiGraph k).Adj i₀ j
        · exact hAj_ind_of_adj j hij
        · have hdisj_j : Disjoint B_new (A j) := hStepB j hij
          intro u hu v hv hne hadj
          rw [SimpleGraph.genZykovSymm_adj_of_disjoint hAB_coe] at hadj
          rcases hadj with ⟨_, _, hadj'⟩ | ⟨_, hvB⟩ | ⟨huB, _⟩
          · exact (hA j).1 hu hv hne hadj'
          · exact Finset.disjoint_left.mp hdisj_j hvB hv
          · exact Finset.disjoint_left.mp hdisj_j huB hu
      have hStepD : ∀ ℓ : Fin (3 * k - 1), ℓ.val < r → Disjoint B_new (B ℓ) := by
        intro ℓ hℓ
        have hne : ℓ ≠ i₀ := by
          intro heq
          have : ℓ.val = r := congrArg Fin.val heq
          omega
        obtain ⟨j, hℓj, hi₀j⟩ := exists_neighbor_not_neighbor_andrasfaiGraph hk hne
        have hBℓ_sub : B ℓ ⊆ A j := (hB ℓ hℓ).2.1 j hℓj
        exact (hStepB j hi₀j).mono_right hBℓ_sub
      have hStepE : ∀ ℓ : Fin (3 * k - 1), ℓ.val < r → ∀ a ∈ A ℓ, ∀ b ∈ B ℓ, G1.Adj a b := by
        intro ℓ hℓ a ha b hb
        have hab' : G'.Adj a b := (hB ℓ hℓ).2.2 a ha b hb
        have hb_not : b ∉ B_new := Finset.disjoint_right.mp (hStepD ℓ hℓ) hb
        rw [SimpleGraph.genZykovSymm_adj_of_disjoint hAB_coe]
        by_cases ha_mem : a ∈ B_new
        · right; right
          have hi₀ℓ : (SimpleGraph.andrasfaiGraph k).Adj i₀ ℓ := by
            by_contra hnadj
            exact Finset.disjoint_left.mp (hStepB ℓ hnadj) ha_mem ha
          have hbA : b ∈ A i₀ := (hB ℓ hℓ).2.1 i₀ hi₀ℓ.symm hb
          exact ⟨ha_mem, hbA⟩
        · left
          exact ⟨ha_mem, hb_not, hab'⟩
      let B' : Fin (3 * k - 1) → Finset V := fun ℓ ↦ if ℓ = i₀ then B_new else B ℓ
      refine ⟨G1, inferInstance, A, B', hG1, hStepC, hAdj, ?_⟩
      intro ℓ hℓ
      by_cases hℓi : ℓ = i₀
      · subst hℓi
        simp only [B', ite_true]
        refine ⟨⟨G'.isIndepSet_genZykovSymm_right hAB_coe, hB_card⟩, hStepA, ?_⟩
        intro a ha b hb
        rw [SimpleGraph.genZykovSymm_adj_of_disjoint hAB_coe]
        exact Or.inr (Or.inl ⟨ha, hb⟩)
      · have hℓ_lt : ℓ.val < r := by
          have : ℓ.val ≠ r := fun h ↦ hℓi (Fin.ext h)
          omega
        simp only [B', hℓi, ite_false]
        refine ⟨⟨?_, (hB ℓ hℓ_lt).1.card_eq⟩, (hB ℓ hℓ_lt).2.1, hStepE ℓ hℓ_lt⟩
        intro u hu v hv hne hadj
        have hdisj_ℓ := hStepD ℓ hℓ_lt
        rw [SimpleGraph.genZykovSymm_adj_of_disjoint hAB_coe] at hadj
        rcases hadj with ⟨_, _, hadj'⟩ | ⟨_, hvB⟩ | ⟨huB, _⟩
        · exact (hB ℓ hℓ_lt).1.1 hu hv hne hadj'
        · exact Finset.disjoint_left.mp hdisj_ℓ hvB hv
        · exact Finset.disjoint_left.mp hdisj_ℓ huB hu
  obtain ⟨G', dG', A, B, hG', hA, hAdj, hB⟩ := hNice (3 * k - 1) le_rfl
  have hA_inj : Function.Injective
      fun i : Fin (3 * k - 1) ↦ (⟨A i, hA i⟩ : { X : Finset V // G'.IsNIndepSet s X }) := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hix, hjx⟩ := exists_neighbor_not_neighbor_andrasfaiGraph hk hne
    have hAi : A i = A j := congrArg Subtype.val hij
    have hdisj : Disjoint (A i) (A x) := (hAdj i x).mp hix
    rw [hAi] at hdisj
    exact hjx ((hAdj j x).mpr hdisj)
  let φ' : Imprint G' s (SimpleGraph.andrasfaiGraph k) :=
    { toFun := fun i ↦ ⟨A i, hA i⟩
      inj' := hA_inj
      map_rel_iff' := fun {i j} ↦ by
        change (fortress G' s).Adj ⟨A i, hA i⟩ ⟨A j, hA j⟩ ↔
          (SimpleGraph.andrasfaiGraph k).Adj i j
        rw [fortress_adj_iff_disjoint hs_pos, hAdj i j] }
  let M : Mould G' s (SimpleGraph.andrasfaiGraph k) :=
    { φ := φ'
      ψ := B
      ψ_isNIndepSet := fun ℓ ↦ (hB ℓ ℓ.isLt).1
      adj_φ_ψ := fun ℓ a ha b hb ↦ (hB ℓ ℓ.isLt).2.2 a ha b hb }
  exact ⟨G', dG', hG', ⟨M⟩⟩

/-- If `4 * |V| < 11 * s`, `8 * s < 3 * |V|`, and an extremal triangle-free graph `G` with
independence number at most `s` contains an imprint of `andrasfaiGraph 3`, then
`ramseyTuranNumber 3 |V| s ≤ andrasfaiQuad 4 |V| s`. -/
theorem ramseyTuranNumber_le_andrasfaiQuad_four_of_imprint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hlo : 4 * Fintype.card V < 11 * s) (hhi : 8 * s < 3 * Fintype.card V)
    (hG : G.IsRamseyTuranExtremal 3 s) (φ : Imprint G s (SimpleGraph.andrasfaiGraph 3)) :
    (SimpleGraph.ramseyTuranNumber 3 (Fintype.card V) s : ℤ) ≤
      SimpleGraph.andrasfaiQuad 4 (Fintype.card V) s := by
  obtain ⟨G', _, hG', ⟨M⟩⟩ := exists_mould_of_imprint (by omega) (by omega) (by omega) hG φ
  exact ramseyTuranNumber_le_andrasfaiQuad_four_of_mould hlo hhi hG' M

end Papers.arxiv_2308_06070
