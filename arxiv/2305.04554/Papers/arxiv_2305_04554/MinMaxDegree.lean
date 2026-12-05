module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Chunlei Xu, "On Sombor
   Index of Graphs", arXiv:2305.04554, https://arxiv.org/abs/2305.04554. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04554.Defs

import Papers.arxiv_2305_04554.PendantShift
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Minimum Sombor Index of Connected Graphs with Fixed Maximum Degree (Theorem 2.2)

This module formalizes Equation `(e10)` and **Theorem 2.2** (`e01`, `e02`) from Section 2 of
Batmend Horoldagva and Chunlei Xu, *"On Sombor Index of Graphs"* (`arXiv:2305.04554`,
`main.tex:172-210`):

- **`somborIndex_starLikeTree_eq`** (`e10`, `main.tex:199`): exact Sombor index formula and leaf
  count bound `2 * Δ ≤ n - 1 + k` for any star-like tree of order `n` with unique vertex `w` of
  degree `Δ ≥ 3` and `k` pendent neighbors of `w`.
- **`min_somborIndex_maxDegree_le`** (Theorem 2.2 (i), `e01`, `main.tex:180-184`): sharp lower bound
  for connected graphs of order `n` with maximum degree `Δ ≥ 3` satisfying `2 * Δ ≤ n - 1`, with
  equality iff `G` is a star-like tree in which every neighbor of the maximum-degree vertex has
  degree `2`.
- **`min_somborIndex_maxDegree_gt`** (Theorem 2.2 (ii), `e02`, `main.tex:187-191`): sharp lower
  bound for connected graphs of order `n` with maximum degree `Δ ≥ 3` satisfying `n - 1 < 2 * Δ`,
  with equality iff `G` is a star-like tree in which the maximum-degree vertex has exactly
  `2 * Δ - n + 1` pendent neighbors.
- Non-vacuity witnesses for both regimes (`starLikeWitnessLe`, `starLikeWitnessGt`).
-/

public section

namespace Papers.arxiv_2305_04554

open SimpleGraph Finset
open scoped Papers.arxiv_2305_04554

section StarLikeFormula

variable {V : Type*} [Fintype V]

private lemma degree_pos_of_connected_of_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) {v w : V} (hvw : v ≠ w) : 1 ≤ G.degree v := by
  obtain ⟨p⟩ := hConn v w
  cases p with
  | nil => exact (hvw rfl).elim
  | @cons _ u _ huv _ =>
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩

private lemma starLike_degree_other_eq_one_or_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSL : IsStarLikeTree G) {w : V} (hw : 3 ≤ G.degree w) {v : V} (hvw : v ≠ w) :
    G.degree v = 1 ∨ G.degree v = 2 := by
  rcases (isStarLikeTree_def G).mp hSL with ⟨hTree, w₀, hw₀, huniq⟩
  have hww₀ : w = w₀ := huniq w hw
  have hle2 : G.degree v ≤ 2 := by
    by_contra hgt
    have hv3 : 3 ≤ G.degree v := by omega
    exact hvw ((huniq v hv3).trans hww₀.symm)
  have hpos : 1 ≤ G.degree v := degree_pos_of_connected_of_ne hTree.connected hvw
  omega

private lemma starLike_not_adj_pendant_pendant {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSL : IsStarLikeTree G) {w x y : V} (hw : 3 ≤ G.degree w)
    (hx : G.IsPendant x) (hy : G.IsPendant y) : ¬ G.Adj x y := by
  intro hxy
  have hxw : x ≠ w := by
    rintro rfl
    have : G.degree x = 1 := SimpleGraph.isPendant_iff.mp hx
    omega
  have hyw : y ≠ w := by
    rintro rfl
    have : G.degree y = 1 := SimpleGraph.isPendant_iff.mp hy
    omega
  have hPath := ((isStarLikeTree_def G).mp hSL).1.connected x w
  obtain ⟨p, hp⟩ := hPath.exists_isPath
  cases p with
  | nil => exact hxw rfl
  | @cons _ u _ hxu q =>
    have huy : u = y := by
      have hcard : (G.neighborFinset x).card = 1 := SimpleGraph.isPendant_iff.mp hx
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have hu1 : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hxu
      have hy1 : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      rw [ha, Finset.mem_singleton] at hu1 hy1
      exact hu1.trans hy1.symm
    subst u
    cases q with
    | nil => exact hyw rfl
    | @cons _ z _ hyz r =>
      have hzx : z = x := by
        have hcard : (G.neighborFinset y).card = 1 := SimpleGraph.isPendant_iff.mp hy
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        have hz1 : z ∈ G.neighborFinset y := (G.mem_neighborFinset y z).mpr hyz
        have hx1 : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
        rw [ha, Finset.mem_singleton] at hz1 hx1
        exact hz1.trans hx1.symm
      subst hzx
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support r))

private lemma somborTerm_two_two : somborTerm 2 2 = 2 * Real.sqrt 2 := by
  rw [somborTerm_def]
  have h8 : ((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 2 ^ 2 * 2 := by norm_num
  rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma somborTerm_two_one : somborTerm 2 1 = Real.sqrt 5 := by
  rw [somborTerm_def]; norm_num

private lemma theta_two : theta 2 = 2 * Real.sqrt 2 - Real.sqrt 5 := by
  rw [theta_apply]
  have h8 : (2 : ℝ) ^ 2 + 4 = 2 ^ 2 * 2 := by norm_num
  have h5 : (2 : ℝ) ^ 2 + 1 = 5 := by norm_num
  rw [h8, h5, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **Equation `(e10)` (`main.tex:199`)**: For a star-like tree `G` of order `n = Fintype.card V`
with unique vertex `w` of degree `Δ = G.degree w ≥ 3` and `k` pendent neighbors of `w`, we have
`2 * Δ ≤ n - 1 + k` and the exact Sombor index identity
`SO(G) = k * (θ(2) - θ(Δ)) + Δ * (√(Δ² + 4) + √5) + 2 * (n - 1 - 2 * Δ) * √2`. -/
theorem somborIndex_starLikeTree_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hSL : IsStarLikeTree G) {w : V} (hw : 3 ≤ G.degree w) :
    let n := Fintype.card V
    let Δ := G.degree w
    let k := ((G.neighborFinset w).filter G.IsPendant).card
    2 * Δ ≤ n - 1 + k ∧
    G.somborIndex =
      (k : ℝ) * (theta 2 - theta (Δ : ℝ)) +
      (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
      2 * ((n : ℝ) - 1 - 2 * (Δ : ℝ)) * Real.sqrt 2 := by
  classical
  intro n Δ k
  have hΔ_eq : G.degree w = Δ := rfl
  have hTree : G.IsTree := ((isStarLikeTree_def G).mp hSL).1
  have hEcard : G.edgeFinset.card + 1 = n := hTree.card_edgeFinset
  have hdeg_other : ∀ v : V, v ≠ w → G.degree v = 1 ∨ G.degree v = 2 :=
    fun v hv ↦ starLike_degree_other_eq_one_or_two hSL hw hv
  have hnot_pend_w : ¬ G.IsPendant w := by
    rw [SimpleGraph.isPendant_iff]; omega
  -- Count all leaves `L` via the handshaking lemma: `L.card = Δ`.
  let L : Finset V := Finset.univ.filter G.IsPendant
  have hL_sub : L ⊆ Finset.univ.erase w := by
    intro v hv
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ v⟩
    rintro rfl
    exact hnot_pend_w (Finset.mem_filter.mp hv).2
  have hL_card : L.card = Δ := by
    have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hsplit_w : ∑ v : V, G.degree v =
        G.degree w + ∑ v ∈ Finset.univ.erase w, G.degree v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have hsplit_L : ∑ v ∈ Finset.univ.erase w, G.degree v =
        ∑ v ∈ L, G.degree v + ∑ v ∈ (Finset.univ.erase w) \ L, G.degree v := by
      rw [← Finset.sum_sdiff hL_sub, add_comm]
    have hsum_L : ∑ v ∈ L, G.degree v = L.card := by
      have h1 : ∀ v ∈ L, G.degree v = 1 := fun v hv ↦
        SimpleGraph.isPendant_iff.mp (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_rest : ∑ v ∈ (Finset.univ.erase w) \ L, G.degree v =
        2 * ((Finset.univ.erase w) \ L).card := by
      have h2 : ∀ v ∈ (Finset.univ.erase w) \ L, G.degree v = 2 := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvw, hvL⟩
        have hne : v ≠ w := (Finset.mem_erase.mp hvw).1
        have hnp : ¬ G.IsPendant v := fun hp ↦ hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
        rw [SimpleGraph.isPendant_iff] at hnp
        rcases hdeg_other v hne with h1 | h2
        · exact (hnp h1).elim
        · exact h2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_er : L.card + ((Finset.univ.erase w) \ L).card = n - 1 := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hL_sub,
        Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    omega
  -- Partition `G.edgeFinset` into four classes: `(Δ,1)`, `(Δ,2)`, `(2,1)`, `(2,2)`.
  let E_w : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ w ∈ e)
  let E_nw : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ w ∉ e)
  let E_w1 : Finset (Sym2 V) := E_w.filter (fun e ↦ ∃ v ∈ e, G.IsPendant v)
  let E_w2 : Finset (Sym2 V) := E_w.filter (fun e ↦ ¬ ∃ v ∈ e, G.IsPendant v)
  let E_21 : Finset (Sym2 V) := E_nw.filter (fun e ↦ ∃ v ∈ e, G.IsPendant v)
  let E_22 : Finset (Sym2 V) := E_nw.filter (fun e ↦ ¬ ∃ v ∈ e, G.IsPendant v)
  have hEw_card : E_w.card = Δ := by
    have heq : E_w = G.incidenceFinset w := by
      ext e; simp [E_w, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    rw [heq, SimpleGraph.card_incidenceFinset_eq_degree]
  have hEw1_card : E_w1.card = k := by
    let f : V ↪ Sym2 V := ⟨fun u ↦ s(w, u), fun u₁ u₂ h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1⟩
    have himg : E_w1 = ((G.neighborFinset w).filter G.IsPendant).map f := by
      ext e
      simp only [E_w1, E_w, Finset.mem_filter, mem_edgeFinset, Finset.mem_map,
        mem_neighborFinset, f]
      constructor
      · induction e using Sym2.ind with
        | _ a b =>
          rintro ⟨⟨hab, hwe⟩, ⟨v, hve, hv⟩⟩
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · refine ⟨b, ⟨hab, ?_⟩, rfl⟩
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact (hnot_pend_w hv).elim
            · exact hv
          · refine ⟨a, ⟨hab.symm, ?_⟩, Sym2.eq_swap⟩
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact hv
            · exact (hnot_pend_w hv).elim
      · rintro ⟨u, ⟨hwu, hu⟩, rfl⟩
        exact ⟨⟨hwu, Sym2.mem_mk_left w u⟩, ⟨u, Sym2.mem_mk_right w u, hu⟩⟩
    rw [himg, Finset.card_map]
  have hEw2_card : E_w2.card = Δ - k := by
    have hadd := Finset.card_filter_add_card_filter_not (s := E_w)
      (p := fun e ↦ ∃ v ∈ e, G.IsPendant v)
    change E_w1.card + E_w2.card = E_w.card at hadd
    omega
  have hk_le_Δ : k ≤ Δ := by
    have hsub : (G.neighborFinset w).filter G.IsPendant ⊆ G.neighborFinset w :=
      Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at hle
  -- Count `E_21`: bijection with `L \ (G.neighborFinset w).filter G.IsPendant`.
  let L_nw : Finset V := L \ (G.neighborFinset w).filter G.IsPendant
  have hLnw_card : L_nw.card = Δ - k := by
    have hsub : (G.neighborFinset w).filter G.IsPendant ⊆ L := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
    rw [Finset.card_sdiff_of_subset hsub, hL_card]
  have hE21_card : E_21.card = Δ - k := by
    rw [← hLnw_card]
    refine Finset.card_bij (fun e he ↦ Classical.choose (Finset.mem_filter.mp he).2)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun x hx ↦ ?_)
    · have hspec := Classical.choose_spec (Finset.mem_filter.mp he).2
      have he_nw : e ∈ E_nw := (Finset.mem_filter.mp he).1
      have heE : e ∈ G.edgeFinset := (Finset.mem_filter.mp he_nw).1
      have hwn : w ∉ e := (Finset.mem_filter.mp he_nw).2
      let v := Classical.choose (Finset.mem_filter.mp he).2
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hspec.2⟩, fun hmem ↦ ?_⟩
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_filter.mp hmem).1
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp heE
        obtain ⟨u, hu, hu_uniq⟩ := hspec.2.existsUnique_adj
        have hw_eq : w = u := hu_uniq w hwv.symm
        rcases Sym2.mem_iff.mp hspec.1 with hva | hvb
        · have hb_eq : b = u := hu_uniq b (hva.symm ▸ hab)
          exact hwn (by rw [hw_eq, ← hb_eq]; simp)
        · have ha_eq : a = u := hu_uniq a (hvb.symm ▸ hab.symm)
          exact hwn (by rw [hw_eq, ← ha_eq]; simp)
    · have h1 := Classical.choose_spec (Finset.mem_filter.mp he₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp he₂).2
      have he₁E : e₁ ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
      have he₂E : e₂ ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
      let v := Classical.choose (Finset.mem_filter.mp he₁).2
      have hv1 : e₁ ∈ G.incidenceFinset v := by
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨G.mem_edgeFinset.mp he₁E, h1.1⟩
      have hv2 : e₂ ∈ G.incidenceFinset v := by
        rw [SimpleGraph.mem_incidenceFinset]
        refine ⟨G.mem_edgeFinset.mp he₂E, ?_⟩
        change Classical.choose (Finset.mem_filter.mp he₁).2 ∈ e₂
        rw [heq]
        exact h2.1
      have hcard : (G.incidenceFinset v).card = 1 := by
        rw [SimpleGraph.card_incidenceFinset_eq_degree]
        exact SimpleGraph.isPendant_iff.mp h1.2
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard
      rw [he₀, Finset.mem_singleton] at hv1 hv2
      exact hv1.trans hv2.symm
    · rcases Finset.mem_sdiff.mp hx with ⟨hxL, hxNw⟩
      have hx_pend : G.IsPendant x := (Finset.mem_filter.mp hxL).2
      obtain ⟨y, hxy, _⟩ := hx_pend.existsUnique_adj
      have hyw : y ≠ w := by
        intro hy_eq
        rw [hy_eq] at hxy
        exact hxNw (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w x).mpr hxy.symm, hx_pend⟩)
      have hxw : x ≠ w := by
        rintro rfl; exact hnot_pend_w hx_pend
      have hs_mem : s(x, y) ∈ E_21 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hxy, ?_⟩,
          ⟨x, by simp, hx_pend⟩⟩
        intro hmem
        rcases Sym2.mem_iff.mp hmem with h | h
        · exact hxw h.symm
        · exact hyw h.symm
      refine ⟨s(x, y), hs_mem, ?_⟩
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hs_mem).2
      rcases Sym2.mem_iff.mp hspec.1 with h | h
      · exact h
      · exfalso
        have hy_pend : G.IsPendant y := h ▸ hspec.2
        exact starLike_not_adj_pendant_pendant hSL hw hx_pend hy_pend hxy
  have hE22_card_add : k + (Δ - k) + (Δ - k) + E_22.card = n - 1 := by
    have hsplit1 := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e ↦ w ∈ e)
    have hsplit2 := Finset.card_filter_add_card_filter_not (s := E_w)
      (p := fun e ↦ ∃ v ∈ e, G.IsPendant v)
    have hsplit3 := Finset.card_filter_add_card_filter_not (s := E_nw)
      (p := fun e ↦ ∃ v ∈ e, G.IsPendant v)
    change E_w.card + E_nw.card = G.edgeFinset.card at hsplit1
    change E_w1.card + E_w2.card = E_w.card at hsplit2
    change E_21.card + E_22.card = E_nw.card at hsplit3
    omega
  have hineq : 2 * Δ ≤ n - 1 + k := by omega
  refine ⟨hineq, ?_⟩
  -- Evaluate the Sombor sum over the 4 edge classes.
  let wt : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ somborTerm (G.degree a) (G.degree b), fun _ _ ↦ somborTerm_comm _ _⟩
  have hSO_split : G.somborIndex =
      ∑ e ∈ E_w1, wt e + ∑ e ∈ E_w2, wt e + ∑ e ∈ E_21, wt e + ∑ e ∈ E_22, wt e := by
    rw [somborIndex_eq_sum_edgeFinset G]
    have h1 := (Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e ↦ w ∈ e) wt).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not E_w
      (fun e ↦ ∃ v ∈ e, G.IsPendant v) wt).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not E_nw
      (fun e ↦ ∃ v ∈ e, G.IsPendant v) wt).symm
    change ∑ e ∈ G.edgeFinset, wt e = ∑ e ∈ E_w, wt e + ∑ e ∈ E_nw, wt e at h1
    change ∑ e ∈ E_w, wt e = ∑ e ∈ E_w1, wt e + ∑ e ∈ E_w2, wt e at h2
    change ∑ e ∈ E_nw, wt e = ∑ e ∈ E_21, wt e + ∑ e ∈ E_22, wt e at h3
    change ∑ e ∈ G.edgeFinset, wt e = _
    linarith
  have hsum_w1 : ∑ e ∈ E_w1, wt e = (k : ℝ) * Real.sqrt ((Δ : ℝ) ^ 2 + 1) := by
    have hval : ∀ e ∈ E_w1, wt e = Real.sqrt ((Δ : ℝ) ^ 2 + 1) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hew, v, hve, hv⟩
      have hwe : w ∈ e := (Finset.mem_filter.mp hew).2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [wt, Sym2.lift_mk]
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact (hnot_pend_w hv).elim
          · rw [SimpleGraph.isPendant_iff.mp hv, somborTerm_def, hΔ_eq]; norm_num
        · rcases Sym2.mem_iff.mp hve with rfl | rfl
          · rw [SimpleGraph.isPendant_iff.mp hv, somborTerm_comm, somborTerm_def, hΔ_eq]; norm_num
          · exact (hnot_pend_w hv).elim
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hEw1_card, nsmul_eq_mul]
  have hsum_w2 : ∑ e ∈ E_w2, wt e = ((Δ - k : ℕ) : ℝ) * Real.sqrt ((Δ : ℝ) ^ 2 + 4) := by
    have hval : ∀ e ∈ E_w2, wt e = Real.sqrt ((Δ : ℝ) ^ 2 + 4) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hew, hnp⟩
      rcases Finset.mem_filter.mp hew with ⟨heE, hwe⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := (G.mem_edgeFinset.mp heE).ne
        simp only [wt, Sym2.lift_mk]
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · have hb2 : G.degree b = 2 := by
            rcases hdeg_other b hne.symm with h1 | h2
            · exact (hnp ⟨b, by simp, SimpleGraph.isPendant_iff.mpr h1⟩).elim
            · exact h2
          rw [hb2, somborTerm_def, hΔ_eq]; norm_num
        · have ha2 : G.degree a = 2 := by
            rcases hdeg_other a hne with h1 | h2
            · exact (hnp ⟨a, by simp, SimpleGraph.isPendant_iff.mpr h1⟩).elim
            · exact h2
          rw [ha2, somborTerm_comm, somborTerm_def, hΔ_eq]; norm_num
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hEw2_card, nsmul_eq_mul]
  have hsum_21 : ∑ e ∈ E_21, wt e = ((Δ - k : ℕ) : ℝ) * Real.sqrt 5 := by
    have hval : ∀ e ∈ E_21, wt e = Real.sqrt 5 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨henw, v, hve, hv⟩
      rcases Finset.mem_filter.mp henw with ⟨heE, hwn⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp heE
        have haw : a ≠ w := fun h ↦ hwn (by simp [h])
        have hbw : b ≠ w := fun h ↦ hwn (by simp [h])
        simp only [wt, Sym2.lift_mk]
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · have hb2 : G.degree b = 2 := by
            rcases hdeg_other b hbw with h1 | h2
            · exact (starLike_not_adj_pendant_pendant hSL hw hv
                (SimpleGraph.isPendant_iff.mpr h1) hab).elim
            · exact h2
          rw [SimpleGraph.isPendant_iff.mp hv, hb2, somborTerm_comm, somborTerm_two_one]
        · have ha2 : G.degree a = 2 := by
            rcases hdeg_other a haw with h1 | h2
            · exact (starLike_not_adj_pendant_pendant hSL hw
                (SimpleGraph.isPendant_iff.mpr h1) hv hab).elim
            · exact h2
          rw [ha2, SimpleGraph.isPendant_iff.mp hv, somborTerm_two_one]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hE21_card, nsmul_eq_mul]
  have hsum_22 : ∑ e ∈ E_22, wt e = (E_22.card : ℝ) * (2 * Real.sqrt 2) := by
    have hval : ∀ e ∈ E_22, wt e = 2 * Real.sqrt 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨henw, hnp⟩
      have hwn : w ∉ e := (Finset.mem_filter.mp henw).2
      induction e using Sym2.ind with
      | _ a b =>
        have haw : a ≠ w := fun h ↦ hwn (by simp [h])
        have hbw : b ≠ w := fun h ↦ hwn (by simp [h])
        have ha2 : G.degree a = 2 := by
          rcases hdeg_other a haw with h1 | h2
          · exact (hnp ⟨a, by simp, SimpleGraph.isPendant_iff.mpr h1⟩).elim
          · exact h2
        have hb2 : G.degree b = 2 := by
          rcases hdeg_other b hbw with h1 | h2
          · exact (hnp ⟨b, by simp, SimpleGraph.isPendant_iff.mpr h1⟩).elim
          · exact h2
        simp only [wt, Sym2.lift_mk, ha2, hb2, somborTerm_two_two]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hΔk_cast : ((Δ - k : ℕ) : ℝ) = (Δ : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hk_le_Δ]
  have hn_pos : 1 ≤ n := by omega
  have hE22_cast : (E_22.card : ℝ) = (n : ℝ) - 1 - 2 * (Δ : ℝ) + (k : ℝ) := by
    have h1 : ((k + (Δ - k) + (Δ - k) + E_22.card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) hE22_card_add
    push_cast [Nat.cast_sub hk_le_Δ, Nat.cast_sub hn_pos] at h1
    linarith
  rw [hSO_split, hsum_w1, hsum_w2, hsum_21, hsum_22, hΔk_cast, hE22_cast, theta_two, theta_apply]
  ring

end StarLikeFormula

/-! ### 2. Structural Characterization of Sombor Minimizers with Fixed Maximum Degree -/

section MinimizerStructure

private lemma exists_edge_not_mem_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (w : V) :
    ∃ x y : V, G.Adj x y ∧ s(x, y) ∈ c.edges ∧ x ≠ w ∧ y ≠ w := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ v₁ _ h₁ c₁ =>
    cases c₁ with
    | nil => simp at hlen
    | @cons _ v₂ _ h₂ c₂ =>
      cases c₂ with
      | nil => simp at hlen
      | @cons _ v₃ _ h₃ p =>
        have hnd := hc.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
          List.mem_cons] at hnd
        have hv₁_nmem : v₁ ∉ p.support := fun h ↦ hnd.1 (Or.inr h)
        have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hnd.1 (Or.inl h)
        have hv₂_nmem : v₂ ∉ p.support := hnd.2.1
        have hu_mem : u ∈ p.support := p.end_mem_support
        have hv₃_mem : v₃ ∈ p.support := p.start_mem_support
        by_cases hw₁ : w = v₁
        · subst hw₁
          refine ⟨v₂, v₃, h₃, ?_, hv₁₂.symm, fun h ↦ hv₁_nmem (h ▸ hv₃_mem)⟩
          simp [SimpleGraph.Walk.edges_cons]
        · by_cases hw₂ : w = v₂
          · subst hw₂
            refine ⟨u, v₁, h₁, ?_, fun h ↦ hv₂_nmem (h ▸ hu_mem), Ne.symm hw₁⟩
            simp [SimpleGraph.Walk.edges_cons]
          · refine ⟨v₁, v₂, h₂, ?_, Ne.symm hw₁, Ne.symm hw₂⟩
            simp [SimpleGraph.Walk.edges_cons]

private lemma moveEdge_connected_of_isTree {V : Type*} {H : SimpleGraph V} (hT : H.IsTree)
    {w u x₁ y₂ : V} (hchild : hT.IsChild w u x₁) (hxy_ne : x₁ ≠ y₂)
    (hy₂_nmem : y₂ ∉ hT.sector w x₁) :
    (moveEdge H u x₁ y₂).Connected := by
  let H' := moveEdge H u x₁ y₂
  have hreach_of_walk : ∀ {a b : V} (p : H.Walk a b),
      s(u, x₁) ∉ p.edges → H'.Reachable a b := by
    intro a b p hp
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a₁ a₂ b₁ h12 q ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hp
      have h12' : H'.Adj a₁ a₂ := (moveEdge_adj H u x₁ y₂ a₁ a₂).mpr (Or.inl ⟨h12, Ne.symm hp.1⟩)
      exact h12'.reachable.trans (ih hp.2)
  have hreach_not_sector : ∀ v : V, v ∉ hT.sector w x₁ → H'.Reachable w v := by
    intro v hv
    apply hreach_of_walk (hT.uniquePath w v)
    intro hmem
    have hx₁_mem : x₁ ∈ (hT.uniquePath w v).support :=
      SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hmem
    exact hv ((hT.mem_sector_iff).mpr ((hT.isAncestor_def w x₁ v).mpr hx₁_mem))
  have hwy₂ : H'.Reachable w y₂ := hreach_not_sector y₂ hy₂_nmem
  have hy₂x₁ : H'.Adj y₂ x₁ :=
    (moveEdge_adj H u x₁ y₂ y₂ x₁).mpr (Or.inr ⟨Sym2.eq_swap, hxy_ne.symm⟩)
  have hwx₁ : H'.Reachable w x₁ := hwy₂.trans hy₂x₁.reachable
  have hall : ∀ v : V, H'.Reachable w v := by
    intro v
    by_cases hv : v ∈ hT.sector w x₁
    · have hanc : hT.IsAncestor w x₁ v := hT.mem_sector_iff.mp hv
      have happ := hT.uniquePath_append_of_mem_support ((hT.isAncestor_def w x₁ v).mp hanc)
      have hx₁v : H'.Reachable x₁ v := by
        apply hreach_of_walk (hT.uniquePath x₁ v)
        intro hmem
        have hu_mem : u ∈ (hT.uniquePath x₁ v).support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem
        have hnd := (hT.uniquePath_isPath w v).support_nodup
        rw [← happ, SimpleGraph.Walk.support_append] at hnd
        have hu_left : u ∈ (hT.uniquePath w x₁).support :=
          (hT.isAncestor_def w u x₁).mp hchild.isAncestor
        have hu_tail : u ∈ (hT.uniquePath x₁ v).support.tail := by
          cases hsup : (hT.uniquePath x₁ v).support with
          | nil => simp [hsup] at hu_mem
          | cons hd tl =>
            have hhd : hd = x₁ := by
              have h0 := SimpleGraph.Walk.head_support (hT.uniquePath x₁ v)
              simpa [hsup] using h0
            rw [hsup] at hu_mem
            rcases List.mem_cons.mp hu_mem with rfl | htl
            · exact (hchild.ne hhd).elim
            · exact htl
        exact (List.nodup_append.mp hnd).2.2 u hu_left u hu_tail rfl
      exact hwx₁.trans hx₁v
    · exact hreach_not_sector v hv
  have : Nonempty V := hT.connected.nonempty
  exact ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩

variable {V : Type*} [Fintype V]

private lemma maxDegree_eq_of_forall_le_of_exists {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hle : ∀ v : V, G.degree v ≤ Δ) {w : V} (hw : G.degree w = Δ) :
    G.maxDegree = Δ := by
  have : Nonempty V := ⟨w⟩
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact hle v
  · rw [← hw]
    exact G.degree_le_maxDegree w

private lemma minimizer_isTree {Δ : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : IsMinSomborIn (fun G : SimpleGraph V ↦ G.Connected ∧
      let _ := Classical.decRel G.Adj; G.maxDegree = Δ) H) :
    H.IsTree := by
  classical
  have hMin' := (isMinSomborIn_def _ H).mp hMin
  have hConn : H.Connected := hMin'.1.1
  have hMax : H.maxDegree = Δ := by
    convert hMin'.1.2
  refine ⟨hConn, ?_⟩
  by_contra hnotAcyc
  unfold SimpleGraph.IsAcyclic at hnotAcyc
  push Not at hnotAcyc
  obtain ⟨u, c, hc⟩ := hnotAcyc
  have : Nonempty V := hConn.nonempty
  obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
  have hdegw : H.degree w = Δ := hw.symm.trans hMax
  obtain ⟨x, y, hxy, he_mem, hxw, hyw⟩ := exists_edge_not_mem_of_isCycle hc w
  have hnotBridge : ¬ H.IsBridge s(x, y) := by
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (H.mem_edgeSet.mpr hxy)]
    push Not
    exact ⟨u, c, hc, he_mem⟩
  let H' : SimpleGraph V := H.deleteEdges {s(x, y)}
  have hConn' : H'.Connected := hConn.preconnected.connected_deleteEdges_of_not_isBridge hnotBridge
  have hdeg_le' : ∀ v : V, H'.degree v ≤ Δ := fun v ↦ by
    have hsub : H'.neighborFinset v ⊆ H.neighborFinset v := fun z hz ↦ by
      rw [mem_neighborFinset] at hz ⊢
      exact (SimpleGraph.deleteEdges_adj.mp hz).1
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((H.degree_le_maxDegree v).trans hMax.le)
  have hdegw' : H'.degree w = Δ := by
    have hnb : H'.neighborFinset w = H.neighborFinset w := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset, SimpleGraph.deleteEdges_adj]
      constructor
      · exact And.left
      · intro hwz
        refine ⟨hwz, fun hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxw rfl
        · exact hyw rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      SimpleGraph.card_neighborFinset_eq_degree, hdegw]
  have hMax' : H'.maxDegree = Δ := maxDegree_eq_of_forall_le_of_exists hdeg_le' hdegw'
  have hH'_in : H'.Connected ∧ (let _ := Classical.decRel H'.Adj; H'.maxDegree = Δ) :=
    ⟨hConn', by convert hMax'⟩
  have hle_SO : H.somborIndex ≤ H'.somborIndex := hMin'.2 H' hH'_in
  have hlt_SO : H'.somborIndex < H.somborIndex := somborIndex_deleteEdge_lt H hxy
  linarith

private lemma moveEdge_degrees_summary [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u x y : V} (hux : G.Adj u x) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (huy_ne : u ≠ y) :
    let G' := moveEdge G u x y
    G'.degree u = G.degree u - 1 ∧
    G'.degree y = G.degree y + 1 ∧
    G'.degree x = G.degree x ∧
    ∀ v : V, v ≠ u → v ≠ y → G'.degree v = G.degree v := by
  classical
  intro G'
  have hnb_u : G'.neighborFinset u = (G.neighborFinset u).erase x := by
    ext v
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset, moveEdge_adj]
    constructor
    · rintro (⟨hadj, hne⟩ | ⟨heq, _⟩)
      · exact ⟨fun hvx ↦ hne (by simp [hvx]), hadj⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hux.ne rfl).elim
        · exact (huy_ne rfl).elim
    · rintro ⟨hvx, hadj⟩
      left
      refine ⟨hadj, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hvx rfl
      · exact hux.ne rfl
  have hnb_y : G'.neighborFinset y = insert x (G.neighborFinset y) := by
    ext v
    rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset, moveEdge_adj]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨heq, _⟩)
      · exact Or.inr hadj
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hyx, rfl⟩ | ⟨_, rfl⟩
        · exact (hxy_ne hyx.symm).elim
        · exact Or.inl rfl
    · rintro (rfl | hadj)
      · exact Or.inr ⟨Sym2.eq_swap, hxy_ne.symm⟩
      · left
        refine ⟨hadj, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hyu, _⟩ | ⟨hyx, _⟩
        · exact huy_ne hyu.symm
        · exact hxy_ne hyx.symm
  have hnb_x : G'.neighborFinset x = insert y ((G.neighborFinset x).erase u) := by
    ext v
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, moveEdge_adj]
    constructor
    · rintro (⟨hadj, hne⟩ | ⟨heq, _⟩)
      · exact Or.inr ⟨fun hvu ↦ hne (by simp [hvu, Sym2.eq_swap]), hadj⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact (hxy_ne rfl).elim
    · rintro (rfl | ⟨hvu, hadj⟩)
      · exact Or.inr ⟨rfl, hxy_ne⟩
      · left
        refine ⟨hadj, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hux.ne rfl
        · exact hvu rfl
  have hdu : G'.degree u = G.degree u - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_u,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u x).mpr hux),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdy : G'.degree y = G.degree y + 1 := by
    have hxnot : x ∉ G.neighborFinset y := by
      rw [mem_neighborFinset]; exact fun h ↦ hxy_nadj h.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_y, Finset.card_insert_of_notMem hxnot,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdx : G'.degree x = G.degree x := by
    have hynot : y ∉ (G.neighborFinset x).erase u := by
      rw [Finset.mem_erase, mem_neighborFinset]; exact fun h ↦ hxy_nadj h.2
    have huin : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hux.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_x, Finset.card_insert_of_notMem hynot,
      Finset.card_erase_of_mem huin, SimpleGraph.card_neighborFinset_eq_degree]
    have hpos : 1 ≤ G.degree x := Finset.card_pos.mpr ⟨u, huin⟩
    omega
  refine ⟨hdu, hdy, hdx, fun v hvu hvy ↦ ?_⟩
  by_cases hvx : v = x
  · subst hvx; exact hdx
  · have hnb_v : G'.neighborFinset v = G.neighborFinset v := by
      ext t
      rw [mem_neighborFinset, mem_neighborFinset, moveEdge_adj]
      constructor
      · rintro (⟨hadj, _⟩ | ⟨heq, _⟩)
        · exact hadj
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (hvx rfl).elim
          · exact (hvy rfl).elim
      · intro hadj
        left
        refine ⟨hadj, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hvu rfl
        · exact hvx rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_v,
      SimpleGraph.card_neighborFinset_eq_degree]

private lemma minimizer_isStarLikeTree {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hMin : IsMinSomborIn (fun G : SimpleGraph V ↦ G.Connected ∧
      let _ := Classical.decRel G.Adj; G.maxDegree = Δ) H) :
    IsStarLikeTree H := by
  classical
  have hT : H.IsTree := minimizer_isTree hMin
  have hMin' := (isMinSomborIn_def _ H).mp hMin
  have hMax : H.maxDegree = Δ := by convert hMin'.1.2
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨w, hw_eq⟩ := H.exists_maximal_degree_vertex
  have hdegw : H.degree w = Δ := hw_eq.symm.trans hMax
  rw [isStarLikeTree_def]
  refine ⟨hT, w, by omega, ?_⟩
  by_contra hnotUniq
  push Not at hnotUniq
  obtain ⟨u₀, hu₀_deg, hu₀_ne⟩ := hnotUniq
  -- Pick `u ≠ w` with `3 ≤ H.degree u` maximizing `H.dist w u`.
  let S : Finset V := Finset.univ.filter (fun v : V ↦ v ≠ w ∧ 3 ≤ H.degree v)
  have hS_ne : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_ne, hu₀_deg⟩⟩
  obtain ⟨u, huS, hu_max⟩ := Finset.exists_max_image S (H.dist w) hS_ne
  obtain ⟨huw, hdu⟩ := (Finset.mem_filter.mp huS).2
  -- Show `u` has at least two distinct children in the tree rooted at `w`.
  have hchildren_eq : hT.childrenFinset w u = (H.neighborFinset u).erase (hT.treeParent w u) := by
    ext v
    rw [hT.mem_childrenFinset_iff, Finset.mem_erase, mem_neighborFinset]
    constructor
    · intro hch
      refine ⟨fun hvp ↦ ?_, hch.adj⟩
      have hpar := hT.isChild_treeParent huw
      have h1 := hch.vertexLength_eq
      have h2 := hpar.vertexLength_eq
      rw [hvp] at h1
      omega
    · rintro ⟨hvp, huv⟩
      rcases (hT.adj_iff_isChild_or_isChild (o := w)).mp huv with hch | hpar'
      · exact hch
      · exact (hvp ((hT.isAncestor_treeParent_of_isChild hpar').symm)).elim
  have hpar_mem : hT.treeParent w u ∈ H.neighborFinset u :=
    (H.mem_neighborFinset u _).mpr (hT.adj_treeParent huw).symm
  have hch_card : 2 ≤ (hT.childrenFinset w u).card := by
    rw [hchildren_eq, Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨x₁, hx₁_mem, x₂, hx₂_mem, hx₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (hT.childrenFinset w u).card)
  have h₁ : hT.IsChild w u x₁ := hT.mem_childrenFinset_iff.mp hx₁_mem
  have h₂ : hT.IsChild w u x₂ := hT.mem_childrenFinset_iff.mp hx₂_mem
  -- `x₁` is strictly farther from `w` than `u`, so `H.degree x₁ ∈ {1, 2}`.
  have hdx₁ : H.degree x₁ = 1 ∨ H.degree x₁ = 2 := by
    have hlt : H.dist w u < H.dist w x₁ := by
      have := h₁.vertexLength_eq
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
      omega
    have hle2 : H.degree x₁ ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ H.degree x₁ := by omega
      have hmem : x₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, h₁.ne_root, h3⟩
      have := hu_max x₁ hmem
      omega
    have hpos : 1 ≤ H.degree x₁ := degree_pos_of_connected_of_ne hT.connected h₁.ne_root
    omega
  -- Pick `y₂` in the sector of `x₂` maximizing `H.dist w y₂`; it is a leaf with parent `z`.
  let sec₂ : Finset V := Finset.univ.filter (fun v : V ↦ v ∈ hT.sector w x₂)
  have hsec₂_ne : sec₂.Nonempty :=
    ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hT.self_mem_sector w x₂⟩⟩
  obtain ⟨y₂, hy₂_mem, hy₂_max⟩ := Finset.exists_max_image sec₂ (H.dist w) hsec₂_ne
  have hy₂_sec : y₂ ∈ hT.sector w x₂ := (Finset.mem_filter.mp hy₂_mem).2
  have hy₂_anc_x₂ : hT.IsAncestor w x₂ y₂ := hT.mem_sector_iff.mp hy₂_sec
  have hy₂_ne_w : y₂ ≠ w := by
    rintro rfl
    exact h₂.ne_root (hT.isAncestor_root_iff.mp hy₂_anc_x₂)
  have hy₂_ne_u : u ≠ y₂ := fun h ↦ hT.notMem_sector_of_isChild h₂ (h ▸ hy₂_sec)
  have hdisj : Disjoint (hT.sector w x₁) (hT.sector w x₂) :=
    hT.disjoint_sector_of_isChild_ne h₁ h₂ hx₁₂
  have hy₂_nmem₁ : y₂ ∉ hT.sector w x₁ := fun h ↦
    Set.disjoint_left.mp hdisj h hy₂_sec
  have hx₁y₂_ne : x₁ ≠ y₂ := fun h ↦ hy₂_nmem₁ (h ▸ hT.self_mem_sector w x₁)
  have hx₁y₂_nadj : ¬ H.Adj x₁ y₂ := by
    intro hadj
    rcases (hT.adj_iff_isChild_or_isChild (o := w)).mp hadj with hc1 | hc2
    · exact hy₂_nmem₁ (hT.mem_sector_iff.mpr hc1.isAncestor)
    · have hx₁_sec₂ : x₁ ∈ hT.sector w x₂ :=
        hT.mem_sector_iff.mpr (hT.isAncestor_trans hy₂_anc_x₂ hc2.isAncestor)
      exact Set.disjoint_left.mp hdisj (hT.self_mem_sector w x₁) hx₁_sec₂
  let z : V := hT.treeParent w y₂
  have hzy₂ : hT.IsChild w z y₂ := hT.isChild_treeParent hy₂_ne_w
  have hdy₂ : H.degree y₂ = 1 := by
    have hnb : H.neighborFinset y₂ = {z} := by
      ext v
      rw [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hv
        rcases (hT.adj_iff_isChild_or_isChild (o := w)).mp hv with hch | hpar
        · exfalso
          have hv_sec : v ∈ sec₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            hT.mem_sector_iff.mpr (hT.isAncestor_trans hy₂_anc_x₂ hch.isAncestor)⟩
          have hle := hy₂_max v hv_sec
          have hgt := hch.vertexLength_eq
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hgt
          omega
        · exact (hT.isAncestor_treeParent_of_isChild hpar).symm
      · rintro rfl; exact hzy₂.adj.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hdz : 2 ≤ H.degree z := by
    by_cases hzu : z = u
    · rw [hzu]; omega
    · have hz_ne_w : z ≠ w := by
        intro hzw
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hy₂_ne_w).mp hy₂_anc_x₂ with
          rfl | hanc
        · exact hzu (hT.isAncestor_treeParent_of_isChild h₂)
        · change hT.IsAncestor w x₂ z at hanc
          rw [hzw] at hanc
          exact h₂.ne_root (hT.isAncestor_root_iff.mp hanc)
      have hpar_z : hT.IsChild w (hT.treeParent w z) z := hT.isChild_treeParent hz_ne_w
      have hne_nb : hT.treeParent w z ≠ y₂ := by
        intro heq
        have h1 := hpar_z.vertexLength_eq
        have h2 := hzy₂.vertexLength_eq
        rw [heq] at h1
        omega
      have hpair : ({hT.treeParent w z, y₂} : Finset V) ⊆ H.neighborFinset z := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [mem_neighborFinset]
        rcases hv with rfl | rfl
        · exact hpar_z.adj.symm
        · exact hzy₂.adj
      have hle := Finset.card_le_card hpair
      rw [Finset.card_pair hne_nb, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle
  -- Apply `moveEdge H u x₁ y₂` and contradict minimality of `H`.
  let H' : SimpleGraph V := moveEdge H u x₁ y₂
  have hSO_lt : H'.somborIndex < H.somborIndex :=
    somborIndex_moveEdge_lt_of_degrees H h₁.adj hzy₂.adj.symm hdu hdx₁ hdy₂ hdz
      hx₁y₂_ne hx₁y₂_nadj hy₂_ne_u
  have hConn' : H'.Connected := moveEdge_connected_of_isTree hT h₁ hx₁y₂_ne hy₂_nmem₁
  obtain ⟨hdu', hdy₂', _, hdother'⟩ :=
    moveEdge_degrees_summary H h₁.adj hx₁y₂_ne hx₁y₂_nadj hy₂_ne_u
  have hdeg_le' : ∀ v : V, H'.degree v ≤ Δ := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu
      have h1 := (H.degree_le_maxDegree v).trans hMax.le
      change (moveEdge H v x₁ y₂).degree v ≤ Δ
      rw [hdu']
      omega
    · by_cases hvy : v = y₂
      · subst hvy
        change (moveEdge H u x₁ v).degree v ≤ Δ
        rw [hdy₂', hdy₂]
        omega
      · rw [hdother' v hvu hvy]
        exact (H.degree_le_maxDegree v).trans hMax.le
  have hdegw' : H'.degree w = Δ := by
    rw [hdother' w huw.symm hy₂_ne_w.symm, hdegw]
  have hMax' : H'.maxDegree = Δ := maxDegree_eq_of_forall_le_of_exists hdeg_le' hdegw'
  have hH'_in : H'.Connected ∧ (let _ := Classical.decRel H'.Adj; H'.maxDegree = Δ) :=
    ⟨hConn', by convert hMax'⟩
  have hle_SO : H.somborIndex ≤ H'.somborIndex := hMin'.2 H' hH'_in
  linarith

private lemma exists_min_sombor_with_maxDegree {Δ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hMax : G.maxDegree = Δ) :
    ∃ H : SimpleGraph V,
      let _ := Classical.decRel H.Adj
      IsMinSomborIn (fun K : SimpleGraph V ↦ K.Connected ∧
        let _ := Classical.decRel K.Adj; K.maxDegree = Δ) H := by
  classical
  let P : SimpleGraph V → Prop := fun K ↦
    K.Connected ∧ (let _ := Classical.decRel K.Adj; K.maxDegree = Δ)
  let S : Finset (SimpleGraph V) := Finset.univ.filter P
  have hG_mem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hConn, by convert hMax⟩
  obtain ⟨H, hHS, hH_min⟩ :=
    Finset.exists_min_image S (fun K ↦ let _ := Classical.decRel K.Adj; K.somborIndex) ⟨G, hG_mem⟩
  refine ⟨H, (isMinSomborIn_def _ H).mpr ⟨(Finset.mem_filter.mp hHS).2, fun K _ hKP ↦ ?_⟩⟩
  have hK_mem : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ K, hKP⟩
  have hle := hH_min K hK_mem
  convert hle

private lemma starLike_center_eq_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSL : IsStarLikeTree G) {Δ : ℕ} (hMax : G.maxDegree = Δ) :
    ∃ w : V, G.degree w = Δ := by
  have : Nonempty V := ((isStarLikeTree_def G).mp hSL).1.connected.nonempty
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  exact ⟨w, hw.symm.trans hMax⟩

private lemma theta_two_sub_theta_pos {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    0 < theta 2 - theta (Δ : ℝ) := by
  have hlt : (2 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 2 < Δ)
  have hanti := strictAntiOn_theta (by norm_num : (2 : ℝ) ∈ Set.Ici (0 : ℝ))
    (Nat.cast_nonneg Δ) hlt
  linarith

end MinimizerStructure

/-! ### 3. Theorem 2.2 (i) and (ii) (`e01`, `e02`, `main.tex:176-210`) -/

section Theorem22

variable {V : Type*} [Fintype V]

/-- **Theorem 2.2 (i) (`e01`, `main.tex:180-184`)**: Let `G` be a connected graph of order
`n = Fintype.card V` with maximum degree `Δ = G.maxDegree ≥ 3` satisfying `2 * Δ ≤ n - 1`. Then
`Δ * (√(Δ² + 4) + √5) + 2 * (n - 2 * Δ - 1) * √2 ≤ SO(G)`, with equality if and only if `G` is a
star-like tree with a vertex `w` of degree `Δ` all of whose neighbors have degree `2`. -/
theorem min_somborIndex_maxDegree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hΔ : 3 ≤ G.maxDegree)
    (hle : 2 * G.maxDegree ≤ Fintype.card V - 1) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
      2 * ((n : ℝ) - 2 * (Δ : ℝ) - 1) * Real.sqrt 2 ≤ G.somborIndex ∧
    (G.somborIndex =
      (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
        2 * ((n : ℝ) - 2 * (Δ : ℝ) - 1) * Real.sqrt 2 ↔
      IsStarLikeTree G ∧ ∃ w : V, G.degree w = Δ ∧
        ∀ u ∈ G.neighborFinset w, G.degree u = 2) := by
  classical
  intro n Δ
  have hn_pos : 1 ≤ n := by omega
  have hcast_rem : ((n - 1 - 2 * Δ : ℕ) : ℝ) = (n : ℝ) - 2 * (Δ : ℝ) - 1 := by
    rw [Nat.cast_sub hle, Nat.cast_sub hn_pos]
    push_cast
    ring
  let B : ℝ := (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
    2 * ((n - 1 - 2 * Δ : ℕ) : ℝ) * Real.sqrt 2
  have hB_eq : B = (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
      2 * ((n : ℝ) - 2 * (Δ : ℝ) - 1) * Real.sqrt 2 := by
    dsimp only [B]; rw [hcast_rem]
  have hθ_pos : 0 < theta 2 - theta (Δ : ℝ) := theta_two_sub_theta_pos hΔ
  have hbound_all : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.Connected → K.maxDegree = Δ → B ≤ K.somborIndex := by
    intro K _ hKConn hKMax
    obtain ⟨H, hHmin⟩ := exists_min_sombor_with_maxDegree K hKConn hKMax
    have hH_SL : IsStarLikeTree H := minimizer_isStarLikeTree hΔ hHmin
    have hHmin' := (isMinSomborIn_def _ H).mp hHmin
    have hH_Max : H.maxDegree = Δ := by convert hHmin'.1.2
    obtain ⟨w, hw⟩ := starLike_center_eq_maxDegree hH_SL hH_Max
    have hform := (somborIndex_starLikeTree_eq H hH_SL (by omega : 3 ≤ H.degree w)).2
    have hK_ge : H.somborIndex ≤ K.somborIndex := by
      have := hHmin'.2 K ⟨hKConn, by convert hKMax⟩
      convert this
    set k := ((H.neighborFinset w).filter H.IsPendant).card
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hB_le_H : B ≤ H.somborIndex := by
      rw [hform, hw, hB_eq]
      have hterm : 0 ≤ (k : ℝ) * (theta 2 - theta (Δ : ℝ)) := mul_nonneg hk_nn hθ_pos.le
      have hring : (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
          2 * ((n : ℝ) - 1 - 2 * (Δ : ℝ)) * Real.sqrt 2 =
          (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
            2 * ((n : ℝ) - 2 * (Δ : ℝ) - 1) * Real.sqrt 2 := by ring
      linarith
    exact hB_le_H.trans hK_ge
  refine ⟨hB_eq ▸ hbound_all G hConn rfl, ⟨fun hEq ↦ ?_, fun ⟨hSL, w, hw, hnb2⟩ ↦ ?_⟩⟩
  · -- Equality implies `G` itself minimizes `SO`, so `G` is a star-like tree with `k = 0`.
    have hGmin : IsMinSomborIn (fun K : SimpleGraph V ↦ K.Connected ∧
        let _ := Classical.decRel K.Adj; K.maxDegree = Δ) G := by
      rw [isMinSomborIn_def]
      refine ⟨⟨hConn, by convert rfl⟩, fun K _ hK ↦ ?_⟩
      have hKMax : K.maxDegree = Δ := by convert hK.2
      have hBK := hbound_all K hK.1 hKMax
      rw [hB_eq] at hBK
      linarith
    have hSL : IsStarLikeTree G := minimizer_isStarLikeTree hΔ hGmin
    obtain ⟨w, hw⟩ := starLike_center_eq_maxDegree hSL rfl
    have hform := (somborIndex_starLikeTree_eq G hSL (by omega : 3 ≤ G.degree w)).2
    set k := ((G.neighborFinset w).filter G.IsPendant).card
    have hk_zero_real : (k : ℝ) * (theta 2 - theta (Δ : ℝ)) = 0 := by
      rw [hform, hw] at hEq
      have hring : (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
          2 * ((n : ℝ) - 1 - 2 * (Δ : ℝ)) * Real.sqrt 2 =
          (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
            2 * ((n : ℝ) - 2 * (Δ : ℝ) - 1) * Real.sqrt 2 := by ring
      linarith
    have hk_zero : k = 0 := by
      have : (k : ℝ) = 0 := (mul_eq_zero.mp hk_zero_real).resolve_right (ne_of_gt hθ_pos)
      exact_mod_cast this
    refine ⟨hSL, w, hw, fun u hu ↦ ?_⟩
    have huw : u ≠ w := ((G.mem_neighborFinset w u).mp hu).ne.symm
    rcases starLike_degree_other_eq_one_or_two hSL (by omega : 3 ≤ G.degree w) huw with h1 | h2
    · exfalso
      have hmem : u ∈ (G.neighborFinset w).filter G.IsPendant :=
        Finset.mem_filter.mpr ⟨hu, SimpleGraph.isPendant_iff.mpr h1⟩
      have hpos : 0 < k := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    · exact h2
  · have hform := (somborIndex_starLikeTree_eq G hSL (by omega : 3 ≤ G.degree w)).2
    have hk0 : ((G.neighborFinset w).filter G.IsPendant).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hp
      have h2 := hnb2 u hu
      have h1 := SimpleGraph.isPendant_iff.mp hp
      omega
    rw [hform, hk0, hw]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    ring

/-- **Theorem 2.2 (ii) (`e02`, `main.tex:187-191`)**: Let `G` be a connected graph of order
`n = Fintype.card V` with maximum degree `Δ = G.maxDegree ≥ 3` satisfying `n - 1 < 2 * Δ`. Then
`(n - 1 - Δ) * (√(Δ² + 4) + √5) + (2 * Δ - n + 1) * √(Δ² + 1) ≤ SO(G)`, with equality if and only
if `G` is a star-like tree with a vertex `w` of degree `Δ` having exactly `2 * Δ - n + 1` pendent
neighbors. -/
theorem min_somborIndex_maxDegree_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hΔ : 3 ≤ G.maxDegree)
    (hgt : Fintype.card V - 1 < 2 * G.maxDegree) :
    let n := Fintype.card V
    let Δ := G.maxDegree
    ((n : ℝ) - 1 - (Δ : ℝ)) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
      (2 * (Δ : ℝ) - (n : ℝ) + 1) * Real.sqrt ((Δ : ℝ) ^ 2 + 1) ≤ G.somborIndex ∧
    (G.somborIndex =
      ((n : ℝ) - 1 - (Δ : ℝ)) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
        (2 * (Δ : ℝ) - (n : ℝ) + 1) * Real.sqrt ((Δ : ℝ) ^ 2 + 1) ↔
      IsStarLikeTree G ∧ ∃ w : V, G.degree w = Δ ∧
        ((G.neighborFinset w).filter G.IsPendant).card = 2 * Δ - n + 1) := by
  classical
  intro n Δ
  let B : ℝ := ((n : ℝ) - 1 - (Δ : ℝ)) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
    (2 * (Δ : ℝ) - (n : ℝ) + 1) * Real.sqrt ((Δ : ℝ) ^ 2 + 1)
  have hθ_pos : 0 < theta 2 - theta (Δ : ℝ) := theta_two_sub_theta_pos hΔ
  have hn_ge4 : 4 ≤ n := by
    have : Nonempty V := hConn.nonempty
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    have hsub : G.neighborFinset w ⊆ Finset.univ.erase w := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w u).mp hu).ne.symm, Finset.mem_univ u⟩
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ] at hle
    omega
  have hn_le_2Δ : n ≤ 2 * Δ := by omega
  have hdiff_id : ∀ k : ℕ,
      (k : ℝ) * (theta 2 - theta (Δ : ℝ)) +
        (Δ : ℝ) * (Real.sqrt ((Δ : ℝ) ^ 2 + 4) + Real.sqrt 5) +
        2 * ((n : ℝ) - 1 - 2 * (Δ : ℝ)) * Real.sqrt 2 =
      B + ((k : ℝ) - (2 * (Δ : ℝ) - (n : ℝ) + 1)) * (theta 2 - theta (Δ : ℝ)) := by
    intro k
    dsimp only [B]
    rw [theta_two, theta_apply]
    ring
  have hbound_all : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.Connected → K.maxDegree = Δ → B ≤ K.somborIndex := by
    intro K _ hKConn hKMax
    obtain ⟨H, hHmin⟩ := exists_min_sombor_with_maxDegree K hKConn hKMax
    have hH_SL : IsStarLikeTree H := minimizer_isStarLikeTree hΔ hHmin
    have hHmin' := (isMinSomborIn_def _ H).mp hHmin
    have hH_Max : H.maxDegree = Δ := by convert hHmin'.1.2
    obtain ⟨w, hw⟩ := starLike_center_eq_maxDegree hH_SL hH_Max
    obtain ⟨hk_lb, hform⟩ := somborIndex_starLikeTree_eq H hH_SL (by omega : 3 ≤ H.degree w)
    have hK_ge : H.somborIndex ≤ K.somborIndex := by
      have := hHmin'.2 K ⟨hKConn, by convert hKMax⟩
      convert this
    set k := ((H.neighborFinset w).filter H.IsPendant).card
    have hk_ge_nat : 2 * Δ - n + 1 ≤ k := by omega
    have hk_ge_real : 2 * (Δ : ℝ) - (n : ℝ) + 1 ≤ (k : ℝ) := by
      have hcast : ((2 * Δ - n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_nat
      rw [Nat.cast_add, Nat.cast_sub hn_le_2Δ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
      exact hcast
    have hB_le_H : B ≤ H.somborIndex := by
      rw [hform, hw, hdiff_id k]
      have hterm : 0 ≤ ((k : ℝ) - (2 * (Δ : ℝ) - (n : ℝ) + 1)) * (theta 2 - theta (Δ : ℝ)) :=
        mul_nonneg (by linarith) hθ_pos.le
      linarith
    exact hB_le_H.trans hK_ge
  refine ⟨hbound_all G hConn rfl, ⟨fun hEq ↦ ?_, fun ⟨hSL, w, hw, hk_eq⟩ ↦ ?_⟩⟩
  · have hGmin : IsMinSomborIn (fun K : SimpleGraph V ↦ K.Connected ∧
        let _ := Classical.decRel K.Adj; K.maxDegree = Δ) G := by
      rw [isMinSomborIn_def]
      refine ⟨⟨hConn, by convert rfl⟩, fun K _ hK ↦ ?_⟩
      have hKMax : K.maxDegree = Δ := by convert hK.2
      have hBK := hbound_all K hK.1 hKMax
      linarith
    have hSL : IsStarLikeTree G := minimizer_isStarLikeTree hΔ hGmin
    obtain ⟨w, hw⟩ := starLike_center_eq_maxDegree hSL rfl
    have hform := (somborIndex_starLikeTree_eq G hSL (by omega : 3 ≤ G.degree w)).2
    set k := ((G.neighborFinset w).filter G.IsPendant).card
    rw [hform, hw, hdiff_id k] at hEq
    have hmul0 : ((k : ℝ) - (2 * (Δ : ℝ) - (n : ℝ) + 1)) * (theta 2 - theta (Δ : ℝ)) = 0 := by
      linarith
    have hk_real : (k : ℝ) = 2 * (Δ : ℝ) - (n : ℝ) + 1 := by
      have := (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hθ_pos)
      linarith
    have hk_nat : k = 2 * Δ - n + 1 := by
      have hcast : (k : ℝ) = ((2 * Δ - n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hn_le_2Δ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        exact hk_real
      exact_mod_cast hcast
    exact ⟨hSL, w, hw, hk_nat⟩
  · have hform := (somborIndex_starLikeTree_eq G hSL (by omega : 3 ≤ G.degree w)).2
    rw [hform, hw, hdiff_id _, hk_eq]
    rw [Nat.cast_add, Nat.cast_sub hn_le_2Δ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

end Theorem22

/-! ### 4. Non-Vacuity Witnesses for Theorem 2.2 (i) and (ii) -/

section NonVacuity

/-- Concrete 7-vertex star-like tree witnessing Theorem 2.2 (i) (`n = 7`, `Δ = 3`, `k = 0`):
center `0` adjacent to `1, 2, 3`, with paths `1 - 4`, `2 - 5`, `3 - 6`. -/
@[expose]
def starLikeWitnessLe : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
    (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `starLikeWitnessLe`. -/
local instance instDecidableRelStarLikeWitnessLe : DecidableRel starLikeWitnessLe.Adj := by
  intro u v; unfold starLikeWitnessLe; infer_instance

/-- Concrete 5-vertex star-like tree witnessing Theorem 2.2 (ii) (`n = 5`, `Δ = 3`, `k = 2`):
center `0` adjacent to `1, 2, 3`, with `1 - 4`. -/
@[expose]
def starLikeWitnessGt : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `starLikeWitnessGt`. -/
local instance instDecidableRelStarLikeWitnessGt : DecidableRel starLikeWitnessGt.Adj := by
  intro u v; unfold starLikeWitnessGt; infer_instance

private lemma starLikeWitnessLe_connected : starLikeWitnessLe.Connected := by
  have hall : ∀ v : Fin 7, starLikeWitnessLe.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : starLikeWitnessLe.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : starLikeWitnessLe.Adj 1 4))
    · exact (SimpleGraph.Adj.reachable (by decide : starLikeWitnessLe.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : starLikeWitnessLe.Adj 2 5))
    · exact (SimpleGraph.Adj.reachable (by decide : starLikeWitnessLe.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : starLikeWitnessLe.Adj 3 6))
  exact ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩

private lemma starLikeWitnessGt_connected : starLikeWitnessGt.Connected := by
  have hall : ∀ v : Fin 5, starLikeWitnessGt.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : starLikeWitnessGt.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : starLikeWitnessGt.Adj 1 4))
  exact ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩

/-- Non-vacuity witness for **Theorem 2.2 (i)**: `starLikeWitnessLe` on `Fin 7` satisfies all
hypotheses and attains equality in `min_somborIndex_maxDegree_le`. -/
theorem min_somborIndex_maxDegree_le_nonvacuous :
    starLikeWitnessLe.Connected ∧
    3 ≤ starLikeWitnessLe.maxDegree ∧
    2 * starLikeWitnessLe.maxDegree ≤ Fintype.card (Fin 7) - 1 ∧
    IsStarLikeTree starLikeWitnessLe ∧
    (∃ w : Fin 7, starLikeWitnessLe.degree w = starLikeWitnessLe.maxDegree ∧
      ∀ u ∈ starLikeWitnessLe.neighborFinset w, starLikeWitnessLe.degree u = 2) := by
  have hConn : starLikeWitnessLe.Connected := starLikeWitnessLe_connected
  have hMax : starLikeWitnessLe.maxDegree = 3 := by decide
  have hE : Nat.card starLikeWitnessLe.edgeSet + 1 = Nat.card (Fin 7) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Set.toFinset_card starLikeWitnessLe.edgeSet]
    decide
  have hTree : starLikeWitnessLe.IsTree :=
    (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hConn, hE⟩
  have hUniq : ∃! w : Fin 7, 3 ≤ starLikeWitnessLe.degree w := by
    refine ⟨0, by decide, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    all_goals exact absurd hv (by decide)
  have hSL : IsStarLikeTree starLikeWitnessLe := (isStarLikeTree_def _).mpr ⟨hTree, hUniq⟩
  refine ⟨hConn, by omega, by simp [hMax], hSL, ⟨0, by decide, by decide⟩⟩

/-- Non-vacuity witness for **Theorem 2.2 (ii)**: `starLikeWitnessGt` on `Fin 5` satisfies all
hypotheses and attains equality in `min_somborIndex_maxDegree_gt`. -/
theorem min_somborIndex_maxDegree_gt_nonvacuous :
    starLikeWitnessGt.Connected ∧
    3 ≤ starLikeWitnessGt.maxDegree ∧
    Fintype.card (Fin 5) - 1 < 2 * starLikeWitnessGt.maxDegree ∧
    IsStarLikeTree starLikeWitnessGt ∧
    (∃ w : Fin 5, starLikeWitnessGt.degree w = starLikeWitnessGt.maxDegree ∧
      ((starLikeWitnessGt.neighborFinset w).filter starLikeWitnessGt.IsPendant).card =
        2 * starLikeWitnessGt.maxDegree - Fintype.card (Fin 5) + 1) := by
  have hConn : starLikeWitnessGt.Connected := starLikeWitnessGt_connected
  have hMax : starLikeWitnessGt.maxDegree = 3 := by decide
  have hE : Nat.card starLikeWitnessGt.edgeSet + 1 = Nat.card (Fin 5) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Set.toFinset_card starLikeWitnessGt.edgeSet]
    decide
  have hTree : starLikeWitnessGt.IsTree :=
    (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hConn, hE⟩
  have hUniq : ∃! w : Fin 5, 3 ≤ starLikeWitnessGt.degree w := by
    refine ⟨0, by decide, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    all_goals exact absurd hv (by decide)
  have hSL : IsStarLikeTree starLikeWitnessGt := (isStarLikeTree_def _).mpr ⟨hTree, hUniq⟩
  refine ⟨hConn, by omega, by simp [hMax], hSL, ⟨0, by decide, by decide⟩⟩

end NonVacuity

end Papers.arxiv_2305_04554

end
