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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.MaxCutDefs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# MaxCut on Regular Bipartite Graphs (Section 4.1)

This module formalizes Section 4.1 of arXiv:2304.12872: Claim 1, Claim 2, Claim 3, and Lemma 4.2.

## Main results

- `Papers.arxiv_2304_12872.even_card_of_isRegularOfDegree_bipartite` and
  `uncutSideCard_sub_eq_mul_degree`:
  balanced bipartition and the double-counting identity `r_L - r_R = d * (n / 2 - n_R)`.
- `Papers.arxiv_2304_12872.claim1_regular_bipartite_n_mul_alphaT` (Section 4.1, Claim 1):
  for a connected `d`-regular bipartite graph (`d ≥ 1`), `1 ≤ l ≤ d` and `n · α_T = 4l / d`.
- `Papers.arxiv_2304_12872.claim3_minimal_separator_of_half_degree` and
  `claim3_regular_counting_contradiction` (Section 4.1, Claim 3):
  when `l = d / 2` and a vertex `v` of degree `d` is flippable, `v` is a cut-vertex separating
  its cut and uncut neighbors; for `d`-regular graphs, quadrant edge counting yields `False`.
- `Papers.arxiv_2304_12872.claim2_regular_bipartite_gap_eq_degree`
  (Section 4.1, Claim 2):
  if `0 < d_max(G_loc)`, then `d` is even, `l = d`, and `n · α_T = 4`.
- `Papers.arxiv_2304_12872.flippableVerts_structure_regular_bipartite`:
  always `|(flippableVerts G x)| ≤ 4`, and equality forces `d ∈ {2, 4}` with all uncut edges
  joining two flippable vertices in one bipartition class to two in the other.
- `Papers.arxiv_2304_12872.lemma_noac_maxDegree_lt_four` (Section 4.1, Lemma 4.2):
  always `d_max(G_loc) ≤ 4`, and if `d ∉ {2, 4}` then `d_max(G_loc) < 4`, `d_max(G_loc) < n · α_T`,
  and `d_max(G_loc) < (n - 1) · α_T`.
-/

public section

namespace Papers.arxiv_2304_12872

open scoped BigOperators
open SimpleGraph

private lemma card_filter_add_not_reg {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬ p a).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ a ∈ s, (if p a then 1 else 0) + (if ¬ p a then 1 else 0) = 1 := fun a _ ↦ by
    by_cases h : p a <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

section RegularBipartiteCounting

variable {V : Type*} [Fintype V]

/-- Edge count of a `d`-regular graph: `2 * |E(G)| = d * |V|`. -/
theorem two_mul_card_edges_of_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = d * Fintype.card V := by
  have h := sum_degrees_eq_twice_card_edges G
  have hsum : ∑ v : V, G.degree v = Fintype.card V * d := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum, mul_comm] at h
  exact h.symm

/-- In any finite `d`-regular bipartite graph with `d ≥ 1`, both bipartition classes have equal
size and `2 * d ≤ |V|`, so `|V|` is even. -/
theorem even_card_and_two_mul_le_of_regular_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    Even (Fintype.card V) ∧ (Nonempty V → 2 * d ≤ Fintype.card V) := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  classical
  have hcover : ∀ v : V, v ∈ s ∨ v ∈ t := by
    intro v
    have hdeg : 0 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, hreg v]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
    rcases hst.mem_of_adj ((mem_neighborFinset G v w).mp hw) with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact Or.inl hv
    · exact Or.inr hv
  let sF : Finset V := Finset.univ.filter (fun v ↦ v ∈ s)
  let tF : Finset V := Finset.univ.filter (fun v ↦ v ∈ t)
  have hdisj : Disjoint sF tF := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp hv1).2
      (Finset.mem_filter.mp hv2).2
  have hunion : sF ∪ tF = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sF, tF]
    exact hcover v
  have hcard : Fintype.card V = sF.card + tF.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hstF : G.IsBipartiteWith (sF : Set V) (tF : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun u w hadj ↦ ?_⟩
    rcases hst.mem_of_adj hadj with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact Or.inl ⟨by simp [sF, hu], by simp [tF, hw]⟩
    · exact Or.inr ⟨by simp [tF, hu], by simp [sF, hw]⟩
  have hsum_eq : ∑ v ∈ sF, G.degree v = ∑ w ∈ tF, G.degree w :=
    isBipartiteWith_sum_degrees_eq hstF
  have hs_sum : ∑ v ∈ sF, G.degree v = sF.card * d := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
  have ht_sum : ∑ w ∈ tF, G.degree w = tF.card * d := by
    rw [Finset.sum_congr rfl fun w _ ↦ hreg w, Finset.sum_const, smul_eq_mul]
  rw [hs_sum, ht_sum] at hsum_eq
  have hs_eq_t : sF.card = tF.card := Nat.eq_of_mul_eq_mul_right (by omega) hsum_eq
  refine ⟨⟨sF.card, by omega⟩, fun ⟨v⟩ ↦ ?_⟩
  rcases hcover v with hvs | hvt
  · have hle_t : d ≤ tF.card := by
      rw [← hreg v]; exact isBipartiteWith_degree_le hstF (by simp [sF, hvs])
    omega
  · have hle_s : d ≤ sF.card := by
      rw [← hreg v]; exact isBipartiteWith_degree_le' hstF (by simp [tF, hvt])
    omega

/-- Edge-counting identity for `d`-regular bipartite graphs (Section 4.1, L314–L317):
`r_L - r_R = d * (n / 2 - n_R)` in `ℤ`. -/
theorem uncutSideCard_sub_eq_mul_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) (x : V → Bool) :
    (uncutSideCard G x false : ℤ) - (uncutSideCard G x true : ℤ) =
      (d : ℤ) * ((Fintype.card V / 2 : ℤ) -
        ((Finset.univ.filter (fun v ↦ x v = true)).card : ℤ)) := by
  have hL := sum_degree_side_eq G x false
  have hR := sum_degree_side_eq G x true
  have hL_deg : ∑ v ∈ Finset.univ.filter (fun v ↦ x v = false), G.degree v =
      (Finset.univ.filter (fun v ↦ x v = false)).card * d := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
  have hR_deg : ∑ v ∈ Finset.univ.filter (fun v ↦ x v = true), G.degree v =
      (Finset.univ.filter (fun v ↦ x v = true)).card * d := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
  rw [hL_deg] at hL
  rw [hR_deg] at hR
  have hpart : (Finset.univ.filter (fun v ↦ x v = false)).card +
      (Finset.univ.filter (fun v ↦ x v = true)).card = Fintype.card V := by
    have heq : (Finset.univ.filter fun v : V ↦ x v = true) =
        (Finset.univ.filter fun v : V ↦ ¬ x v = false) := by
      ext v; simp only [Finset.mem_filter]; cases x v <;> simp
    rw [heq, card_filter_add_not_reg, Finset.card_univ]
  obtain ⟨⟨m, hm⟩, _⟩ := even_card_and_two_mul_le_of_regular_bipartite hd hreg hbip
  have hhalf : (Fintype.card V / 2 : ℤ) = (m : ℤ) := by omega
  have hL_Z : ((Finset.univ.filter (fun v ↦ x v = false)).card : ℤ) * d =
      2 * (uncutSideCard G x false : ℤ) + (cutCard G x : ℤ) := by exact_mod_cast hL
  have hR_Z : ((Finset.univ.filter (fun v ↦ x v = true)).card : ℤ) * d =
      2 * (uncutSideCard G x true : ℤ) + (cutCard G x : ℤ) := by exact_mod_cast hR
  have hpart_Z : ((Finset.univ.filter (fun v ↦ x v = false)).card : ℤ) +
      ((Finset.univ.filter (fun v ↦ x v = true)).card : ℤ) = 2 * (m : ℤ) := by
    have : (Finset.univ.filter (fun v ↦ x v = false)).card +
        (Finset.univ.filter (fun v ↦ x v = true)).card = 2 * m := by omega
    exact_mod_cast this
  rw [hhalf]
  nlinarith

end RegularBipartiteCounting

section ClaimsAndLemma

variable {V : Type*} [Fintype V]

/-- **Section 4.1, Claim 3 — Minimal Separator Property**:
Let `G` be a bipartite graph, `x : V → Bool` a configuration with `l > 0` uncut edges,
and `v : V` a vertex of degree `2 * l` whose flip preserves `uncutCard` (equivalently
`uncutDeg G x v = l`). Then:
1. `v` has `l` neighbors on each side (`uncutDeg G x v = l` and `cutDeg G x v = l`),
2. every edge of `G` not incident to `v` is cut by `x`, and
3. no walk in `G - v` connects `cutNeighbors G x v` to `uncutNeighbors G x v`; consequently
   `G - v` is disconnected (so `v` is a cut-vertex / minimal separator of `G`). -/
theorem claim3_minimal_separator_of_half_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {x : V → Bool} {l : ℕ} (hl : 0 < l)
    (huncut : uncutCard G x = l) {v : V} (hdeg : G.degree v = 2 * l)
    (hflip : v ∈ flippableVerts G x) :
    uncutDeg G x v = l ∧
    cutDeg G x v = l ∧
    (∀ a b : V, a ≠ v → b ≠ v → G.Adj a b → x a ≠ x b) ∧
    (∀ a ∈ cutNeighbors G x v, ∀ b ∈ uncutNeighbors G x v,
      ∀ (ha : a ≠ v) (hb : b ≠ v),
        ¬ (G.induce {w : V | w ≠ v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩) ∧
    ¬ (G.induce {w : V | w ≠ v}).Connected := by
  classical
  have hu_deg : uncutDeg G x v = l := by
    have := (mem_flippableVerts_iff G x v).mp hflip; omega
  have hc_deg : cutDeg G x v = l := by
    have := uncutDeg_add_cutDeg G x v; omega
  have hinc_sub : (uncutNeighbors G x v).image (fun w ↦ s(v, w)) ⊆ uncutEdges G x := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨w, hw, rfl⟩ := he
    rw [mem_uncutNeighbors_iff] at hw
    rw [mem_uncutEdges_iff, mem_edgeFinset]
    exact ⟨hw.1, (isCutEdge_eq_false_iff x v w).mpr hw.2.symm⟩
  have hinc_card : ((uncutNeighbors G x v).image (fun w ↦ s(v, w))).card = l := by
    rw [Finset.card_image_of_injOn]
    · rw [← uncutDeg_eq]; exact hu_deg
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe, mem_uncutNeighbors_iff] at hw₁ hw₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact ((G.ne_of_adj hw₂.1) h1).elim
  have hall_inc : (uncutNeighbors G x v).image (fun w ↦ s(v, w)) = uncutEdges G x :=
    Finset.eq_of_subset_of_card_le hinc_sub (by rw [hinc_card, ← uncutCard_eq]; exact huncut.le)
  have hcut_away : ∀ a b : V, a ≠ v → b ≠ v → G.Adj a b → x a ≠ x b := by
    intro a b ha hb hadj hsame
    have hmem : s(a, b) ∈ uncutEdges G x := by
      rw [mem_uncutEdges_iff, mem_edgeFinset]
      exact ⟨hadj, (isCutEdge_eq_false_iff x a b).mpr hsame⟩
    rw [← hall_inc, Finset.mem_image] at hmem
    obtain ⟨w, _, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha h1.symm
    · exact hb h1.symm
  have hwalk_parity : ∀ {a b : {w : V | w ≠ v}} (p : (G.induce {w : V | w ≠ v}).Walk a b),
      Even p.length ↔ x a.1 = x b.1 := by
    intro a b p
    induction p with
    | nil => simp
    | @cons p₁ p₂ p₃ hadj _ ih =>
      have hne : x p₁.1 ≠ x p₂.1 := hcut_away p₁.1 p₂.1 p₁.2 p₂.2 hadj
      simp only [Walk.length_cons, Nat.even_add_one, ih]
      cases h1 : x p₁.1 <;> cases h2 : x p₂.1 <;> cases h3 : x p₃.1 <;> simp_all
  have hno_reach : ∀ a ∈ cutNeighbors G x v, ∀ b ∈ uncutNeighbors G x v,
      ∀ (ha : a ≠ v) (hb : b ≠ v),
        ¬ (G.induce {w : V | w ≠ v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a ha b hb ha_ne hb_ne ⟨p⟩
    rw [mem_cutNeighbors_iff] at ha
    rw [mem_uncutNeighbors_iff] at hb
    have hodd : ¬ Even p.length := by
      rw [hwalk_parity p]
      intro hab
      exact ha.2 (hab.trans hb.2)
    let q : G.Walk a b := p.map (Embedding.induce {w : V | w ≠ v}).toHom
    let cyc : G.Walk v v := Walk.cons ha.1 (q.concat hb.1.symm)
    have hcyc_even : Even cyc.length :=
      (isBipartite_iff_forall_walk_even_length.mp hbip) v cyc
    have hq_len : q.length = p.length := Walk.length_map _ p
    have hlen : cyc.length = p.length + 2 := by
      change (q.concat hb.1.symm).length + 1 = p.length + 2
      rw [Walk.length_concat, hq_len]
    rw [hlen] at hcyc_even
    exact hodd (by simpa [Nat.even_add] using hcyc_even)
  have hnot_conn : ¬ (G.induce {w : V | w ≠ v}).Connected := by
    intro hc
    obtain ⟨a, ha⟩ := Finset.card_pos.mp
      (by rw [← cutDeg_eq]; omega : 0 < (cutNeighbors G x v).card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (by rw [← uncutDeg_eq]; omega : 0 < (uncutNeighbors G x v).card)
    have ha_ne : a ≠ v := (G.ne_of_adj ((mem_cutNeighbors_iff G x v a).mp ha).1).symm
    have hb_ne : b ≠ v := (G.ne_of_adj ((mem_uncutNeighbors_iff G x v b).mp hb).1).symm
    exact hno_reach a ha b hb ha_ne hb_ne (hc ⟨a, ha_ne⟩ ⟨b, hb_ne⟩)
  exact ⟨hu_deg, hc_deg, hcut_away, hno_reach, hnot_conn⟩

/-- **Section 4.1, Case `l = d / 2` contradiction (L305–L309)**:
In a `2 * l`-regular bipartite graph (`l > 0`), the quadrant edge-counting equation
`l * (2 * l - 1) + 2 * l * n_DL = 2 * l * n_DR` has no integer solution, so no configuration
with `l = d / 2` uncut edges can have a flippable vertex. -/
theorem claim3_regular_counting_contradiction {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : ℕ} (hl : 0 < l) (hreg : G.IsRegularOfDegree (2 * l)) (hbip : G.IsBipartite)
    {x : V → Bool} (huncut : uncutCard G x = l) {v : V} (hflip : v ∈ flippableVerts G x) :
    False := by
  have ⟨hu_deg, _, hcut_away, hno_reach, _⟩ :=
    claim3_minimal_separator_of_half_degree hbip hl huncut (hreg v) hflip
  classical
  let Gv := G.induce {w : V | w ≠ v}
  let inU : {w : V // w ≠ v} → Prop :=
    fun w ↦ ∃ a : {z : V // z ≠ v}, a.1 ∈ cutNeighbors G x v ∧ Gv.Reachable a w
  let DL : Finset {w : V // w ≠ v} := Finset.univ.filter (fun w ↦ ¬ inU w ∧ x w.1 = x v)
  let DR : Finset {w : V // w ≠ v} := Finset.univ.filter (fun w ↦ ¬ inU w ∧ x w.1 ≠ x v)
  have hD_closed : ∀ {w₁ w₂ : {w : V // w ≠ v}}, ¬ inU w₁ → Gv.Adj w₁ w₂ → ¬ inU w₂ := by
    intro w₁ w₂ h1 hadj ⟨a, ha, hreach⟩
    exact h1 ⟨a, ha, hreach.trans (Adj.reachable hadj.symm)⟩
  have hDR_not_adj_v : ∀ w ∈ DR, ¬ G.Adj v w.1 := by
    intro w hw hadj
    simp only [DR, Finset.mem_filter] at hw
    have hmem_cut : w.1 ∈ cutNeighbors G x v := (mem_cutNeighbors_iff G x v w.1).mpr ⟨hadj, hw.2.2⟩
    exact hw.2.1 ⟨w, hmem_cut, Reachable.refl w⟩
  have hcount : ∑ w ∈ DL, Gv.degree w = ∑ w ∈ DR, Gv.degree w := by
    have hDL_eq : ∑ w ∈ DL, Gv.degree w =
        ∑ w ∈ DL, ∑ u ∈ DR, (if Gv.Adj w u then 1 else 0) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [DL, Finset.mem_filter] at hw
      rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [mem_neighborFinset, Finset.mem_filter, DR, Finset.mem_univ, true_and]
      refine ⟨fun hadj ↦ ⟨⟨hD_closed hw.2.1 hadj, ?_⟩, hadj⟩, fun h ↦ h.2⟩
      have hne := hcut_away w.1 u.1 w.2 u.2 hadj
      rw [hw.2.2] at hne
      exact hne.symm
    have hDR_eq : ∑ u ∈ DR, Gv.degree u =
        ∑ u ∈ DR, ∑ w ∈ DL, (if Gv.Adj w u then 1 else 0) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [DR, Finset.mem_filter] at hu
      rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext w
      simp only [mem_neighborFinset, Finset.mem_filter, DL, Finset.mem_univ, true_and]
      refine ⟨fun hadj ↦ ⟨⟨hD_closed hu.2.1 hadj, ?_⟩, hadj.symm⟩, fun h ↦ h.2.symm⟩
      have hne := hcut_away u.1 w.1 u.2 w.2 hadj
      cases hxw : x w.1 <;> cases hxu : x u.1 <;> cases hxv : x v <;> simp_all
    rw [hDL_eq, Finset.sum_comm, ← hDR_eq]
  have hdeg_Gv : ∀ w : {z : V // z ≠ v},
      Gv.degree w + (if G.Adj v w.1 then 1 else 0) = 2 * l := by
    intro w
    have hreg_w : G.degree w.1 = 2 * l := hreg w.1
    rw [← hreg_w, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hbij : (Gv.neighborFinset w).card = ((G.neighborFinset w.1).erase v).card := by
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
      · intro u hu
        rw [mem_neighborFinset] at hu
        rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨u.2, hu⟩
      · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
      · intro z hz
        rw [Finset.mem_erase, mem_neighborFinset] at hz
        exact ⟨⟨z, hz.1⟩, (mem_neighborFinset _ _ _).mpr hz.2, rfl⟩
    rw [hbij]
    by_cases hadj : G.Adj v w.1
    · have hv_mem : v ∈ G.neighborFinset w.1 := (mem_neighborFinset _ _ _).mpr hadj.symm
      simp only [hadj, ↓reduceIte, Finset.card_erase_add_one hv_mem]
    · have hv_nmem : v ∉ G.neighborFinset w.1 := fun h ↦ hadj ((mem_neighborFinset _ _ _).mp h).symm
      simp only [hadj, ↓reduceIte, Finset.erase_eq_of_notMem hv_nmem, add_zero]
  have hDR_sum : ∑ u ∈ DR, Gv.degree u = 2 * l * DR.card := by
    have h1 : ∀ u ∈ DR, Gv.degree u = 2 * l := by
      intro u hu
      have h := hdeg_Gv u
      simp only [hDR_not_adj_v u hu, ↓reduceIte, add_zero] at h
      exact h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
  let ND : Finset {w : V // w ≠ v} := DL.filter (fun w ↦ G.Adj v w.1)
  have hND_card : ND.card = l := by
    rw [← hu_deg, uncutDeg_eq]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      simp only [ND, DL, Finset.mem_filter] at hw
      exact (mem_uncutNeighbors_iff G x v w.1).mpr ⟨hw.2, hw.1.2.2⟩
    · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
    · intro b hb
      have ⟨hb_adj, hb_same⟩ := (mem_uncutNeighbors_iff G x v b).mp hb
      have hb_ne : b ≠ v := (G.ne_of_adj hb_adj).symm
      have hb_notU : ¬ inU ⟨b, hb_ne⟩ := by
        rintro ⟨a, ha, hreach⟩
        exact hno_reach a.1 ha b hb a.2 hb_ne hreach
      refine ⟨⟨b, hb_ne⟩, ?_, rfl⟩
      simp [ND, DL, hb_notU, hb_same, hb_adj]
  have hDL_sum : ∑ w ∈ DL, Gv.degree w + l = 2 * l * DL.card := by
    have h1 : ∑ w ∈ DL, (Gv.degree w + if G.Adj v w.1 then 1 else 0) = 2 * l * DL.card := by
      rw [Finset.sum_congr rfl fun w _ ↦ hdeg_Gv w, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ w ∈ DL, (if G.Adj v w.1 then 1 else 0) = l := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact hND_card
    omega
  have heq_mul : 2 * l * DR.card + l = 2 * l * DL.card := by
    rw [← hDR_sum, ← hcount, hDL_sum]
  have hdvd : 2 * l ∣ l := by
    refine ⟨DL.card - DR.card, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hle : 2 * l ≤ l := Nat.le_of_dvd hl hdvd
  omega

/-- **Section 4.1, Claim 2 — Core combinatorial statement**:
In any finite `d`-regular bipartite graph `G` (`d ≥ 1`), if a first excited configuration `x`
(`uncutCard G x = firstExcitedGap G`) admits at least one flippable vertex `v`, then `d` is even
and `firstExcitedGap G = d`. -/
theorem claim2_of_exists_flippable {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) {x : V → Bool}
    (hx : uncutCard G x = firstExcitedGap G) {v : V} (hflip : v ∈ flippableVerts G x) :
    Even d ∧ firstExcitedGap G = d := by
  classical
  have h2u : 2 * uncutDeg G x v = d := by
    rw [← hreg v]; exact (mem_flippableVerts_iff G x v).mp hflip
  have heven : Even d := ⟨uncutDeg G x v, by omega⟩
  have hl_le : firstExcitedGap G ≤ d := by
    have hdeg : G.degree v = d := hreg v
    rw [← hdeg]
    exact firstExcitedGap_le_degree_of_bipartite hbip (by omega)
  suffices hgen : ∀ z : V → Bool, uncutCard G z = firstExcitedGap G →
      z v = false → 2 * uncutDeg G z v = d → firstExcitedGap G = d by
    refine ⟨heven, ?_⟩
    cases hxv : x v
    · exact hgen x hx hxv h2u
    · refine hgen (fun u ↦ !x u) (by rw [uncutCard_not, hx]) (by simp [hxv]) ?_
      have hsame : uncutDeg G (fun u ↦ !x u) v = uncutDeg G x v := by
        rw [uncutDeg_eq, uncutDeg_eq]
        congr 1; ext w
        simp [mem_uncutNeighbors_iff]
      omega
  intro z hz hzv h2uz
  have hrL_ge : uncutDeg G z v ≤ uncutSideCard G z false := by
    have hsub : (uncutNeighbors G z v).image (fun w ↦ s(v, w)) ⊆ uncutSideEdges G z false := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨w, hw, rfl⟩ := he
      rw [mem_uncutNeighbors_iff] at hw
      rw [mk_mem_uncutSideEdges_iff]
      exact ⟨hw.1, hzv, hw.2.trans hzv⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn] at hcard
    · rw [uncutDeg_eq, uncutSideCard_eq]; exact hcard
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe, mem_uncutNeighbors_iff] at hw₁ hw₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact ((G.ne_of_adj hw₂.1) h1).elim
  have hsum : uncutSideCard G z false + uncutSideCard G z true = firstExcitedGap G := by
    rw [uncutSideCard_false_add_true, hz]
  have hdiff := uncutSideCard_sub_eq_mul_degree hd hreg hbip z
  set k : ℤ := (Fintype.card V / 2 : ℤ) - ((Finset.univ.filter (fun u ↦ z u = true)).card : ℤ)
  have hr_nn : (0 : ℤ) ≤ (uncutSideCard G z false : ℤ) - (uncutSideCard G z true : ℤ) := by omega
  have hr_le : (uncutSideCard G z false : ℤ) - (uncutSideCard G z true : ℤ) ≤ (d : ℤ) := by omega
  have hk_nn : 0 ≤ k := by
    have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
    nlinarith
  have hk_le : k ≤ 1 := by
    have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
    nlinarith
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with hk0 | hk1
  · rw [hk0, mul_zero] at hdiff; omega
  · rw [hk1, mul_one] at hdiff; omega

variable [DecidableEq V]

/-- Structural lemma underlying Lemma 4.2 and Appendix B.2 (`d = 4`):
In any finite `d`-regular bipartite graph `G` (`d ≥ 1`) with bipartition `(s, t)`, for every
first excited configuration `x` (`uncutCard G x = firstExcitedGap G`):
1. `|(flippableVerts G x)| ≤ 4`.
2. If `|(flippableVerts G x)| = 4`, then `d = 2 ∨ d = 4`, and there exist two distinct vertices
   `a₁, a₂ ∈ s` and two distinct vertices `b₁, b₂ ∈ t` such that
   `flippableVerts G x = {a₁, a₂, b₁, b₂}` and every uncut edge of `x` joins `{a₁, a₂}` to
   `{b₁, b₂}`. -/
theorem flippableVerts_structure_regular_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {s t : Set V} (hst : G.IsBipartiteWith s t) {x : V → Bool}
    (hx : uncutCard G x = firstExcitedGap G) :
    (flippableVerts G x).card ≤ 4 ∧
    ((flippableVerts G x).card = 4 →
      (d = 2 ∨ d = 4) ∧
      ∃ a₁ a₂ b₁ b₂ : V,
        a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ∈ s ∧ a₂ ∈ s ∧ b₁ ∈ t ∧ b₂ ∈ t ∧
        flippableVerts G x = {a₁, a₂, b₁, b₂} ∧
        ∀ e ∈ uncutEdges G x, ∃ a ∈ ({a₁, a₂} : Finset V), ∃ b ∈ ({b₁, b₂} : Finset V),
          e = s(a, b)) := by
  classical
  have hbip : G.IsBipartite := hst.isBipartite
  let F := flippableVerts G x
  let Fs := F.filter (fun v ↦ v ∈ s)
  let Ft := F.filter (fun v ↦ v ∈ t)
  have hcover : ∀ v : V, v ∈ s ∨ v ∈ t := by
    intro v
    have hdeg : 0 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, hreg v]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
    rcases hst.mem_of_adj ((mem_neighborFinset G v w).mp hw) with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact Or.inl hv
    · exact Or.inr hv
  have hdisj_st : Disjoint Fs Ft := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp hv1).2
      (Finset.mem_filter.mp hv2).2
  have hunion_st : Fs ∪ Ft = F := by
    ext v
    simp only [Fs, Ft, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (·.1) (·.1), fun hv ↦ (hcover v).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩
  have hcard_F : F.card = Fs.card + Ft.card := by
    rw [← hunion_st, Finset.card_union_of_disjoint hdisj_st]
  have hindep_bound : ∀ (A : Finset V),
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
      ∀ (m : ℕ), (∀ v ∈ A, uncutDeg G x v = m) →
        (A.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w)))).card = A.card * m ∧
        A.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w))) ⊆ uncutEdges G x := by
    intro A hindep m hm
    have hsub : A.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w))) ⊆
        uncutEdges G x := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨v, _, hv⟩ := he
      rw [Finset.mem_image] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rw [mem_uncutNeighbors_iff] at hw
      rw [mem_uncutEdges_iff, mem_edgeFinset]
      exact ⟨hw.1, (isCutEdge_eq_false_iff x v w).mpr hw.2.symm⟩
    have hpw : (A : Set V).PairwiseDisjoint
        (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w))) := by
      intro u hu v hv huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_image] at he1 he2
      obtain ⟨w₁, hw₁, rfl⟩ := he1
      obtain ⟨w₂, hw₂, heq⟩ := he2
      rw [mem_uncutNeighbors_iff] at hw₁ hw₂
      rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hvw₁, _⟩
      · exact huv hvu.symm
      · exact hindep u hu v hv (hvw₁ ▸ hw₁.1)
    have hcard : (A.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w)))).card =
        A.card * m := by
      rw [Finset.card_biUnion hpw]
      have heach : ∀ v ∈ A, ((uncutNeighbors G x v).image (fun w ↦ s(v, w))).card = m := by
        intro v hv
        rw [Finset.card_image_of_injOn]
        · rw [← uncutDeg_eq]; exact hm v hv
        · intro w₁ hw₁ w₂ hw₂ heq
          rw [Finset.mem_coe, mem_uncutNeighbors_iff] at hw₁ hw₂
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact ((G.ne_of_adj hw₂.1) h1).elim
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    exact ⟨hcard, hsub⟩
  by_cases hF_empty : F = ∅
  · refine ⟨by simp [F, hF_empty], fun h4 ↦ by simp [F, hF_empty] at h4⟩
  obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF_empty
  have ⟨⟨m, hm_eq⟩, hl_eq⟩ := claim2_of_exists_flippable hd hreg hbip hx hv₀
  have hm_pos : 0 < m := by omega
  have huncut_d : uncutCard G x = 2 * m := by omega
  have hdeg_m : ∀ v ∈ F, uncutDeg G x v = m := by
    intro v hv
    have := (mem_flippableVerts_iff G x v).mp hv
    rw [hreg v] at this
    omega
  have hindep_s : ∀ u ∈ Fs, ∀ v ∈ Fs, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp hv).2
      (hst.mem_of_mem_adj (Finset.mem_filter.mp hu).2 hadj)
  have hindep_t : ∀ u ∈ Ft, ∀ v ∈ Ft, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact Set.disjoint_right.mp hst.disjoint (Finset.mem_filter.mp hv).2
      (hst.mem_of_mem_adj' (Finset.mem_filter.mp hu).2 hadj.symm)
  have ⟨hcard_Es, hsub_Es⟩ := hindep_bound Fs hindep_s m
    (fun v hv ↦ hdeg_m v (Finset.mem_filter.mp hv).1)
  have ⟨hcard_Et, hsub_Et⟩ := hindep_bound Ft hindep_t m
    (fun v hv ↦ hdeg_m v (Finset.mem_filter.mp hv).1)
  have hFs_le : Fs.card ≤ 2 := by
    have hle : Fs.card * m ≤ 2 * m := by
      rw [← hcard_Es, ← huncut_d, uncutCard_eq]; exact Finset.card_le_card hsub_Es
    exact Nat.le_of_mul_le_mul_right hle hm_pos
  have hFt_le : Ft.card ≤ 2 := by
    have hle : Ft.card * m ≤ 2 * m := by
      rw [← hcard_Et, ← huncut_d, uncutCard_eq]; exact Finset.card_le_card hsub_Et
    exact Nat.le_of_mul_le_mul_right hle hm_pos
  refine ⟨show F.card ≤ 4 by omega, fun h4 ↦ ?_⟩
  have hF_four : F.card = 4 := h4
  have hFs_two : Fs.card = 2 := by omega
  have hFt_two : Ft.card = 2 := by omega
  obtain ⟨a₁, a₂, ha_ne, hFs_eq⟩ := Finset.card_eq_two.mp hFs_two
  obtain ⟨b₁, b₂, hb_ne, hFt_eq⟩ := Finset.card_eq_two.mp hFt_two
  have ha₁_s : a₁ ∈ s := (Finset.mem_filter.mp (show a₁ ∈ Fs by rw [hFs_eq]; simp)).2
  have ha₂_s : a₂ ∈ s := (Finset.mem_filter.mp (show a₂ ∈ Fs by rw [hFs_eq]; simp)).2
  have hb₁_t : b₁ ∈ t := (Finset.mem_filter.mp (show b₁ ∈ Ft by rw [hFt_eq]; simp)).2
  have hb₂_t : b₂ ∈ t := (Finset.mem_filter.mp (show b₂ ∈ Ft by rw [hFt_eq]; simp)).2
  have hEs_eq : Fs.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w))) =
      uncutEdges G x :=
    Finset.eq_of_subset_of_card_le hsub_Es
      (by rw [hcard_Es, hFs_two, ← uncutCard_eq]; exact huncut_d.le)
  have hEt_eq : Ft.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w))) =
      uncutEdges G x :=
    Finset.eq_of_subset_of_card_le hsub_Et
      (by rw [hcard_Et, hFt_two, ← uncutCard_eq]; exact huncut_d.le)
  have halle : ∀ e ∈ uncutEdges G x,
      ∃ a ∈ ({a₁, a₂} : Finset V), ∃ b ∈ ({b₁, b₂} : Finset V), e = s(a, b) := by
    intro e he
    have he1 : e ∈ Fs.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w))) :=
      hEs_eq.symm ▸ he
    have he2 : e ∈ Ft.biUnion (fun v ↦ (uncutNeighbors G x v).image (fun w ↦ s(v, w))) :=
      hEt_eq.symm ▸ he
    rw [Finset.mem_biUnion] at he1 he2
    obtain ⟨a, ha, ha_img⟩ := he1
    obtain ⟨b, hb, hb_img⟩ := he2
    rw [Finset.mem_image] at ha_img hb_img
    obtain ⟨w₁, _, rfl⟩ := ha_img
    obtain ⟨_, _, heq⟩ := hb_img
    have ha_in_s : a ∈ s := (Finset.mem_filter.mp ha).2
    have hb_in_t : b ∈ t := (Finset.mem_filter.mp hb).2
    have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hst.disjoint ha_in_s (h ▸ hb_in_t)
    have he_ab : s(a, w₁) = s(a, b) := by
      rcases Sym2.eq_iff.mp heq with ⟨hba, _⟩ | ⟨hbw₁, _⟩
      · exact (hab_ne hba.symm).elim
      · rw [hbw₁]
    rw [hFs_eq] at ha
    rw [hFt_eq] at hb
    exact ⟨a, ha, b, hb, he_ab⟩
  have hsub_K22 : uncutEdges G x ⊆
      (({a₁, a₂} : Finset V) ×ˢ ({b₁, b₂} : Finset V)).image (fun p ↦ s(p.1, p.2)) := by
    intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := halle e he
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hd_le_four : d ≤ 4 := by
    have h1 : uncutCard G x ≤
        ((({a₁, a₂} : Finset V) ×ˢ ({b₁, b₂} : Finset V)).image (fun p ↦ s(p.1, p.2))).card := by
      rw [uncutCard_eq]; exact Finset.card_le_card hsub_K22
    have h2 : ((({a₁, a₂} : Finset V) ×ˢ ({b₁, b₂} : Finset V)).image
        (fun p ↦ s(p.1, p.2))).card ≤ 4 := by
      calc
        _ ≤ (({a₁, a₂} : Finset V) ×ˢ ({b₁, b₂} : Finset V)).card := Finset.card_image_le
        _ = ({a₁, a₂} : Finset V).card * ({b₁, b₂} : Finset V).card := Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
        _ = 4 := by norm_num
    omega
  have hd_cases : d = 2 ∨ d = 4 := by omega
  have hF_eq : F = {a₁, a₂, b₁, b₂} := by
    rw [← hunion_st, hFs_eq, hFt_eq]
    ext z; simp; tauto
  exact ⟨hd_cases, a₁, a₂, b₁, b₂, ha_ne, hb_ne, ha₁_s, ha₂_s, hb₁_t, hb₂_t, hF_eq, halle⟩

/-- **Section 4.1, Claim 1**: For any finite connected `d`-regular bipartite graph `G` (`d ≥ 1`)
with pinned vertex `v₀` and unique ground state `y_gs`, the first excited gap `l = ΔH₁` satisfies
`1 ≤ l ≤ d` and `n · α_T = 4l / d` (where `n = |V|`). -/
theorem claim1_regular_bipartite_n_mul_alphaT {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) (v₀ : V) {y_gs : FixedConfig v₀}
    (hgs : uncutCard G (extendFixed v₀ y_gs) = 0) :
    1 ≤ firstExcitedGap G ∧
    firstExcitedGap G ≤ d ∧
    (Fintype.card V : ℝ) *
      alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) =
      4 * (firstExcitedGap G : ℝ) / (d : ℝ) := by
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have h2E : 2 * G.edgeFinset.card = d * Fintype.card V := two_mul_card_edges_of_regular hreg
  have hE_pos : 0 < G.edgeFinset.card := by
    have : 0 < d * Fintype.card V := Nat.mul_pos (by omega) hn_pos
    omega
  have hl_pos : 1 ≤ firstExcitedGap G := firstExcitedGap_pos hE_pos
  have hl_le : firstExcitedGap G ≤ d := by
    have hdeg : G.degree v₀ = d := hreg v₀
    rw [← hdeg]
    exact firstExcitedGap_le_degree_of_bipartite hbip (by omega)
  refine ⟨hl_pos, hl_le, ?_⟩
  have hgs_E : maxCutFixedEnergy G v₀ y_gs = -(G.edgeFinset.card : ℝ) := by
    rw [maxCutFixedEnergy_eq, maxCutEnergy_eq_uncut, hgs]; simp
  have hmean : meanEnergy (maxCutFixedEnergy G v₀) = -(G.edgeFinset.card : ℝ) / 2 :=
    meanEnergy_maxCutFixedEnergy G v₀
  have h2E_R : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast h2E
  have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE_pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alphaT_eq, hgs_E, hmean, maxCutFirstExcitedEnergy_eq]
  field_simp [hE_ne, hd_ne]
  nlinarith [h2E_R]

/-- **Section 4.1, Claim 2 in terms of `G_loc`**:
If `0 < d_max(G_loc)` for a connected `d`-regular bipartite graph (`d ≥ 1`), then `d` is even,
`l = d`, and `n · α_T = 4`. -/
theorem claim2_regular_bipartite_gap_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) (v₀ : V) {y_gs : FixedConfig v₀}
    (hgs : uncutCard G (extendFixed v₀ y_gs) = 0)
    (hdeg_pos : 0 < locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)) :
    Even d ∧
    firstExcitedGap G = d ∧
    (Fintype.card V : ℝ) *
      alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) = 4 := by
  classical
  rw [locMaxDegree_eq_maxDegree] at hdeg_pos
  obtain ⟨y, hy_pos⟩ : ∃ y, 0 < (maxCutLocGraph G v₀).degree y := by
    by_contra hall
    push Not at hall
    have hle : (maxCutLocGraph G v₀).maxDegree ≤ 0 :=
      (maxCutLocGraph G v₀).maxDegree_le_of_forall_degree_le 0 fun y ↦
        Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall y))
    change 0 < (maxCutLocGraph G v₀).maxDegree at hdeg_pos
    omega
  rw [degree_maxCutLocGraph_eq_card_flippable] at hy_pos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hy_pos
  have hv_flip : v ∈ flippableVerts G (extendFixed v₀ y.1) := Finset.mem_of_mem_erase hv
  have hy_uncut : uncutCard G (extendFixed v₀ y.1) = firstExcitedGap G :=
    (mem_maxCutLocSet_iff G v₀ y.1).mp y.2
  have ⟨heven, hl_eq⟩ := claim2_of_exists_flippable hd hreg hbip hy_uncut hv_flip
  have ⟨_, _, hnaT⟩ := claim1_regular_bipartite_n_mul_alphaT hd hconn hreg hbip v₀ hgs
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨heven, hl_eq, ?_⟩
  rw [hnaT, hl_eq]
  field_simp [hd_ne]

/-- **Section 4.1, Lemma 4.2**:
For any finite connected `d`-regular bipartite graph `G` (`d ≥ 1`) with pinned vertex `v₀`:
1. Always `d_max(G_loc) ≤ 4`.
2. If `d ≠ 2` and `d ≠ 4`, then `d_max(G_loc) < 4`.
3. Moreover, if `d ≠ 2` and `d ≠ 4`, then `d_max(G_loc) < n · α_T` (and even
   `d_max(G_loc) < (n - 1) · α_T`), establishing the NO-AC regime via the Section 3 Corollary. -/
theorem lemma_noac_maxDegree_lt_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hbip : G.IsBipartite) (v₀ : V) {y_gs : FixedConfig v₀}
    (hgs : uncutCard G (extendFixed v₀ y_gs) = 0) :
    locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) ≤ 4 ∧
    (d ≠ 2 → d ≠ 4 →
      locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) < 4 ∧
      (locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) : ℝ) <
        (Fintype.card V : ℝ) *
          alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) ∧
      (locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) : ℝ) <
        ((Fintype.card V - 1 : ℕ) : ℝ) *
          alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G)) := by
  classical
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  set D := locMaxDegree (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)
  have hD_eq : D = (maxCutLocGraph G v₀).maxDegree := locMaxDegree_eq_maxDegree _ _
  have hle4 : D ≤ 4 := by
    rw [hD_eq]
    apply maxDegree_le_of_forall_degree_le
    intro y
    have hy_uncut := (mem_maxCutLocSet_iff G v₀ y.1).mp y.2
    exact (degree_maxCutLocGraph_le_card_flippable G v₀ y).trans
      (flippableVerts_structure_regular_bipartite hd hreg hst hy_uncut).1
  refine ⟨hle4, fun hd2 hd4 ↦ ?_⟩
  have hle3 : D ≤ 3 := by
    rw [hD_eq]
    apply maxDegree_le_of_forall_degree_le
    intro y
    have hy_uncut := (mem_maxCutLocSet_iff G v₀ y.1).mp y.2
    have hstr := flippableVerts_structure_regular_bipartite hd hreg hst hy_uncut
    have hdeg_le := degree_maxCutLocGraph_le_card_flippable G v₀ y
    have hne4 : (flippableVerts G (extendFixed v₀ y.1)).card ≠ 4 := by
      intro h4
      rcases (hstr.2 h4).1 with rfl | rfl <;> contradiction
    omega
  have hlt4 : D < 4 := by omega
  have ⟨hl_pos, _, hnaT⟩ := claim1_regular_bipartite_n_mul_alphaT hd hconn hreg hbip v₀ hgs
  have hn_ge : 2 * d ≤ Fintype.card V :=
    (even_card_and_two_mul_le_of_regular_bipartite hd hreg hbip).2 hconn.nonempty
  have halpha_pos : 0 < alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : 0 < Fintype.card V := by omega
      positivity
    have h4l : (0 : ℝ) < 4 * (firstExcitedGap G : ℝ) / (d : ℝ) := by positivity
    nlinarith [hnaT]
  by_cases hzero : D = 0
  · refine ⟨hlt4, ?_, ?_⟩
    · rw [hzero, Nat.cast_zero, hnaT]; positivity
    · rw [hzero, Nat.cast_zero]
      have hn1_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
        have : 1 ≤ Fintype.card V - 1 := by omega
        positivity
      exact mul_pos hn1_pos halpha_pos
  · have hpos_deg : 0 < D := Nat.pos_of_ne_zero hzero
    have ⟨heven, _, h4⟩ := claim2_regular_bipartite_gap_eq_degree hd hconn hreg hbip v₀ hgs hpos_deg
    have hd6 : 6 ≤ d := by
      obtain ⟨m, rfl⟩ := heven; omega
    have hn12 : 12 ≤ Fintype.card V := by omega
    have hD_le3_R : (D : ℝ) ≤ 3 := by exact_mod_cast hle3
    refine ⟨hlt4, by rw [h4]; linarith, ?_⟩
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have halpha_eq : alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) =
        4 / (Fintype.card V : ℝ) := by
      rw [eq_div_iff hn_pos.ne', mul_comm]; exact h4
    rw [halpha_eq]
    have hsub_cast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub_cast]
    have hn12_R : (12 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn12
    have hgt3 : (3 : ℝ) < ((Fintype.card V : ℝ) - 1) * (4 / (Fintype.card V : ℝ)) := by
      rw [mul_div_assoc', lt_div_iff₀ hn_pos]
      linarith
    linarith

end ClaimsAndLemma

end Papers.arxiv_2304_12872
