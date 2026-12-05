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

public import Papers.arxiv_2304_11021.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Edge-Minimal Doubly Eulerian Graphs: Excess `ξ ≤ 2` and $\Gamma(a, b, c, d)$ API

This module formalizes the first part of Section 4 of G. Erskine,
T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`):

1. **Edge excess `ξ = 0, 1, 2` structural and negative results**:
   - Any Eulerian graph with `edgeExcess = 0` is `2`-regular, isomorphic to $C_n$ (`n ≥ 3`), and
     not doubly Eulerian.
   - Any Eulerian graph with `edgeExcess = 1` has a unique degree-`4` vertex with all others of
     degree `2`, and is not doubly Eulerian (witnessed by `excessOneExample`).
   - Any Eulerian graph with `edgeExcess = 2` either has one degree-`6` vertex and all others of
     degree `2` (never doubly Eulerian, witnessed by `excessTwoSingleHexExample`) or two
     degree-`4` vertices and all others of degree `2` (yielding $\Gamma(a, b, c, d)$).
2. **$\Gamma(a, b, c, d)$ path/walk API, Eulerianity, and degree/edge counts**:
   - `GammaPath`, `gammaPathLen`, `gammaPathVert`, `gammaSwapIso`, `gammaWalkUV`, `gammaWalkVU`,
     `gammaToUAux`, `gammaToVAux`, `gammaFromUAux`, `gammaFromVAux`,
     `gammaGraph_isEulerianGraph`, `gammaGraph_card_edgeFinset`, and
     `gammaGraph_isEulerian_of_edges_perm`.

Figures `fig:minimal_8` and `fig:n9e12` are formalized in
`Papers.arxiv_2304_11021.MinimalWitnesses`, while `lemma_abc3`, `lemma_ca1`, `theorem_a0`,
`theorem_a1b4`, and `theorem_ba3` are formalized in `Papers.arxiv_2304_11021.MinimalBa3`
(using tour helpers from `MinimalGammaTours`).

## Main declarations

- `Papers.arxiv_2304_11021.not_isDoublyEulerian_of_exists_forall_ne_degree_two`,
  `Papers.arxiv_2304_11021.excess_zero_eulerian_structure`,
  `Papers.arxiv_2304_11021.excess_one_eulerian_structure`,
  `Papers.arxiv_2304_11021.excess_two_eulerian_dichotomy`,
  `Papers.arxiv_2304_11021.excess_two_single_deg6_not_doublyEulerian`
- `Papers.arxiv_2304_11021.excessOneExample_props`,
  `Papers.arxiv_2304_11021.excessTwoSingleHexExample_props`
- `Papers.arxiv_2304_11021.GammaPath`, `Papers.arxiv_2304_11021.gammaPathLen`,
  `Papers.arxiv_2304_11021.gammaPathVert`, `Papers.arxiv_2304_11021.gammaSwapIso`,
  `Papers.arxiv_2304_11021.gammaWalkUV`, `Papers.arxiv_2304_11021.gammaWalkVU`,
  `Papers.arxiv_2304_11021.gammaGraph_isEulerianGraph`,
  `Papers.arxiv_2304_11021.gammaGraph_card_edgeFinset`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 4, lines 439–592):
- Edge excess `ξ = 0, 1, 2` and Figure `\label{fig:xs12}`: `excess_zero_eulerian_structure`,
  `excess_one_eulerian_structure`, `excess_two_eulerian_dichotomy`,
  `excess_two_single_deg6_not_doublyEulerian`, `excessOneExample_props`,
  `excessTwoSingleHexExample_props`.
- Graph $\Gamma(a, b, c, d)$ structural API: `GammaPath` through `gammaGraph_avoidanceIndex_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Auxiliary trail and vertex-visit counting lemmas -/

section Helpers

theorem walk_isTrail_getVert_add_two_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) {j : ℕ} (hj : j + 2 ≤ p.length) :
    p.getVert (j + 2) ≠ p.getVert j := by
  intro heq
  have hj_lt : j < p.edges.length := by rw [Walk.length_edges]; omega
  have hj1_lt : j + 1 < p.edges.length := by rw [Walk.length_edges]; omega
  have he0 : p.edges[j]'hj_lt = s(p.getVert j, p.getVert (j + 1)) := Walk.getElem_edges _
  have he1 : p.edges[j + 1]'hj1_lt = s(p.getVert (j + 1), p.getVert (j + 2)) :=
    Walk.getElem_edges _
  have heq_edges : p.edges[j]'hj_lt = p.edges[j + 1]'hj1_lt := by
    rw [he0, he1, heq, Sym2.eq_swap]
  have hfin : (⟨j, hj_lt⟩ : Fin p.edges.length) = ⟨j + 1, hj1_lt⟩ :=
    List.nodup_iff_injective_getElem.mp hp.edges_nodup heq_edges
  simp at hfin

private lemma darts_countP_fst_add_eq {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b : V} (p : G.Walk a b) (x : V) :
    p.darts.countP (fun d ↦ d.fst = x) + (if b = x then 1 else 0) =
      p.darts.countP (fun d ↦ d.snd = x) + (if a = x then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    simp only [Walk.darts_cons, List.countP_cons, decide_eq_true_eq]
    split_ifs at ih ⊢ <;> omega

private lemma mem_dart_edge_iff {V : Type*} {G : SimpleGraph V} (d : G.Dart) (x : V) :
    x ∈ d.edge ↔ x = d.fst ∨ x = d.snd := by
  rcases d with ⟨⟨a, b⟩, _⟩; exact Sym2.mem_iff

private lemma countP_edges_eq_two_mul_countP_fst {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u : V} (p : G.Walk u u) (x : V) :
    p.edges.countP (fun e ↦ x ∈ e) = 2 * p.darts.countP (fun d ↦ d.fst = x) := by
  have hsum : p.edges.countP (fun e ↦ x ∈ e) =
      p.darts.countP (fun d ↦ d.fst = x) + p.darts.countP (fun d ↦ d.snd = x) := by
    rw [Walk.edges_eq_map_darts, List.countP_map]
    induction p.darts with
    | nil => simp
    | cons d ds ih =>
      simp only [List.countP_cons, Function.comp_apply, mem_dart_edge_iff, decide_eq_true_eq]
      have hne : d.fst ≠ d.snd := d.adj.ne
      by_cases h1 : x = d.fst <;> by_cases h2 : x = d.snd
      · exact absurd (h1.symm.trans h2) hne
      · subst h1; simp [Ne.symm h2, hne]; omega
      · subst h2; simp [Ne.symm h1, hne.symm]; omega
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]; omega
  have hbal := darts_countP_fst_add_eq p x
  omega

private lemma card_filter_range_getVert_eq_countP_fst {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {a b : V} (p : G.Walk a b) (x : V) :
    ((Finset.range p.length).filter (fun i ↦ p.getVert i = x)).card =
      p.darts.countP (fun d ↦ d.fst = x) := by
  induction p with
  | nil => rw [Walk.length_nil, Finset.range_zero, Finset.filter_empty, Finset.card_empty]; rfl
  | @cons u v w hadj q ih =>
    rw [Walk.length_cons, Walk.darts_cons, List.countP_cons]
    have hsplit :
        (Finset.range (q.length + 1)).filter (fun i ↦ (Walk.cons hadj q).getVert i = x) =
          (if u = x then {0} else ∅) ∪
            ((Finset.range q.length).filter (fun j ↦ q.getVert j = x)).map
              ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext i
      cases i with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
          Walk.getVert_zero, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Nat.succ_ne_zero, and_false, exists_false, or_false]
        by_cases h : u = x <;> simp [h]
      | succ j =>
        simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
          Walk.getVert_cons_succ, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Nat.succ.injEq, exists_eq_right]
        by_cases h : u = x <;> simp [h]
    have hdisj : Disjoint (if u = x then ({0} : Finset ℕ) else ∅)
        (((Finset.range q.length).filter (fun j ↦ q.getVert j = x)).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
      by_cases h : u = x <;> simp [h]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, ih]
    by_cases h : u = x <;> simp [h, Nat.add_comm]

private lemma card_filter_range_getVert_eq_half_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {p : G.Walk u u}
    (hp : p.IsEulerian) (x : V) :
    ((Finset.range p.length).filter (fun i ↦ p.getVert i = x)).card = G.degree x / 2 := by
  have h1 := countP_edges_eq_two_mul_countP_fst p x
  have h2 := card_filter_range_getVert_eq_countP_fst p x
  have hdeg : p.edges.countP (fun e ↦ x ∈ e) = G.degree x := by
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter,
      ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, ← hp.edgesFinset_eq]
    simp [Finset.card_def]
  omega

end Helpers

/-! ### Edge excess `ξ = 0, 1, 2` and Figure `fig:xs12` -/

section EdgeExcess

private lemma not_isIsolated_of_connected_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) (v : V) :
    ¬ G.IsIsolated v := by
  intro hiso
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    obtain ⟨q⟩ := hconn.preconnected v a
    cases q with
    | nil => exact hiso b hadj
    | cons h _ => exact hiso _ h

private lemma two_le_degree_of_eulerian {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (heul : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty) (v : V) :
    2 ≤ G.degree v := by
  have hiso := not_isIsolated_of_connected_nonempty heul.connected hne v
  have hpos : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr
    (exists_adj_iff_not_isIsolated.mpr hiso)
  obtain ⟨k, hk⟩ := heul.even_degree v
  omega

/-- Any finite Eulerian graph with at least one edge in which all vertices except possibly one
have degree `2` is not doubly Eulerian. -/
theorem not_isDoublyEulerian_of_exists_forall_ne_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heul : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (w : V) (hdeg2 : ∀ v : V, v ≠ w → G.degree v = 2) :
    ¬ G.IsDoublyEulerian := by
  intro hdoub
  have hw_niso : ¬ G.IsIsolated w := not_isIsolated_of_connected_nonempty heul.connected hne w
  obtain ⟨C, hC_eul⟩ := (exists_closed_isEulerian_iff (u := w)).mpr
    ⟨heul.connected.isActiveConnected, heul.even_degree, .inr hw_niso⟩
  have hC_pos : 1 ≤ C.length := by
    rw [hC_eul.length_eq_card_edgeFinset]; exact Finset.card_pos.mpr hne
  let P : ℕ → Prop := fun k ↦ 1 ≤ k ∧ k ≤ C.length ∧ C.getVert k = w
  have hexP : ∃ k, P k := ⟨C.length, hC_pos, le_rfl, C.getVert_length⟩
  classical
  let k := Nat.find hexP
  have hk_spec : P k := Nat.find_spec hexP
  have hk_min : ∀ j, j < k → ¬ P j := fun j hj ↦ Nat.find_min hexP hj
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt
    have hk12 : k = 1 ∨ k = 2 := by have := hk_spec.1; omega
    rcases hk12 with hk1 | hk2
    · have hadj := C.adj_getVert_succ (i := 0) (by omega)
      simp only [Walk.getVert_zero, Nat.zero_add] at hadj
      rw [← hk1, hk_spec.2.2] at hadj
      exact G.loopless.irrefl w hadj
    · have hne2 := walk_isTrail_getVert_add_two_ne hC_eul.isTrail (j := 0) (by omega)
      simp only [Nat.zero_add, Walk.getVert_zero] at hne2
      exact hne2 (hk2 ▸ hk_spec.2.2)
  have hnb_cycle : ∀ j : ℕ, 1 ≤ j → j < k →
      C.getVert (j - 1) ≠ C.getVert (j + 1) ∧
      G.neighborFinset (C.getVert j) = {C.getVert (j - 1), C.getVert (j + 1)} := by
    intro j hj1 hjk
    have hne_w : C.getVert j ≠ w := fun heq ↦ hk_min j hjk ⟨hj1, by omega, heq⟩
    have hne_pm : C.getVert (j - 1) ≠ C.getVert (j + 1) := by
      have h := walk_isTrail_getVert_add_two_ne hC_eul.isTrail (j := j - 1) (by omega)
      rw [show j - 1 + 2 = j + 1 by omega] at h; exact h.symm
    have hadj_prev : G.Adj (C.getVert j) (C.getVert (j - 1)) := by
      have h := C.adj_getVert_succ (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at h; exact h.symm
    have hadj_next : G.Adj (C.getVert j) (C.getVert (j + 1)) :=
      C.adj_getVert_succ (i := j) (by omega)
    have hsub : {C.getVert (j - 1), C.getVert (j + 1)} ⊆ G.neighborFinset (C.getVert j) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
    have hcard : (G.neighborFinset (C.getVert j)).card ≤
        ({C.getVert (j - 1), C.getVert (j + 1)} : Finset V).card := by
      rw [card_neighborFinset_eq_degree, hdeg2 _ hne_w, Finset.card_pair hne_pm]
    exact ⟨hne_pm, (Finset.eq_of_subset_of_card_le hsub hcard).symm⟩
  let m := k / 2
  have hm1 : 1 ≤ m := by omega
  have hmk : m < k := by omega
  let s := C.getVert m
  obtain ⟨_, hs_nb⟩ := hnb_cycle m hm1 hmk
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hdoub).2 s
  have hlen1 : C₁.length = C.length := h1.length_eq hC_eul
  have hlen2 : C₂.length = C.length := h2.length_eq hC_eul
  have h1_mem : C₁.getVert 1 ∈ G.neighborFinset s := by
    rw [mem_neighborFinset]
    simpa only [Walk.getVert_zero] using C₁.adj_getVert_succ (i := 0) (by omega)
  have h2_mem : C₂.getVert 1 ∈ G.neighborFinset s := by
    rw [mem_neighborFinset]
    simpa only [Walk.getVert_zero] using C₂.adj_getVert_succ (i := 0) (by omega)
  have h1_ne_2 : C₁.getVert 1 ≠ C₂.getVert 1 := (hav.2 1 le_rfl (by omega)).1
  rw [hs_nb, Finset.mem_insert, Finset.mem_singleton] at h1_mem h2_mem
  have hbranch : ∀ (P₁ P₂ : G.Walk s s), P₁.IsEulerian → P₂.IsEulerian →
      G.AreAvoidingWalks P₁ P₂ →
      P₁.getVert 1 = C.getVert (m - 1) → P₂.getVert 1 = C.getVert (m + 1) → False := by
    intro P₁ P₂ hP₁ hP₂ hPav hP₁_1 hP₂_1
    have hPlen1 : P₁.length = C.length := hP₁.length_eq hC_eul
    have hPlen2 : P₂.length = C.length := hP₂.length_eq hC_eul
    have hP₁_det : ∀ j : ℕ, j ≤ m → P₁.getVert j = C.getVert (m - j) := by
      intro j
      induction j using Nat.strongRecOn with | ind j ih =>
        intro hjm
        rcases j with _ | _ | j'
        · simp [s]
        · exact hP₁_1
        · have hj1 : 1 ≤ m - (j' + 1) := by omega
          have hjk : m - (j' + 1) < k := by omega
          have hprev := ih j' (by omega) (by omega)
          have hcurr := ih (j' + 1) (by omega) (by omega)
          have hmem : P₁.getVert (j' + 2) ∈ G.neighborFinset (P₁.getVert (j' + 1)) := by
            rw [mem_neighborFinset]; exact P₁.adj_getVert_succ (i := j' + 1) (by omega)
          rw [hcurr, (hnb_cycle (m - (j' + 1)) hj1 hjk).2, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          have hne_prev := walk_isTrail_getVert_add_two_ne hP₁.isTrail (j := j') (by omega)
          rw [hprev] at hne_prev
          rw [show m - (j' + 1) + 1 = m - j' by omega,
            show m - (j' + 1) - 1 = m - (j' + 2) by omega] at hmem
          exact hmem.resolve_right (by simpa [eq_comm] using hne_prev)
    have hP₂_det : ∀ j : ℕ, j ≤ k - m → P₂.getVert j = C.getVert (m + j) := by
      intro j
      induction j using Nat.strongRecOn with | ind j ih =>
        intro hjm
        rcases j with _ | _ | j'
        · simp [s]
        · exact hP₂_1
        · have hj1 : 1 ≤ m + j' + 1 := by omega
          have hjk : m + j' + 1 < k := by omega
          have hprev := ih j' (by omega) (by omega)
          have hcurr := ih (j' + 1) (by omega) (by omega)
          have hmem : P₂.getVert (j' + 2) ∈ G.neighborFinset (P₂.getVert (j' + 1)) := by
            rw [mem_neighborFinset]; exact P₂.adj_getVert_succ (i := j' + 1) (by omega)
          rw [hcurr, show m + (j' + 1) = m + j' + 1 by omega,
            (hnb_cycle (m + j' + 1) hj1 hjk).2, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hne_prev := walk_isTrail_getVert_add_two_ne hP₂.isTrail (j := j') (by omega)
          rw [hprev] at hne_prev
          rw [show m + j' + 1 - 1 = m + j' by omega,
            show m + j' + 1 + 1 = m + (j' + 2) by omega] at hmem
          exact hmem.resolve_left hne_prev
    have hm_lt : m < P₁.length := by omega
    have hP₁_m : P₁.getVert m = w := by
      have h := hP₁_det m le_rfl; rwa [Nat.sub_self, Walk.getVert_zero] at h
    have hP₂_m : P₂.getVert m = C.getVert (m + m) := hP₂_det m (by omega)
    have hm_av := hPav.2 m hm1 hm_lt
    by_cases hev : k = 2 * m
    · rw [show m + m = k by omega, hk_spec.2.2] at hP₂_m
      exact hm_av.1 (hP₁_m.trans hP₂_m.symm)
    · rw [show m + m = k - 1 by omega] at hP₂_m
      have hadj : G.Adj (P₂.getVert m) (P₁.getVert m) := by
        have h := C.adj_getVert_succ (i := k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, hk_spec.2.2] at h
        rw [hP₂_m, hP₁_m]
        exact h
      exact hm_av.2 hadj.symm
  rcases h1_mem with h1a | h1b <;> rcases h2_mem with h2a | h2b
  · exact h1_ne_2 (h1a.trans h2a.symm)
  · exact hbranch C₁ C₂ h1 h2 hav h1a h2b
  · exact hbranch C₂ C₁ h2 h1 hav.symm h2a h1b
  · exact h1_ne_2 (h1b.trans h2b.symm)

/-- **Edge excess `ξ = 0` (`Eulerian.tex:440`)**: any finite Eulerian graph with `edgeExcess = 0`
has at least `3` vertices, is `2`-regular, is isomorphic to a cycle graph `cycleGraph |V|`, and
is not doubly Eulerian. -/
theorem excess_zero_eulerian_structure {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (heul : G.IsEulerianGraph) (hxs : G.edgeExcess = 0) :
    3 ≤ Fintype.card V ∧ G.IsRegularOfDegree 2 ∧
      Nonempty (G ≃g cycleGraph (Fintype.card V)) ∧ ¬ G.IsDoublyEulerian := by
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr heul.connected.nonempty
  have hcardE : G.edgeFinset.card = Fintype.card V := by rw [edgeExcess_def] at hxs; omega
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hge2 : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_eulerian heul hne
  have hsum : ∑ v : V, G.degree v = ∑ _v : V, 2 := by
    rw [sum_degrees_eq_twice_card_edges, hcardE, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Nat.mul_comm]
  have hreg : G.IsRegularOfDegree 2 := by
    intro v
    have hsum_sub : ∑ u ∈ (Finset.univ : Finset V), (G.degree u - 2) +
        ∑ _u ∈ (Finset.univ : Finset V), 2 = ∑ u : V, G.degree u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hge2 u)
    have hdiff : ∑ u : V, (G.degree u - 2) = 0 := by omega
    have hv0 := Finset.sum_eq_zero_iff.mp hdiff v (Finset.mem_univ v)
    have := hge2 v; omega
  obtain ⟨u⟩ := heul.connected.nonempty
  have hV3 : 3 ≤ Fintype.card V := by have := G.degree_lt_card_verts u; rw [hreg u] at this; omega
  have hiso : Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
    obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ Fintype.card V)
    have hn1 : 1 ≤ n' := by omega
    obtain ⟨C, hC_eul⟩ := (exists_closed_isEulerian_iff (u := u)).mpr
      ⟨heul.connected.isActiveConnected, heul.even_degree,
        .inr (not_isIsolated_of_connected_nonempty heul.connected hne u)⟩
    have hClen : C.length = n' + 2 := by rw [hC_eul.length_eq_card_edgeFinset, hcardE, hn']
    let f : Fin (n' + 2) → V := fun i ↦ C.getVert i.val
    have hfiber : ∀ x : V,
        ((Finset.univ : Finset (Fin (n' + 2))).filter (fun i ↦ f i = x)).card = 1 :=
      fun x ↦ by
        have hbij : ((Finset.univ : Finset (Fin (n' + 2))).filter (fun i ↦ f i = x)).card =
            ((Finset.range C.length).filter (fun i ↦ C.getVert i = x)).card := by
          refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, f] at hi ⊢
            exact ⟨by omega, hi⟩
          · simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact ⟨⟨j, by omega⟩, by simp [f, hj.2], rfl⟩
        rw [hbij, card_filter_range_getVert_eq_half_degree hC_eul x, hreg x]
    have hbij : Function.Bijective f := by
      constructor
      · intro i j hij
        by_contra hne_ij
        have hsub : ({i, j} : Finset (Fin (n' + 2))) ⊆
            (Finset.univ : Finset (Fin (n' + 2))).filter (fun k ↦ f k = f i) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl
          · exact rfl
          · exact hij.symm
        have h2_le := Finset.card_le_card hsub
        rw [Finset.card_pair hne_ij, hfiber (f i)] at h2_le; omega
      · intro x
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hfiber x]; exact Nat.zero_lt_one)
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    let e := Equiv.ofBijective f hbij
    have h1lt : 1 < n' + 2 := by omega
    have hval1 : (1 : Fin (n' + 2)).val = 1 := by simp [Nat.mod_eq_of_lt h1lt]
    have he_adj_step : ∀ i : Fin (n' + 2), G.Adj (e i) (e (i + 1)) := fun i ↦ by
      change G.Adj (C.getVert i.val) (C.getVert (i + 1 : Fin (n' + 2)).val)
      rw [Fin.val_add, hval1]
      by_cases hilast : i.val + 1 = n' + 2
      · rw [hilast, Nat.mod_self, Walk.getVert_zero]
        have h := C.adj_getVert_succ (i := i.val) (by omega)
        have heq : C.getVert (i.val + 1) = u := by
          rw [hilast, ← hClen, Walk.getVert_length]
        rwa [heq] at h
      · rw [Nat.mod_eq_of_lt (by omega)]
        exact C.adj_getVert_succ (i := i.val) (by omega)
    have hmap_adj : ∀ i j : Fin (n' + 2),
        (cycleGraph (n' + 2)).Adj i j ↔ G.Adj (e i) (e j) := fun i j ↦ by
      have hnb : G.neighborFinset (e i) = {e (i - 1), e (i + 1)} := by
        have hne_pm : e (i - 1) ≠ e (i + 1) := by
          apply e.injective.ne
          intro heq
          have h0 : (0 : Fin (n' + 2)) = 1 + 1 := by
            have h1 := congrArg (· + 1) heq
            rw [sub_add_cancel, add_assoc] at h1
            exact add_left_cancel (a := i) (by simpa using h1)
          have h2v := congrArg Fin.val h0
          rw [Fin.val_zero, Fin.val_add, hval1] at h2v
          rw [Nat.mod_eq_of_lt (by omega)] at h2v
          omega
        have hsub : {e (i - 1), e (i + 1)} ⊆ G.neighborFinset (e i) := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          · have hstep := (he_adj_step (i - 1)).symm
            rwa [sub_add_cancel] at hstep
          · exact he_adj_step i
        have hle : (G.neighborFinset (e i)).card ≤
            ({e (i - 1), e (i + 1)} : Finset V).card := by
          rw [card_neighborFinset_eq_degree, hreg (e i), Finset.card_pair hne_pm]
        exact (Finset.eq_of_subset_of_card_le hsub hle).symm
      rw [← mem_neighborFinset (G := G), hnb, Finset.mem_insert, Finset.mem_singleton,
        ← mem_neighborFinset (G := cycleGraph (n' + 2)), cycleGraph_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff, e.injective.eq_iff]
    rw [hn']
    exact ⟨⟨e.symm, fun {a b} ↦ by
      obtain ⟨i, rfl⟩ := e.surjective a; obtain ⟨j, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply]
      exact hmap_adj i j⟩⟩
  exact ⟨hV3, hreg, hiso, not_isDoublyEulerian_of_exists_forall_ne_degree_two heul hne u
    (fun v _ ↦ hreg v)⟩

/-- **Edge excess `ξ = 1` (`Eulerian.tex:440`)**: any finite Eulerian graph with `edgeExcess = 1`
has a unique vertex of degree `4` with all other vertices of degree `2`, and is not doubly
Eulerian. -/
theorem excess_one_eulerian_structure {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (heul : G.IsEulerianGraph) (hxs : G.edgeExcess = 1) :
    (∃! w : V, G.degree w = 4 ∧ ∀ v : V, v ≠ w → G.degree v = 2) ∧
      ¬ G.IsDoublyEulerian := by
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr heul.connected.nonempty
  have hcardE : G.edgeFinset.card = Fintype.card V + 1 := by rw [edgeExcess_def] at hxs; omega
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hge2 : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_eulerian heul hne
  have hsum_excess : ∑ v : V, (G.degree v - 2) = 2 := by
    have h2V : ∑ _v ∈ (Finset.univ : Finset V), 2 = 2 * Fintype.card V := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.mul_comm]
    have hsum_add : ∑ v : V, (G.degree v - 2) + 2 * Fintype.card V = 2 * G.edgeFinset.card := by
      rw [← h2V, ← Finset.sum_add_distrib, ← sum_degrees_eq_twice_card_edges]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hge2 v)
    omega
  have hex_w : ∃ w : V, G.degree w = 4 ∧ ∀ v : V, v ≠ w → G.degree v = 2 := by
    by_contra hno
    push Not at hno
    have hle0 : ∀ v : V, G.degree v - 2 = 0 := by
      by_contra hex_pos
      push Not at hex_pos
      obtain ⟨w, hw⟩ := hex_pos
      have hge4 : 4 ≤ G.degree w := by obtain ⟨k, hk⟩ := heul.even_degree w; have := hge2 w; omega
      have hle2 : G.degree w - 2 ≤ 2 :=
        (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (G.degree x - 2)) (Finset.mem_univ w)).trans
          hsum_excess.le
      obtain ⟨v, hvw, hvne2⟩ := hno w (by omega)
      have hv_ge4 : 4 ≤ G.degree v := by
        obtain ⟨k, hk⟩ := heul.even_degree v; have := hge2 v; omega
      have hsum_pair : (G.degree w - 2) + (G.degree v - 2) ≤ ∑ x : V, (G.degree x - 2) :=
        Finset.add_le_sum (f := fun x ↦ G.degree x - 2) (fun x _ ↦ Nat.zero_le _)
          (Finset.mem_univ w) (Finset.mem_univ v) hvw.symm
      omega
    have h0 : ∑ v : V, (G.degree v - 2) = 0 := Finset.sum_eq_zero fun v _ ↦ hle0 v
    omega
  obtain ⟨w, hw4, hw2⟩ := hex_w
  refine ⟨⟨w, ⟨hw4, hw2⟩, fun w' hw' ↦ ?_⟩,
    not_isDoublyEulerian_of_exists_forall_ne_degree_two heul hne w hw2⟩
  by_contra hne_w; have := hw2 w' hne_w; omega

/-- **Edge excess `ξ = 2` dichotomy (`Eulerian.tex:440`)**: any finite Eulerian graph with
`edgeExcess = 2` either has one vertex of degree `6` and all others of degree `2`, or two
distinct vertices of degree `4` and all others of degree `2`. -/
theorem excess_two_eulerian_dichotomy {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (heul : G.IsEulerianGraph) (hxs : G.edgeExcess = 2) :
    (∃! w : V, G.degree w = 6 ∧ ∀ v : V, v ≠ w → G.degree v = 2) ∨
      (∃ u v : V, u ≠ v ∧ G.degree u = 4 ∧ G.degree v = 4 ∧
        ∀ x : V, x ≠ u → x ≠ v → G.degree x = 2) := by
  classical
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr heul.connected.nonempty
  have hcardE : G.edgeFinset.card = Fintype.card V + 2 := by rw [edgeExcess_def] at hxs; omega
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hge2 : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_eulerian heul hne
  have hsum_excess : ∑ v : V, (G.degree v - 2) = 4 := by
    have h2V : ∑ _v ∈ (Finset.univ : Finset V), 2 = 2 * Fintype.card V := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.mul_comm]
    have hsum_add : ∑ v : V, (G.degree v - 2) + 2 * Fintype.card V = 2 * G.edgeFinset.card := by
      rw [← h2V, ← Finset.sum_add_distrib, ← sum_degrees_eq_twice_card_edges]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hge2 v)
    omega
  let S := (Finset.univ : Finset V).filter (fun v ↦ 4 ≤ G.degree v)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have h0 : ∑ v : V, (G.degree v - 2) = 0 := Finset.sum_eq_zero fun v _ ↦ by
      have hv := hemp (Finset.mem_univ v); obtain ⟨k, hk⟩ := heul.even_degree v
      have := hge2 v; omega
    omega
  have hS_sum : ∑ v ∈ S, (G.degree v - 2) = 4 := by
    have hcompl : ∀ v ∈ Sᶜ, G.degree v - 2 = 0 := fun v hv ↦ by
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have := hge2 v; obtain ⟨k, hk⟩ := heul.even_degree v; omega
    have hsplit := Finset.sum_add_sum_compl S (fun v ↦ G.degree v - 2)
    rw [Finset.sum_eq_zero hcompl, add_zero] at hsplit
    exact hsplit.trans hsum_excess
  have hS_card : S.card ≤ 2 := by
    have h2 : 2 * S.card ≤ ∑ v ∈ S, (G.degree v - 2) := by
      calc 2 * S.card = ∑ _v ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ S, (G.degree v - 2) := Finset.sum_le_sum fun v hv ↦ by
            have := (Finset.mem_filter.mp hv).2; omega
    omega
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
  · obtain ⟨w, hwS⟩ := Finset.card_eq_one.mp h1
    rw [hwS, Finset.sum_singleton] at hS_sum
    have hw_mem : w ∈ S := by rw [hwS]; simp
    have hw4 : 4 ≤ G.degree w := (Finset.mem_filter.mp hw_mem).2
    have hw2 : ∀ v : V, v ≠ w → G.degree v = 2 := fun v hvw ↦ by
      have hvS : v ∉ S := by rw [hwS]; simp [hvw]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvS
      have := hge2 v; obtain ⟨k, hk⟩ := heul.even_degree v; omega
    refine .inl ⟨w, ⟨by omega, hw2⟩, fun w' hw' ↦ ?_⟩
    by_contra hne_w; have := hw2 w' hne_w; omega
  · obtain ⟨u, v, huv, huvS⟩ := Finset.card_eq_two.mp h2
    rw [huvS, Finset.sum_pair huv] at hS_sum
    have hu_mem : u ∈ S := by rw [huvS]; simp
    have hv_mem : v ∈ S := by rw [huvS]; simp
    have hu4 : 4 ≤ G.degree u := (Finset.mem_filter.mp hu_mem).2
    have hv4 : 4 ≤ G.degree v := (Finset.mem_filter.mp hv_mem).2
    have hux : ∀ x : V, x ≠ u → x ≠ v → G.degree x = 2 := fun x hxu hxv ↦ by
      have hxS : x ∉ S := by rw [huvS]; simp [hxu, hxv]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxS
      have := hge2 x; obtain ⟨k, hk⟩ := heul.even_degree x; omega
    exact .inr ⟨u, v, huv, by omega, by omega, hux⟩

/-- **Edge excess `ξ = 2` possibility (1) (`Eulerian.tex:440`)**: any finite Eulerian graph with
one vertex of degree `6` and all others of degree `2` is not doubly Eulerian. -/
theorem excess_two_single_deg6_not_doublyEulerian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heul : G.IsEulerianGraph) (w : V)
    (hw : G.degree w = 6) (hdeg2 : ∀ v : V, v ≠ w → G.degree v = 2) : ¬ G.IsDoublyEulerian := by
  have hne : G.edgeFinset.Nonempty := by
    obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj w).mp (by omega)
    exact ⟨s(w, y), mem_edgeFinset.mpr hy⟩
  exact not_isDoublyEulerian_of_exists_forall_ne_degree_two heul hne w hdeg2

/-- Decidable adjacency instance for `excessOneExample`. -/
local instance instMinimalExcessOneExampleAdj : DecidableRel excessOneExample.Adj := by
  change DecidableRel (graphFromPairs 8 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Decidable adjacency instance for `excessTwoSingleHexExample`. -/
local instance instMinimalExcessTwoSingleHexExampleAdj :
    DecidableRel excessTwoSingleHexExample.Adj := by
  change DecidableRel (graphFromPairs 10 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Figure `fig:xs12` (a) (`xs1.tex`): `excessOneExample` is Eulerian with edge excess `1`, vertex
`0` of degree `4` and all other vertices of degree `2`, and is not doubly Eulerian. -/
theorem excessOneExample_props :
    excessOneExample.IsEulerianGraph ∧
    excessOneExample.edgeExcess = 1 ∧
    excessOneExample.degree 0 = 4 ∧
    (∀ v : Fin 8, v ≠ 0 → excessOneExample.degree v = 2) ∧
    ¬ excessOneExample.IsDoublyEulerian := by
  have hconn : excessOneExample.Connected := by
    have hreach : ∀ v : Fin 8, excessOneExample.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.rfl
      · exact (by decide : excessOneExample.Adj 0 1).reachable
      · exact (by decide : excessOneExample.Adj 0 1).reachable.trans
          (by decide : excessOneExample.Adj 1 2).reachable
      · exact (by decide : excessOneExample.Adj 0 4).reachable.trans
          (by decide : excessOneExample.Adj 4 3).reachable
      · exact (by decide : excessOneExample.Adj 0 4).reachable
      · exact (by decide : excessOneExample.Adj 0 5).reachable
      · exact (by decide : excessOneExample.Adj 0 5).reachable.trans
          (by decide : excessOneExample.Adj 5 6).reachable
      · exact (by decide : excessOneExample.Adj 0 7).reachable
    exact Connected.mk (fun a b ↦ (hreach a).symm.trans (hreach b))
  have hev : ∀ v : Fin 8, Even (excessOneExample.degree v) := fun v ↦ by fin_cases v <;> decide
  have heul : excessOneExample.IsEulerianGraph := isEulerianGraph_iff.mpr ⟨hconn, hev⟩
  have hxs : excessOneExample.edgeExcess = 1 := by
    rw [edgeExcess_def]
    have hc : excessOneExample.edgeFinset.card = 9 := by decide
    simp [hc]
  have hdeg0 : excessOneExample.degree 0 = 4 := by decide
  have hdeg2 : ∀ v : Fin 8, v ≠ 0 → excessOneExample.degree v = 2 := by
    intro v hv; fin_cases v <;> first | exact absurd rfl hv | decide
  exact ⟨heul, hxs, hdeg0, hdeg2, (excess_one_eulerian_structure heul hxs).2⟩

/-- Figure `fig:xs12` (b) (`xs2.tex`): `excessTwoSingleHexExample` is Eulerian with edge excess `2`,
vertex `1` of degree `6` and all other vertices of degree `2`, and is not doubly Eulerian. -/
theorem excessTwoSingleHexExample_props :
    excessTwoSingleHexExample.IsEulerianGraph ∧
    excessTwoSingleHexExample.edgeExcess = 2 ∧
    excessTwoSingleHexExample.degree 1 = 6 ∧
    (∀ v : Fin 10, v ≠ 1 → excessTwoSingleHexExample.degree v = 2) ∧
    ¬ excessTwoSingleHexExample.IsDoublyEulerian := by
  have hconn : excessTwoSingleHexExample.Connected := by
    have hreach : ∀ v : Fin 10, excessTwoSingleHexExample.Reachable 1 v := fun v ↦ by
      fin_cases v
      · exact (by decide : excessTwoSingleHexExample.Adj 1 0).reachable
      · exact Reachable.rfl
      · exact (by decide : excessTwoSingleHexExample.Adj 1 2).reachable
      · exact (by decide : excessTwoSingleHexExample.Adj 1 3).reachable
      · exact (by decide : excessTwoSingleHexExample.Adj 1 3).reachable.trans
          (by decide : excessTwoSingleHexExample.Adj 3 4).reachable
      · exact (by decide : excessTwoSingleHexExample.Adj 1 0).reachable.trans
          (by decide : excessTwoSingleHexExample.Adj 0 5).reachable
      · exact (by decide : excessTwoSingleHexExample.Adj 1 7).reachable.trans
          (by decide : excessTwoSingleHexExample.Adj 7 6).reachable
      · exact (by decide : excessTwoSingleHexExample.Adj 1 7).reachable
      · exact (by decide : excessTwoSingleHexExample.Adj 1 8).reachable
      · exact (by decide : excessTwoSingleHexExample.Adj 1 9).reachable
    exact Connected.mk (fun a b ↦ (hreach a).symm.trans (hreach b))
  have hev : ∀ v : Fin 10, Even (excessTwoSingleHexExample.degree v) := fun v ↦ by
    fin_cases v <;> decide
  have heul : excessTwoSingleHexExample.IsEulerianGraph := isEulerianGraph_iff.mpr ⟨hconn, hev⟩
  have hxs : excessTwoSingleHexExample.edgeExcess = 2 := by
    rw [edgeExcess_def]
    have hc : excessTwoSingleHexExample.edgeFinset.card = 12 := by decide
    simp [hc]
  have hdeg1 : excessTwoSingleHexExample.degree 1 = 6 := by decide
  have hdeg2 : ∀ v : Fin 10, v ≠ 1 → excessTwoSingleHexExample.degree v = 2 := by
    intro v hv; fin_cases v <;> first | exact absurd rfl hv | decide
  exact ⟨heul, hxs, hdeg1, hdeg2,
    excess_two_single_deg6_not_doublyEulerian heul 1 hdeg1 hdeg2⟩

end EdgeExcess

/-! ### Path API, Eulerianity, and symmetries for $\Gamma(a, b, c, d)$ -/

section GammaAPI

/-- Index of the four internal paths between `u` and `v` in `gammaGraph a b c d`. -/
inductive GammaPath : Type
  | A | B | C | D
  deriving DecidableEq

/-- Number of internal degree-2 vertices on path `P` of `gammaGraph a b c d`. -/
@[expose] def gammaPathLen (a b c d : ℕ) : GammaPath → ℕ
  | .A => a
  | .B => b
  | .C => c
  | .D => d

@[simp]
theorem gammaPathLen_A (a b c d : ℕ) : gammaPathLen a b c d .A = a := rfl

@[simp]
theorem gammaPathLen_B (a b c d : ℕ) : gammaPathLen a b c d .B = b := rfl

@[simp]
theorem gammaPathLen_C (a b c d : ℕ) : gammaPathLen a b c d .C = c := rfl

@[simp]
theorem gammaPathLen_D (a b c d : ℕ) : gammaPathLen a b c d .D = d := rfl

/-- The `i`-th internal vertex along path `P` of `gammaGraph a b c d` (ordered from `u` to `v`). -/
@[expose] def gammaPathVert {a b c d : ℕ} :
    (P : GammaPath) → Fin (gammaPathLen a b c d P) → GammaVertex a b c d
  | .A, i => .onA i
  | .B, i => .onB i
  | .C, i => .onC i
  | .D, i => .onD i

theorem gammaPathVert_D {a b c d : ℕ} (i : Fin d) :
    gammaPathVert (a := a) (b := b) (c := c) (d := d) .D i = .onD i := rfl

theorem gammaPathVert_injective {a b c d : ℕ} {P Q : GammaPath}
    {i : Fin (gammaPathLen a b c d P)} {j : Fin (gammaPathLen a b c d Q)}
    (h : gammaPathVert P i = gammaPathVert Q j) : P = Q ∧ i.val = j.val := by
  cases P <;> cases Q <;> simp only [gammaPathVert] at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem gammaPathVert_ne_u {a b c d : ℕ} (P : GammaPath) (i : Fin (gammaPathLen a b c d P)) :
    gammaPathVert P i ≠ .u := by cases P <;> simp [gammaPathVert]

theorem gammaPathVert_ne_v {a b c d : ℕ} (P : GammaPath) (i : Fin (gammaPathLen a b c d P)) :
    gammaPathVert P i ≠ .v := by cases P <;> simp [gammaPathVert]

theorem gammaGraph_adj_u_vert {a b c d : ℕ} (P : GammaPath)
    (i : Fin (gammaPathLen a b c d P)) :
    (gammaGraph a b c d).Adj .u (gammaPathVert P i) ↔ i.val = 0 := by
  cases P <;> rfl

theorem gammaGraph_adj_v_vert {a b c d : ℕ} (P : GammaPath)
    (i : Fin (gammaPathLen a b c d P)) :
    (gammaGraph a b c d).Adj .v (gammaPathVert P i) ↔ i.val + 1 = gammaPathLen a b c d P := by
  cases P <;> rfl

theorem gammaGraph_adj_vert_vert {a b c d : ℕ} {P Q : GammaPath}
    (i : Fin (gammaPathLen a b c d P)) (j : Fin (gammaPathLen a b c d Q)) :
    (gammaGraph a b c d).Adj (gammaPathVert P i) (gammaPathVert Q j) ↔
      P = Q ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  cases P <;> cases Q <;>
    first
    | exact ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
    | exact ⟨False.elim, fun ⟨h, _⟩ ↦ by cases h⟩

private lemma gammaVertex_cover {a b c d : ℕ} (y : GammaVertex a b c d) :
    y = .u ∨ y = .v ∨ ∃ (Q : GammaPath) (j : Fin (gammaPathLen a b c d Q)),
      y = gammaPathVert Q j := by
  cases y with
  | u => exact .inl rfl
  | v => exact .inr (.inl rfl)
  | onA j => exact .inr (.inr ⟨.A, j, rfl⟩)
  | onB j => exact .inr (.inr ⟨.B, j, rfl⟩)
  | onC j => exact .inr (.inr ⟨.C, j, rfl⟩)
  | onD j => exact .inr (.inr ⟨.D, j, rfl⟩)

private def gammaSwapFun {a b c d : ℕ} : GammaVertex a b c d → GammaVertex a b c d
  | .u => .v
  | .v => .u
  | .onA i => .onA ⟨a - 1 - i.val, by omega⟩
  | .onB i => .onB ⟨b - 1 - i.val, by omega⟩
  | .onC i => .onC ⟨c - 1 - i.val, by omega⟩
  | .onD i => .onD ⟨d - 1 - i.val, by omega⟩

private lemma gammaSwapFun_invol {a b c d : ℕ} (x : GammaVertex a b c d) :
    gammaSwapFun (gammaSwapFun x) = x := by
  cases x <;> simp [gammaSwapFun, Fin.ext_iff] <;> omega

private lemma gammaSwapFun_vert {a b c d : ℕ} (P : GammaPath)
    (i : Fin (gammaPathLen a b c d P)) :
    gammaSwapFun (gammaPathVert P i) =
      gammaPathVert P ⟨gammaPathLen a b c d P - 1 - i.val, by omega⟩ := by
  cases P <;> rfl

private lemma gammaSwapFun_adj {a b c d : ℕ} {x y : GammaVertex a b c d}
    (h : (gammaGraph a b c d).Adj x y) :
    (gammaGraph a b c d).Adj (gammaSwapFun x) (gammaSwapFun y) := by
  rcases gammaVertex_cover x with rfl | rfl | ⟨P, i, rfl⟩ <;>
    rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
  · exact absurd h ((gammaGraph a b c d).loopless.irrefl .u)
  · change (gammaGraph a b c d).Adj .v .u; exact h.symm
  · rw [gammaGraph_adj_u_vert] at h
    rw [gammaSwapFun_vert]; change (gammaGraph a b c d).Adj .v _; rw [gammaGraph_adj_v_vert]
    dsimp; have := j.isLt; omega
  · change (gammaGraph a b c d).Adj .u .v; exact h.symm
  · exact absurd h ((gammaGraph a b c d).loopless.irrefl .v)
  · rw [gammaGraph_adj_v_vert] at h
    rw [gammaSwapFun_vert]; change (gammaGraph a b c d).Adj .u _; rw [gammaGraph_adj_u_vert]
    dsimp; have := j.isLt; omega
  · rw [adj_comm, gammaGraph_adj_u_vert] at h
    rw [gammaSwapFun_vert]; change (gammaGraph a b c d).Adj _ .v
    rw [adj_comm, gammaGraph_adj_v_vert]; dsimp; have := i.isLt; omega
  · rw [adj_comm, gammaGraph_adj_v_vert] at h
    rw [gammaSwapFun_vert]; change (gammaGraph a b c d).Adj _ .u
    rw [adj_comm, gammaGraph_adj_u_vert]; dsimp; have := i.isLt; omega
  · rw [gammaGraph_adj_vert_vert] at h
    rcases h with ⟨rfl, hij⟩
    rw [gammaSwapFun_vert, gammaSwapFun_vert, gammaGraph_adj_vert_vert]
    refine ⟨rfl, ?_⟩
    dsimp; have := i.isLt; have := j.isLt; omega

/-- The reflection automorphism of `gammaGraph a b c d` swapping `u ↔ v` and reversing each of
the four paths `A, B, C, D`. -/
@[expose] def gammaSwapIso (a b c d : ℕ) : gammaGraph a b c d ≃g gammaGraph a b c d where
  toFun
    | .u => .v
    | .v => .u
    | .onA i => .onA ⟨a - 1 - i.val, by omega⟩
    | .onB i => .onB ⟨b - 1 - i.val, by omega⟩
    | .onC i => .onC ⟨c - 1 - i.val, by omega⟩
    | .onD i => .onD ⟨d - 1 - i.val, by omega⟩
  invFun
    | .u => .v
    | .v => .u
    | .onA i => .onA ⟨a - 1 - i.val, by omega⟩
    | .onB i => .onB ⟨b - 1 - i.val, by omega⟩
    | .onC i => .onC ⟨c - 1 - i.val, by omega⟩
    | .onD i => .onD ⟨d - 1 - i.val, by omega⟩
  left_inv x := by
    change gammaSwapFun (gammaSwapFun x) = x
    exact gammaSwapFun_invol x
  right_inv x := by
    change gammaSwapFun (gammaSwapFun x) = x
    exact gammaSwapFun_invol x
  map_rel_iff' := by
    intro x y
    change (gammaGraph a b c d).Adj (gammaSwapFun x) (gammaSwapFun y) ↔
      (gammaGraph a b c d).Adj x y
    refine ⟨fun h ↦ ?_, gammaSwapFun_adj⟩
    have h' := gammaSwapFun_adj h
    rwa [gammaSwapFun_invol x, gammaSwapFun_invol y] at h'

@[simp]
theorem gammaSwapIso_u (a b c d : ℕ) : gammaSwapIso a b c d .u = .v := rfl

@[simp]
theorem gammaSwapIso_v (a b c d : ℕ) : gammaSwapIso a b c d .v = .u := rfl

@[simp]
theorem gammaSwapIso_vert {a b c d : ℕ} (P : GammaPath)
    (i : Fin (gammaPathLen a b c d P)) :
    gammaSwapIso a b c d (gammaPathVert P i) =
      gammaPathVert P ⟨gammaPathLen a b c d P - 1 - i.val, by omega⟩ := by
  cases P <;> rfl

/-- Walk along path `P` from `gammaPathVert P ⟨k, _⟩` to `.v` in `r + 1` steps. -/
@[expose] def gammaToVAux {a b c d : ℕ} (P : GammaPath) :
    ∀ (r k : ℕ) (h : k + r + 1 = gammaPathLen a b c d P),
      (gammaGraph a b c d).Walk (gammaPathVert P ⟨k, by omega⟩) .v
  | 0, k, h =>
    Walk.cons ((gammaGraph_adj_v_vert P ⟨k, by omega⟩).mpr (by omega)).symm Walk.nil
  | r + 1, k, h =>
    have hadj : (gammaGraph a b c d).Adj (gammaPathVert P ⟨k, by omega⟩)
        (gammaPathVert P ⟨k + 1, by omega⟩) :=
      (gammaGraph_adj_vert_vert _ _).mpr ⟨rfl, .inl rfl⟩
    Walk.cons hadj (gammaToVAux P r (k + 1) (by omega))

/-- Walk along path `P` from `gammaPathVert P ⟨k, _⟩` to `.u` in `k + 1` steps. -/
@[expose] def gammaToUAux {a b c d : ℕ} (P : GammaPath) :
    ∀ (k : ℕ) (hk : k < gammaPathLen a b c d P),
      (gammaGraph a b c d).Walk (gammaPathVert P ⟨k, hk⟩) .u
  | 0, hk =>
    Walk.cons ((gammaGraph_adj_u_vert P ⟨0, hk⟩).mpr rfl).symm Walk.nil
  | k + 1, hk =>
    have hadj : (gammaGraph a b c d).Adj (gammaPathVert P ⟨k + 1, hk⟩)
        (gammaPathVert P ⟨k, by omega⟩) :=
      (gammaGraph_adj_vert_vert _ _).mpr ⟨rfl, .inr rfl⟩
    Walk.cons hadj (gammaToUAux P k (by omega))

/-- Reverse walk from `.u` to `gammaPathVert P ⟨k, hk⟩` along path `P` in `k + 1` steps. -/
@[expose] def gammaFromUAux {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) :
    (gammaGraph a b c d).Walk .u (gammaPathVert P ⟨k, hk⟩) :=
  (gammaToUAux P k hk).reverse

/-- Reverse walk from `.v` to `gammaPathVert P ⟨k, _⟩` along path `P` in `r + 1` steps. -/
@[expose] def gammaFromVAux {a b c d : ℕ} (P : GammaPath) (r k : ℕ)
    (h : k + r + 1 = gammaPathLen a b c d P) :
    (gammaGraph a b c d).Walk .v (gammaPathVert P ⟨k, by omega⟩) :=
  (gammaToVAux P r k h).reverse

/-- Full walk along path `P` from `.u` to `.v` in `gammaPathLen a b c d P + 1` steps. -/
@[expose] def gammaWalkUV {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) :
    (gammaGraph a b c d).Walk .u .v :=
  match hn : gammaPathLen a b c d P with
  | 0 => Walk.cons (hzero hn) Walk.nil
  | r + 1 =>
    Walk.cons ((gammaGraph_adj_u_vert P ⟨0, by omega⟩).mpr rfl) (gammaToVAux P r 0 (by omega))

/-- Full walk along path `P` from `.v` to `.u` in `gammaPathLen a b c d P + 1` steps. -/
@[expose] def gammaWalkVU {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) :
    (gammaGraph a b c d).Walk .v .u :=
  (gammaWalkUV P hzero).reverse

@[simp]
theorem gammaToVAux_length {a b c d : ℕ} (P : GammaPath) (r k : ℕ)
    (h : k + r + 1 = gammaPathLen a b c d P) : (gammaToVAux P r k h).length = r + 1 := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => simp [gammaToVAux, ih]

@[simp]
theorem gammaToUAux_length {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) : (gammaToUAux P k hk).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gammaToUAux, ih]

@[simp]
theorem gammaFromUAux_length {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) : (gammaFromUAux P k hk).length = k + 1 := by
  simp [gammaFromUAux]

@[simp]
theorem gammaFromVAux_length {a b c d : ℕ} (P : GammaPath) (r k : ℕ)
    (h : k + r + 1 = gammaPathLen a b c d P) : (gammaFromVAux P r k h).length = r + 1 := by
  simp [gammaFromVAux]

@[simp]
theorem gammaWalkUV_length {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) :
    (gammaWalkUV P hzero).length = gammaPathLen a b c d P + 1 := by
  unfold gammaWalkUV; split <;> next h => simp [h]

@[simp]
theorem gammaWalkVU_length {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) :
    (gammaWalkVU P hzero).length = gammaPathLen a b c d P + 1 := by
  simp [gammaWalkVU]

theorem gammaFromUAux_edges {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) :
    (gammaFromUAux P k hk).edges = (gammaToUAux P k hk).edges.reverse := by
  simp [gammaFromUAux]

theorem gammaFromVAux_edges {a b c d : ℕ} (P : GammaPath) (r k : ℕ)
    (h : k + r + 1 = gammaPathLen a b c d P) :
    (gammaFromVAux P r k h).edges = (gammaToVAux P r k h).edges.reverse := by
  simp [gammaFromVAux]

theorem gammaWalkVU_edges {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) :
    (gammaWalkVU P hzero).edges = (gammaWalkUV P hzero).edges.reverse := by
  simp [gammaWalkVU]

theorem gammaToVAux_getVert {a b c d : ℕ} (P : GammaPath) (r k : ℕ)
    (h : k + r + 1 = gammaPathLen a b c d P) (j : ℕ) :
    (gammaToVAux P r k h).getVert j =
      if hj : j ≤ r then gammaPathVert P ⟨k + j, by omega⟩ else .v := by
  induction r generalizing k j with
  | zero => cases j <;> simp [gammaToVAux]
  | succ r ih =>
    cases j with
    | zero => simp [gammaToVAux]
    | succ j' =>
      simp only [gammaToVAux, Walk.getVert_cons_succ, ih]
      split_ifs with h1 h2 h2
      · congr 2; omega
      · omega
      · omega
      · rfl

theorem gammaToUAux_getVert {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) (j : ℕ) :
    (gammaToUAux P k hk).getVert j =
      if hj : j ≤ k then gammaPathVert P ⟨k - j, by omega⟩ else .u := by
  induction k generalizing j with
  | zero => cases j <;> simp [gammaToUAux]
  | succ k ih =>
    cases j with
    | zero => simp [gammaToUAux]
    | succ j' =>
      simp only [gammaToUAux, Walk.getVert_cons_succ, ih]
      split_ifs with h1 h2 h2
      · congr 2; omega
      · omega
      · omega
      · rfl

theorem gammaFromUAux_getVert {a b c d : ℕ} (P : GammaPath) (k : ℕ)
    (hk : k < gammaPathLen a b c d P) (j : ℕ) :
    (gammaFromUAux P k hk).getVert j =
      if j = 0 then .u
      else if hj : j ≤ k + 1 then gammaPathVert P ⟨j - 1, by omega⟩
      else gammaPathVert P ⟨k, hk⟩ := by
  rw [gammaFromUAux, Walk.getVert_reverse, gammaToUAux_length, gammaToUAux_getVert]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · by_cases hj : j ≤ k + 1
    · simp only [hj0, ↓reduceIte, hj, ↓reduceDIte, show k + 1 - j ≤ k by omega]
      congr 2; omega
    · simp only [hj0, ↓reduceIte, hj, ↓reduceDIte, show k + 1 - j = 0 by omega, Nat.zero_le,
        Nat.sub_zero]

theorem gammaFromVAux_getVert {a b c d : ℕ} (P : GammaPath) (r k : ℕ)
    (h : k + r + 1 = gammaPathLen a b c d P) (j : ℕ) :
    (gammaFromVAux P r k h).getVert j =
      if hj0 : j = 0 then .v
      else if hj : j ≤ r + 1 then gammaPathVert P ⟨k + r + 1 - j, by omega⟩
      else gammaPathVert P ⟨k, by omega⟩ := by
  rw [gammaFromVAux, Walk.getVert_reverse, gammaToVAux_length, gammaToVAux_getVert]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · by_cases hj : j ≤ r + 1
    · simp only [hj0, ↓reduceDIte, hj, show r + 1 - j ≤ r by omega]
      congr 2; omega
    · simp only [hj0, ↓reduceDIte, hj, show r + 1 - j = 0 by omega, Nat.zero_le,
        Nat.add_zero]

theorem gammaWalkUV_getVert {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) (j : ℕ) :
    (gammaWalkUV P hzero).getVert j =
      if hj0 : j = 0 then .u
      else if hj : j ≤ gammaPathLen a b c d P then gammaPathVert P ⟨j - 1, by omega⟩
      else .v := by
  unfold gammaWalkUV
  split
  · next hn => cases j <;> simp [hn]
  · next r hn =>
    have hn' : gammaPathLen a b c d P = r + 1 := hn
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Walk.getVert_cons_succ, gammaToVAux_getVert, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte]
      split_ifs with h1 h2 h2
      · congr 2; omega
      · omega
      · omega
      · rfl

theorem gammaWalkVU_getVert {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) (j : ℕ) :
    (gammaWalkVU P hzero).getVert j =
      if hj0 : j = 0 then .v
      else if hj : j ≤ gammaPathLen a b c d P then
        gammaPathVert P ⟨gammaPathLen a b c d P - j, by omega⟩
      else .u := by
  rw [gammaWalkVU, Walk.getVert_reverse, gammaWalkUV_length, gammaWalkUV_getVert]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · by_cases hj : j ≤ gammaPathLen a b c d P
    · simp only [hj0, ↓reduceDIte, hj,
        show gammaPathLen a b c d P + 1 - j ≠ 0 by omega,
        show gammaPathLen a b c d P + 1 - j ≤ gammaPathLen a b c d P by omega]
      congr 2; omega
    · simp [hj0, hj, show gammaPathLen a b c d P + 1 - j = 0 by omega]

private lemma gammaToVAux_irrel {a b c d : ℕ} (P : GammaPath) {r₁ r₂ k : ℕ} (hr : r₁ = r₂)
    (h₁ : k + r₁ + 1 = gammaPathLen a b c d P) (h₂ : k + r₂ + 1 = gammaPathLen a b c d P) :
    (gammaToVAux P r₁ k h₁).edges = (gammaToVAux P r₂ k h₂).edges := by
  subst hr; rfl

theorem gammaWalkUV_edges_eq {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v)
    {r k : ℕ} (hk : k < gammaPathLen a b c d P) (h : k + r + 1 = gammaPathLen a b c d P) :
    (gammaToUAux P k hk).edges.reverse ++ (gammaToVAux P r k h).edges =
      (gammaWalkUV P hzero).edges := by
  have hr_eq : r = gammaPathLen a b c d P - 1 - k := by omega
  subst hr_eq
  unfold gammaWalkUV
  split
  · next hn => omega
  · next n' hn =>
    clear hzero
    induction k with
    | zero =>
      simp only [gammaToUAux, Walk.edges_cons, Walk.edges_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append]
      congr 1
      · exact Sym2.eq_swap
      · exact gammaToVAux_irrel (a := a) (b := b) (c := c) (d := d) P (by omega) h _
    | succ k ih =>
      have hk_prev : k < gammaPathLen a b c d P := by omega
      have ih' := ih hk_prev (by omega)
      have hr1 : gammaPathLen a b c d P - 1 - k =
          (gammaPathLen a b c d P - 1 - (k + 1)) + 1 := by omega
      have hp1 : k + (gammaPathLen a b c d P - 1 - k) + 1 = gammaPathLen a b c d P := by omega
      have hp2 : k + ((gammaPathLen a b c d P - 1 - (k + 1)) + 1) + 1 =
          gammaPathLen a b c d P := by omega
      have h_eq : (gammaToVAux (a := a) (b := b) (c := c) (d := d) P
            (gammaPathLen a b c d P - 1 - k) k hp1).edges =
          (gammaToVAux (a := a) (b := b) (c := c) (d := d) P
            ((gammaPathLen a b c d P - 1 - (k + 1)) + 1) k hp2).edges :=
        gammaToVAux_irrel (a := a) (b := b) (c := c) (d := d) P hr1 hp1 hp2
      rw [h_eq, gammaToVAux, Walk.edges_cons] at ih'
      rw [gammaToUAux, Walk.edges_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, Sym2.eq_swap]
      exact ih'

private lemma gammaPath_edges_nodup {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v) :
    (gammaWalkUV P hzero).edges.Nodup := by
  refine Walk.edges_nodup_of_support_nodup ?_
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi_len : (gammaWalkUV P hzero).support.length = gammaPathLen a b c d P + 2 := by
    rw [Walk.length_support, gammaWalkUV_length]
  have hi_lt : i.val < gammaPathLen a b c d P + 2 := hi_len ▸ i.isLt
  have hj_lt : j.val < gammaPathLen a b c d P + 2 := hi_len ▸ j.isLt
  dsimp only at hij
  rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert,
    gammaWalkUV_getVert, gammaWalkUV_getVert] at hij
  split_ifs at hij with h1 h2 h3 h4 h5 h6
  all_goals first
    | (ext; omega)
    | exact absurd hij (gammaPathVert_ne_u _ _)
    | exact absurd hij.symm (gammaPathVert_ne_u _ _)
    | exact absurd hij (gammaPathVert_ne_v _ _)
    | exact absurd hij.symm (gammaPathVert_ne_v _ _)
    | (obtain ⟨_, heq⟩ := gammaPathVert_injective hij; dsimp at heq; ext; omega)

private lemma mem_gammaWalkUV_edges_iff {a b c d : ℕ} (P : GammaPath)
    (hzero : gammaPathLen a b c d P = 0 → (gammaGraph a b c d).Adj .u .v)
    {e : Sym2 (GammaVertex a b c d)} :
    e ∈ (gammaWalkUV P hzero).edges ↔
      if hn : gammaPathLen a b c d P = 0 then e = s(.u, .v)
      else e = s(.u, gammaPathVert P ⟨0, Nat.pos_of_ne_zero hn⟩) ∨
        e = s(gammaPathVert P ⟨gammaPathLen a b c d P - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn)
          zero_lt_one⟩, .v) ∨
        ∃ j : ℕ, ∃ hj : j + 1 < gammaPathLen a b c d P,
          e = s(gammaPathVert P ⟨j, Nat.lt_of_succ_lt hj⟩, gammaPathVert P ⟨j + 1, hj⟩) := by
  induction e using Sym2.ind with | _ y z =>
  rw [Walk.mk_mem_edges_iff_exists, gammaWalkUV_length]
  by_cases hn : gammaPathLen a b c d P = 0
  · simp only [hn, ↓reduceDIte, zero_add, Nat.lt_one_iff]
    constructor
    · rintro ⟨i, rfl, hi⟩
      simp only [gammaWalkUV_getVert, hn, ↓reduceDIte, le_zero_iff] at hi
      exact hi.symm
    · intro he
      refine ⟨0, rfl, ?_⟩
      simp only [gammaWalkUV_getVert, hn, ↓reduceDIte, le_zero_iff]
      exact he.symm
  · simp only [hn, ↓reduceDIte]
    have hpos : 0 < gammaPathLen a b c d P := Nat.pos_of_ne_zero hn
    constructor
    · rintro ⟨i, hi, he⟩
      rw [gammaWalkUV_getVert, gammaWalkUV_getVert] at he
      rcases i with _ | i
      · simp only [↓reduceDIte, Nat.zero_add,
          show 1 ≤ gammaPathLen a b c d P by omega, Nat.sub_self] at he
        exact .inl he.symm
      · by_cases hlast : i + 1 = gammaPathLen a b c d P
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            show i + 1 ≤ gammaPathLen a b c d P by omega,
            show ¬ (i + 1 + 1 ≤ gammaPathLen a b c d P) by omega, Nat.add_sub_cancel] at he
          refine .inr (.inl ?_)
          rw [← he]; congr 2; ext; dsimp; omega
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            show i + 1 ≤ gammaPathLen a b c d P by omega,
            show i + 1 + 1 ≤ gammaPathLen a b c d P by omega, Nat.add_sub_cancel] at he
          refine .inr (.inr ⟨i, by omega, ?_⟩)
          rw [← he]
    · rintro (he | he | ⟨j, hj, he⟩)
      · rw [he]
        exact ⟨0, by omega, by simp [gammaWalkUV_getVert, show 1 ≤ gammaPathLen a b c d P by omega]⟩
      · rw [he]
        refine ⟨gammaPathLen a b c d P, by omega, ?_⟩
        simp [gammaWalkUV_getVert, hn,
          show ¬ gammaPathLen a b c d P + 1 ≤ gammaPathLen a b c d P by omega]
      · rw [he]
        refine ⟨j + 1, by omega, ?_⟩
        simp [gammaWalkUV_getVert, show j + 1 ≤ gammaPathLen a b c d P by omega,
          show j + 1 + 1 ≤ gammaPathLen a b c d P by omega]

theorem gammaWalkUV_all_edges_nodup {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let hA : gammaPathLen a b c d .A = 0 → (gammaGraph a b c d).Adj .u .v :=
      fun h ↦ gammaGraph_adj_u_v.mpr (.inl h)
    let hB : gammaPathLen a b c d .B = 0 → (gammaGraph a b c d).Adj .u .v :=
      fun h ↦ absurd h (by simp [gammaPathLen]; omega)
    let hC : gammaPathLen a b c d .C = 0 → (gammaGraph a b c d).Adj .u .v :=
      fun h ↦ absurd h (by simp [gammaPathLen]; omega)
    let hD : gammaPathLen a b c d .D = 0 → (gammaGraph a b c d).Adj .u .v :=
      fun h ↦ absurd h (by simp [gammaPathLen]; omega)
    ((gammaWalkUV .A hA).edges ++ (gammaWalkUV .B hB).edges ++
      (gammaWalkUV .C hC).edges ++ (gammaWalkUV .D hD).edges).Nodup := by
  intro hA hB hC hD
  have hdisj_PQ : ∀ {P Q : GammaPath} (hP : gammaPathLen a b c d P = 0 → _)
      (hQ : gammaPathLen a b c d Q = 0 → _), P ≠ Q → 1 ≤ gammaPathLen a b c d Q →
      List.Disjoint (gammaWalkUV P hP).edges (gammaWalkUV Q hQ).edges := by
    intro P Q hP hQ hPQ hQpos e heP heQ
    rw [mem_gammaWalkUV_edges_iff] at heP heQ
    have hQ0 : gammaPathLen a b c d Q ≠ 0 := by omega
    simp only [hQ0, ↓reduceDIte] at heQ
    have has_Q : ∃ j, gammaPathVert Q j ∈ e := by
      rcases heQ with rfl | rfl | ⟨j, hj, rfl⟩
      · exact ⟨⟨0, hQpos⟩, Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨gammaPathLen a b c d Q - 1, Nat.sub_lt hQpos zero_lt_one⟩,
          Sym2.mem_mk_left _ _⟩
      · exact ⟨⟨j, Nat.lt_of_succ_lt hj⟩, Sym2.mem_mk_left _ _⟩
    obtain ⟨j, hj_mem⟩ := has_Q
    by_cases hP0 : gammaPathLen a b c d P = 0
    · simp only [hP0, ↓reduceDIte] at heP
      rw [heP, Sym2.mem_iff] at hj_mem
      rcases hj_mem with h | h
      · exact gammaPathVert_ne_u Q j h
      · exact gammaPathVert_ne_v Q j h
    · simp only [hP0, ↓reduceDIte] at heP
      rcases heP with rfl | rfl | ⟨k, hk, rfl⟩ <;> simp only [Sym2.mem_iff] at hj_mem
      · rcases hj_mem with h | h
        · exact gammaPathVert_ne_u Q j h
        · exact hPQ (gammaPathVert_injective h).1.symm
      · rcases hj_mem with h | h
        · exact hPQ (gammaPathVert_injective h).1.symm
        · exact gammaPathVert_ne_v Q j h
      · rcases hj_mem with h | h <;> exact hPQ (gammaPathVert_injective h).1.symm
  simp only [List.nodup_append]
  refine ⟨⟨⟨gammaPath_edges_nodup _ _, gammaPath_edges_nodup _ _,
    fun e heA e' heB heq ↦
      hdisj_PQ hA hB (by decide) (by simp [gammaPathLen]; omega) heA (heq ▸ heB)⟩,
    gammaPath_edges_nodup _ _, fun e heAB e' heC heq ↦ ?_⟩,
    gammaPath_edges_nodup _ _, fun e heABC e' heD heq ↦ ?_⟩
  · simp only [List.mem_append] at heAB
    rcases heAB with heA | heB
    · exact hdisj_PQ hA hC (by decide) (by simp [gammaPathLen]; omega) heA (heq ▸ heC)
    · exact hdisj_PQ hB hC (by decide) (by simp [gammaPathLen]; omega) heB (heq ▸ heC)
  · simp only [List.mem_append] at heABC
    rcases heABC with (heA | heB) | heC
    · exact hdisj_PQ hA hD (by decide) (by simp [gammaPathLen]; omega) heA (heq ▸ heD)
    · exact hdisj_PQ hB hD (by decide) (by simp [gammaPathLen]; omega) heB (heq ▸ heD)
    · exact hdisj_PQ hC hD (by decide) (by simp [gammaPathLen]; omega) heC (heq ▸ heD)

theorem gammaGraph_degree_vert {a b c d : ℕ} (P : GammaPath)
    (i : Fin (gammaPathLen a b c d P)) :
    (gammaGraph a b c d).degree (gammaPathVert P i) = 2 := by
  let pred : GammaVertex a b c d :=
    if h0 : i.val = 0 then .u else gammaPathVert P ⟨i.val - 1, by omega⟩
  let succ : GammaVertex a b c d :=
    if hlast : i.val + 1 = gammaPathLen a b c d P then .v
    else gammaPathVert P ⟨i.val + 1, by omega⟩
  have hne : pred ≠ succ := by
    dsimp [pred, succ]; split_ifs
    · simp
    · exact (gammaPathVert_ne_u _ _).symm
    · exact gammaPathVert_ne_v _ _
    · intro heq; obtain ⟨_, hval⟩ := gammaPathVert_injective heq; dsimp at hval; omega
  have hnb : (gammaGraph a b c d).neighborFinset (gammaPathVert P i) = {pred, succ} := by
    ext y
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
    · rw [adj_comm, gammaGraph_adj_u_vert]
      by_cases h0 : i.val = 0
      · simp [pred, h0]
      · refine ⟨fun h ↦ absurd h h0, fun h ↦ ?_⟩
        exfalso
        rcases h with h | h
        · dsimp [pred] at h; split_ifs at h
          exact gammaPathVert_ne_u _ _ h.symm
        · dsimp [succ] at h; split_ifs at h
          exact gammaPathVert_ne_u _ _ h.symm
    · rw [adj_comm, gammaGraph_adj_v_vert]
      by_cases hlast : i.val + 1 = gammaPathLen a b c d P
      · simp [succ, hlast]
      · refine ⟨fun h ↦ absurd h hlast, fun h ↦ ?_⟩
        exfalso
        rcases h with h | h
        · dsimp [pred] at h; split_ifs at h
          exact gammaPathVert_ne_v _ _ h.symm
        · dsimp [succ] at h; split_ifs at h
          exact gammaPathVert_ne_v _ _ h.symm
    · rw [gammaGraph_adj_vert_vert]
      constructor
      · rintro ⟨rfl, hij | hji⟩
        · refine .inr ?_
          dsimp [succ]; split_ifs
          · omega
          · congr 1; ext; exact hij.symm
        · refine .inl ?_
          dsimp [pred]; split_ifs
          · omega
          · congr 1; ext; dsimp; omega
      · rintro (h | h)
        · dsimp [pred] at h; split_ifs at h with h0
          · exact absurd h (gammaPathVert_ne_u _ _)
          · obtain ⟨rfl, hval⟩ := gammaPathVert_injective h; dsimp at hval
            exact ⟨rfl, .inr (by omega)⟩
        · dsimp [succ] at h; split_ifs at h with hlast
          · exact absurd h (gammaPathVert_ne_v _ _)
          · obtain ⟨rfl, hval⟩ := gammaPathVert_injective h; dsimp at hval
            exact ⟨rfl, .inl (by omega)⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

theorem gammaGraph_degree_u {a b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (gammaGraph a b c d).degree .u = 4 := by
  let nA : GammaVertex a b c d := if ha : a = 0 then .v else .onA ⟨0, by omega⟩
  let nB : GammaVertex a b c d := .onB ⟨0, by omega⟩
  let nC : GammaVertex a b c d := .onC ⟨0, by omega⟩
  let nD : GammaVertex a b c d := .onD ⟨0, by omega⟩
  have hnb : (gammaGraph a b c d).neighborFinset .u = {nA, nB, nC, nD} := by
    ext y
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    rcases gammaVertex_cover y with rfl | rfl | ⟨Q, j, rfl⟩
    · dsimp [nA, nB, nC, nD]; split_ifs <;> simp
    · simp only [gammaGraph_adj_u_v]; dsimp [nA, nB, nC, nD]; split_ifs with ha
      · simp [ha]
      · simp [ha, show b ≠ 0 by omega, show c ≠ 0 by omega, show d ≠ 0 by omega]
    · rw [gammaGraph_adj_u_vert]
      cases Q <;> (dsimp [nA, nB, nC, nD, gammaPathVert]; dsimp only [gammaPathLen] at j)
      · split_ifs with ha
        · exact ⟨fun _ ↦ absurd j.isLt (by omega), fun h ↦ by simp at h⟩
        · simp [Fin.ext_iff]
      · split_ifs <;> simp [Fin.ext_iff]
      · split_ifs <;> simp [Fin.ext_iff]
      · split_ifs <;> simp [Fin.ext_iff]
  have h4 : ({nA, nB, nC, nD} : Finset (GammaVertex a b c d)).card = 4 := by
    have hAB : nA ≠ nB := by dsimp [nA, nB]; split_ifs <;> simp
    have hAC : nA ≠ nC := by dsimp [nA, nC]; split_ifs <;> simp
    have hAD : nA ≠ nD := by dsimp [nA, nD]; split_ifs <;> simp
    have hBC : nB ≠ nC := by simp [nB, nC]
    have hBD : nB ≠ nD := by simp [nB, nD]
    have hCD : nC ≠ nD := by simp [nC, nD]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hCD]
    · simp [hBC, hBD]
    · simp [hAB, hAC, hAD]
  rw [← card_neighborFinset_eq_degree, hnb, h4]

theorem gammaGraph_degree_v {a b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (gammaGraph a b c d).degree .v = 4 := by
  have hcard : ((gammaGraph a b c d).neighborFinset .u).card =
      ((gammaGraph a b c d).neighborFinset .v).card := by
    refine Finset.card_bij (fun x _ ↦ gammaSwapIso a b c d x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ (gammaSwapIso a b c d).injective h) (fun y hy ↦ ?_)
    · simp only [mem_neighborFinset] at hx ⊢
      exact (gammaSwapIso a b c d).map_adj_iff.mpr hx
    · obtain ⟨x, rfl⟩ := (gammaSwapIso a b c d).surjective y
      simp only [mem_neighborFinset] at hy ⊢
      exact ⟨x, (gammaSwapIso a b c d).map_adj_iff.mp hy, rfl⟩
  rw [← card_neighborFinset_eq_degree, ← hcard, card_neighborFinset_eq_degree,
    gammaGraph_degree_u hb hc hd]

private lemma sum_gammaVertex {a b c d : ℕ} (f : GammaVertex a b c d → ℕ) :
    ∑ x : GammaVertex a b c d, f x =
      f .u + (f .v + ((∑ i : Fin a, f (.onA i)) + ((∑ i : Fin b, f (.onB i)) +
        ((∑ i : Fin c, f (.onC i)) + ∑ i : Fin d, f (.onD i))))) := by
  let S := Unit ⊕ Unit ⊕ Fin a ⊕ Fin b ⊕ Fin c ⊕ Fin d
  let g : S → GammaVertex a b c d :=
    Sum.elim (fun _ ↦ .u) (Sum.elim (fun _ ↦ .v)
      (Sum.elim .onA (Sum.elim .onB (Sum.elim .onC .onD))))
  let gInv : GammaVertex a b c d → S
    | .u => .inl () | .v => .inr (.inl ()) | .onA i => .inr (.inr (.inl i))
    | .onB i => .inr (.inr (.inr (.inl i)))
    | .onC i => .inr (.inr (.inr (.inr (.inl i))))
    | .onD i => .inr (.inr (.inr (.inr (.inr i))))
  let e : S ≃ GammaVertex a b c d :=
    { toFun := g, invFun := gInv
      left_inv := fun s ↦ by rcases s with _ | _ | _ | _ | _ | _ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [← Fintype.sum_equiv e (fun s ↦ f (g s)) f (fun _ ↦ rfl)]
  dsimp only [S, g]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]

/-- Number of edges of `gammaGraph a b c d` when at most one path has `0` internal vertices. -/
theorem gammaGraph_card_edgeFinset {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (gammaGraph a b c d).edgeFinset.card = a + b + c + d + 4 := by
  have hsum := (gammaGraph a b c d).sum_degrees_eq_twice_card_edges
  rw [sum_gammaVertex (fun x ↦ (gammaGraph a b c d).degree x)] at hsum
  have hdu : (gammaGraph a b c d).degree .u = 4 :=
    gammaGraph_degree_u hb (by omega) (by omega)
  have hdv : (gammaGraph a b c d).degree .v = 4 :=
    gammaGraph_degree_v hb (by omega) (by omega)
  have hdA : ∀ i : Fin a, (gammaGraph a b c d).degree (.onA i) = 2 := fun i ↦
    gammaGraph_degree_vert .A i
  have hdB : ∀ i : Fin b, (gammaGraph a b c d).degree (.onB i) = 2 := fun i ↦
    gammaGraph_degree_vert .B i
  have hdC : ∀ i : Fin c, (gammaGraph a b c d).degree (.onC i) = 2 := fun i ↦
    gammaGraph_degree_vert .C i
  have hdD : ∀ i : Fin d, (gammaGraph a b c d).degree (.onD i) = 2 := fun i ↦
    gammaGraph_degree_vert .D i
  rw [hdu, hdv] at hsum
  simp only [hdA, hdB, hdC, hdD, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- `gammaGraph a b c d` is Eulerian whenever `1 ≤ b ≤ c ≤ d`. -/
theorem gammaGraph_isEulerianGraph {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (gammaGraph a b c d).IsEulerianGraph := by
  have : Nonempty (GammaVertex a b c d) := ⟨.u⟩
  have hconn : (gammaGraph a b c d).Connected := by
    have hreach : ∀ x : GammaVertex a b c d, (gammaGraph a b c d).Reachable .u x := fun x ↦ by
      cases x with
      | u => exact Reachable.rfl
      | v => exact (gammaWalkUV .B (fun h ↦ absurd h (by simp [gammaPathLen]; omega))).reachable
      | onA i => exact (gammaFromUAux .A i.val i.isLt).reachable
      | onB i => exact (gammaFromUAux .B i.val i.isLt).reachable
      | onC i => exact (gammaFromUAux .C i.val i.isLt).reachable
      | onD i => exact (gammaFromUAux .D i.val i.isLt).reachable
    exact Connected.mk (fun x y ↦ (hreach x).symm.trans (hreach y))
  refine isEulerianGraph_iff.mpr ⟨hconn, fun x ↦ ?_⟩
  rcases gammaVertex_cover x with rfl | rfl | ⟨P, i, rfl⟩
  · rw [gammaGraph_degree_u hb (by omega) (by omega)]; exact even_iff_two_dvd.mpr ⟨2, rfl⟩
  · rw [gammaGraph_degree_v hb (by omega) (by omega)]; exact even_iff_two_dvd.mpr ⟨2, rfl⟩
  · rw [gammaGraph_degree_vert]; exact even_two

/-- Any closed walk in `gammaGraph a b c d` whose edge list is a permutation of the combined edges
of paths `A, B, C, D` is Eulerian. -/
theorem gammaGraph_isEulerian_of_edges_perm {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) {w : GammaVertex a b c d} (C : (gammaGraph a b c d).Walk w w)
    (hperm : C.edges.Perm
      ((gammaWalkUV .A (fun h ↦ gammaGraph_adj_u_v.mpr (.inl h))).edges ++
        (gammaWalkUV .B (fun h ↦ absurd h (by simp [gammaPathLen]; omega))).edges ++
        (gammaWalkUV .C (fun h ↦ absurd h (by simp [gammaPathLen]; omega))).edges ++
        (gammaWalkUV .D (fun h ↦ absurd h (by simp [gammaPathLen]; omega))).edges)) :
    C.IsEulerian := by
  have hnd : C.edges.Nodup :=
    hperm.nodup_iff.mpr (gammaWalkUV_all_edges_nodup (a := a) hb hbc hcd)
  have htr : C.IsTrail := ⟨hnd⟩
  refine htr.isEulerian_of_forall_mem fun e he ↦ ?_
  have hsub : htr.edgesFinset ⊆ (gammaGraph a b c d).edgeFinset := fun x hx ↦
    mem_edgeFinset.mpr (C.edges_subset_edgeSet (by simpa using hx))
  have hcard : (gammaGraph a b c d).edgeFinset.card ≤ htr.edgesFinset.card := by
    rw [gammaGraph_card_edgeFinset hb hbc hcd, Finset.card_mk, Multiset.coe_card, hperm.length_eq]
    simp [gammaWalkUV_length, gammaPathLen]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hx : e ∈ htr.edgesFinset := heq ▸ mem_edgeFinset.mpr he
  simpa using hx

/-- Every `gammaGraph a b c d` with `1 ≤ b ≤ c ≤ d` has avoidance index at most `2`. -/
theorem gammaGraph_avoidanceIndex_le_two {a b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (gammaGraph a b c d).avoidanceIndex ≤ 2 := by
  have hne : (gammaGraph a b c d).edgeFinset.Nonempty := by
    rw [← Finset.card_pos, gammaGraph_card_edgeFinset hb hbc hcd]; omega
  let v₀ : GammaVertex a b c d := .onB ⟨0, hb⟩
  exact ((gammaGraph a b c d).avoidanceIndex_le_vertexAvoidanceIndex v₀).trans
    ((vertexAvoidanceIndex_le_degree hne v₀).trans
      (by
        change (gammaGraph a b c d).degree (gammaPathVert .B ⟨0, hb⟩) ≤ 2
        rw [gammaGraph_degree_vert]))

end GammaAPI

end Papers.arxiv_2304_11021
