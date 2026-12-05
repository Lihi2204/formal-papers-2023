module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.ForestBounds

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Equation (2) and the 2-Approximation Ratio (Section 3)

This module completes Section 3 of I-Cheng Liao and Hsueh-I Lu, *A Simple 2-Approximation for
Maximum-Leaf Spanning Tree* (`arXiv:2303.03125`, `main.tex:408-556`).

## Main results

- `Papers.arxiv_2303_03125.TreeAlgoTrace.repaired_equation3`: sharp repair of Equation (3)
  (`main.tex:435-438`), proving `L(R) ∩ V(R') ∩ L(F) = ∅` when `F` has at least two components.
- `Papers.arxiv_2303_03125.TreeAlgoTrace.no_two_leaves_on_distinct_rank_path`: unified proof of
  Cases 1, 2, 3a, 3b, and 3c (`main.tex:464-556`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.equation2_leaf_bound`: Equation (2) (`main.tex:410-413`),
  `|L(R)| + |U| + k ≤ n + 1` for every spanning tree `R` of `G`.
- `Papers.arxiv_2303_03125.TreeAlgoTrace.two_approx_strict_of_trace`:
  `|L(R)| + 1 ≤ 2 |L(T)|` for every spanning tree `R` of `G`.
- `Papers.arxiv_2303_03125.TreeAlgoTrace.two_approx_of_trace`: 2-approximation guarantee
  `|L(R)| ≤ 2 |L(T)|` (`main.tex:109-113`, Theorem 1 approximation part).
- `Papers.arxiv_2303_03125.exists_treeAlgoTrace`: every connected finite simple graph `G` with
  a vertex `a` of degree at least `2` admits a valid execution trace of `tree(G)`.
-/

public section

namespace Papers.arxiv_2303_03125

open SimpleGraph

private theorem ncard_sdiff_add_ncard_inter' {α : Type*} [Finite α] (s t : Set α) :
    (s \ t).ncard + (s ∩ t).ncard = s.ncard := by
  have hdisj : Disjoint (s \ t) (s ∩ t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx1.2 hx2.2
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]

namespace TreeAlgoTrace

variable {V : Type*} [Finite V] {G : SimpleGraph V} {a : V} (tr : TreeAlgoTrace G a)

/-! ### 1. Valley-Free Unimodality and Unified Path Contradiction (Cases 1, 2, 3a–3c) -/

/-- Along any walk whose consecutive vertices are `G`-adjacent and whose vertices have pairwise
distinct ranks, once rank drops it must keep strictly dropping (`Lemma 2`). -/
private theorem rank_decreasing_right {L : List V}
    (hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (hdist : L.Pairwise fun x y ↦ tr.rank x ≠ tr.rank y)
    {i : ℕ} (hi : i + 1 < L.length) (hdrop : tr.rank L[i + 1] < tr.rank L[i]) :
    ∀ j (hj : j + 1 < L.length), i ≤ j → tr.rank L[j + 1] < tr.rank L[j] := by
  intro j
  induction j with
  | zero =>
    intro hj hij
    have hi0 : i = 0 := by omega
    subst hi0
    exact hdrop
  | succ j ih =>
    intro hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact hdrop
    · have hprev := ih (by omega) (by omega)
      have hne : tr.rank L[j + 1] ≠ tr.rank L[j + 2] :=
        List.pairwise_iff_getElem.mp hdist (j + 1) (j + 2) (by omega) (by omega) (by omega)
      by_contra hnot
      have hgt : tr.rank L[j + 1] < tr.rank L[j + 2] := lt_of_le_of_ne (not_lt.mp hnot) hne
      have heq := tr.lemma2_at_most_one_higher_neighbor (hadj j (by omega)).symm
        (hadj (j + 1) hj) hprev hgt
      have hne02 : tr.rank L[j] ≠ tr.rank L[j + 2] :=
        List.pairwise_iff_getElem.mp hdist j (j + 2) (by omega) (by omega) (by omega)
      exact hne02 (congrArg tr.rank heq)

/-- Symmetrically, once rank rises along a distinct-rank `G`-walk, it must have been strictly
rising at every earlier step (`Lemma 2`). -/
private theorem rank_increasing_left {L : List V}
    (hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (hdist : L.Pairwise fun x y ↦ tr.rank x ≠ tr.rank y)
    {i : ℕ} (hi : i + 1 < L.length) (hrise : tr.rank L[i] < tr.rank L[i + 1]) :
    ∀ j (hj : j ≤ i), tr.rank (L[j]'(by omega)) < tr.rank (L[j + 1]'(by omega)) := by
  intro j hji
  by_contra hnot
  have hne : tr.rank (L[j]'(by omega)) ≠ tr.rank (L[j + 1]'(by omega)) :=
    List.pairwise_iff_getElem.mp hdist j (j + 1) (by omega) (by omega) (by omega)
  have hdrop : tr.rank (L[j + 1]'(by omega)) < tr.rank (L[j]'(by omega)) :=
    lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hbad := tr.rank_decreasing_right hadj hdist (by omega) hdrop i hi hji
  omega

/-- Every nonempty distinct-rank `G`-walk has a unique peak index `m`: ranks strictly increase up
to `m` and strictly decrease after `m`. -/
private theorem exists_peak_of_distinct_ranks {L : List V} (hne : 0 < L.length)
    (hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (hdist : L.Pairwise fun x y ↦ tr.rank x ≠ tr.rank y) :
    ∃ m : ℕ, ∃ hm : m < L.length,
      (∀ j (hj : j < m), tr.rank L[j] < tr.rank L[j + 1]) ∧
      (∀ j (hj : j + 1 < L.length), m ≤ j → tr.rank L[j + 1] < tr.rank L[j]) := by
  classical
  by_cases hdrop_ex : ∃ j : ℕ, ∃ hj : j + 1 < L.length, tr.rank L[j + 1] < tr.rank L[j]
  · set m := Nat.find hdrop_ex
    obtain ⟨hm_succ, hm_drop⟩ := Nat.find_spec hdrop_ex
    refine ⟨m, by omega, fun j hj ↦ ?_, tr.rank_decreasing_right hadj hdist hm_succ hm_drop⟩
    have hmin := Nat.find_min hdrop_ex hj
    push Not at hmin
    have hle := hmin (by omega)
    have hne' : tr.rank L[j] ≠ tr.rank L[j + 1] :=
      List.pairwise_iff_getElem.mp hdist j (j + 1) (by omega) (by omega) (by omega)
    exact lt_of_le_of_ne hle hne'
  · push Not at hdrop_ex
    refine ⟨L.length - 1, by omega, fun j hj ↦ ?_, fun j hj hm ↦ by omega⟩
    have hle := hdrop_ex j (by omega)
    have hne' : tr.rank L[j] ≠ tr.rank L[j + 1] :=
      List.pairwise_iff_getElem.mp hdist j (j + 1) (by omega) (by omega) (by omega)
    exact lt_of_le_of_ne hle hne'

/-- If `x ∈ U`, `xy ∈ E(G)`, `r(x) < r(y)`, and `y ∉ U`, then `y ∈ V₂(F)`. -/
private theorem mem_internalSet_rankForest_of_mem_U_adj_rank_lt {x y : V}
    (hxU : x ∈ tr.uniqueRankSet) (hxy : G.Adj x y) (hr : tr.rank x < tr.rank y)
    (hy_notU : y ∉ tr.uniqueRankSet) : y ∈ internalSet tr.rankForest := by
  obtain ⟨_, ix, _, _, _, _, hix_exp, hy_out, _, _⟩ :=
    tr.step_of_mem_U_of_adj_of_rank_lt hxU hxy hr
  have hy_out' : y ∈ outsideNeighbors G (tr.tree ix.castSucc) (tr.expanded ix) := by
    rwa [hix_exp]
  have hix_W1 : tr.expanded ix ∈ W1 G (tr.tree ix.castSucc) :=
    (tr.mem_W1_iff_rank_lt_not_mem_U hy_out').mpr ⟨by rwa [hix_exp], hy_notU⟩
  have hix_notW2 : tr.expanded ix ∉ W2 G (tr.tree ix.castSucc) :=
    fun h2 ↦ Set.disjoint_left.mp (W2_disjoint_W1 G _) h2 hix_W1
  obtain ⟨_, hcard, y', hy', hy'2⟩ := hix_W1
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard
  have hyy' : y' = y := (by simpa [hz] using hy' : y' = z).trans
    (by simpa [hz] using hy_out' : y = z).symm
  rw [hyy', ← tr.tree_succ ix] at hy'2
  have hy_ne : (outsideNeighbors G (tr.tree ix.succ) y).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨hlt_s, hj_exp⟩ := tr.expanded_succ_of_not_W2 hix_notW2 hy_out' hy_ne
  let j : Fin tr.steps := ⟨ix.1 + 1, hlt_s⟩
  have hj_W2 : tr.expanded j ∈ W2 G (tr.tree j.castSucc) := by
    rw [hj_exp]
    refine ⟨?_, hy'2⟩
    change y ∈ (tr.tree ix.succ).verts
    rw [tr.tree_succ ix, verts_expandSubgraph G (tr.expanded_mem_verts ix)]
    exact Or.inr hy_out'
  have hsub : outsideNeighbors G (tr.tree j.castSucc) (tr.expanded j) ⊆
      tr.rankForest.neighborSet y := by
    intro w hw
    refine ⟨hj_exp ▸ tr.outputTree_adj_of_mem_outside hw, ?_⟩
    rw [tr.rank_of_mem_outside_W2 hw hj_W2, hj_exp]
  rw [mem_internalSet]
  exact hj_W2.2.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

omit [Finite V] in
/-- Support adjacency helper for a graph walk. -/
private theorem adj_getElem_support {H : SimpleGraph V} {u v : V} (p : H.Walk u v) :
    ∀ i (hi : i + 1 < p.support.length), H.Adj p.support[i] p.support[i + 1] := by
  induction p with
  | nil => intro i hi; simp at hi
  | @cons x y z hxy q ih =>
    intro i hi
    cases i with
    | zero =>
      cases q with
      | nil => exact hxy
      | cons _ _ => exact hxy
    | succ i =>
      exact ih i (by simpa [Walk.support_cons] using hi)

/-- In a connected spanning tree `R ≤ G`, if a path `p` joins two leaves `u, v ∈ L(R)` and every
interior vertex of `p` has `G`-degree `2`, then `a` must lie on `p`. -/
private theorem root_mem_support_of_leaves_and_deg_two {R : SimpleGraph V}
    (hR : G.IsSpanningTree R) {u v : V} (p : R.Walk u v) (hp : p.IsPath) (huv : u ≠ v)
    (huL : u ∈ leafSet R) (hvL : v ∈ leafSet R)
    (hint : ∀ j, 0 < j → ∀ (hj1 : j + 1 < p.support.length),
      (G.neighborSet p.support[j]).ncard = 2) :
    a ∈ p.support := by
  have hclosed : ∀ x ∈ p.support, ∀ y : V, R.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hx
    have hadj_supp := adj_getElem_support p
    have hlen : 2 ≤ p.support.length := by
      cases p with
      | nil => exact (huv rfl).elim
      | cons _ _ => simp [Walk.support_cons]
    by_cases hj0 : j = 0
    · subst hj0
      have hx_eq : p.support[0] = u := by cases p <;> rfl
      have h1 : R.Adj p.support[0] p.support[1] := hadj_supp 0 (by omega)
      have huniq := mem_leafSet_iff_existsUnique_adj.mp (hx_eq ▸ huL)
      have hy1 : y = p.support[1] := huniq.unique hxy h1
      rw [hy1]
      exact List.getElem_mem (by omega)
    · by_cases hj_last : j + 1 = p.support.length
      · have hx_eq : p.support[j] = v := by
          have hlast_eq : p.support[p.support.length - 1] = v := by
            rw [← List.getLast_eq_getElem (Walk.support_ne_nil p), Walk.getLast_support]
          have hidx : j = p.support.length - 1 := by omega
          have heq_el : p.support[j] = p.support[p.support.length - 1] := by congr 1
          exact heq_el.trans hlast_eq
        have hprev : R.Adj p.support[j] p.support[j - 1] := by
          have := hadj_supp (j - 1) (by omega)
          have hsub : j - 1 + 1 = j := by omega
          simpa [hsub] using this.symm
        have huniq := mem_leafSet_iff_existsUnique_adj.mp (hx_eq ▸ hvL)
        have hy_prev : y = p.support[j - 1] := huniq.unique hxy hprev
        rw [hy_prev]
        exact List.getElem_mem (by omega)
      · have hprev_adj : G.Adj p.support[j] p.support[j - 1] := by
          have := hadj_supp (j - 1) (by omega)
          have hsub : j - 1 + 1 = j := by omega
          exact hR.1 (by simpa [hsub] using this.symm)
        have hnext_adj : G.Adj p.support[j] p.support[j + 1] :=
          hR.1 (hadj_supp j (by omega))
        have hne_pn : p.support[j - 1] ≠ p.support[j + 1] := by
          have hnd := List.pairwise_iff_getElem.mp hp.support_nodup
          exact hnd (j - 1) (j + 1) (by omega) (by omega) (by omega)
        have hpair_sub : ({p.support[j - 1], p.support[j + 1]} : Set V) ⊆
            G.neighborSet p.support[j] := by
          intro w hw
          rcases hw with rfl | rfl
          · exact hprev_adj
          · exact hnext_adj
        have hpair_eq : ({p.support[j - 1], p.support[j + 1]} : Set V) =
            G.neighborSet p.support[j] :=
          Set.eq_of_subset_of_ncard_le hpair_sub
            (by rw [Set.ncard_pair hne_pn, hint j (by omega) (by omega)])
            (Set.toFinite _)
        have hy_mem : y ∈ ({p.support[j - 1], p.support[j + 1]} : Set V) := by
          rw [hpair_eq]
          exact hR.1 hxy
        rcases hy_mem with rfl | rfl
        · exact List.getElem_mem (by omega)
        · exact List.getElem_mem (by omega)
  obtain ⟨q⟩ := hR.2.connected u a
  have hreach_mem : ∀ {x z : V} (w : R.Walk x z), x ∈ p.support → z ∈ p.support := by
    intro x z w
    induction w with
    | nil => exact id
    | cons hadj _ ih => intro hx; exact ih (hclosed _ hx _ hadj)
  exact hreach_mem q (Walk.start_mem_support p)

/-- **Unified Main Claim (`main.tex:464-556`, Cases 1, 2, 3a, 3b, 3c)**:
no path `p` in `R` with pairwise distinct vertex ranks can join two distinct leaves `u, v ∈ L(R)`
that both lie outside `L(F)`. -/
theorem no_two_leaves_on_distinct_rank_path {R : SimpleGraph V} (hR : G.IsSpanningTree R)
    {u v : V} (p : R.Walk u v) (hp : p.IsPath) (huv : u ≠ v)
    (huL : u ∈ leafSet R) (hvL : v ∈ leafSet R)
    (huNotF : u ∉ leafSet tr.rankForest) (hvNotF : v ∉ leafSet tr.rankForest)
    (hdist : p.support.Pairwise fun x y ↦ tr.rank x ≠ tr.rank y) : False := by
  have huv_rank : tr.rank u ≠ tr.rank v := by
    have hlen : 2 ≤ p.support.length := by
      cases p with
      | nil => exact (huv rfl).elim
      | cons _ _ => simp [Walk.support_cons]
    have h0 : p.support[0] = u := by cases p <;> rfl
    have hlast : p.support[p.support.length - 1] = v := by
      rw [← List.getLast_eq_getElem (Walk.support_ne_nil p), Walk.getLast_support]
    have hne_0last : tr.rank p.support[0] ≠ tr.rank p.support[p.support.length - 1] :=
      List.pairwise_iff_getElem.mp hdist 0 (p.support.length - 1)
        (by omega) (by omega) (by omega)
    rwa [h0, hlast] at hne_0last
  wlog hlt_uv : tr.rank u < tr.rank v generalizing u v p
  · have hdist_rev : p.reverse.support.Pairwise fun x y ↦ tr.rank x ≠ tr.rank y := by
      rw [Walk.support_reverse]
      exact List.pairwise_reverse.mpr (hdist.imp fun h ↦ h.symm)
    exact this p.reverse hp.reverse huv.symm hvL huL hvNotF huNotF hdist_rev huv_rank.symm
      (lt_of_le_of_ne (not_lt.mp hlt_uv) huv_rank.symm)
  let L := p.support
  have hLlen : L.length = p.support.length := rfl
  have hlen : 2 ≤ L.length := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons _ _ => simp [L, Walk.support_cons]
  have h0 : L[0] = u := by cases p <;> rfl
  have hlast : L[L.length - 1] = v := by
    rw [← List.getLast_eq_getElem (Walk.support_ne_nil p), Walk.getLast_support]
  have hadjG : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1] :=
    fun i hi ↦ hR.1 (adj_getElem_support p i hi)
  have hu_case : u ∈ tr.uniqueRankSet ∨ u ∈ internalSet tr.rankForest := by
    rcases mem_isolated_or_leaf_or_internal tr.rankForest u with h0' | h1' | h2'
    · exact Or.inl (tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0')
    · exact (huNotF h1').elim
    · exact Or.inr h2'
  have hv_case : v ∈ tr.uniqueRankSet ∨ v ∈ internalSet tr.rankForest := by
    rcases mem_isolated_or_leaf_or_internal tr.rankForest v with h0' | h1' | h2'
    · exact Or.inl (tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0')
    · exact (hvNotF h1').elim
    · exact Or.inr h2'
  rcases hu_case with huU | huV2
  · rcases hv_case with hvU | hvV2
    · -- Case 3: `{u, v} ⊆ U`.
      obtain ⟨m, hm_lt, hinc, hdec⟩ :=
        tr.exists_peak_of_distinct_ranks (by omega) hadjG hdist
      -- No vertex strictly left or strictly right of peak `m` lies in `V₂(F)` (Lemma 3).
      have hnotV2_left : ∀ j (hj : j < m), L[j] ∉ internalSet tr.rankForest := fun j hj hV2 ↦
        not_lt.mpr (tr.lemma3_rank_ge_of_mem_V2 (hadjG j (by omega)) hV2) (hinc j hj)
      have hnotV2_right : ∀ j (hj1 : j < L.length), m < j → L[j] ∉ internalSet tr.rankForest := by
        intro j hj1 hmj hV2
        have hadj_rev : G.Adj L[j] L[j - 1] := by
          have := hadjG (j - 1) (by omega)
          have hsub : j - 1 + 1 = j := by omega
          simpa [hsub] using this.symm
        have hlt_rev : tr.rank L[j] < tr.rank L[j - 1] := by
          have := hdec (j - 1) (by omega) (by omega)
          have hsub : j - 1 + 1 = j := by omega
          simpa [hsub] using this
        exact not_lt.mpr (tr.lemma3_rank_ge_of_mem_V2 hadj_rev hV2) hlt_rev
      -- No vertex with `j ≤ m` lies in `L(F)` (minimal one has predecessor in `U`, vs Lemma 4).
      have hnotLF_left : ∀ j (hj : j ≤ m), L[j] ∉ leafSet tr.rankForest := by
        intro j hj hLF
        classical
        have hex : ∃ k : ℕ, ∃ hk : k ≤ m, L[k]'(by omega) ∈ leafSet tr.rankForest :=
          ⟨j, hj, hLF⟩
        set k := Nat.find hex
        obtain ⟨hk_le, hk_LF⟩ := Nat.find_spec hex
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          have hLk : L[k]'(by omega) = u := by simp only [hk_eq, h0]
          exact huNotF (hLk ▸ hk_LF)
        have hprev_notLF : L[k - 1]'(by omega) ∉ leafSet tr.rankForest := by
          intro h
          exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, h⟩
        have hprev_notV2 : L[k - 1]'(by omega) ∉ internalSet tr.rankForest :=
          hnotV2_left (k - 1) (by omega)
        have hprev_U : L[k - 1]'(by omega) ∈ tr.uniqueRankSet := by
          rcases mem_isolated_or_leaf_or_internal tr.rankForest L[k - 1] with h0' | h1' | h2'
          · exact tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0'
          · exact (hprev_notLF h1').elim
          · exact (hprev_notV2 h2').elim
        have hadj_k : G.Adj L[k - 1] L[k] := by
          have := hadjG (k - 1) (by omega)
          have hsub : k - 1 + 1 = k := by omega
          simpa [hsub] using this
        have hlt_k : tr.rank L[k - 1] < tr.rank L[k] := by
          have := hinc (k - 1) (by omega)
          have hsub : k - 1 + 1 = k := by omega
          simpa [hsub] using this
        have hgt_k := tr.lemma4_rank_gt_of_mem_U_of_mem_leaf hadj_k hprev_U hk_LF
        omega
      -- Symmetrically, no vertex with `m ≤ j` lies in `L(F)`.
      have hnotLF_right : ∀ j (hj : j < L.length), m ≤ j → L[j] ∉ leafSet tr.rankForest := by
        intro j hj hmj hLF
        classical
        -- Find the largest `k < L.length` with `m ≤ k` and `L[k] ∈ L(F)`.
        have hex : ∃ d : ℕ, ∃ hd : d ≤ L.length - 1 - m,
            L[L.length - 1 - d]'(by omega) ∈ leafSet tr.rankForest :=
          ⟨L.length - 1 - j, by omega, by
            have hsub : L.length - 1 - (L.length - 1 - j) = j := by omega
            simpa [hsub] using hLF⟩
        set d := Nat.find hex
        obtain ⟨hd_le, hd_LF⟩ := Nat.find_spec hex
        set k := L.length - 1 - d
        have hd_pos : 0 < d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          have hLk : L[L.length - 1 - d]'(by omega) = v := by simp only [hd_eq, Nat.sub_zero, hlast]
          exact hvNotF (hLk ▸ hd_LF)
        have hnext_notLF : L[k + 1]'(by omega) ∉ leafSet tr.rankForest := by
          intro h
          refine Nat.find_min hex (show d - 1 < d by omega) ⟨by omega, ?_⟩
          have hsub : L.length - 1 - (d - 1) = k + 1 := by omega
          simpa [hsub] using h
        have hnext_notV2 : L[k + 1]'(by omega) ∉ internalSet tr.rankForest :=
          hnotV2_right (k + 1) (by omega) (by omega)
        have hnext_U : L[k + 1]'(by omega) ∈ tr.uniqueRankSet := by
          rcases mem_isolated_or_leaf_or_internal tr.rankForest L[k + 1] with h0' | h1' | h2'
          · exact tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0'
          · exact (hnext_notLF h1').elim
          · exact (hnext_notV2 h2').elim
        have hadj_k : G.Adj L[k + 1] L[k] := (hadjG k (by omega)).symm
        have hlt_k : tr.rank L[k + 1] < tr.rank L[k] := hdec k (by omega) (by omega)
        have hgt_k := tr.lemma4_rank_gt_of_mem_U_of_mem_leaf hadj_k hnext_U hd_LF
        omega
      -- Therefore every vertex `L[j]` with `j ≠ m` lies in `U`!
      have hU_of_ne_m : ∀ j (hj : j < L.length), j ≠ m → L[j] ∈ tr.uniqueRankSet := by
        intro j hj hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases mem_isolated_or_leaf_or_internal tr.rankForest L[j] with h0' | h1' | h2'
          · exact tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0'
          · exact (hnotLF_left j (le_of_lt hlt) h1').elim
          · exact (hnotV2_left j hlt h2').elim
        · rcases mem_isolated_or_leaf_or_internal tr.rankForest L[j] with h0' | h1' | h2'
          · exact tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0'
          · exact (hnotLF_right j hj (le_of_lt hgt) h1').elim
          · exact (hnotV2_right j hj hgt h2').elim
      -- Rule out `m = 0`, `m = L.length - 1`, and `0 < m < L.length - 1`.
      by_cases hm0 : m = 0
      · have hdrop0 : tr.rank L[1] < tr.rank L[0] := hdec 0 (by omega) (by omega)
        have hge : ∀ k (hk : k < L.length), 0 < k → tr.rank L[k] < tr.rank L[0] := by
          intro k
          induction k with
          | zero => intro _ h; omega
          | succ k ih =>
            intro hk _
            cases k with
            | zero => exact hdrop0
            | succ k =>
              have hstep := hdec (k + 1) hk (by omega)
              have hprev := ih (by omega) (by omega)
              omega
        have hbad := hge (L.length - 1) (by omega) (by omega)
        rw [h0, hlast] at hbad
        omega
      · by_cases hmlast : m = L.length - 1
        · -- Every vertex of `L` is in `U`, and ranks strictly increase, so interior `G`-deg = 2.
          have hall_U : ∀ x ∈ L, x ∈ tr.uniqueRankSet := by
            intro x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            by_cases hjm : j = m
            · subst hjm
              have hjeq : L[j] = L[L.length - 1] := by congr 1
              rw [hjeq, hlast]
              exact hvU
            · exact hU_of_ne_m j hj hjm
          have hint_deg : ∀ j (hj0 : 0 < j) (hj1 : j + 1 < L.length),
              (G.neighborSet L[j]).ncard = 2 := by
            intro j hj0 hj1
            have hadj1 : G.Adj L[j - 1] L[j] := by
              have := hadjG (j - 1) (by omega)
              have hsub : j - 1 + 1 = j := by omega
              simpa [hsub] using this
            have hlt1 : tr.rank L[j - 1] < tr.rank L[j] := by
              have := hinc (j - 1) (by omega)
              have hsub : j - 1 + 1 = j := by omega
              simpa [hsub] using this
            exact tr.lemma1_deg_eq_two hadj1 (hadjG j hj1)
              (hall_U L[j - 1] (List.getElem_mem (by omega)))
              (hall_U L[j] (List.getElem_mem (by omega)))
              hlt1 (hinc j (by omega))
          have ha_mem :=
            root_mem_support_of_leaves_and_deg_two (a := a) hR p hp huv huL hvL hint_deg
          exact tr.root_notMem_uniqueRankSet (hall_U a ha_mem)
        · -- Interior peak `0 < m < L.length - 1`: neighbors `L[m - 1]` and `L[m + 1]` are in `U`
          -- with rank `< r(L[m])`, forcing `L[m - 1] = p(L[m]) = L[m + 1]`.
          have hUm1 : L[m - 1]'(by omega) ∈ tr.uniqueRankSet :=
            hU_of_ne_m (m - 1) (by omega) (by omega)
          have hUp1 : L[m + 1]'(by omega) ∈ tr.uniqueRankSet :=
            hU_of_ne_m (m + 1) (by omega) (by omega)
          have hadj1 : G.Adj L[m - 1] L[m] := by
            have := hadjG (m - 1) (by omega)
            have hsub : m - 1 + 1 = m := by omega
            simpa [hsub] using this
          have hlt1 : tr.rank L[m - 1] < tr.rank L[m] := by
            have := hinc (m - 1) (by omega)
            have hsub : m - 1 + 1 = m := by omega
            simpa [hsub] using this
          have hadj2 : G.Adj L[m + 1] L[m] := (hadjG m (by omega)).symm
          have hlt2 : tr.rank L[m + 1] < tr.rank L[m] := hdec m (by omega) le_rfl
          obtain ⟨_, _, _, _, _, _, _, _, hp1, _⟩ :=
            tr.step_of_mem_U_of_adj_of_rank_lt hUm1 hadj1 hlt1
          obtain ⟨_, _, _, _, _, _, _, _, hp2, _⟩ :=
            tr.step_of_mem_U_of_adj_of_rank_lt hUp1 hadj2 hlt2
          have heq : L[m - 1]'(by omega) = L[m + 1]'(by omega) := hp1.symm.trans hp2
          have hne : L[m - 1]'(by omega) ≠ L[m + 1]'(by omega) :=
            List.pairwise_iff_getElem.mp hp.support_nodup (m - 1) (m + 1)
              (by omega) (by omega) (by omega)
          exact hne heq
    · -- Case 2: `u ∈ U` and `v ∈ V₂(F)` (`main.tex:497-509`).
      have hlast_adj : G.Adj L[L.length - 1] L[L.length - 2] := by
        have := hadjG (L.length - 2) (by omega)
        have hsub : L.length - 2 + 1 = L.length - 1 := by omega
        simpa [hsub] using this.symm
      have hlast_le : tr.rank L[L.length - 2] ≤ tr.rank L[L.length - 1] :=
        tr.lemma3_rank_ge_of_mem_V2 hlast_adj (by rw [hlast]; exact hvV2)
      have hlast_ne : tr.rank L[L.length - 2] ≠ tr.rank L[L.length - 1] :=
        List.pairwise_iff_getElem.mp hdist (L.length - 2) (L.length - 1)
          (by omega) (by omega) (by omega)
      have hlast_lt : tr.rank L[L.length - 2] < tr.rank L[L.length - 1] :=
        lt_of_le_of_ne hlast_le hlast_ne
      have hlast_lt' : tr.rank L[L.length - 2] < tr.rank (L[L.length - 2 + 1]'(by omega)) := by
        have hsub : L.length - 2 + 1 = L.length - 1 := by omega
        have heq_el : L[L.length - 2 + 1]'(by omega) = L[L.length - 1] := by congr 1
        rw [heq_el]
        exact hlast_lt
      have hinc : ∀ j (hj : j + 1 < L.length), tr.rank L[j] < tr.rank L[j + 1] := by
        intro j hj
        exact tr.rank_increasing_left hadjG hdist (i := L.length - 2) (by omega) hlast_lt' j
          (by omega)
      -- Every vertex `L[j]` with `j < L.length - 1` lies in `U`.
      have hinit_U : ∀ j (hj : j + 1 < L.length), L[j] ∈ tr.uniqueRankSet := by
        intro j
        induction j with
        | zero => intro _; rw [h0]; exact huU
        | succ j ih =>
          intro hj
          have hprevU := ih (by omega)
          by_contra hnotU
          have hV2 := tr.mem_internalSet_rankForest_of_mem_U_adj_rank_lt hprevU
            (hadjG j (by omega)) (hinc j (by omega)) hnotU
          have hle := tr.lemma3_rank_ge_of_mem_V2 (hadjG (j + 1) hj) hV2
          have hlt := hinc (j + 1) hj
          omega
      have hint_deg : ∀ j (hj0 : 0 < j) (hj1 : j + 1 < L.length),
          (G.neighborSet L[j]).ncard = 2 := by
        intro j hj0 hj1
        have hadj1 : G.Adj L[j - 1] L[j] := by
          have := hadjG (j - 1) (by omega)
          have hsub : j - 1 + 1 = j := by omega
          simpa [hsub] using this
        have hlt1 : tr.rank L[j - 1] < tr.rank L[j] := by
          have := hinc (j - 1) (by omega)
          have hsub : j - 1 + 1 = j := by omega
          simpa [hsub] using this
        exact tr.lemma1_deg_eq_two hadj1 (hadjG j hj1)
          (hinit_U (j - 1) (by omega)) (hinit_U j hj1) hlt1 (hinc j hj1)
      have ha_mem := root_mem_support_of_leaves_and_deg_two (a := a) hR p hp huv huL hvL hint_deg
      obtain ⟨j, hj_lt, hja⟩ := List.getElem_of_mem ha_mem
      by_cases hj_last : j + 1 < L.length
      · exact tr.root_notMem_uniqueRankSet (hja ▸ hinit_U j hj_last)
      · have hj_eq : j = L.length - 1 := by omega
        have heq_el : L[L.length - 1] = L[j] := by congr 1; exact hj_eq.symm
        have hav : v = a := by rw [← hlast, heq_el]; exact hja
        have h1 := tr.one_le_rank u
        rw [hav, tr.rank_root] at hlt_uv
        omega
  · -- Case 1: `u ∈ V₂(F)` (`main.tex:488-492`).
    have hdrop_le : tr.rank L[1] ≤ tr.rank L[0] :=
      tr.lemma3_rank_ge_of_mem_V2 (hadjG 0 (by omega)) (by rw [h0]; exact huV2)
    have hne01 : tr.rank L[0] ≠ tr.rank L[1] :=
      List.pairwise_iff_getElem.mp hdist 0 1 (by omega) (by omega) (by omega)
    have hdrop0 : tr.rank L[1] < tr.rank L[0] := lt_of_le_of_ne hdrop_le hne01.symm
    have hdec := tr.rank_decreasing_right hadjG hdist (by omega) hdrop0
    have hlt_all : ∀ k (hk : k < L.length), 0 < k → tr.rank L[k] < tr.rank L[0] := by
      intro k
      induction k with
      | zero => intro _ h; omega
      | succ k ih =>
        intro hk _
        cases k with
        | zero => exact hdrop0
        | succ k =>
          have hstep := hdec (k + 1) hk (by omega)
          have hprev := ih (by omega) (by omega)
          omega
    have hbad := hlt_all (L.length - 1) (by omega) (by omega)
    rw [h0, hlast] at hbad
    omega

/-! ### 2. Repaired Equation (3), Minimal Forest `S`, and Equation (2) (`main.tex:408-470`) -/

/-- Every connected component of `F` contains a vertex not in `L(F)` (`main.tex:430-431`). -/
theorem exists_nonleaf_in_rankForest_comp (c : tr.rankForest.ConnectedComponent) :
    ∃ x ∈ c.supp, x ∉ leafSet tr.rankForest := by
  rcases tr.rankForest_comp_ncard_eq_one_or_ge_three c with ⟨_, u, huU, hsupp⟩ | h3
  · refine ⟨u, by rw [hsupp]; exact Set.mem_singleton u, fun huL ↦ ?_⟩
    rw [tr.uniqueRankSet_eq_isolatedSet_rankForest] at huU
    exact Set.disjoint_left.mp (leafSet_disjoint_isolatedSet tr.rankForest) huL huU
  · have hbound := tr.ncard_largeComp_le_two_mul_leaves c h3
    by_contra hall
    push Not at hall
    have hsub : c.supp ⊆ leafSet tr.rankForest := fun x hx ↦ hall x hx
    have hinter : c.supp ∩ leafSet tr.rankForest = c.supp := Set.inter_eq_left.mpr hsub
    -- If every vertex in `c.supp` had `F`-degree `1`, then `2(|c| - 1) = |c|` gives `|c| = 2 < 3`.
    classical
    have := Fintype.ofFinite V
    obtain ⟨v_rep, hv_eq⟩ := c.exists_rep
    have hv_eq' : tr.rankForest.connectedComponentMk v_rep = c := hv_eq
    let H := tr.rankForest.induce c.supp
    have hH_tree : H.IsTree := by
      have : Nonempty c.supp := ⟨⟨v_rep, hv_eq'⟩⟩
      refine ⟨⟨fun x y ↦ ?_⟩, fun x p hp ↦ ?_⟩
      · have hxy : tr.rankForest.Reachable x.1 y.1 :=
          ConnectedComponent.eq.mp (x.2.trans y.2.symm)
        obtain ⟨p⟩ := hxy
        have hlift : ∀ {a₁ b₁ : V} (q : tr.rankForest.Walk a₁ b₁),
            (ha : a₁ ∈ c.supp) → (hb : b₁ ∈ c.supp) → H.Reachable ⟨a₁, ha⟩ ⟨b₁, hb⟩ := by
          intro a₁ b₁ q
          induction q with
          | nil => intro _ _; exact Reachable.rfl
          | @cons x₁ y₁ z₁ hxy q' ih =>
            intro hx hz
            have hy : y₁ ∈ c.supp := (ConnectedComponent.sound hxy.symm.reachable).trans hx
            exact (show H.Adj ⟨x₁, hx⟩ ⟨y₁, hy⟩ from hxy).reachable.trans (ih hy hz)
        exact hlift p x.2 y.2
      · exact tr.isAcyclic_rankForest (p.map (Embedding.induce c.supp).toHom)
          (hp.map Subtype.val_injective)
    have hdeg1 : ∀ x : c.supp, H.degree x = 1 := by
      intro x
      rw [← ncard_neighborSet_eq_degree]
      have himg : Subtype.val '' H.neighborSet x = tr.rankForest.neighborSet x.1 := by
        ext w
        simp only [Set.mem_image, mem_neighborSet]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hw
          have hwS : w ∈ c.supp := (ConnectedComponent.sound hw.symm.reachable).trans x.2
          exact ⟨⟨w, hwS⟩, hw, rfl⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      exact hall x.1 x.2
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hedge := hH_tree.card_edgeFinset
    have hsum1 : ∑ x : c.supp, H.degree x = Fintype.card c.supp := by
      calc ∑ x : c.supp, H.degree x = ∑ _x : c.supp, 1 := Finset.sum_congr rfl fun x _ ↦ hdeg1 x
        _ = Fintype.card c.supp := by simp
    have hcard : Fintype.card c.supp = c.supp.ncard := by
      rw [Set.ncard_eq_toFinset_card' c.supp, Set.toFinset_card]
    omega

/-- **Repaired Equation (3)** (`main.tex:435-438`): for any nontrivial set `A ⊆ V(G) \ L(F)`,
no leaf of `R` lying in the minimal subtree `R' = R.subtreeHull A` belongs to `L(F)`. -/
theorem repaired_equation3 {R : SimpleGraph V} (hR : G.IsSpanningTree R)
    {A : Set V} (hA : A.Nontrivial) (hA_disj : Disjoint A (leafSet tr.rankForest)) :
    leafSet R ∩ (R.subtreeHull A).verts ∩ leafSet tr.rankForest = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro ⟨hxR, hxR'⟩ hxF
  have hxNotA : x ∉ A := fun hxA ↦ Set.disjoint_left.mp hA_disj hxA hxF
  let H := R.subtreeHull A
  have hH : H.IsSubtree := hR.2.isSubtree_subtreeHull hA.nonempty
  have hsub_nbr : (H.coe.neighborSet ⟨x, hxR'⟩).Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    have huniq := mem_leafSet_iff_existsUnique_adj.mp hxR
    exact Subtype.ext (huniq.unique (H.adj_sub hy₁) (H.adj_sub hy₂))
  let H' : R.Subgraph := H.deleteVerts {x}
  have hAH' : A ⊆ H'.verts := fun a ha ↦ by
    rw [Subgraph.deleteVerts_verts]
    exact ⟨R.subset_verts_subtreeHull A ha, fun hax ↦ hxNotA (hax ▸ ha)⟩
  have hwalk : ∀ {a₁ b₁ : H.verts} (q : H.coe.Walk a₁ b₁),
      (∀ w ∈ q.support, w ≠ ⟨x, hxR'⟩) →
      ∀ (ha : a₁.1 ∈ H'.verts) (hb : b₁.1 ∈ H'.verts), H'.coe.Reachable ⟨a₁.1, ha⟩ ⟨b₁.1, hb⟩ := by
    intro a₁ b₁ q hq ha hb
    induction q with
    | nil => exact Reachable.rfl
    | @cons c₁ d₁ _ hcd _ ih =>
      have hd : d₁ ≠ ⟨x, hxR'⟩ := hq d₁ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hd' : d₁.1 ∈ H'.verts := by
        rw [Subgraph.deleteVerts_verts]
        exact ⟨d₁.2, fun h ↦ hd (Subtype.ext h)⟩
      have hc_not : c₁.1 ∉ ({x} : Set V) :=
        ((Set.ext_iff.mp Subgraph.deleteVerts_verts c₁.1).mp ha).2
      have hd_not : d₁.1 ∉ ({x} : Set V) :=
        ((Set.ext_iff.mp Subgraph.deleteVerts_verts d₁.1).mp hd').2
      have hstep : H'.coe.Adj ⟨c₁.1, ha⟩ ⟨d₁.1, hd'⟩ := by
        rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
        exact ⟨c₁.2, hc_not, d₁.2, hd_not, hcd⟩
      exact hstep.reachable.trans (ih (fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)) hd' hb)
  have hH'_conn : H'.Connected := by
    rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
    obtain ⟨a₀, ha₀⟩ := hA.nonempty
    refine ⟨⟨a₀, hAH' ha₀⟩, fun y ↦ ?_⟩
    have hy' : y.1 ∈ H.verts ∧ y.1 ∉ ({x} : Set V) :=
      (Set.ext_iff.mp Subgraph.deleteVerts_verts y.1).mp y.2
    have ha' : a₀ ∈ H.verts ∧ a₀ ∉ ({x} : Set V) :=
      (Set.ext_iff.mp Subgraph.deleteVerts_verts a₀).mp (hAH' ha₀)
    obtain ⟨p, hp⟩ := hH.isTree.connected.exists_isPath ⟨a₀, ha'.1⟩ ⟨y.1, hy'.1⟩
    have hx_not : (⟨x, hxR'⟩ : H.verts) ∉ p.support :=
      hp.isTrail.notMem_support_of_subsingleton_neighborSet
        (fun h ↦ ha'.2 (congrArg Subtype.val h).symm)
        (fun h ↦ hy'.2 (congrArg Subtype.val h).symm) hsub_nbr
    exact hwalk p (fun w hw hwx ↦ hx_not (hwx ▸ hw)) (hAH' ha₀) y.2
  have hle : H ≤ H' := subtreeHull_le_of_isSubtree
    ((Subgraph.isSubtree_iff_connected_of_isAcyclic hR.2.isAcyclic H').mpr hH'_conn) hAH'
  exact ((Set.ext_iff.mp Subgraph.deleteVerts_verts x).mp (hle.1 hxR')).2 rfl

omit [Finite V] in
/-- Adding an edge connecting two vertices in distinct connected components of an acyclic graph
preserves acyclicity. -/
private theorem isAcyclic_sup_edge_of_not_reachable {H : SimpleGraph V} (hH : H.IsAcyclic)
    {u v : V} (hnot : ¬H.Reachable u v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  intro x c hc
  let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have huv : u ≠ v := fun h ↦ hnot (h ▸ Reachable.rfl)
  -- Either `s(u, v)` is not on `c` (so `c` is a cycle in `H`), or `s(u, v)` appears once on `c`
  -- (so the remaining path in `c` connects `u` and `v` in `H`).
  by_cases hmem : s(u, v) ∈ c.edges
  · -- Any trail `w : H'.Walk a₁ b₁` with `s(u, v) ∉ w.edges` lifts to `H`.
    have hlift_no : ∀ {a₁ b₁ : V} (w : H'.Walk a₁ b₁), s(u, v) ∉ w.edges → H.Reachable a₁ b₁ := by
      intro a₁ b₁ w
      induction w with
      | nil => intro _; exact Reachable.rfl
      | @cons x₁ y₁ z₁ hxy q ih =>
        intro hno
        rw [Walk.edges_cons, List.mem_cons, not_or] at hno
        have hxyH : H.Adj x₁ y₁ := by
          rcases hxy with h | h
          · exact h
          · have hsame : s(x₁, y₁) = s(u, v) := by simpa [SimpleGraph.fromEdgeSet] using h.1
            exact (hno.1 hsame.symm).elim
        exact hxyH.reachable.trans (ih hno.2)
    -- Extract the subwalk around `s(u, v)` in trail `c`!
    have hreach_uv : ∀ {a₁ b₁ : V} (w : H'.Walk a₁ b₁), w.IsTrail → s(u, v) ∈ w.edges →
        (H.Reachable a₁ u ∧ H.Reachable v b₁) ∨ (H.Reachable a₁ v ∧ H.Reachable u b₁) := by
      intro a₁ b₁ w
      induction w with
      | nil => intro _ hm; simp at hm
      | @cons x₁ y₁ z₁ hxy q ih =>
        intro htr hm
        rw [Walk.isTrail_cons] at htr
        rw [Walk.edges_cons, List.mem_cons] at hm
        rcases hm with heq | htail
        · have hno_q : s(u, v) ∉ q.edges := heq ▸ htr.2
          have hqH : H.Reachable y₁ z₁ := hlift_no q hno_q
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨Reachable.rfl, hqH⟩
          · exact Or.inr ⟨Reachable.rfl, hqH⟩
        · have hxyH : H.Adj x₁ y₁ := by
            rcases hxy with h | h
            · exact h
            · have hsame : s(x₁, y₁) = s(u, v) := by simpa [SimpleGraph.fromEdgeSet] using h.1
              exact (htr.2 (hsame ▸ htail)).elim
          rcases ih htr.1 htail with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hxyH.reachable.trans h1, h2⟩
          · exact Or.inr ⟨hxyH.reachable.trans h1, h2⟩
    rcases hreach_uv c hc.isTrail hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · -- Lift `c` into `H`, contradicting `hH`.
    have hlift_walk : ∀ {a₁ b₁ : V} (w : H'.Walk a₁ b₁), s(u, v) ∉ w.edges →
        ∃ w' : H.Walk a₁ b₁, w'.map (Hom.ofLE le_sup_left) = w := by
      intro a₁ b₁ w
      induction w with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons x₁ y₁ z₁ hxy q ih =>
        intro hno
        rw [Walk.edges_cons, List.mem_cons, not_or] at hno
        have hxyH : H.Adj x₁ y₁ := by
          rcases hxy with h | h
          · exact h
          · have hsame : s(x₁, y₁) = s(u, v) := by simpa [SimpleGraph.fromEdgeSet] using h.1
            exact (hno.1 hsame.symm).elim
        obtain ⟨q', hq'⟩ := ih hno.2
        refine ⟨.cons hxyH q', ?_⟩
        rw [Walk.map_cons, hq']
    obtain ⟨c', hc'⟩ := hlift_walk c hmem
    exact hH c' (Walk.IsCycle.of_map (hc' ▸ hc))

/-- Greedy augmentation: inside a connected graph `F ⊔ R'.spanningCoe`, there exists an edge set
`E_S ⊆ R'.edgeSet` disjoint from `E(F)` such that `F ⊔ fromEdgeSet E_S` is a spanning tree. -/
private theorem exists_augmenting_edges {R : SimpleGraph V}
    {R' : R.Subgraph} (hconn_union : (tr.rankForest ⊔ R'.spanningCoe).Connected) :
    ∃ E_S : Set (Sym2 V),
      E_S ⊆ R'.edgeSet ∧
      Disjoint E_S tr.rankForest.edgeSet ∧
      (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E_S).IsTree := by
  classical
  have := Fintype.ofFinite V
  -- Strong induction on the number of components of `F ⊔ fromEdgeSet E`.
  suffices h : ∀ m (E : Set (Sym2 V)),
      E ⊆ R'.edgeSet →
      Disjoint E tr.rankForest.edgeSet →
      (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E).IsAcyclic →
      Nat.card (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E).ConnectedComponent ≤ m →
      ∃ E_S : Set (Sym2 V),
        E_S ⊆ R'.edgeSet ∧
        Disjoint E_S tr.rankForest.edgeSet ∧
        (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E_S).IsTree by
    exact h (Nat.card tr.rankForest.ConnectedComponent) ∅ (Set.empty_subset _)
      (Set.empty_disjoint _)
      (by rw [SimpleGraph.fromEdgeSet_empty, sup_bot_eq]; exact tr.isAcyclic_rankForest)
      (by rw [SimpleGraph.fromEdgeSet_empty, sup_bot_eq])
  intro m
  induction m with
  | zero =>
    intro E _ _ _ hle
    have : Nonempty (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E).ConnectedComponent :=
      ⟨(tr.rankForest ⊔ SimpleGraph.fromEdgeSet E).connectedComponentMk a⟩
    have hpos : 0 < Nat.card (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E).ConnectedComponent :=
      Nat.card_pos
    omega
  | succ m ih =>
    intro E hER' hEdisj hEacyc hcard
    let H := tr.rankForest ⊔ SimpleGraph.fromEdgeSet E
    by_cases hHconn : H.Connected
    · exact ⟨E, hER', hEdisj, ⟨hHconn, hEacyc⟩⟩
    · -- Find an edge `s(u, v) ∈ R'.edgeSet` bridging two components of `H`.
      have hex_bridge : ∃ u v : V, R'.Adj u v ∧ ¬H.Reachable u v := by
        by_contra hno
        push Not at hno
        apply hHconn
        have : Nonempty V := ⟨a⟩
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨p⟩ := hconn_union x y
        induction p with
        | nil => exact Reachable.rfl
        | @cons x₁ y₁ z₁ hxy _ ihp =>
          have hstep : H.Reachable x₁ y₁ := by
            rcases hxy with hF | hR'
            · exact (show H.Adj x₁ y₁ from Or.inl hF).reachable
            · exact hno x₁ y₁ hR'
          exact hstep.trans ihp
      obtain ⟨u, v, huvR', hnot_reach⟩ := hex_bridge
      have huv_mem_R' : s(u, v) ∈ R'.edgeSet := huvR'
      have huv_not_F : s(u, v) ∉ tr.rankForest.edgeSet := fun hF ↦
        hnot_reach (show H.Adj u v from Or.inl hF).reachable
      have huv_not_E : s(u, v) ∉ E := fun hE ↦
        hnot_reach (show H.Adj u v from Or.inr ⟨hE, huvR'.ne⟩).reachable
      let E' := insert s(u, v) E
      have hH'_eq : tr.rankForest ⊔ SimpleGraph.fromEdgeSet E' =
          H ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
        ext x y
        simp only [H, E', sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      have hE'acyc : (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E').IsAcyclic := by
        rw [hH'_eq]
        exact isAcyclic_sup_edge_of_not_reachable hEacyc hnot_reach
      have hE'sub : E' ⊆ R'.edgeSet := Set.insert_subset huv_mem_R' hER'
      have hE'disj : Disjoint E' tr.rankForest.edgeSet :=
        Set.disjoint_insert_left.mpr ⟨huv_not_F, hEdisj⟩
      -- Show `|E(H')| = |E(H)| + 1`, so `|π₀(H')| = |π₀(H)| - 1 ≤ m`.
      have hH_euler := card_edgeSet_add_components_of_isAcyclic hEacyc
      have hH'_euler := card_edgeSet_add_components_of_isAcyclic hE'acyc
      have hH'_edges : (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E').edgeSet =
          insert s(u, v) H.edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [hH'_eq, SimpleGraph.mem_edgeSet, sup_adj, SimpleGraph.fromEdgeSet_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (h | ⟨heq, _⟩)
            · exact Or.inr h
            · exact Or.inl heq
          · rintro (heq | h)
            · have huv_ne : u ≠ v := (R'.adj_sub huvR').ne
              exact Or.inr ⟨heq, by
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv_ne
                · exact huv_ne.symm⟩
            · exact Or.inl h
      have huv_not_H : s(u, v) ∉ H.edgeSet := fun h ↦ hnot_reach h.reachable
      have hcard_inc : (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E').edgeSet.ncard =
          H.edgeSet.ncard + 1 := by
        rw [hH'_edges, Set.ncard_insert_of_notMem huv_not_H (Set.toFinite _)]
      have hcard_dec :
          Nat.card (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E').ConnectedComponent ≤ m := by
        dsimp only [H] at hcard_inc
        omega
      exact ih E' hE'sub hE'disj hE'acyc hcard_dec

/-- **Equation (2)** (`main.tex:410-413`): for every spanning tree `R` of `G`,
`|L(R)| ≤ n - |U| - k + 1` (written subtraction-free in `ℕ`: `|L(R)| + |U| + k ≤ n + 1`). -/
theorem equation2_leaf_bound {R : SimpleGraph V} (hR : G.IsSpanningTree R) :
    (leafSet R).ncard + tr.uniqueRankSet.ncard + tr.largeCompCount ≤ Nat.card V + 1 := by
  classical
  have := Fintype.ofFinite V
  -- Trivial case: `k + |U| = 1` (since `k ≥ 1`, `|U| = 0` and `k = 1`).
  by_cases hcomp1 : tr.largeCompCount + tr.uniqueRankSet.ncard ≤ 1
  · have hk1 := tr.one_le_largeCompCount
    have hle : (leafSet R).ncard ≤ Nat.card V := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega
  have hcomp2 : 2 ≤ tr.largeCompCount + tr.uniqueRankSet.ncard := by omega
  -- Pick one non-leaf vertex `f c ∈ c.supp \ L(F)` from each component `c` of `F`.
  let f : tr.rankForest.ConnectedComponent → V :=
    fun c ↦ (tr.exists_nonleaf_in_rankForest_comp c).choose
  have hf_mem : ∀ c, f c ∈ c.supp := fun c ↦ (tr.exists_nonleaf_in_rankForest_comp c).choose_spec.1
  have hf_notL : ∀ c, f c ∉ leafSet tr.rankForest :=
    fun c ↦ (tr.exists_nonleaf_in_rankForest_comp c).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have h1 : tr.rankForest.connectedComponentMk (f c₁) = c₁ := hf_mem c₁
    have h2 : tr.rankForest.connectedComponentMk (f c₂) = c₂ := hf_mem c₂
    rw [← h1, ← h2, heq]
  let A : Set V := Set.range f
  have hA_disj : Disjoint A (leafSet tr.rankForest) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, rfl⟩ hxL
    exact hf_notL c hxL
  have hA_nontriv : A.Nontrivial := by
    have hfin_c : Finite tr.rankForest.ConnectedComponent :=
      Finite.of_surjective tr.rankForest.connectedComponentMk Quot.exists_rep
    have hcard_A : A.ncard = Nat.card tr.rankForest.ConnectedComponent := by
      dsimp only [A]
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ]
    rw [tr.card_rankForest_components] at hcard_A
    exact Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  let R' : R.Subgraph := R.subtreeHull A
  have hR'_sub : R'.IsSubtree := hR.2.isSubtree_subtreeHull hA_nontriv.nonempty
  have hEq3 := tr.repaired_equation3 hR hA_nontriv hA_disj
  -- Show `F ⊔ R'.spanningCoe` is connected.
  have hconn_union : (tr.rankForest ⊔ R'.spanningCoe).Connected := by
    have : Nonempty V := ⟨a⟩
    refine ⟨fun x y ↦ ?_⟩
    let cx := tr.rankForest.connectedComponentMk x
    let cy := tr.rankForest.connectedComponentMk y
    have h1 : tr.rankForest.Reachable x (f cx) :=
      ConnectedComponent.eq.mp (hf_mem cx).symm
    have h2 : tr.rankForest.Reachable (f cy) y :=
      ConnectedComponent.eq.mp (hf_mem cy)
    have hfx : f cx ∈ R'.verts := R.subset_verts_subtreeHull A ⟨cx, rfl⟩
    have hfy : f cy ∈ R'.verts := R.subset_verts_subtreeHull A ⟨cy, rfl⟩
    have hmid : R'.spanningCoe.Reachable (f cx) (f cy) := by
      have hr := hR'_sub.connected ⟨f cx, hfx⟩ ⟨f cy, hfy⟩
      exact hr.map { toFun := Subtype.val, map_rel' := fun h ↦ h }
    exact (h1.map (Hom.ofLE le_sup_left)).trans
      ((hmid.map (Hom.ofLE le_sup_right)).trans (h2.map (Hom.ofLE le_sup_left)))
  -- Construct minimal connecting edge set `E_S ⊆ R'.edgeSet`.
  obtain ⟨E_S, hES_sub, hES_disj, hFS_tree⟩ := tr.exists_augmenting_edges hconn_union
  have hES_no_diag : ∀ e ∈ E_S, ¬e.IsDiag := fun e he ↦
    R.not_isDiag_of_mem_edgeSet (R'.edgeSet_subset (hES_sub he))
  have hES_edges_eq : (SimpleGraph.fromEdgeSet E_S).edgeSet = E_S := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hxy ↦ hES_no_diag s(x, y) h (by simp [hxy])⟩⟩
  -- Compute `|E_S| = k + |U| - 1` via Euler's formula on `F ⊔ fromEdgeSet E_S` vs `F`.
  have hFS_euler := card_edgeSet_add_components_of_isAcyclic hFS_tree.isAcyclic
  have hF_euler := card_edgeSet_add_components_of_isAcyclic tr.isAcyclic_rankForest
  have hFS_comp1 :
      Nat.card (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E_S).ConnectedComponent = 1 := by
    have : Unique (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E_S).ConnectedComponent :=
      { default := (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E_S).connectedComponentMk a
        uniq := fun c ↦ by
          obtain ⟨w, hw⟩ := c.exists_rep
          have hw' : (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E_S).connectedComponentMk w = c := hw
          rw [← hw']
          exact ConnectedComponent.sound (hFS_tree.connected w a) }
    exact Nat.card_unique
  have hFS_edge_union : (tr.rankForest ⊔ SimpleGraph.fromEdgeSet E_S).edgeSet =
      tr.rankForest.edgeSet ∪ E_S := by
    rw [SimpleGraph.edgeSet_sup, hES_edges_eq]
  have hES_card : E_S.ncard + 1 = tr.largeCompCount + tr.uniqueRankSet.ncard := by
    have hu := Set.ncard_union_eq hES_disj.symm (Set.toFinite _) (Set.toFinite _)
    rw [← hFS_edge_union] at hu
    rw [tr.card_rankForest_components] at hF_euler
    omega
  -- Define vertex set `V_S` and graph `S` on `V_S`.
  let S_amb : SimpleGraph V := SimpleGraph.fromEdgeSet E_S
  let V_S : Set V := {v : V | ∃ w : V, S_amb.Adj v w}
  have hVS_sub_R' : V_S ⊆ R'.verts := by
    rintro v ⟨w, hvw⟩
    exact R'.edge_vert (hES_sub hvw.1)
  let S : SimpleGraph V_S := S_amb.induce V_S
  have hS_le_R : S_amb ≤ R := fun x y h ↦ R'.adj_sub (hES_sub h.1)
  have hS_acyc : S.IsAcyclic := by
    intro x c hc
    exact hR.2.isAcyclic (c.map ((Hom.ofLE hS_le_R).comp (Embedding.induce V_S).toHom))
      (hc.map Subtype.val_injective)
  have hS_euler := card_edgeSet_add_components_of_isAcyclic hS_acyc
  have hS_edge_card : S.edgeSet.ncard = E_S.ncard := by
    rw [← hES_edges_eq]
    have himg : Sym2.map Subtype.val '' S.edgeSet = S_amb.edgeSet := by
      ext e
      simp only [Set.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ x y => exact he'
      · intro he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : S_amb.Adj x y := he
          exact ⟨s(⟨x, y, hxy⟩, ⟨y, x, hxy.symm⟩), hxy, rfl⟩
    rw [← himg]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  have hVS_card : Nat.card V_S = V_S.ncard := (Set.ncard_def V_S).symm ▸ (Nat.card_coe_set_eq V_S)
  -- Actually `Set.ncard_def` is `s.encard.toNat`; use `Fintype` cleanly:
  have hVS_natCard : Nat.card V_S = V_S.ncard := by
    rw [Set.ncard_eq_toFinset_card' V_S, Set.toFinset_card, Nat.card_eq_fintype_card]
  let t := Nat.card S.ConnectedComponent
  have hVS_eq : V_S.ncard + 1 = tr.uniqueRankSet.ncard + tr.largeCompCount + t := by
    omega
  -- Show vertices in the same component of `S` have distinct ranks!
  have hS_distinct_ranks : ∀ {x y : V_S}, S.Reachable x y → x ≠ y → tr.rank x.1 ≠ tr.rank y.1 := by
    intro x y hxy hne hr_eq
    have hxy_F : tr.rankForest.Reachable x.1 y.1 :=
      tr.rankForest_reachable_iff_rank_eq.mpr hr_eq
    obtain ⟨pS, hpS⟩ := hxy.exists_isPath
    obtain ⟨pF, hpF⟩ := hxy_F.exists_isPath
    let fS : S →g (tr.rankForest ⊔ S_amb) :=
      (Hom.ofLE le_sup_right).comp (Embedding.induce V_S).toHom
    let fF : tr.rankForest →g (tr.rankForest ⊔ S_amb) := Hom.ofLE le_sup_left
    have hpS_map : (pS.map fS).IsPath := hpS.map Subtype.val_injective
    have hpF_map : (pF.map fF).IsPath := hpF.map Function.injective_id
    -- In tree `F ⊔ S_amb`, unique path between `x.1` and `y.1` forces `pS.map fS = pF.map fF`.
    have heq_path : pS.map fS = pF.map fF :=
      hFS_tree.existsUnique_path x.1 y.1 |>.unique hpS_map hpF_map
    cases pS with
    | nil => exact hne rfl
    | @cons _ y₁ _ hstep qS =>
      have he_in_S : s(x.1, y₁.1) ∈ (pF.map fF).edges := by
        have hmem_S : s(x.1, y₁.1) ∈ ((Walk.cons hstep qS).map fS).edges := by
          rw [Walk.map_cons, Walk.edges_cons]
          exact List.mem_cons_self
        have heq_edges : ((Walk.cons hstep qS).map fS).edges = (pF.map fF).edges :=
          congrArg Walk.edges heq_path
        exact heq_edges ▸ hmem_S
      have he_in_F : s(x.1, y₁.1) ∈ tr.rankForest.edgeSet := by
        rw [Walk.edges_map] at he_in_S
        obtain ⟨e₀, he₀_mem, he₀_eq⟩ := List.mem_map.mp he_in_S
        have he₀_F : e₀ ∈ tr.rankForest.edgeSet := pF.edges_subset_edgeSet he₀_mem
        have he₀_eq' : e₀ = s(x.1, y₁.1) := by simpa [fF] using he₀_eq
        rwa [he₀_eq'] at he₀_F
      exact Set.disjoint_left.mp hES_disj hstep.1 he_in_F
  -- Each component of `S` contains at most one leaf of `R`!
  have hleaf_inter_le : (leafSet R ∩ V_S).ncard ≤ t := by
    let g : {v : V // v ∈ leafSet R ∩ V_S} → S.ConnectedComponent :=
      fun x ↦ S.connectedComponentMk ⟨x.1, x.2.2⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      by_contra hne
      have hne_S : (⟨x.1, x.2.2⟩ : V_S) ≠ ⟨y.1, y.2.2⟩ := fun h ↦
        hne (Subtype.ext (Subtype.mk.inj h))
      have hreach : S.Reachable ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ := ConnectedComponent.eq.mp hxy
      obtain ⟨q, hq⟩ := hreach.exists_isPath
      let fR : S →g R := (Hom.ofLE hS_le_R).comp (Embedding.induce V_S).toHom
      have hp : (q.map fR).IsPath := hq.map Subtype.val_injective
      have hxNotF : x.1 ∉ leafSet tr.rankForest := fun hxF ↦ by
        have hmem : x.1 ∈ leafSet R ∩ R'.verts ∩ leafSet tr.rankForest :=
          ⟨⟨x.2.1, hVS_sub_R' x.2.2⟩, hxF⟩
        rw [hEq3] at hmem
        exact hmem
      have hyNotF : y.1 ∉ leafSet tr.rankForest := fun hyF ↦ by
        have hmem : y.1 ∈ leafSet R ∩ R'.verts ∩ leafSet tr.rankForest :=
          ⟨⟨y.2.1, hVS_sub_R' y.2.2⟩, hyF⟩
        rw [hEq3] at hmem
        exact hmem
      have hdist : (q.map fR).support.Pairwise fun w₁ w₂ ↦ tr.rank w₁ ≠ tr.rank w₂ := by
        rw [Walk.support_map, List.pairwise_map]
        have hq_reach : ∀ w ∈ q.support, S.Reachable ⟨x.1, x.2.2⟩ w := by
          intro w hw
          obtain ⟨q₁, _, _, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
          exact ⟨q₁⟩
        have hnd := hq.support_nodup
        refine hnd.imp_of_mem fun {w₁ w₂} hw₁ hw₂ hne_w ↦ ?_
        exact hS_distinct_ranks ((hq_reach w₁ hw₁).symm.trans (hq_reach w₂ hw₂)) hne_w
      exact tr.no_two_leaves_on_distinct_rank_path hR (q.map fR) hp
        (fun h ↦ hne (Subtype.ext h)) x.2.1 y.2.1 hxNotF hyNotF hdist
    have hfin_c : Finite S.ConnectedComponent :=
      Finite.of_surjective S.connectedComponentMk Quot.exists_rep
    have := Fintype.ofFinite S.ConnectedComponent
    have hle := Fintype.card_le_of_injective g hg_inj
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
    have hcard_inter : Nat.card {v : V // v ∈ leafSet R ∩ V_S} = (leafSet R ∩ V_S).ncard := by
      rw [Set.ncard_eq_toFinset_card' (leafSet R ∩ V_S), Set.toFinset_card,
        Nat.card_eq_fintype_card]
    exact hcard_inter ▸ hle
  -- Combine `|L(R)| = |L(R) \ V_S| + |L(R) ∩ V_S| ≤ (n - |V_S|) + t = n - |U| - k + 1`!
  have hsplit_L := ncard_sdiff_add_ncard_inter' (leafSet R) V_S
  have hdiff_le : (leafSet R \ V_S).ncard + V_S.ncard ≤ Nat.card V := by
    have hdisj : Disjoint (leafSet R \ V_S) V_S := Set.disjoint_sdiff_left
    have hu := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have hle : ((leafSet R \ V_S) ∪ V_S).ncard ≤ (Set.univ : Set V).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_univ] at hle
    omega
  omega

/-- Strict 2-approximation inequality (`main.tex:403-413`):
for every spanning tree `R` of `G`, `|L(R)| + 1 ≤ 2 |L(T)|` (i.e. `|L(R)| ≤ 2 |L(T)| - 1`). -/
theorem two_approx_strict_of_trace {R : SimpleGraph V} (hR : G.IsSpanningTree R) :
    (leafSet R).ncard + 1 ≤ 2 * (leafSet tr.outputTree).ncard := by
  have h1 := tr.card_verts_sub_U_bound
  have h2 := tr.equation2_leaf_bound hR
  omega

/-- **2-Approximation Ratio Theorem (`main.tex:109-113`, Theorem 1)**:
every spanning tree `T` produced by Algorithm `tree(G)` has at least half as many leaves as any
spanning tree `R` of `G`. -/
theorem two_approx_of_trace {R : SimpleGraph V} (hR : G.IsSpanningTree R) :
    (leafSet R).ncard ≤ 2 * (leafSet tr.outputTree).ncard := by
  have := tr.two_approx_strict_of_trace hR
  omega

end TreeAlgoTrace

/-! ### 3. Existence of a `TreeAlgoTrace` and Small-Graph Corollary -/

/-- Every finite connected simple graph `G` with a vertex `a` of degree at least `2` admits a valid
execution trace of Algorithm `tree(G)` (`main.tex:209-236`). -/
theorem exists_treeAlgoTrace {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {a : V} (ha : 2 ≤ (G.neighborSet a).ncard) :
    Nonempty (TreeAlgoTrace G a) := by
  classical
  have := Fintype.ofFinite V
  -- Partial state during greedy execution of Figure 1.
  suffices h : ∀ rem : ℕ, ∀ (k : ℕ) (tree : Fin (k + 1) → G.Subgraph)
      (expanded : Fin k → V) (joinOrder : V → ℕ),
      (Set.univ \ (tree (Fin.last k)).verts).ncard ≤ rem →
      tree 0 = G.singletonSubgraph a →
      (∀ i : Fin k, tree i.succ = expandSubgraph G (tree i.castSucc) (expanded i)) →
      (∀ i : Fin k,
        let T := tree i.castSucc
        let u := expanded i
        ((W2 G T).Nonempty → u ∈ W2 G T) ∧
        (W2 G T = ∅ → (W1 G T).Nonempty → u ∈ W1 G T) ∧
        (W2 G T = ∅ → W1 G T = ∅ → u ∈ W0 G T ∧ ∀ w ∈ W0 G T, joinOrder w ≤ joinOrder u)) →
      Function.Injective joinOrder →
      (∀ (i : Fin k) {x y : V},
        x ∈ (tree i.castSucc).verts → y ∉ (tree i.castSucc).verts → joinOrder x < joinOrder y) →
      (∀ {x y : V},
        x ∈ (tree (Fin.last k)).verts → y ∉ (tree (Fin.last k)).verts →
          joinOrder x < joinOrder y) →
      Nonempty (TreeAlgoTrace G a) by
    -- Build initial `joinOrder` with `a ↦ 0` and all other vertices mapped bijectively to `1..n-1`.
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let join₀ : V → ℕ := fun v ↦ if v = a then 0 else (e v).1 + 1
    have hinj₀ : Function.Injective join₀ := by
      intro x y hxy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact hxa.trans hya.symm
      · simp [join₀, hxa, hya] at hxy
      · simp [join₀, hxa, hya] at hxy
      · simp only [join₀, hxa, hya, ↓reduceIte, Nat.add_right_cancel_iff] at hxy
        exact e.injective (Fin.ext hxy)
    refine h (Nat.card V) 0 (fun _ ↦ G.singletonSubgraph a) Fin.elim0 join₀
      (by rw [← Set.ncard_univ]; exact Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
      rfl (fun i ↦ i.elim0) (fun i ↦ i.elim0) hinj₀ (fun i ↦ i.elim0) ?_
    intro x y hx hy
    have hxa : x = a := by simpa [SimpleGraph.singletonSubgraph] using hx
    have hya : y ≠ a := fun h ↦ hy (by simpa [SimpleGraph.singletonSubgraph] using h)
    simp [join₀, hxa, hya]
  intro rem
  induction rem with
  | zero =>
    intro k tree expanded joinOrder hrem h0 hsucc hchoice hinj hlt _
    have hlast : (tree (Fin.last k)).verts = Set.univ := by
      have hempty : Set.univ \ (tree (Fin.last k)).verts = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hrem)
      exact Set.eq_univ_of_forall fun v ↦ by
        by_contra hv
        have : v ∈ Set.univ \ (tree (Fin.last k)).verts := ⟨trivial, hv⟩
        rw [hempty] at this
        exact this
    exact ⟨⟨k, tree, expanded, joinOrder, ha, h0, hsucc, hchoice, hinj, hlt, hlast⟩⟩
  | succ rem ih =>
    intro k tree expanded joinOrder hrem h0 hsucc hchoice hinj hlt hlt_last
    let T := tree (Fin.last k)
    by_cases hdone : T.verts = Set.univ
    · exact ⟨⟨k, tree, expanded, joinOrder, ha, h0, hsucc, hchoice, hinj, hlt, hdone⟩⟩
    · -- Since `T.verts ≠ Set.univ`, `a ∈ T.verts`, and `G` is connected, there is an outgoing edge.
      have haT : a ∈ T.verts := by
        have hmono : ∀ j : Fin (k + 1), a ∈ (tree j).verts := by
          intro ⟨j, hj⟩
          induction j with
          | zero => change a ∈ (tree 0).verts; rw [h0]; simp [SimpleGraph.singletonSubgraph]
          | succ j ihj =>
            have hj' : j < k := Nat.lt_of_succ_lt_succ hj
            have hfin : (⟨j + 1, hj⟩ : Fin (k + 1)) = (⟨j, hj'⟩ : Fin k).succ := rfl
            rw [hfin, hsucc ⟨j, hj'⟩]
            exact (le_expandSubgraph G _ _).1 (ihj (Nat.lt_of_succ_lt hj))
        exact hmono (Fin.last k)
      have hex_out : ∃ u ∈ T.verts, (outsideNeighbors G T u).Nonempty := by
        obtain ⟨y, hy⟩ : ∃ y : V, y ∉ T.verts := by
          by_contra hall
          push Not at hall
          exact hdone (Set.eq_univ_of_forall hall)
        obtain ⟨p⟩ := hG a y
        have hfind : ∀ {x z : V} (w : G.Walk x z), x ∈ T.verts → z ∉ T.verts →
            ∃ u ∈ T.verts, (outsideNeighbors G T u).Nonempty := by
          intro x z w
          induction w with
          | nil => intro hx hnx; exact (hnx hx).elim
          | @cons x₁ y₁ _ hxy _ ihw =>
            intro hx₁ hz
            by_cases hy₁ : y₁ ∈ T.verts
            · exact ihw hy₁ hz
            · exact ⟨x₁, hx₁, y₁, hy₁, hxy⟩
        exact hfind p haT hy
      -- Choose `u` according to Figure 1 (`W₂ → W₁ → max joinOrder in W₀`).
      have hex_u : ∃ u : V,
          ((W2 G T).Nonempty → u ∈ W2 G T) ∧
          (W2 G T = ∅ → (W1 G T).Nonempty → u ∈ W1 G T) ∧
          (W2 G T = ∅ → W1 G T = ∅ → u ∈ W0 G T ∧ ∀ w ∈ W0 G T, joinOrder w ≤ joinOrder u) := by
        by_cases h2 : (W2 G T).Nonempty
        · obtain ⟨u, hu⟩ := h2
          refine ⟨u, fun _ ↦ hu, fun he _ ↦ (by rw [he] at hu; exact hu : False).elim,
            fun he _ ↦ (by rw [he] at hu; exact hu : False).elim⟩
        · have h2e : W2 G T = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
          by_cases h1 : (W1 G T).Nonempty
          · obtain ⟨u, hu⟩ := h1
            refine ⟨u, fun h ↦ (h2 h).elim, fun _ _ ↦ hu,
              fun _ he ↦ (by rw [he] at hu; exact hu : False).elim⟩
          · have h1e : W1 G T = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
            have h0_ne : (W0 G T).Nonempty := by
              obtain ⟨u₀, hu₀, hne₀⟩ := hex_out
              rcases mem_W2_or_W1_or_W0 G hu₀ hne₀ with h | h | h
              · exact (h2 ⟨u₀, h⟩).elim
              · exact (h1 ⟨u₀, h⟩).elim
              · exact ⟨u₀, h⟩
            have hfin_ne : (W0 G T).toFinset.Nonempty := by
              obtain ⟨u₀, hu₀⟩ := h0_ne
              exact ⟨u₀, Set.mem_toFinset.mpr hu₀⟩
            obtain ⟨u, hu_mem, hu_max⟩ :=
              Finset.exists_max_image (W0 G T).toFinset joinOrder hfin_ne
            refine ⟨u, fun h ↦ (h2 h).elim, fun _ h ↦ (h1 h).elim, fun _ _ ↦
              ⟨Set.mem_toFinset.mp hu_mem, fun w hw ↦ hu_max w (Set.mem_toFinset.mpr hw)⟩⟩
      obtain ⟨u, hu_rule⟩ := hex_u
      have hu_class : u ∈ W2 G T ∨ u ∈ W1 G T ∨ u ∈ W0 G T := by
        by_cases h2 : (W2 G T).Nonempty
        · exact Or.inl (hu_rule.1 h2)
        · have h2e : W2 G T = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
          by_cases h1 : (W1 G T).Nonempty
          · exact Or.inr (Or.inl (hu_rule.2.1 h2e h1))
          · exact Or.inr (Or.inr (hu_rule.2.2 h2e (Set.not_nonempty_iff_eq_empty.mp h1)).1)
      have huT : u ∈ T.verts := by
        rcases hu_class with h | h | h <;> exact h.1
      have hu_out_ne : (outsideNeighbors G T u).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        rcases hu_class with h | h | h
        · have := h.2; omega
        · have := h.2.1; omega
        · have := h.2.1; omega
      -- Re-order `joinOrder` on `V \ T.verts` so `outsideNeighbors G T u` precedes `V \ T'.verts`
      -- while leaving `joinOrder` unchanged on `T.verts`.
      let T' := expandSubgraph G T u
      let M := (Finset.univ.image joinOrder).max'
        ⟨joinOrder a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ + 1
      let join' : V → ℕ := fun v ↦
        if v ∈ T.verts then joinOrder v
        else if v ∈ outsideNeighbors G T u then M + joinOrder v
        else 2 * M + joinOrder v
      have hlt_M : ∀ v : V, joinOrder v < M := fun v ↦
        Nat.lt_succ_of_le (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
      have hinj' : Function.Injective join' := by
        intro x y hxy
        have hMx := hlt_M x
        have hMy := hlt_M y
        by_cases hxT : x ∈ T.verts <;> by_cases hyT : y ∈ T.verts
        · simp only [join', hxT, hyT, ↓reduceIte] at hxy; exact hinj hxy
        · by_cases hyO : y ∈ outsideNeighbors G T u <;>
            simp only [join', hxT, hyT, hyO, ↓reduceIte] at hxy <;> omega
        · by_cases hxO : x ∈ outsideNeighbors G T u <;>
            simp only [join', hxT, hyT, hxO, ↓reduceIte] at hxy <;> omega
        · by_cases hxO : x ∈ outsideNeighbors G T u <;> by_cases hyO : y ∈ outsideNeighbors G T u
          · simp only [join', hxT, hyT, hxO, hyO, ↓reduceIte] at hxy
            exact hinj (by omega)
          · simp only [join', hxT, hyT, hxO, hyO, ↓reduceIte] at hxy; omega
          · simp only [join', hxT, hyT, hxO, hyO, ↓reduceIte] at hxy; omega
          · simp only [join', hxT, hyT, hxO, hyO, ↓reduceIte] at hxy
            exact hinj (by omega)
      -- Extend `tree` and `expanded` by one step.
      let tree' : Fin (k + 1 + 1) → G.Subgraph := Fin.snoc tree T'
      let expanded' : Fin (k + 1) → V := Fin.snoc expanded u
      have htree_le : ∀ i : Fin (k + 1), (tree i).verts ⊆ T.verts := by
        intro i
        have hmono : ∀ {i₁ i₂ : Fin (k + 1)}, i₁ ≤ i₂ → (tree i₁).verts ⊆ (tree i₂).verts := by
          intro i₁ i₂ hle
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          have : ∀ m (hm : i₁.1 + m ≤ k),
              (tree i₁).verts ⊆ (tree ⟨i₁.1 + m, Nat.lt_succ_of_le hm⟩).verts := by
            intro m
            induction m with
            | zero => intro _; exact Set.Subset.rfl
            | succ m ihm =>
              intro hm
              have h1 := ihm (Nat.le_of_succ_le hm)
              have h2 := (le_expandSubgraph G
                (tree ⟨i₁.1 + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)
                (expanded ⟨i₁.1 + m, hm⟩)).1
              have h3 := hsucc ⟨i₁.1 + m, hm⟩
              exact h1.trans (h3 ▸ h2)
          have hm : i₁.1 + d ≤ k := by have := i₂.2; omega
          have hfin : (⟨i₁.1 + d, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = i₂ := Fin.ext hd.symm
          simpa [hfin] using this d hm
        exact hmono (Fin.le_last i)
      have hjoin'_eq_on_T : ∀ v ∈ T.verts, join' v = joinOrder v := fun v hv ↦ by
        simp [join', hv]
      have hrem' : (Set.univ \ (tree' (Fin.last (k + 1))).verts).ncard ≤ rem := by
        have hlast' : tree' (Fin.last (k + 1)) = T' := Fin.snoc_last _ _
        rw [hlast']
        obtain ⟨v₀, hv₀⟩ := hu_out_ne
        have hv₀_T' : v₀ ∈ T'.verts := by
          rw [verts_expandSubgraph G huT]; exact Or.inr hv₀
        have hss : Set.univ \ T'.verts ⊂ Set.univ \ T.verts := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x ⟨_, hx⟩; exact ⟨trivial, fun hxT ↦ hx ((le_expandSubgraph G T u).1 hxT)⟩
          · intro heq
            have : v₀ ∈ Set.univ \ T.verts := ⟨trivial, hv₀.1⟩
            rw [← heq] at this
            exact this.2 hv₀_T'
        have hlt_card := Set.ncard_lt_ncard hss (Set.toFinite _)
        change (Set.univ \ T.verts).ncard ≤ rem + 1 at hrem
        omega
      refine ih (k + 1) tree' expanded' join' hrem' ?_ ?_ ?_ hinj' ?_ ?_
      · simpa [tree'] using h0
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [tree', expanded', T', T]
        · have hj1 : (j.castSucc : Fin (k + 1)).succ = j.succ.castSucc := rfl
          rw [hj1]
          simp only [tree', expanded', Fin.snoc_castSucc]
          exact hsucc j
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [tree', expanded', Fin.snoc_castSucc, Fin.snoc_last]
          refine ⟨hu_rule.1, hu_rule.2.1, fun h2e h1e ↦ ?_⟩
          obtain ⟨hu0, hmax0⟩ := hu_rule.2.2 h2e h1e
          exact ⟨hu0, fun w hw ↦ by
            rw [hjoin'_eq_on_T w hw.1, hjoin'_eq_on_T u hu0.1]
            exact hmax0 w hw⟩
        · simp only [tree', expanded', Fin.snoc_castSucc]
          have hjc := hchoice j
          refine ⟨hjc.1, hjc.2.1, fun h2e h1e ↦ ?_⟩
          obtain ⟨hu0, hmax0⟩ := hjc.2.2 h2e h1e
          exact ⟨hu0, fun w hw ↦ by
            rw [hjoin'_eq_on_T w (htree_le j.castSucc hw.1),
              hjoin'_eq_on_T (expanded j) (htree_le j.castSucc hu0.1)]
            exact hmax0 w hw⟩
      · intro i x y
        refine Fin.lastCases (fun hx hy ↦ ?_) (fun j hx hy ↦ ?_) i
        · simp only [tree', Fin.snoc_castSucc] at hx hy
          change x ∈ T.verts at hx
          change y ∉ T.verts at hy
          have hMx := hlt_M x
          by_cases hyO : y ∈ outsideNeighbors G T u <;>
            simp only [join', hx, hy, hyO, ↓reduceIte] <;> omega
        · simp only [tree', Fin.snoc_castSucc] at hx hy
          have hxT : x ∈ T.verts := htree_le j.castSucc hx
          by_cases hyT : y ∈ T.verts
          · rw [hjoin'_eq_on_T x hxT, hjoin'_eq_on_T y hyT]
            exact hlt j hx hy
          · have hMx := hlt_M x
            by_cases hyO : y ∈ outsideNeighbors G T u <;>
              simp only [join', hxT, hyT, hyO, ↓reduceIte] <;> omega
      · intro x y hx hy
        have hlast' : tree' (Fin.last (k + 1)) = T' := Fin.snoc_last _ _
        rw [hlast', verts_expandSubgraph G huT] at hx hy
        have hyT : y ∉ T.verts := fun h ↦ hy (Or.inl h)
        have hyO : y ∉ outsideNeighbors G T u := fun h ↦ hy (Or.inr h)
        have hMx := hlt_M x
        rcases hx with hxT | hxO
        · simp only [join', hxT, hyT, hyO, ↓reduceIte]; omega
        · have hxNotT : x ∉ T.verts := hxO.1
          simp only [join', hxNotT, hxO, hyT, hyO, ↓reduceIte]; omega

/-- Corollary covering all finite connected simple graphs `G` (including the degenerate `n ≤ 2`
cases where every vertex has degree `≤ 1` and `G` itself is already a spanning tree):
there exists a spanning tree `T` of `G` with `|L(R)| ≤ 2 |L(T)|` for every spanning tree `R` of `G`.
-/
theorem exists_two_approx_spanningTree_all {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ T : SimpleGraph V, G.IsSpanningTree T ∧
      ∀ R : SimpleGraph V, G.IsSpanningTree R → (leafSet R).ncard ≤ 2 * (leafSet T).ncard := by
  by_cases hdeg : ∃ a : V, 2 ≤ (G.neighborSet a).ncard
  · obtain ⟨a, ha⟩ := hdeg
    obtain ⟨tr⟩ := exists_treeAlgoTrace hG ha
    exact ⟨tr.outputTree, tr.isSpanningTree_outputTree, fun R hR ↦ tr.two_approx_of_trace hR⟩
  · push Not at hdeg
    -- Every vertex of `G` has degree ≤ 1, so `G` is acyclic (hence a tree itself).
    have hacyc : G.IsAcyclic := by
      intro x c hc
      have hsub : (G.neighborSet x).Subsingleton := by
        have hle : (G.neighborSet x).ncard ≤ 1 := Nat.le_of_lt_succ (hdeg x)
        by_contra hns
        rw [Set.not_subsingleton_iff] at hns
        have hgt := Set.one_lt_ncard_iff_nontrivial.mpr hns
        omega
      cases c with
      | nil => exact hc.ne_nil rfl
      | @cons _ z _ hxz p =>
        classical
        have hzMem : z ∈ (Walk.cons hxz p).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support p)
        have hc' : ((Walk.cons hxz p).rotate z hzMem).IsCycle := hc.rotate hzMem
        have hxMem' : x ∈ ((Walk.cons hxz p).rotate z hzMem).support :=
          (Walk.mem_support_rotate_iff (Walk.cons hxz p) z hzMem).mpr (Walk.start_mem_support _)
        exact hc'.isTrail.notMem_support_of_subsingleton_neighborSet hxz.ne hxz.ne hsub hxMem'
    refine ⟨G, ⟨le_rfl, ⟨hG, hacyc⟩⟩, fun R hR ↦ ?_⟩
    have hRG : R = G := by
      -- Two spanning trees with `R ≤ G` must be equal (same edge count `|V| - 1`).
      classical
      have := Fintype.ofFinite V
      have hsub : R.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hR.1
      have hcardR : R.edgeSet.ncard + 1 = Fintype.card V := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        exact hR.2.card_edgeFinset
      have hcardG : G.edgeSet.ncard + 1 = Fintype.card V := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        exact (⟨hG, hacyc⟩ : G.IsTree).card_edgeFinset
      have heqE : R.edgeSet = G.edgeSet :=
        Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
      ext u v
      exact ⟨fun h ↦ hR.1 h, fun h ↦ by
        have : s(u, v) ∈ R.edgeSet := heqE.symm ▸ h
        exact this⟩
    rw [hRG]
    omega

end Papers.arxiv_2303_03125
