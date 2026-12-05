module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Vera Kovačević-Vujčić,
   Mirjana Čangalović, "A new lower bound for doubly metric dimension and related extremal
   differences", arXiv:2310.06071, https://arxiv.org/abs/2310.06071. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06071.HittingBounds

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Extremal Differences and Maximal-Neighbor Characterization (arXiv:2310.06071)

Formalization of Theorems 3--6 and Corollary 4 in Section 3 of Jozef Kratica, Vera
Kovačević-Vujčić, and Mirjana Čangalović, *"A new lower bound for doubly metric dimension and
related extremal differences"* (`arXiv:2310.06071`), under standard Lean axioms:

1. **Extremal differences between `mhsLe` and `SimpleGraph.doublyMetricDim`**:
   for `3 ≤ n`, `extDiff mhsLe SimpleGraph.doublyMetricDim n = 0` and
   `extDiff SimpleGraph.doublyMetricDim mhsLe n = (n : ℤ) - 3` (`extDiff_mhsLe_doublyMetricDim`,
   `extDiff_doublyMetricDim_mhsLe`).
2. **Extremal differences between `mhsLe` and `mhsLt`**:
   for `3 ≤ n`, `extDiff mhsLe mhsLt n = 0` and `extDiff mhsLt mhsLe n = (n : ℤ) - 2`
   (`extDiff_mhsLe_mhsLt`, `extDiff_mhsLt_mhsLe`).
3. **Maximal-neighbor characterization of `mhsLt G = Fintype.card V`**:
   for every finite connected simple graph `G`,
   `mhsLt G = Fintype.card V ↔ G.IsMaximalNeighborGraph` (`Connected.mhsLt_eq_card_iff`),
   and equivalently `mhsLt G = Fintype.card V ↔ G.mixedMetricDim = Fintype.card V`
   (`Connected.mhsLt_eq_card_iff_mixedMetricDim_eq_card`).
4. **Extremal differences between `mhsLt` and `SimpleGraph.mixedMetricDim`**:
   for `3 ≤ n`, `extDiff mhsLt SimpleGraph.mixedMetricDim n = 0` and
   `extDiff SimpleGraph.mixedMetricDim mhsLt n = (n : ℤ) - 3` (`extDiff_mhsLt_mixedMetricDim`,
   `extDiff_mixedMetricDim_mhsLt`), together with concrete order-`4` and order-`5` separation
   witnesses.

## Main declarations

* `Papers.arxiv_2310_06071.extDiff_mhsLe_doublyMetricDim`
* `Papers.arxiv_2310_06071.extDiff_doublyMetricDim_mhsLe`
* `Papers.arxiv_2310_06071.extDiff_mhsLe_mhsLt`
* `Papers.arxiv_2310_06071.extDiff_mhsLt_mhsLe`
* `Papers.arxiv_2310_06071.Connected.mhsLt_eq_card_iff`
* `Papers.arxiv_2310_06071.Connected.mhsLt_eq_card_iff_mixedMetricDim_eq_card`
* `Papers.arxiv_2310_06071.extDiff_mhsLt_mixedMetricDim`
* `Papers.arxiv_2310_06071.extDiff_mixedMetricDim_mhsLt`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2310.06071`):
* Section 3, Theorem 3: `extDiff_mhsLe_doublyMetricDim`,
  `extDiff_doublyMetricDim_mhsLe`.
* Section 3, Theorem 4: `extDiff_mhsLe_mhsLt`, `extDiff_mhsLt_mhsLe`.
* Section 3, Theorem 5: `Connected.mhsLt_eq_card_iff`.
* Section 3, Corollary 4:
  `Connected.mhsLt_eq_card_iff_mixedMetricDim_eq_card`.
* Section 3, Theorem 6: `extDiff_mhsLt_mixedMetricDim`,
  `extDiff_mixedMetricDim_mhsLt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06071

open SimpleGraph

/-! ### 1. Extremal Differences Between `mhsLe`, `SimpleGraph.doublyMetricDim`, and `mhsLt` -/

section DoublyAndHittingDifferences

/-- For `3 ≤ n`, `extDiff mhsLe SimpleGraph.doublyMetricDim n = 0`. -/
theorem extDiff_mhsLe_doublyMetricDim {n : ℕ} (hn : 3 ≤ n) :
    extDiff mhsLe SimpleGraph.doublyMetricDim n = 0 := by
  refine extDiff_eq_of_bounds mhsLe SimpleGraph.doublyMetricDim (by omega)
    (connected_pathGraph.mpr (by omega) : (pathGraph n).Connected) ?_ ?_
  · rw [mhsLe_pathGraph (by omega), doublyMetricDim_pathGraph (by omega)]
    decide
  · intro G hG
    have hle := Connected.mhsLe_le_doublyMetricDim hG
    omega

/-- For `3 ≤ n`, `extDiff SimpleGraph.doublyMetricDim mhsLe n = (n : ℤ) - 3`. -/
theorem extDiff_doublyMetricDim_mhsLe {n : ℕ} (hn : 3 ≤ n) :
    extDiff SimpleGraph.doublyMetricDim mhsLe n = (n : ℤ) - 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine extDiff_eq_of_bounds SimpleGraph.doublyMetricDim mhsLe (by omega)
    (connected_top (V := Fin n)) ?_ ?_
  · rw [doublyMetricDim_top_fin (by omega), mhsLe_top_fin hn]
    have hmax : max 2 (n - 1) = n - 1 := by omega
    rw [hmax]
    omega
  · intro G hG
    have h1 : G.doublyMetricDim ≤ n - 1 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
        hG.doublyMetricDim_le_card_sub_one (by simpa [Nat.card_eq_fintype_card] using hn)
    have h2 : 2 ≤ mhsLe G :=
      two_le_mhsLe_of_connected_three_le_card hG (by simpa using hn)
    omega

/-- For `3 ≤ n`, `extDiff mhsLe mhsLt n = 0`. -/
theorem extDiff_mhsLe_mhsLt {n : ℕ} (hn : 3 ≤ n) :
    extDiff mhsLe mhsLt n = 0 := by
  refine extDiff_eq_of_bounds mhsLe mhsLt (by omega)
    (connected_pathGraph.mpr (by omega) : (pathGraph n).Connected) ?_ ?_
  · rw [mhsLe_pathGraph (by omega), mhsLt_pathGraph (by omega)]
    decide
  · intro G _
    have hle := mhsLe_le_mhsLt G
    omega

/-- For `3 ≤ n`, `extDiff mhsLt mhsLe n = (n : ℤ) - 2`. -/
theorem extDiff_mhsLt_mhsLe {n : ℕ} (hn : 3 ≤ n) :
    extDiff mhsLt mhsLe n = (n : ℤ) - 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine extDiff_eq_of_bounds mhsLt mhsLe (by omega)
    (connected_top (V := Fin n)) ?_ ?_
  · rw [mhsLt_top_fin hn, mhsLe_top_fin hn]
    omega
  · intro G hG
    have h1 : mhsLt G ≤ n := by
      simpa using mhsLt_le_card G
    have h2 : 2 ≤ mhsLe G :=
      two_le_mhsLe_of_connected_three_le_card hG (by simpa using hn)
    omega

end DoublyAndHittingDifferences

/-! ### 2. Maximal-Neighbor Characterization and Extremal Differences for `mhsLt` and `β_M` -/

section MaximalNeighborAndMixedDifferences

private lemma closerSet_eq_singleton_of_closedNeighborSet_subset {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) {v u : V}
    (hadj : G.Adj v u) (hsub : G.closedNeighborSet v ⊆ G.closedNeighborSet u) :
    G.closerSet v u = {v} := by
  ext w
  rw [hconn.mem_closerSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hlt ↦ ?_, fun hw ↦ ?_⟩
  · by_contra hne
    obtain ⟨p, _, hp_len⟩ := hconn.exists_path_of_dist v w
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hne)
    have hle : G.dist w u ≤ G.dist w v := by
      cases p with
      | nil => exact (hnil .nil).elim
      | @cons _ x _ hvx q =>
        have hxu : x ∈ G.closedNeighborSet u :=
          hsub ((G.mem_closedNeighborSet v x).mpr (Or.inr hvx))
        have htri : G.dist v w ≤ 1 + G.dist x w := by
          have := hconn.dist_triangle (u := v) (v := x) (w := w)
          rw [dist_eq_one_iff_adj.mpr hvx] at this
          exact this
        have hq_le : G.dist x w ≤ q.length := dist_le q
        rw [Walk.length_cons] at hp_len
        have hvx_eq : G.dist v w = 1 + G.dist x w := by omega
        have hvx_comm : G.dist w v = 1 + G.dist x w := by
          rw [G.dist_comm, hvx_eq]
        rcases (G.mem_closedNeighborSet u x).mp hxu with hx_eq | hux
        · rw [hx_eq, G.dist_comm (u := u) (v := w)] at hvx_comm
          omega
        · have htri_u := hconn.dist_triangle (u := u) (v := x) (w := w)
          rw [dist_eq_one_iff_adj.mpr hux, G.dist_comm (u := u) (v := w)] at htri_u
          omega
    omega
  · subst hw
    rw [G.dist_self, G.dist_comm]
    exact hconn.pos_dist_of_ne hadj.ne.symm

/-- A finite connected simple graph `G` satisfies `mhsLt G = Fintype.card V` if and only if
`G` is a maximal neighbor graph. -/
theorem Connected.mhsLt_eq_card_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    mhsLt G = Fintype.card V ↔ G.IsMaximalNeighborGraph := by
  constructor
  · intro hmhs
    have hle1 := Connected.mhsLt_le_mixedMetricDim hG
    have hle2 := G.mixedMetricDim_le_card
    have hdim : G.mixedMetricDim = Fintype.card V := by omega
    exact (mixedMetricDim_eq_card_iff_isMaximalNeighborGraph G).mp hdim
  · intro hmng
    refine le_antisymm (mhsLt_le_card G) ?_
    obtain ⟨H, hcard, hH⟩ := exists_finset_card_eq_mhsLt G
    rw [← hcard]
    have hall : ∀ v : V, v ∈ H := by
      intro v
      obtain ⟨u, hadj, hsub⟩ := hmng v
      obtain ⟨w, hwH, hw_mem⟩ := hH hadj
      rw [closerSet_eq_singleton_of_closedNeighborSet_subset hG hadj hsub,
        Set.mem_singleton_iff] at hw_mem
      exact hw_mem ▸ hwH
    simpa [← Finset.card_univ] using Finset.card_le_card fun v _ ↦ hall v

/-- A finite connected simple graph `G` satisfies `mhsLt G = Fintype.card V` if and only if
`G.mixedMetricDim = Fintype.card V`. -/
theorem Connected.mhsLt_eq_card_iff_mixedMetricDim_eq_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    mhsLt G = Fintype.card V ↔ G.mixedMetricDim = Fintype.card V :=
  (Connected.mhsLt_eq_card_iff hG).trans (mixedMetricDim_eq_card_iff_isMaximalNeighborGraph G).symm

/-- For `3 ≤ n`, `extDiff mhsLt SimpleGraph.mixedMetricDim n = 0`. -/
theorem extDiff_mhsLt_mixedMetricDim {n : ℕ} (hn : 3 ≤ n) :
    extDiff mhsLt SimpleGraph.mixedMetricDim n = 0 := by
  refine extDiff_eq_of_bounds mhsLt SimpleGraph.mixedMetricDim (by omega)
    (connected_pathGraph.mpr (by omega) : (pathGraph n).Connected) ?_ ?_
  · rw [mhsLt_pathGraph (by omega), mixedMetricDim_pathGraph (by omega)]
    decide
  · intro G hG
    have hle := Connected.mhsLt_le_mixedMetricDim hG
    omega

/-- For `3 ≤ n`, `extDiff SimpleGraph.mixedMetricDim mhsLt n = (n : ℤ) - 3`. -/
theorem extDiff_mixedMetricDim_mhsLt {n : ℕ} (hn : 3 ≤ n) :
    extDiff SimpleGraph.mixedMetricDim mhsLt n = (n : ℤ) - 3 := by
  have hub : ∀ G : SimpleGraph (Fin n), G.Connected →
      (G.mixedMetricDim : ℤ) - (mhsLt G : ℤ) ≤ (n : ℤ) - 3 := by
    intro G hG
    have hdim : G.mixedMetricDim ≤ n := by
      simpa using G.mixedMetricDim_le_card
    have hn_nt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hmhs : 2 ≤ mhsLt G := two_le_mhsLt_of_connected hG
    by_cases heq : G.mixedMetricDim = n
    · have hmhs_eq : mhsLt G = n := by
        simpa using (Connected.mhsLt_eq_card_iff_mixedMetricDim_eq_card hG).mpr
          (by simpa using heq)
      omega
    · omega
  by_cases hn3 : n = 3
  · subst hn3
    refine extDiff_eq_of_bounds SimpleGraph.mixedMetricDim mhsLt (by decide)
      (connected_pathGraph.mpr (by decide) : (pathGraph 3).Connected) ?_ hub
    rw [mixedMetricDim_pathGraph (by decide), mhsLt_pathGraph (by decide)]
    decide
  · have hn4 : 4 ≤ n := by omega
    have : Nonempty (Fin (n - 2)) := ⟨⟨0, by omega⟩⟩
    refine extDiff_eq_of_bounds_iso
      (fun f ↦ f.mixedMetricDim_eq) (fun f ↦ Iso.mhsLt_eq f)
      (V := Fin 2 ⊕ Fin (n - 2)) (G := completeBipartiteGraph (Fin 2) (Fin (n - 2)))
      (by omega) (by simp; omega) connected_completeBipartiteGraph ?_ hub
    rw [mixedMetricDim_completeBipartiteGraph_fin (by decide) (by omega),
      ite_eq_left (Or.inl rfl), mhsLt_completeBipartiteGraph_two_fin (by omega)]
    omega

end MaximalNeighborAndMixedDifferences

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete order-`4` check on `extDiff`: `mhsLt - mhsLe` reaches `2` via `K_4`, while
`mhsLe - doublyMetricDim` and `mhsLt - mixedMetricDim` reach `0` via `P_4`. -/
theorem extremal_differences_four_witness :
    extDiff mhsLe SimpleGraph.doublyMetricDim 4 = 0 ∧
      extDiff SimpleGraph.doublyMetricDim mhsLe 4 = 1 ∧
      extDiff mhsLe mhsLt 4 = 0 ∧
      extDiff mhsLt mhsLe 4 = 2 ∧
      extDiff mhsLt SimpleGraph.mixedMetricDim 4 = 0 ∧
      extDiff SimpleGraph.mixedMetricDim mhsLt 4 = 1 := by
  refine ⟨extDiff_mhsLe_doublyMetricDim (by decide), ?_, extDiff_mhsLe_mhsLt (by decide), ?_,
    extDiff_mhsLt_mixedMetricDim (by decide), ?_⟩
  · rw [extDiff_doublyMetricDim_mhsLe (by decide)]
    decide
  · rw [extDiff_mhsLt_mhsLe (by decide)]
    decide
  · rw [extDiff_mixedMetricDim_mhsLt (by decide)]
    decide

/-- Concrete witness on `K_{2, 3}` (`5` vertices) realizing `mixedMetricDim - mhsLt = 5 - 3 = 2`
and confirming `extDiff SimpleGraph.mixedMetricDim mhsLt 5 = 2`. -/
theorem completeBipartiteGraph_two_three_mixed_mhsLt_witness :
    ((completeBipartiteGraph (Fin 2) (Fin 3)).mixedMetricDim : ℤ) -
        (mhsLt (completeBipartiteGraph (Fin 2) (Fin 3)) : ℤ) = 2 ∧
      extDiff SimpleGraph.mixedMetricDim mhsLt 5 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [mixedMetricDim_completeBipartiteGraph_fin (by decide) (by decide),
      ite_eq_left (Or.inl rfl), mhsLt_completeBipartiteGraph_two_fin (by decide)]
    decide
  · rw [extDiff_mixedMetricDim_mhsLt (by decide)]
    decide

end Witnesses

end Papers.arxiv_2310_06071
