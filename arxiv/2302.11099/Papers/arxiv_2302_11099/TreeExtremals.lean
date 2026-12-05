module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "Harmonic-Arithmetic Index of (Molecular) Trees",
   arXiv:2302.11099, https://arxiv.org/abs/2302.11099. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11099.Defs
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.DistanceSpectrum.Starlike
import PaperLib.Combinatorics.OrderedGraph.Basic
import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
import PaperLib.Combinatorics.TopologicalIndex.Randic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Extremal Trees, Molecular Trees, and Connected Graphs for the Harmonic-Arithmetic Index

Formalization of Theorem 2.1, the repaired connected-graph extremal theorem
corresponding to Corollary 2.1, and Corollary 2.2
from `arXiv:2302.11099`, under standard Lean axioms on canonical `SimpleGraph`, `IsTree`,
`starGraph`, `pathGraph`, `IsRegular`, `leafFinset`, and `branchVertexFinset` carriers.

## Main declarations

- **Concrete graph evaluations**: `harmonicArithmeticIndex_starGraph`
  (`HA(S_n) = 4(1 - 1/n)^2`), `harmonicArithmeticIndex_pathGraph`
  (`HA(P_n) = n - 11/9` for `n ≥ 3`), and sharpness benchmarks
  `harmonicArithmeticIndex_pathGraph_two` and `harmonicArithmeticIndex_pathGraph_of_le_one`.
- **Equality in `HA(G) ≤ |E(G)|`**: `harmonicArithmeticIndex_eq_card_edgeFinset_iff`,
  `harmonicArithmeticIndex_eq_card_edgeFinset_iff_isComponentRegular`, and
  `harmonicArithmeticIndex_eq_card_edgeFinset_iff_isRegular_of_connected`.
- **Connected graph extremals (repaired Corollary 2.1)**:
  `four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_connected`,
  `harmonicArithmeticIndex_eq_min_iff_of_connected`, `harmonicArithmeticIndex_le_top`,
  `harmonicArithmeticIndex_eq_top_iff`, `connected_harmonicArithmeticIndex_bounds_and_extremals`,
  `connected_isMin_harmonicArithmeticIndex_iff`, and
  `connected_isMax_harmonicArithmeticIndex_iff`.
- **Extremal trees of order `n ≥ 4` (Theorem 2.1)**:
  `four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_isTree`,
  `harmonicArithmeticIndex_eq_star_iff_of_isTree`,
  `harmonicArithmeticIndex_eq_min_iff_iso_starGraph_of_isTree`,
  `harmonicArithmeticIndex_le_card_sub_eleven_ninths_of_isTree`,
  `harmonicArithmeticIndex_eq_path_iff_of_isTree`,
  `tree_harmonicArithmeticIndex_bounds_and_extremals`,
  `tree_isMin_harmonicArithmeticIndex_iff`, and `tree_isMax_harmonicArithmeticIndex_iff`.
- **Extremal molecular trees of order `n ≥ 4` (Corollary 2.2)**:
  `molecularTree_harmonicArithmeticIndex_le`, `molecularTree_harmonicArithmeticIndex_eq_max_iff`,
  `molecularTree_isMax_harmonicArithmeticIndex_iff`, and
  `molecularTree_harmonicArithmeticIndex_eq_min_iff_of_le_five`.

## Source correspondence

Corresponds to `CM-Template.tex` (`arXiv:2302.11099`), Section 2:
- Section 2, Theorem 2.1 (, lines 280--322):
  `tree_harmonicArithmeticIndex_bounds_and_extremals`, `tree_isMin_harmonicArithmeticIndex_iff`,
  `tree_isMax_harmonicArithmeticIndex_iff`, and their component bounds/characterizations.
- Section 2, Corollary 2.1 (, lines 326--328):
  `connected_harmonicArithmeticIndex_bounds_and_extremals`,
  `connected_isMin_harmonicArithmeticIndex_iff`, and
  `connected_isMax_harmonicArithmeticIndex_iff` (minimization by `starGraph` and repaired
  maximization by `⊤` / `K_n`) together with
  `harmonicArithmeticIndex_eq_card_edgeFinset_iff_isRegular_of_connected`.
- Section 2, Corollary 2.2 (, lines 333--335):
  `molecularTree_harmonicArithmeticIndex_le`, `molecularTree_harmonicArithmeticIndex_eq_max_iff`,
  and `molecularTree_isMax_harmonicArithmeticIndex_iff`.

## Formalization Notes

Corollary 2.1 in the paper claims that among all connected graphs of
order `n ≥ 4`, all regular graphs attain the maximum HA index. In fact, every `d`-regular graph
(`d ≥ 1`) satisfies `HA(G) = |E(G)|` (characterized here by
`harmonicArithmeticIndex_eq_card_edgeFinset_iff_isRegular_of_connected`), so non-complete regular
connected graphs such as `cycleGraph n` (`n ≥ 4`) have `HA(C_n) = n < n(n - 1)/2 = HA(K_n)`.
The sharp maximum among all connected graphs of order `n` is uniquely attained by the complete
graph `K_n = ⊤` (`harmonicArithmeticIndex_le_top`, `harmonicArithmeticIndex_eq_top_iff`,
`connected_isMax_harmonicArithmeticIndex_iff`).
-/

public section

namespace Papers.arxiv_2302_11099

open SimpleGraph
open scoped Finset

/-! ### 1. Concrete Evaluations on `starGraph` and `pathGraph` -/

section ConcreteEvaluations

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma card_sub_one_mul_phi_card_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * phi ((n - 1 : ℕ) : ℝ) = 4 * (1 - 1 / (n : ℝ)) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, phi_def]
  field_simp [hn0]
  ring

/-- The harmonic-arithmetic index of a star graph `starGraph r` on `n` vertices equals
`4 * (1 - 1 / n) ^ 2`. -/
theorem harmonicArithmeticIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    harmonicArithmeticIndex (starGraph r) = 4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 := by
  by_cases hcard : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hcard1 : Fintype.card V = 1 := le_antisymm hcard (Fintype.card_pos_iff.mpr ⟨r⟩)
    rw [harmonicArithmeticIndex_def, edgeDegreeSum_eq_zero_of_subsingleton, hcard1]
    norm_num
  · have hn2 : 2 ≤ Fintype.card V := by omega
    have hcongr :
        harmonicArithmeticIndex (starGraph r) =
          (#(starGraph r).edgeFinset : ℝ) * phi ((Fintype.card V - 1 : ℕ) : ℝ) := by
      rw [harmonicArithmeticIndex_def, ← (starGraph r).edgeDegreeSum_const
        (phi ((Fintype.card V - 1 : ℕ) : ℝ))]
      refine (starGraph r).edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
      rcases (starGraph_adj.mp huv).2 with rfl | rfl
      · have hne : v ≠ u := (starGraph_adj.mp huv).1.symm
        rw [degree_starGraph_center, degree_starGraph_of_ne_center hne, Nat.cast_one,
          harmonicArithmeticWeight_eq_phi_div one_ne_zero, div_one]
      · have hne : u ≠ v := (starGraph_adj.mp huv).1
        rw [degree_starGraph_center, degree_starGraph_of_ne_center hne, Nat.cast_one,
          harmonicArithmeticWeight_comm, harmonicArithmeticWeight_eq_phi_div one_ne_zero, div_one]
    have hedge : #(starGraph r).edgeFinset = Fintype.card V - 1 := by
      have ht := (isTree_starGraph r).card_edgeFinset
      omega
    rw [hcongr, hedge, card_sub_one_mul_phi_card_sub_one hn2]

private lemma sum_fin_add_two {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (k + 2) → α) :
    ∑ i : Fin (k + 2), f i =
      f ⟨0, by omega⟩ + (∑ j : Fin k, f ⟨j.1 + 1, by omega⟩) + f ⟨k + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

/-- For `n ≥ 3`, the harmonic-arithmetic index of `pathGraph n` equals `n - 11 / 9`. -/
theorem harmonicArithmeticIndex_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    harmonicArithmeticIndex (pathGraph n) = (n : ℝ) - 11 / 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hk2 : 2 ≤ k + 3 := by omega
  rw [harmonicArithmeticIndex_def, edgeDegreeSum_def, edgeWeightSum_def, edgeFinset_pathGraph,
    Finset.sum_map]
  have hsimp : ∑ i : Fin (k + 3 - 1),
      Sym2.lift ⟨fun u v ↦
          harmonicArithmeticWeight ((pathGraph (k + 3)).degree u) ((pathGraph (k + 3)).degree v),
        fun _ _ ↦ harmonicArithmeticWeight_comm _ _⟩ (pathGraphEdgeEmb (k + 3) i) =
      ∑ i : Fin (k + 2),
        harmonicArithmeticWeight ((pathGraph (k + 3)).degree ⟨i.1, by omega⟩)
          ((pathGraph (k + 3)).degree ⟨i.1 + 1, by omega⟩) := rfl
  rw [hsimp, sum_fin_add_two, degree_pathGraph_zero hk2,
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨1, by omega⟩)
      (show 0 < 1 by omega) (show 1 + 1 < k + 3 by omega),
    degree_pathGraph_of_interior (l := k + 3) (i := ⟨k + 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega),
    show (⟨k + 1 + 1, by omega⟩ : Fin (k + 3)) = ⟨k + 3 - 1, by omega⟩ from rfl,
    degree_pathGraph_last hk2,
    Finset.sum_congr rfl fun j _ ↦ by
      rw [degree_pathGraph_of_interior (i := ⟨j.1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        degree_pathGraph_of_interior (i := ⟨j.1 + 1 + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        harmonicArithmeticWeight_self (by norm_num)],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hw12 : harmonicArithmeticWeight 1 2 = 8 / 9 := by
    rw [harmonicArithmeticWeight_def]; norm_num
  have hw21 : harmonicArithmeticWeight 2 1 = 8 / 9 := by
    rw [harmonicArithmeticWeight_comm, hw12]
  norm_num [hw12, hw21]
  ring

/-- For `n ≤ 1`, `harmonicArithmeticIndex (pathGraph n) = 0`. -/
theorem harmonicArithmeticIndex_pathGraph_of_le_one {n : ℕ} (hn : n ≤ 1) :
    harmonicArithmeticIndex (pathGraph n) = 0 := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  rw [harmonicArithmeticIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

private def pathGraphTwoIsoTop : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by simp [pathGraph_two_eq_top]

/-- Sharpness benchmark at `n = 2`: `HA(P_2) = 1 ≠ 2 - 11 / 9`. -/
theorem harmonicArithmeticIndex_pathGraph_two :
    harmonicArithmeticIndex (pathGraph 2) = 1 := by
  rw [Iso.harmonicArithmeticIndex_eq pathGraphTwoIsoTop, harmonicArithmeticIndex_top]
  norm_num

end ConcreteEvaluations

/-! ### 2. Equality Characterization of `HA(G) ≤ |E(G)|` -/

section EqualityEdgeCount

/-- Equality `HA(G) = |E(G)|` holds iff adjacent vertices always have equal degree. -/
theorem harmonicArithmeticIndex_eq_card_edgeFinset_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicArithmeticIndex G = (#G.edgeFinset : ℝ) ↔
      ∀ u v : V, G.Adj u v → G.degree u = G.degree v := by
  rw [harmonicArithmeticIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    show (#G.edgeFinset : ℝ) = ∑ _ ∈ G.edgeFinset, (1 : ℝ) by simp]
  rw [Finset.sum_eq_sum_iff_of_le fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact harmonicArithmeticWeight_le_one _ _]
  constructor
  · intro h u v huv
    have he := h s(u, v) (G.mem_edgeFinset.mpr huv)
    have hdu : 1 ≤ G.degree u := one_le_degree_of_adj huv
    have hpos : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu
      have : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast (harmonicArithmeticWeight_eq_one_iff hpos).mp he
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hdu : 1 ≤ G.degree u := one_le_degree_of_adj huv
      have hne : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (by omega : G.degree u ≠ 0)
      change harmonicArithmeticWeight (G.degree u) (G.degree v) = 1
      rw [← h u v huv, harmonicArithmeticWeight_self hne]

/-- Equality `HA(G) = |E(G)|` holds iff every connected component of `G` is regular. -/
theorem harmonicArithmeticIndex_eq_card_edgeFinset_iff_isComponentRegular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicArithmeticIndex G = (#G.edgeFinset : ℝ) ↔ G.IsComponentRegular := by
  rw [harmonicArithmeticIndex_eq_card_edgeFinset_iff, isComponentRegular_iff_adj_degree_eq]

/-- For a connected finite simple graph `G`, `HA(G) = |E(G)|` holds iff `G` is regular. -/
theorem harmonicArithmeticIndex_eq_card_edgeFinset_iff_isRegular_of_connected {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    harmonicArithmeticIndex G = (#G.edgeFinset : ℝ) ↔ G.IsRegular := by
  rw [harmonicArithmeticIndex_eq_card_edgeFinset_iff_isComponentRegular]
  constructor
  · intro hcomp
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨G.degree v₀, fun v ↦ ?_⟩
    exact (G.isComponentRegular_iff_reachable_degree_eq.mp hcomp) (hconn.preconnected v v₀)
  · exact IsRegular.isComponentRegular

end EqualityEdgeCount

/-! ### 3. Connected Graph Extremals (Repaired Corollary 2.1 / `lem-0.5ju-ds`) -/

section ConnectedExtremals

/-- A finite simple graph on a nonempty vertex type `V` equals `starGraph r` for some `r : V` iff
it is isomorphic to `starGraph 0` on `Fin (Fintype.card V)`. -/
theorem exists_eq_starGraph_iff_nonempty_iso {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hpos : 0 < Fintype.card V) :
    (∃ r : V, G = starGraph r) ↔
      Nonempty (G ≃g starGraph (⟨0, hpos⟩ : Fin (Fintype.card V))) := by
  constructor
  · rintro ⟨r, rfl⟩
    let e₀ := Fintype.equivFin V
    let e : V ≃ Fin (Fintype.card V) := e₀.trans (Equiv.swap (e₀ r) ⟨0, hpos⟩)
    have her : e r = ⟨0, hpos⟩ := by simp [e]
    refine ⟨{
      toEquiv := e
      map_rel_iff' := fun {x y} ↦ ?_
    }⟩
    simp only [starGraph_adj, ne_eq, e.apply_eq_iff_eq, ← her]
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, hpos⟩, ?_⟩
    ext x y
    rw [← e.map_rel_iff]
    simp only [starGraph_adj, ne_eq, e.apply_eq_iff_eq]
    constructor
    · rintro ⟨hne, hx | hy⟩
      · exact ⟨hne, Or.inl (e.injective (by simpa using hx))⟩
      · exact ⟨hne, Or.inr (e.injective (by simpa using hy))⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact ⟨hne, Or.inl (e.apply_symm_apply _)⟩
      · exact ⟨hne, Or.inr (e.apply_symm_apply _)⟩

private lemma edge_weight_ge_phi_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {u v : V} (huv : G.Adj u v) :
    phi ((Fintype.card V - 1 : ℕ) : ℝ) ≤
      harmonicArithmeticWeight (G.degree u) (G.degree v) := by
  have hu1 : (1 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast one_le_degree_of_adj huv
  have hv1 : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast one_le_degree_of_adj huv.symm
  have hu_le : (G.degree u : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    have := G.degree_lt_card_verts u
    exact_mod_cast (by omega : G.degree u ≤ Fintype.card V - 1)
  have hv_le : (G.degree v : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    have := G.degree_lt_card_verts v
    exact_mod_cast (by omega : G.degree v ≤ Fintype.card V - 1)
  rcases le_total (G.degree u) (G.degree v) with huv_deg | hvu_deg
  · have hle : (G.degree v : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (G.degree u : ℝ) := by
      have hC0 : (0 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact harmonicArithmeticWeight_ge_phi_of_le (by linarith) (by exact_mod_cast huv_deg) hle
  · rw [harmonicArithmeticWeight_comm]
    have hle : (G.degree u : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (G.degree v : ℝ) := by
      have hC0 : (0 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact harmonicArithmeticWeight_ge_phi_of_le (by linarith) (by exact_mod_cast hvu_deg) hle

private lemma card_sub_one_le_card_edgeFinset_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V - 1 ≤ #G.edgeFinset := by
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hcard
  omega

/-- Lower bound for connected graphs: `4 * (1 - 1 / n) ^ 2 ≤ HA(G)`. -/
theorem four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ≤ harmonicArithmeticIndex G := by
  by_cases hcard : Fintype.card V ≤ 1
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    have hcard1 : Fintype.card V = 1 := by omega
    rw [hcard1]
    norm_num [harmonicArithmeticIndex_nonneg]
  · have hn2 : 2 ≤ Fintype.card V := by omega
    have hphi_nonneg : 0 ≤ phi ((Fintype.card V - 1 : ℕ) : ℝ) :=
      (phi_pos (by exact_mod_cast (by omega : 0 < Fintype.card V - 1))).le
    have hstep1 :
        ((Fintype.card V - 1 : ℕ) : ℝ) * phi ((Fintype.card V - 1 : ℕ) : ℝ) ≤
          (#G.edgeFinset : ℝ) * phi ((Fintype.card V - 1 : ℕ) : ℝ) := by
      have hle : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (#G.edgeFinset : ℝ) := by
        exact_mod_cast card_sub_one_le_card_edgeFinset_of_connected hconn
      exact mul_le_mul_of_nonneg_right hle hphi_nonneg
    have hstep2 :
        (#G.edgeFinset : ℝ) * phi ((Fintype.card V - 1 : ℕ) : ℝ) ≤ harmonicArithmeticIndex G := by
      rw [harmonicArithmeticIndex_def]
      exact G.card_mul_le_edgeDegreeSum _ fun u v huv ↦ edge_weight_ge_phi_card_sub_one hn2 huv
    rw [← card_sub_one_mul_phi_card_sub_one hn2]
    exact hstep1.trans hstep2

/-- Minimization equality characterization for connected graphs: `HA(G) = 4 * (1 - 1 / n) ^ 2`
holds iff `G = starGraph r` for some center `r : V`. -/
theorem harmonicArithmeticIndex_eq_min_iff_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    harmonicArithmeticIndex G = 4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ↔
      ∃ r : V, G = starGraph r := by
  classical
  constructor
  · intro heq
    by_cases hcard : Fintype.card V ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
      obtain ⟨r⟩ := hconn.nonempty
      refine ⟨r, ?_⟩
      ext u v
      simp [Subsingleton.elim u v]
    · have hn2 : 2 ≤ Fintype.card V := by omega
      let c : ℝ := phi ((Fintype.card V - 1 : ℕ) : ℝ)
      have hc_pos : 0 < c := phi_pos (by exact_mod_cast (by omega : 0 < Fintype.card V - 1))
      have hmul_eq : ((Fintype.card V - 1 : ℕ) : ℝ) * c = harmonicArithmeticIndex G := by
        rw [heq, ← card_sub_one_mul_phi_card_sub_one hn2]
      have hle1 : ((Fintype.card V - 1 : ℕ) : ℝ) * c ≤ (#G.edgeFinset : ℝ) * c := by
        have hle : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (#G.edgeFinset : ℝ) := by
          exact_mod_cast card_sub_one_le_card_edgeFinset_of_connected hconn
        exact mul_le_mul_of_nonneg_right hle hc_pos.le
      have hle2 : (#G.edgeFinset : ℝ) * c ≤ harmonicArithmeticIndex G := by
        rw [harmonicArithmeticIndex_def]
        exact G.card_mul_le_edgeDegreeSum _ fun u v huv ↦ edge_weight_ge_phi_card_sub_one hn2 huv
      have hedge_real : (#G.edgeFinset : ℝ) * c = ((Fintype.card V - 1 : ℕ) : ℝ) * c :=
        le_antisymm (hle2.trans_eq hmul_eq.symm) hle1
      have hedge_nat : #G.edgeFinset = Fintype.card V - 1 := by
        have : (#G.edgeFinset : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) :=
          mul_right_cancel₀ hc_pos.ne' hedge_real
        exact_mod_cast this
      have hT : G.IsTree := by
        rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← edgeFinset_card, hedge_nat]
        exact ⟨hconn, by omega⟩
      have hsum_eq :
          ∑ _ ∈ G.edgeFinset, c = harmonicArithmeticIndex G := by
        rw [Finset.sum_const, nsmul_eq_mul, hedge_real, hmul_eq]
      rw [harmonicArithmeticIndex_def, edgeDegreeSum_def, edgeWeightSum_def] at hsum_eq
      have hpoint := (Finset.sum_eq_sum_iff_of_le fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v => exact edge_weight_ge_phi_card_sub_one hn2 (G.mem_edgeFinset.mp he)).mp hsum_eq
      have hne_edge : G.edgeFinset.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty] at hedge_nat
        omega
      obtain ⟨e, he⟩ := hne_edge
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        have hw_eq : harmonicArithmeticWeight (G.degree u) (G.degree v) = c :=
          (hpoint s(u, v) he).symm
        have h_univ : ∃ r : V, G.IsUniversal r := by
          have hu1 : (1 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast one_le_degree_of_adj huv
          have hv1 : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast one_le_degree_of_adj huv.symm
          have hu_le : G.degree u ≤ Fintype.card V - 1 := by
            have := G.degree_lt_card_verts u; omega
          have hv_le : G.degree v ≤ Fintype.card V - 1 := by
            have := G.degree_lt_card_verts v; omega
          rcases le_total (G.degree u) (G.degree v) with huv_deg | hvu_deg
          · have hC : (G.degree v : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (G.degree u : ℝ) := by
              have hC0 : (0 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              have hv_r : (G.degree v : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
                exact_mod_cast hv_le
              nlinarith
            have hmul := (harmonicArithmeticWeight_eq_phi_iff (by linarith)
              (by exact_mod_cast huv_deg) hC).mp hw_eq
            have hdegv : G.degree v = Fintype.card V - 1 := by
              have hnat : G.degree v = (Fintype.card V - 1) * G.degree u := by exact_mod_cast hmul
              have : 1 ≤ G.degree u := one_le_degree_of_adj huv
              nlinarith
            exact ⟨v, (G.degree_eq_card_sub_one v).mp hdegv⟩
          · rw [harmonicArithmeticWeight_comm] at hw_eq
            have hC : (G.degree u : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (G.degree v : ℝ) := by
              have hC0 : (0 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              have hu_r : (G.degree u : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
                exact_mod_cast hu_le
              nlinarith
            have hmul := (harmonicArithmeticWeight_eq_phi_iff (by linarith)
              (by exact_mod_cast hvu_deg) hC).mp hw_eq
            have hdegu : G.degree u = Fintype.card V - 1 := by
              have hnat : G.degree u = (Fintype.card V - 1) * G.degree v := by exact_mod_cast hmul
              have : 1 ≤ G.degree v := one_le_degree_of_adj huv.symm
              nlinarith
            exact ⟨u, (G.degree_eq_card_sub_one u).mp hdegu⟩
        obtain ⟨r, hr⟩ := h_univ
        exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three hr hT.isAcyclic.cliqueFree_three⟩
  · rintro ⟨r, rfl⟩
    convert harmonicArithmeticIndex_starGraph r

/-- Upper bound `HA(G) ≤ HA(⊤)` for every finite simple graph `G`. -/
theorem harmonicArithmeticIndex_le_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicArithmeticIndex G ≤ harmonicArithmeticIndex (⊤ : SimpleGraph V) := by
  calc harmonicArithmeticIndex G
      ≤ (#G.edgeFinset : ℝ) := harmonicArithmeticIndex_le_card_edgeFinset G
    _ ≤ ((Fintype.card V).choose 2 : ℝ) := by
        exact_mod_cast G.card_edgeFinset_le_card_choose_two
    _ = harmonicArithmeticIndex (⊤ : SimpleGraph V) := (harmonicArithmeticIndex_top).symm

/-- Equality characterization `HA(G) = HA(⊤) ↔ G = ⊤` for finite simple graphs. -/
theorem harmonicArithmeticIndex_eq_top_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicArithmeticIndex G = harmonicArithmeticIndex (⊤ : SimpleGraph V) ↔ G = ⊤ := by
  constructor
  · intro heq
    have h1 : harmonicArithmeticIndex G ≤ (#G.edgeFinset : ℝ) :=
      harmonicArithmeticIndex_le_card_edgeFinset G
    have h2 : (#G.edgeFinset : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
      exact_mod_cast G.card_edgeFinset_le_card_choose_two
    have hedge_card : #G.edgeFinset = #(⊤ : SimpleGraph V).edgeFinset := by
      have : (#G.edgeFinset : ℝ) = ((Fintype.card V).choose 2 : ℝ) := by
        linarith [harmonicArithmeticIndex_top (V := V)]
      rw [card_edgeFinset_top_eq_card_choose_two]
      exact_mod_cast this
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
    have hedge_eq : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub hedge_card.ge
    ext u v
    simpa [SimpleGraph.mem_edgeFinset] using congrArg (s(u, v) ∈ ·) hedge_eq
  · rintro rfl
    convert rfl

/-- Among all connected graphs on a finite vertex type `V`, `starGraph` uniquely minimizes the
harmonic-arithmetic index with value `4 * (1 - 1 / n) ^ 2`, and the complete graph `⊤` uniquely
maximizes the harmonic-arithmetic index with value `n.choose 2`. -/
theorem connected_harmonicArithmeticIndex_bounds_and_extremals {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ≤ harmonicArithmeticIndex G ∧
      (harmonicArithmeticIndex G = 4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ↔
        ∃ r : V, G = starGraph r)) ∧
    (harmonicArithmeticIndex G ≤ harmonicArithmeticIndex (⊤ : SimpleGraph V) ∧
      (harmonicArithmeticIndex G = harmonicArithmeticIndex (⊤ : SimpleGraph V) ↔ G = ⊤)) :=
  ⟨⟨four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_connected hconn,
      harmonicArithmeticIndex_eq_min_iff_of_connected hconn⟩,
    ⟨harmonicArithmeticIndex_le_top G, harmonicArithmeticIndex_eq_top_iff G⟩⟩

/-- Among all connected graphs on `V`, `G` attains the minimum harmonic-arithmetic index if and
only if `G = starGraph r` for some center `r : V`. -/
theorem connected_isMin_harmonicArithmeticIndex_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
    ∃ r : V, G = starGraph r := by
  classical
  constructor
  · intro hle
    obtain ⟨r⟩ := hconn.nonempty
    have h1 := hle (starGraph r) (isTree_starGraph r).connected
    rw [harmonicArithmeticIndex_starGraph r] at h1
    have h2 := four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_connected hconn
    exact (harmonicArithmeticIndex_eq_min_iff_of_connected hconn).mp (by linarith)
  · intro hstar H _ hconnH
    rw [(harmonicArithmeticIndex_eq_min_iff_of_connected hconn).mpr hstar]
    exact four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_connected hconnH

/-- Among all connected graphs on `V`, `G` attains the maximum harmonic-arithmetic index if and
only if `G = ⊤`. -/
theorem connected_isMax_harmonicArithmeticIndex_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → harmonicArithmeticIndex H ≤ harmonicArithmeticIndex G) ↔
    G = ⊤ := by
  classical
  have : Nonempty V := hconn.nonempty
  constructor
  · intro hge
    have h1 := hge (⊤ : SimpleGraph V) connected_top
    have h2 := harmonicArithmeticIndex_le_top G
    exact (harmonicArithmeticIndex_eq_top_iff G).mp (by linarith)
  · rintro rfl H _ _
    exact (harmonicArithmeticIndex_le_top H).trans_eq
      (@Iso.harmonicArithmeticIndex_eq V V _ _ (⊤ : SimpleGraph V) (⊤ : SimpleGraph V)
        (Top.adjDecidable V) _ SimpleGraph.Iso.refl)

end ConnectedExtremals

/-! ### 4. Extremal Trees of Order `n ≥ 4` (Theorem 2.1 / `lem-0.5`) -/

section TreeExtremals

/-- Lower bound for any tree: `4 * (1 - 1 / n) ^ 2 ≤ HA(T)`. -/
theorem four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ≤ harmonicArithmeticIndex G :=
  four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_connected hT.connected

/-- Minimization equality characterization for trees: `HA(T) = 4 * (1 - 1 / n) ^ 2` iff
`T = starGraph r` for some `r : V`. -/
theorem harmonicArithmeticIndex_eq_star_iff_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    harmonicArithmeticIndex G = 4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ↔
      ∃ r : V, G = starGraph r :=
  harmonicArithmeticIndex_eq_min_iff_of_connected hT.connected

/-- Isomorphism form of tree minimization equality characterization:
`HA(T) = 4 * (1 - 1 / n) ^ 2` iff `T ≃g starGraph 0`. -/
theorem harmonicArithmeticIndex_eq_min_iff_iso_starGraph_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    harmonicArithmeticIndex G = 4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ↔
      Nonempty (G ≃g starGraph (⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩ :
        Fin (Fintype.card V))) :=
  (harmonicArithmeticIndex_eq_star_iff_of_isTree hT).trans
    (exists_eq_starGraph_iff_nonempty_iso G (Fintype.card_pos_iff.mpr hT.connected.nonempty))

private def isPendentEdge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩

private lemma isPendentEdge_mk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : isPendentEdge G s(u, v) ↔ G.degree u = 1 ∨ G.degree v = 1 :=
  Iff.rfl

private lemma harmonicArithmeticIndex_le_card_sub_one_sub_ninth_card_leafFinset {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hT : G.IsTree) :
    harmonicArithmeticIndex G ≤
      (Fintype.card V : ℝ) - 1 - (1 / 9 : ℝ) * (G.leafFinset.card : ℝ) := by
  classical
  let E' : Finset (Sym2 V) := G.edgeFinset.filter (isPendentEdge G)
  let E'' : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ ¬ isPendentEdge G e)
  have hcard3 : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have hcard_bij : G.leafFinset.card = E'.card := by
    let nbr : ∀ v ∈ G.leafFinset, V := fun v hv ↦ (isLeaf_iff.mp (mem_leafFinset.mp hv)).choose
    have hnbr_adj : ∀ (v : V) (hv : v ∈ G.leafFinset), G.Adj v (nbr v hv) := fun v hv ↦
      (isLeaf_iff.mp (mem_leafFinset.mp hv)).choose_spec.1
    have hnbr_uniq : ∀ (v : V) (hv : v ∈ G.leafFinset) {w : V}, G.Adj v w → w = nbr v hv :=
      fun v hv w hw ↦ (isLeaf_iff.mp (mem_leafFinset.mp hv)).choose_spec.2 w hw
    refine Finset.card_bij (fun v hv ↦ s(v, nbr v hv)) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hnbr_adj v hv), ?_⟩
      rw [isPendentEdge_mk]
      exact Or.inl (isLeaf_iff_degree_eq_one.mp (mem_leafFinset.mp hv))
    · intro u hu v hv heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact False.elim (hT.connected.not_adj_of_isLeaf_of_isLeaf hcard3
          (mem_leafFinset.mp hv) (mem_leafFinset.mp hu) (hnbr_adj v hv))
    · intro e he
      obtain ⟨he_edge, he_pend⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he_edge
        rw [isPendentEdge_mk] at he_pend
        rcases he_pend with hu1 | hv1
        · have hu : u ∈ G.leafFinset := mem_leafFinset.mpr (isLeaf_iff_degree_eq_one.mpr hu1)
          exact ⟨u, hu, by rw [hnbr_uniq u hu huv]⟩
        · have hv : v ∈ G.leafFinset := mem_leafFinset.mpr (isLeaf_iff_degree_eq_one.mpr hv1)
          exact ⟨v, hv, by rw [hnbr_uniq v hv huv.symm, Sym2.eq_swap]⟩
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ harmonicArithmeticWeight (G.degree u) (G.degree v),
      fun _ _ ↦ harmonicArithmeticWeight_comm _ _⟩
  have hpendent_bound : ∀ e ∈ E', f e ≤ 8 / 9 := by
    intro e he
    obtain ⟨he_edge, he_pend⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he_edge
      rw [isPendentEdge_mk] at he_pend
      have hnot_both : ¬ (G.degree u = 1 ∧ G.degree v = 1) := by
        rintro ⟨hu1, hv1⟩
        exact hT.connected.not_adj_of_isLeaf_of_isLeaf hcard3
          (isLeaf_iff_degree_eq_one.mpr hu1) (isLeaf_iff_degree_eq_one.mpr hv1) huv
      rcases he_pend with hu1 | hv1
      · have hv2 : 2 ≤ G.degree v := by
          have := one_le_degree_of_adj huv.symm
          omega
        change harmonicArithmeticWeight (G.degree u) (G.degree v) ≤ 8 / 9
        rw [hu1, Nat.cast_one]
        exact harmonicArithmeticWeight_le_eight_ninths_of_one hv2
      · have hu2 : 2 ≤ G.degree u := by
          have := one_le_degree_of_adj huv
          omega
        change harmonicArithmeticWeight (G.degree u) (G.degree v) ≤ 8 / 9
        rw [harmonicArithmeticWeight_comm, hv1, Nat.cast_one]
        exact harmonicArithmeticWeight_le_eight_ninths_of_one hu2
  have hsum_split : harmonicArithmeticIndex G = (∑ e ∈ E', f e) + (∑ e ∈ E'', f e) := by
    rw [harmonicArithmeticIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
      ← Finset.sum_filter_add_sum_filter_not G.edgeFinset (isPendentEdge G) f]
  have hsum1 : ∑ e ∈ E', f e ≤ (E'.card : ℝ) * (8 / 9 : ℝ) := by
    calc ∑ e ∈ E', f e ≤ ∑ _ ∈ E', (8 / 9 : ℝ) := Finset.sum_le_sum hpendent_bound
      _ = (E'.card : ℝ) * (8 / 9 : ℝ) := by simp [nsmul_eq_mul]
  have hsum2 : ∑ e ∈ E'', f e ≤ (E''.card : ℝ) := by
    calc ∑ e ∈ E'', f e ≤ ∑ _ ∈ E'', (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ u v => exact harmonicArithmeticWeight_le_one _ _
      _ = (E''.card : ℝ) := by simp
  have hedge_sum : E'.card + E''.card = Fintype.card V - 1 := by
    rw [Finset.card_filter_add_card_filter_not]
    have ht := hT.card_edgeFinset
    omega
  have hedge_real : (E'.card : ℝ) + (E''.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hnat : ((E'.card + E''.card : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast hedge_sum
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at hnat
    exact hnat
  linarith [show (E'.card : ℝ) = (G.leafFinset.card : ℝ) by exact_mod_cast hcard_bij.symm]

/-- Upper bound for any tree of order `n ≥ 3`: `HA(T) ≤ n - 11 / 9`. -/
theorem harmonicArithmeticIndex_le_card_sub_eleven_ninths_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hT : G.IsTree) :
    harmonicArithmeticIndex G ≤ (Fintype.card V : ℝ) - 11 / 9 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hL : 2 ≤ G.leafFinset.card := by
    have := hT.card_branchVertexFinset_add_two_le_card_leafFinset
    omega
  have hL_real : (2 : ℝ) ≤ (G.leafFinset.card : ℝ) := by exact_mod_cast hL
  have hmain := harmonicArithmeticIndex_le_card_sub_one_sub_ninth_card_leafFinset hn hT
  linarith

/-- Maximization equality characterization for trees of order `n ≥ 3`:
`HA(T) = n - 11 / 9` holds iff `T` is isomorphic to `pathGraph n`. -/
theorem harmonicArithmeticIndex_eq_path_iff_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hT : G.IsTree) :
    harmonicArithmeticIndex G = (Fintype.card V : ℝ) - 11 / 9 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  constructor
  · intro heq
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hL2 : 2 ≤ G.leafFinset.card := by
      have := hT.card_branchVertexFinset_add_two_le_card_leafFinset
      omega
    have hmain := harmonicArithmeticIndex_le_card_sub_one_sub_ninth_card_leafFinset hn hT
    have hL_le : G.leafFinset.card ≤ 2 := by
      have : (G.leafFinset.card : ℝ) ≤ 2 := by linarith
      exact_mod_cast this
    have hL_eq : G.leafFinset.card = 2 := le_antisymm hL_le hL2
    have hsum := hT.sum_degree_sub_two_eq_card_leafFinset
    rw [hL_eq] at hsum
    have hsum0 : ∑ v ∈ G.branchVertexFinset, (G.degree v - 2) = 0 := by omega
    have hdeg_le_two : ∀ v : V, G.degree v ≤ 2 := by
      intro v
      by_contra hgt
      push Not at hgt
      have hv_mem : v ∈ G.branchVertexFinset :=
        mem_branchVertexFinset.mpr (isBranchVertex_iff_three_le_degree.mpr (by omega))
      have hterm : G.degree v - 2 = 0 := (Finset.sum_eq_zero_iff.mp hsum0) v hv_mem
      omega
    exact hT.nonempty_iso_pathGraph_of_degree_le_two hdeg_le_two
  · rintro ⟨e⟩
    rw [Iso.harmonicArithmeticIndex_eq e, harmonicArithmeticIndex_pathGraph hn]

/-- For any tree `G` on `n ≥ 4` vertices, `4 * (1 - 1 / n) ^ 2 ≤ HA(G) ≤ n - 11 / 9`, with lower
equality iff `G ≃g starGraph 0` and upper equality iff `G ≃g pathGraph n`. -/
theorem tree_harmonicArithmeticIndex_bounds_and_extremals {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V) (hT : G.IsTree) :
    (4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ≤ harmonicArithmeticIndex G ∧
      (harmonicArithmeticIndex G = 4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ↔
        Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))))) ∧
    (harmonicArithmeticIndex G ≤ (Fintype.card V : ℝ) - 11 / 9 ∧
      (harmonicArithmeticIndex G = (Fintype.card V : ℝ) - 11 / 9 ↔
        Nonempty (G ≃g pathGraph (Fintype.card V)))) :=
  ⟨⟨four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_isTree hT,
      harmonicArithmeticIndex_eq_min_iff_iso_starGraph_of_isTree hT⟩,
    ⟨harmonicArithmeticIndex_le_card_sub_eleven_ninths_of_isTree (by omega) hT,
      harmonicArithmeticIndex_eq_path_iff_of_isTree (by omega) hT⟩⟩

private def pullbackGraph {V W : Type*} (e : V ≃ W) (H : SimpleGraph W) : SimpleGraph V where
  Adj x y := H.Adj (e x) (e y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h⟩

private def pullbackGraphIso {V W : Type*} (e : V ≃ W) (H : SimpleGraph W) :
    pullbackGraph e H ≃g H where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-- Among all trees on `V`, `G` attains the minimum harmonic-arithmetic index if and only if
`G` is isomorphic to `starGraph 0`. -/
theorem tree_isMin_harmonicArithmeticIndex_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.IsTree → harmonicArithmeticIndex G ≤ harmonicArithmeticIndex H) ↔
    Nonempty (G ≃g starGraph (⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩ :
      Fin (Fintype.card V))) := by
  classical
  constructor
  · intro hle
    obtain ⟨r⟩ := hT.connected.nonempty
    have h1 := hle (starGraph r) (isTree_starGraph r)
    rw [harmonicArithmeticIndex_starGraph r] at h1
    have h2 := four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_isTree hT
    exact (harmonicArithmeticIndex_eq_min_iff_iso_starGraph_of_isTree hT).mp (by linarith)
  · intro hiso H _ hTH
    rw [(harmonicArithmeticIndex_eq_min_iff_iso_starGraph_of_isTree hT).mpr hiso]
    exact four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_isTree hTH

/-- Among all trees on a finite vertex type `V` of cardinality `n ≥ 3`, `G` attains the maximum
harmonic-arithmetic index if and only if `G` is isomorphic to `pathGraph n`. -/
theorem tree_isMax_harmonicArithmeticIndex_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hT : G.IsTree) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.IsTree → harmonicArithmeticIndex H ≤ harmonicArithmeticIndex G) ↔
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  let P := pullbackGraph (Fintype.equivFin V) (pathGraph (Fintype.card V))
  let isoP : P ≃g pathGraph (Fintype.card V) :=
    pullbackGraphIso (Fintype.equivFin V) (pathGraph (Fintype.card V))
  have hTP : P.IsTree := isoP.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))
  constructor
  · intro hge
    have h1 := hge P hTP
    rw [Iso.harmonicArithmeticIndex_eq isoP, harmonicArithmeticIndex_pathGraph hn] at h1
    have h2 := harmonicArithmeticIndex_le_card_sub_eleven_ninths_of_isTree hn hT
    exact (harmonicArithmeticIndex_eq_path_iff_of_isTree hn hT).mp (by linarith)
  · intro hiso H _ hTH
    rw [(harmonicArithmeticIndex_eq_path_iff_of_isTree hn hT).mpr hiso]
    exact harmonicArithmeticIndex_le_card_sub_eleven_ninths_of_isTree hn hTH

end TreeExtremals

/-! ### 5. Extremal Molecular Trees of Order `n ≥ 4` -/

section MolecularTreeMax

/-- For any molecular tree `G` on `n ≥ 4` vertices, `HA(G) ≤ n - 11 / 9`. -/
theorem molecularTree_harmonicArithmeticIndex_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V) (hM : IsMolecularTree G) :
    harmonicArithmeticIndex G ≤ (Fintype.card V : ℝ) - 11 / 9 :=
  harmonicArithmeticIndex_le_card_sub_eleven_ninths_of_isTree (by omega) hM.isTree

/-- Among molecular trees of order `n ≥ 4`, `HA(G) = n - 11 / 9` holds iff `G` is isomorphic to
`pathGraph n`. -/
theorem molecularTree_harmonicArithmeticIndex_eq_max_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V) (hM : IsMolecularTree G) :
    harmonicArithmeticIndex G = (Fintype.card V : ℝ) - 11 / 9 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) :=
  harmonicArithmeticIndex_eq_path_iff_of_isTree (by omega) hM.isTree

/-- Among all molecular trees on a finite vertex type `V` of cardinality `n ≥ 4`, `G` uniquely
attains the maximum harmonic-arithmetic index if and only if `G` is isomorphic to `pathGraph n`. -/
theorem molecularTree_isMax_harmonicArithmeticIndex_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V) (hM : IsMolecularTree G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsMolecularTree H → harmonicArithmeticIndex H ≤ harmonicArithmeticIndex G) ↔
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  let P := pullbackGraph (Fintype.equivFin V) (pathGraph (Fintype.card V))
  let isoP : P ≃g pathGraph (Fintype.card V) :=
    pullbackGraphIso (Fintype.equivFin V) (pathGraph (Fintype.card V))
  have hMP : IsMolecularTree P :=
    (Iso.isMolecularTree_iff isoP).mpr (isMolecularTree_pathGraph (by omega))
  constructor
  · intro hge
    have h1 := hge P hMP
    rw [Iso.harmonicArithmeticIndex_eq isoP, harmonicArithmeticIndex_pathGraph (by omega)] at h1
    have h2 := molecularTree_harmonicArithmeticIndex_le hn hM
    exact (molecularTree_harmonicArithmeticIndex_eq_max_iff hn hM).mp (by linarith)
  · intro hiso H _ hMH
    rw [(molecularTree_harmonicArithmeticIndex_eq_max_iff hn hM).mpr hiso]
    exact molecularTree_harmonicArithmeticIndex_le hn hMH

/-- Lower bound `4 * (1 - 1 / n) ^ 2 ≤ HA(G)` for any molecular tree `G`. -/
theorem molecularTree_harmonicArithmeticIndex_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ≤ harmonicArithmeticIndex G :=
  four_mul_one_sub_inv_sq_le_harmonicArithmeticIndex_of_isTree hM.isTree

/-- For `n ≤ 5`, `starGraph 0` is a molecular tree and uniquely attains the minimum
harmonic-arithmetic index `4 * (1 - 1 / n) ^ 2` among all molecular trees of order `n`. -/
theorem molecularTree_harmonicArithmeticIndex_eq_min_iff_of_le_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : Fintype.card V ≤ 5) (hM : IsMolecularTree G) :
    IsMolecularTree (starGraph (⟨0, Fintype.card_pos_iff.mpr hM.isTree.connected.nonempty⟩ :
        Fin (Fintype.card V))) ∧
      (harmonicArithmeticIndex G = 4 * (1 - 1 / (Fintype.card V : ℝ)) ^ 2 ↔
        Nonempty (G ≃g starGraph (⟨0, Fintype.card_pos_iff.mpr hM.isTree.connected.nonempty⟩ :
          Fin (Fintype.card V)))) :=
  ⟨(isMolecularTree_starGraph_iff _).mpr (by simpa),
    harmonicArithmeticIndex_eq_min_iff_iso_starGraph_of_isTree hM.isTree⟩

end MolecularTreeMax

end Papers.arxiv_2302_11099
