module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peisheng Yu, "On a specific problem of
   partition of graph", arXiv:2308.07349 (v1, 2023-08-14), https://arxiv.org/abs/2308.07349.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2308_07349.Defs
public import Papers.arxiv_2308_07349.Examples
public import Papers.arxiv_2308_07349.MainBound
public import Papers.arxiv_2308_07349.Refinement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Intended-Domain Witnesses (`arXiv:2308.07349`)

This module constructs genuine, non-degenerate intended-domain witnesses satisfying all
hypotheses of the main theorems (`edgeCutCount_ge_lambda_min`,
`edgeCutCount_ge_lambda_min_of_noIsolated`, `edgeCutCount_ge_sharpCaseOne`,
`edgeCutCount_ge_refined_piecewise_of_noIsolated`) simultaneously, demonstrating non-vacuity
in both Case 1 (`min(e(S), e(Sᶜ)) > c^2 / (4(1 - c)) * |V|`) and Case 2
(`min(e(S), e(Sᶜ)) ≤ c^2 / (4(1 - c)) * |V|`), with non-trivial `2`-partitions having multiple
overlapping blocks (`|𝒜| = 7`, `blockDegree 𝒜 v = 3`) using the canonical Fano plane
`SteinerTriple.fanoBlocks`.

## Main declarations

- `Papers.arxiv_2308_07349.isTwoPartition_fanoBlocks`: `SteinerTriple.fanoBlocks` is a
  non-trivial `2`-partition on `Fin 7` (`7` blocks of size `3`, `r(v) = 3`).
- `Papers.arxiv_2308_07349.fanoStarUnionGraph`: the `14`-edge graph on `Fin 7` obtained by
  placing a `P_3` star (center at the cyclic base vertex of each Fano block) on every block of
  `SteinerTriple.fanoBlocks`, so every induced block `G[A]` is a star (`1/2`-small) and has no
  isolated vertices.
- `Papers.arxiv_2308_07349.fano_complete_intended_witness`: `(⊤ : SimpleGraph (Fin 7))` with
  `SteinerTriple.fanoBlocks` and `c = 2/3` satisfies `IsTwoPartition`, `NoIsolatedSubgraphs`,
  `c`-smallness on every block (`K_3` is `2/3`-small), and realizes both Case 1 (`S = {0, 1, 2}`)
  and Case 2 (`S = {0, 1}`) of Eq. (20) alongside Eq. (1).
- `Papers.arxiv_2308_07349.fano_starUnion_intended_witness`: `fanoStarUnionGraph` with
  `SteinerTriple.fanoBlocks` and `c = 1/2` (strictly non-complete graph where every induced block
  is a `P_3` star graph) satisfies all hypotheses jointly and realizes non-trivial bounds in
  Eq. (1) and Eq. (20).
-/

public section

namespace Papers.arxiv_2308_07349

open Finset SimpleGraph

/-! ### Fano Plane `2`-Partition on `Fin 7` -/

/-- The canonical Fano plane `SteinerTriple.fanoBlocks` on `Fin 7` (`STS(7)`) is a non-trivial
`2`-partition with `7` blocks of size `3` (`r(v) = 3`). -/
lemma isTwoPartition_fanoBlocks : IsTwoPartition SteinerTriple.fanoBlocks :=
  isTwoPartition_of_isSteinerTriple

/-! ### Witness 1: `K_7` Partitioned by the Fano Plane (`c = 2/3`) -/

private lemma top_fin7_induce_isCSmall_two_thirds {A : Finset (Fin 7)} (hA : #A = 3) :
    IsCSmall ((⊤ : SimpleGraph (Fin 7)).induce (A : Set (Fin 7))) (2 / 3) := by
  classical
  have hcardA : Fintype.card A = 3 := by simp [Fintype.card_coe, hA]
  have hmulti := isCSmall_completeMultipartiteGraph (fun _ : A => Unit) (by omega)
  have he : ((⊤ : SimpleGraph (Fin 7)).induce (A : Set (Fin 7))) ≃g
      completeMultipartiteGraph (fun _ : A => Unit) :=
    { toFun := fun v => ⟨v, ()⟩
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ()⟩ => rfl
      map_rel_iff' := by intro a b; simp [completeMultipartiteGraph, comap_adj] }
  rw [isCSmall_congr he]
  convert hmulti using 1
  rw [hcardA]
  norm_num

/-- **Intended-domain witness 1 (`K_7` with Fano plane, `c = 2/3`)**:
satisfies all hypotheses (`0 < 2/3 < 1`, `IsTwoPartition SteinerTriple.fanoBlocks`,
`NoIsolatedSubgraphs`, `blockDegree ≤ degree`, and every induced block `2/3`-small), and
explicitly demonstrates:
- **Case 1** (`S = {0, 1, 2}`): `e(S) = 3`, `e(Sᶜ) = 6`, threshold `c^2 / (4(1-c)) * 7 = 7/3 < 3`,
  cut `e(S, Sᶜ) = 12 ≥ 2 * (1/3) / (5/3) * 3 + (2/3)/4 * 7 = 71/30` (and sharp `f(1/2) = 13/5`);
- **Case 2** (`S = {0, 1}`): `e(S) = 1`, `e(Sᶜ) = 10`, `1 ≤ 7/3`,
  cut `e(S, Sᶜ) = 10 ≥ (2 * (1/3) / (2/3)) * 1 = 1`;
- **Main theorem Eq. (1)**: `e(S, Sᶜ) ≥ λ(2/3) * min(e(S), e(Sᶜ))` on both cuts. -/
theorem fano_complete_intended_witness :
    IsTwoPartition SteinerTriple.fanoBlocks ∧
      IsTwoPartition.NoIsolatedSubgraphs (⊤ : SimpleGraph (Fin 7)) SteinerTriple.fanoBlocks ∧
      (∀ v : Fin 7,
        blockDegree SteinerTriple.fanoBlocks v ≤ (⊤ : SimpleGraph (Fin 7)).degree v) ∧
      (∀ A ∈ SteinerTriple.fanoBlocks,
        IsCSmall ((⊤ : SimpleGraph (Fin 7)).induce (A : Set (Fin 7))) (2 / 3)) ∧
      let G : SimpleGraph (Fin 7) := ⊤
      let S₁ : Finset (Fin 7) := {0, 1, 2}
      let S₂ : Finset (Fin 7) := {0, 1}
      (2 / 3 : ℝ) ^ 2 / (4 * (1 - 2 / 3)) * Fintype.card (Fin 7) <
          min (TauCeti.inducedEdgeCount G S₁ : ℝ) (TauCeti.inducedEdgeCount G S₁ᶜ : ℝ) ∧
        lambdaFactor (2 / 3) *
              min (TauCeti.inducedEdgeCount G S₁ : ℝ) (TauCeti.inducedEdgeCount G S₁ᶜ : ℝ) +
            (2 / 3 : ℝ) / 4 * Fintype.card (Fin 7) ≤
          G.edgeCutCount S₁ ∧
        min (TauCeti.inducedEdgeCount G S₂ : ℝ) (TauCeti.inducedEdgeCount G S₂ᶜ : ℝ) ≤
          (2 / 3 : ℝ) ^ 2 / (4 * (1 - 2 / 3)) * Fintype.card (Fin 7) ∧
        2 * (1 - 2 / 3) / (2 / 3 : ℝ) *
            min (TauCeti.inducedEdgeCount G S₂ : ℝ) (TauCeti.inducedEdgeCount G S₂ᶜ : ℝ) ≤
          G.edgeCutCount S₂ := by
  have hpart := isTwoPartition_fanoBlocks
  have hnoiso :
      IsTwoPartition.NoIsolatedSubgraphs (⊤ : SimpleGraph (Fin 7)) SteinerTriple.fanoBlocks := by
    have hline : ∀ k v : Fin 7, v ∈ ({k, k + 1, k + 3} : Finset (Fin 7)) →
        ∃ w ∈ ({k, k + 1, k + 3} : Finset (Fin 7)), v ≠ w := by
      intro k v hv
      by_cases hvk : v = k
      · refine ⟨k + 1, by simp, fun h => ?_⟩
        have h1 : (0 : Fin 7) = 1 := by
          have hk : k + 0 = k + 1 := by simpa only [hvk, add_zero] using h
          exact add_left_cancel hk
        exact absurd h1 (by decide)
      · exact ⟨k, by simp, hvk⟩
    rw [isTwoPartition_noIsolatedSubgraphs_def]
    intro A hA v hv
    simp only [SteinerTriple.fanoBlocks_def, mem_insert, mem_singleton] at hA
    simp only [top_adj]
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hline 0 v hv
    · exact hline 1 v hv
    · exact hline 2 v hv
    · exact hline 3 v hv
    · exact hline 4 v hv
    · exact hline 5 v hv
    · exact hline 6 v hv
  have hrle := blockDegree_le_degree_of_noIsolated (⊤ : SimpleGraph (Fin 7)) hpart hnoiso
  have hcsmall : ∀ A ∈ SteinerTriple.fanoBlocks,
      IsCSmall ((⊤ : SimpleGraph (Fin 7)).induce (A : Set (Fin 7))) (2 / 3) := by
    intro A hA
    apply top_fin7_induce_isCSmall_two_thirds
    simp only [SteinerTriple.fanoBlocks_def, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨hpart, hnoiso, hrle, hcsmall, ?_⟩
  have hcut1 : (⊤ : SimpleGraph (Fin 7)).edgeCutCount {0, 1, 2} = 12 := by
    rw [edgeCutCount_eq_card_filter]; decide
  have heS1 : TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7)) {0, 1, 2} = 3 := by
    have h2 : 2 * TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7)) {0, 1, 2} = 6 := by
      rw [TauCeti.two_mul_inducedEdgeCount]; decide
    omega
  have heS1c :
      TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7)) ({0, 1, 2} : Finset (Fin 7))ᶜ = 6 := by
    have h2 : 2 * TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7))
        ({0, 1, 2} : Finset (Fin 7))ᶜ = 12 := by
      rw [TauCeti.two_mul_inducedEdgeCount]; decide
    omega
  have hcut2 : (⊤ : SimpleGraph (Fin 7)).edgeCutCount {0, 1} = 10 := by
    rw [edgeCutCount_eq_card_filter]; decide
  have heS2 : TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7)) {0, 1} = 1 := by
    have h2 : 2 * TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7)) {0, 1} = 2 := by
      rw [TauCeti.two_mul_inducedEdgeCount]; decide
    omega
  have heS2c :
      TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7)) ({0, 1} : Finset (Fin 7))ᶜ = 10 := by
    have h2 : 2 * TauCeti.inducedEdgeCount (⊤ : SimpleGraph (Fin 7))
        ({0, 1} : Finset (Fin 7))ᶜ = 20 := by
      rw [TauCeti.two_mul_inducedEdgeCount]; decide
    omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [hcut1, heS1, heS1c, hcut2, heS2, heS2c, lambdaFactor_def, Fintype.card_fin] <;>
    norm_num

/-! ### Witness 2: Non-Complete Graph from Fano Stars (`c = 1/2`) -/

/-- A 14-edge subgraph of `K_7` built as the union of 7 edge-disjoint `P_3` stars supported on the
blocks of `SteinerTriple.fanoBlocks`:
`{k, k + 1, k + 3}` with star center `k` (edges `k-(k+1)` and `k-(k+3)` in `Fin 7`).
Because consecutive Fano lines intersect in at most `1` vertex, each induced subgraph
`fanoStarUnionGraph[A]` is precisely a `P_3` star graph (`(1/2)`-small, no isolated vertices). -/
@[expose] def fanoStarUnionGraph : SimpleGraph (Fin 7) where
  Adj u v := v = u + 1 ∨ v = u + 3 ∨ u = v + 1 ∨ u = v + 3
  symm := by
    refine ⟨fun u v h => ?_⟩
    rcases h with h | h | h | h <;> tauto
  loopless := by
    refine ⟨fun u h => ?_⟩
    fin_cases u <;> revert h <;> decide

/-- Decidable adjacency instance for `fanoStarUnionGraph`. -/
instance instDecidableRelAdjFanoStarUnionGraph :
    DecidableRel fanoStarUnionGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (v = u + 1 ∨ v = u + 3 ∨ u = v + 1 ∨ u = v + 3))

private lemma fanoStarUnion_induce_star (k : Fin 7) :
    let A : Finset (Fin 7) := {k, k + 1, k + 3}
    IsCSmall (fanoStarUnionGraph.induce (A : Set (Fin 7))) (1 / 2) := by
  classical
  intro A
  let c₀ : (A : Set (Fin 7)) := ⟨k, by simp [A]⟩
  have hstar0 : ∀ a b : Fin 7,
      a ∈ ({0, 1, 3} : Finset (Fin 7)) →
      b ∈ ({0, 1, 3} : Finset (Fin 7)) →
      (fanoStarUnionGraph.Adj a b ↔ a ≠ b ∧ (a = 0 ∨ b = 0)) := by
    decide
  have htrans : ∀ a b : Fin 7,
      fanoStarUnionGraph.Adj (k + a) (k + b) ↔ fanoStarUnionGraph.Adj a b := by
    intro a b
    simp only [fanoStarUnionGraph, add_assoc]
    simp only [add_left_cancel_iff]
  have hstar : ∀ x y : Fin 7,
      x ∈ A → y ∈ A →
      (fanoStarUnionGraph.Adj x y ↔ x ≠ y ∧ (x = k ∨ y = k)) := by
    intro x y hx hy
    have hmem : ∀ z ∈ A, z - k ∈ ({0, 1, 3} : Finset (Fin 7)) := by
      intro z hz
      simp only [A, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp
    have hxy := hstar0 (x - k) (y - k) (hmem x hx) (hmem y hy)
    have hadd_x : k + (x - k) = x := by abel
    have hadd_y : k + (y - k) = y := by abel
    calc
      fanoStarUnionGraph.Adj x y
          ↔ fanoStarUnionGraph.Adj (k + (x - k)) (k + (y - k)) := by rw [hadd_x, hadd_y]
      _ ↔ fanoStarUnionGraph.Adj (x - k) (y - k) := htrans (x - k) (y - k)
      _ ↔ x - k ≠ y - k ∧ (x - k = 0 ∨ y - k = 0) := hxy
      _ ↔ x ≠ y ∧ (x = k ∨ y = k) := by
          refine ⟨fun ⟨hne, hk⟩ => ⟨fun heq => hne (by rw [heq]), ?_⟩,
            fun ⟨hne, hk⟩ => ⟨fun heq => hne (by rw [← hadd_x, ← hadd_y, heq]), ?_⟩⟩
          · rcases hk with h0 | h0
            · left; rw [← hadd_x, h0, add_zero]
            · right; rw [← hadd_y, h0, add_zero]
          · rcases hk with rfl | rfl
            · left; simp
            · right; simp
  have hiso : (fanoStarUnionGraph.induce (A : Set (Fin 7))) ≃g starGraph c₀ :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        have hb := hstar x y (mem_coe.mp hx) (mem_coe.mp hy)
        rw [induce_adj, hb]
        simp [starGraph_adj, c₀] }
  exact (isCSmall_congr hiso (1 / 2)).mpr (isCSmall_starGraph c₀)

/-- **Intended-domain witness 2 (Fano star union on `Fin 7`, `c = 1/2`)**:
a strict subgraph of `K_7` (`4`-regular, not complete) where `SteinerTriple.fanoBlocks` is a
`2`-partition, every induced subgraph `G[A]` is a `P_3` star graph (`1/2`-small with no isolated
vertices), `r(v) = 3 ≤ 4 = G.degree v`, and for `S = {0, 1, 2}` both Case 1 of Eq. (20)
(`e(S) = 2`, `e(Sᶜ) = 4`, `min = 2 > 7/8`, `e(S, Sᶜ) = 8 ≥ 2/3 * 2 + 7/8 = 53/24`) and Eq. (1)
(`8 ≥ 4/3`) hold strictly. -/
theorem fano_starUnion_intended_witness :
    fanoStarUnionGraph ≠ ⊤ ∧
      IsTwoPartition SteinerTriple.fanoBlocks ∧
      IsTwoPartition.NoIsolatedSubgraphs fanoStarUnionGraph SteinerTriple.fanoBlocks ∧
      (∀ v : Fin 7, blockDegree SteinerTriple.fanoBlocks v ≤ fanoStarUnionGraph.degree v) ∧
      (∀ A ∈ SteinerTriple.fanoBlocks,
        IsCSmall (fanoStarUnionGraph.induce (A : Set (Fin 7))) (1 / 2)) ∧
      let S : Finset (Fin 7) := {0, 1, 2}
      (1 / 2 : ℝ) ^ 2 / (4 * (1 - 1 / 2)) * Fintype.card (Fin 7) <
          min (TauCeti.inducedEdgeCount fanoStarUnionGraph S : ℝ)
            (TauCeti.inducedEdgeCount fanoStarUnionGraph Sᶜ : ℝ) ∧
        lambdaFactor (1 / 2) *
            min (TauCeti.inducedEdgeCount fanoStarUnionGraph S : ℝ)
              (TauCeti.inducedEdgeCount fanoStarUnionGraph Sᶜ : ℝ) +
            (1 / 2 : ℝ) / 4 * Fintype.card (Fin 7) ≤
          fanoStarUnionGraph.edgeCutCount S := by
  have hneTop : fanoStarUnionGraph ≠ ⊤ := by
    intro h
    have hadj : fanoStarUnionGraph.Adj 0 2 :=
      h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 7)).Adj 0 2)
    revert hadj
    decide
  have hpart := isTwoPartition_fanoBlocks
  have hnoiso :
      IsTwoPartition.NoIsolatedSubgraphs fanoStarUnionGraph SteinerTriple.fanoBlocks := by
    have hline : ∀ k v : Fin 7, v ∈ ({k, k + 1, k + 3} : Finset (Fin 7)) →
        ∃ w ∈ ({k, k + 1, k + 3} : Finset (Fin 7)), fanoStarUnionGraph.Adj v w := by
      intro k v hv
      by_cases hvk : v = k
      · exact ⟨k + 1, by simp, by subst hvk; simp [fanoStarUnionGraph]⟩
      · exact ⟨k, by simp, by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact absurd rfl hvk
          · simp [fanoStarUnionGraph]
          · simp [fanoStarUnionGraph]⟩
    rw [isTwoPartition_noIsolatedSubgraphs_def]
    intro A hA v hv
    simp only [SteinerTriple.fanoBlocks_def, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hline 0 v hv
    · exact hline 1 v hv
    · exact hline 2 v hv
    · exact hline 3 v hv
    · exact hline 4 v hv
    · exact hline 5 v hv
    · exact hline 6 v hv
  have hrle := blockDegree_le_degree_of_noIsolated fanoStarUnionGraph hpart hnoiso
  have hcsmall : ∀ A ∈ SteinerTriple.fanoBlocks,
      IsCSmall (fanoStarUnionGraph.induce (A : Set (Fin 7))) (1 / 2) := by
    intro A hA
    simp only [SteinerTriple.fanoBlocks_def, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fanoStarUnion_induce_star 0
    · exact fanoStarUnion_induce_star 1
    · exact fanoStarUnion_induce_star 2
    · exact fanoStarUnion_induce_star 3
    · exact fanoStarUnion_induce_star 4
    · exact fanoStarUnion_induce_star 5
    · exact fanoStarUnion_induce_star 6
  refine ⟨hneTop, hpart, hnoiso, hrle, hcsmall, ?_⟩
  have hcut : fanoStarUnionGraph.edgeCutCount {0, 1, 2} = 8 := by
    rw [edgeCutCount_eq_card_filter]; decide
  have heS : TauCeti.inducedEdgeCount fanoStarUnionGraph {0, 1, 2} = 2 := by
    have h2 : 2 * TauCeti.inducedEdgeCount fanoStarUnionGraph {0, 1, 2} = 4 := by
      rw [TauCeti.two_mul_inducedEdgeCount]; decide
    omega
  have heSc :
      TauCeti.inducedEdgeCount fanoStarUnionGraph ({0, 1, 2} : Finset (Fin 7))ᶜ = 4 := by
    have h2 :
        2 * TauCeti.inducedEdgeCount fanoStarUnionGraph ({0, 1, 2} : Finset (Fin 7))ᶜ = 8 := by
      rw [TauCeti.two_mul_inducedEdgeCount]; decide
    omega
  dsimp only
  refine ⟨?_, ?_⟩ <;>
    simp only [hcut, heS, heSc, lambdaFactor_def, Fintype.card_fin] <;> norm_num

end Papers.arxiv_2308_07349
