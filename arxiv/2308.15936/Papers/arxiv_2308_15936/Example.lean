module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15936.Defs
import Mathlib.Tactic.NormNum

/-!
# Toy Example (`Example 1`, `ex:toy-soft`, `fig:toy`)

This module formalizes Example 1 (`main.tex:507-625`) of Chamalee Wickrama Arachchi and
Nikolaj Tatti, *"Jaccard-constrained dense subgraph discovery"* (`arXiv:2308.15936`).

On the 6-vertex graph sequence `{G₁, G₂, G₃}` of Figure 1 (`a = 0, b = 1, c = 2, d = 3, e = 4,
f = 5`) with `S₁ = {a, b, d, f}`, `S₂ = {a, b, c, f}`, `S₃ = {a, b, d, e, f}`, and `λ = 0.3`:
- `d(S₁) = 4/4 = 1`, `d(S₂) = 6/4 = 1.5`, `d(S₃) = 8/5 = 1.6`, total density `4.1`;
- `J(S₁, S₂) = 3/5 = 0.6`, `J(S₁, S₃) = 4/5 = 0.8`, `J(S₂, S₃) = 3/6 = 0.5`;
- objective score `q(S; 0.3) = 4.1 + 0.3 * (0.6 + 0.8 + 0.5) = 4.67`.
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.Probability

namespace ToyExample

/-- Raw undirected edge list of `G₁` in Figure 1 (`a=0, b=1, c=2, d=3, e=4, f=5`). -/
@[expose] def g1Edges : List (ℕ × ℕ) := [(0, 1), (0, 3), (1, 3), (3, 5)]

/-- Raw undirected edge list of `G₂` in Figure 1. -/
@[expose] def g2Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 5), (1, 2), (1, 3), (1, 5), (3, 4), (5, 2)]

/-- Raw undirected edge list of `G₃` in Figure 1. -/
@[expose] def g3Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (0, 5), (0, 4), (1, 3), (3, 5), (3, 4), (5, 2), (5, 4)]

/-- The `JWDSInstance` corresponding to Example 1 with `λ = 3/10` and threshold `467/100`. -/
abbrev toyInstance : JWDSInstance :=
  ⟨6, [g1Edges, g2Edges, g3Edges], 3 / 10, 467 / 100⟩

/-- The graph sequence `{G₁, G₂, G₃}` of Figure 1. -/
abbrev toyGraphs : Fin 3 → SimpleGraph (Fin 6) := toyInstance.snapshotGraph

/-- The vertex subsets `S₁ = {a,b,d,f}`, `S₂ = {a,b,c,f}`, `S₃ = {a,b,d,e,f}` of Example 1. -/
def toySubsets : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 3, 5}
  | 1 => {0, 1, 2, 5}
  | 2 => {0, 1, 3, 4, 5}

private theorem inducedEdgeCount_from_handshaking {i : Fin 3} {S : Finset (Fin 6)} {e : ℕ}
    (h : ∑ v ∈ S, (S.filter fun u =>
      u ≠ v ∧ ((v.val, u.val) ∈ toyInstance.snapshots[i.val] ∨
        (u.val, v.val) ∈ toyInstance.snapshots[i.val])).card = 2 * e) :
    inducedEdgeCount (toyGraphs i) S = e := by
  have hshake := two_mul_inducedEdgeCount (toyGraphs i) S
  have hsum : ∑ v ∈ S, inducedDeg (toyGraphs i) S v = 2 * e := by
    rw [← h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inducedDeg_eq_card_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [JWDSInstance.snapshotGraph_adj]
    exact ⟨fun ⟨hne, hor⟩ => ⟨hne.symm, hor⟩, fun ⟨hne, hor⟩ => ⟨hne.symm, hor⟩⟩
  omega

/-- Induced edge counts in Example 1: `|E₁(S₁)| = 4`, `|E₂(S₂)| = 6`, `|E₃(S₃)| = 8`. -/
theorem toy_edge_counts :
    inducedEdgeCount (toyGraphs 0) (toySubsets 0) = 4 ∧
      inducedEdgeCount (toyGraphs 1) (toySubsets 1) = 6 ∧
      inducedEdgeCount (toyGraphs 2) (toySubsets 2) = 8 := by
  refine ⟨inducedEdgeCount_from_handshaking (by decide),
    inducedEdgeCount_from_handshaking (by decide),
    inducedEdgeCount_from_handshaking (by decide)⟩

/-- Individual densities in Example 1: `d(S₁) = 1`, `d(S₂) = 3/2`, `d(S₃) = 8/5`. -/
theorem toy_densities :
    subgraphDensityRat (toyGraphs 0) (toySubsets 0) = 1 ∧
      subgraphDensityRat (toyGraphs 1) (toySubsets 1) = 3 / 2 ∧
      subgraphDensityRat (toyGraphs 2) (toySubsets 2) = 8 / 5 := by
  have ⟨h0, h1, h2⟩ := toy_edge_counts
  have hc0 : (toySubsets 0).card = 4 := by decide
  have hc1 : (toySubsets 1).card = 4 := by decide
  have hc2 : (toySubsets 2).card = 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [subgraphDensityRat_eq_div, h0, hc0]; norm_num
  · rw [subgraphDensityRat_eq_div, h1, hc1]; norm_num
  · rw [subgraphDensityRat_eq_div, h2, hc2]; norm_num

/-- Total density in Example 1 equals `41/10 = 4.1`. -/
theorem toy_totalDensity : totalDensityRat toyGraphs toySubsets = 41 / 10 := by
  have ⟨h0, h1, h2⟩ := toy_densities
  rw [totalDensityRat_eq_sum, Fin.sum_univ_three, h0, h1, h2]
  norm_num

/-- Pairwise Jaccard indices in Example 1: `J(S₁, S₂) = 3/5`, `J(S₁, S₃) = 4/5`,
`J(S₂, S₃) = 1/2`. -/
theorem toy_jaccard :
    jaccard (toySubsets 0) (toySubsets 1) = 3 / 5 ∧
      jaccard (toySubsets 0) (toySubsets 2) = 4 / 5 ∧
      jaccard (toySubsets 1) (toySubsets 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jaccard_eq_div (by decide)]
    have hi : (toySubsets 0 ∩ toySubsets 1).card = 3 := by decide
    have hu : (toySubsets 0 ∪ toySubsets 1).card = 5 := by decide
    rw [hi, hu]
    norm_num
  · rw [jaccard_eq_div (by decide)]
    have hi : (toySubsets 0 ∩ toySubsets 2).card = 4 := by decide
    have hu : (toySubsets 0 ∪ toySubsets 2).card = 5 := by decide
    rw [hi, hu]
    norm_num
  · rw [jaccard_eq_div (by decide)]
    have hi : (toySubsets 1 ∩ toySubsets 2).card = 3 := by decide
    have hu : (toySubsets 1 ∪ toySubsets 2).card = 6 := by decide
    rw [hi, hu]
    norm_num

/-- Total objective score in Example 1 (`ex:toy-soft`, `main.tex:620-624`):
`q(S; 0.3) = 4.1 + 0.3 * (0.6 + 0.8 + 0.5) = 4.67 = 467/100`. -/
theorem toy_score : jwdsScore toyGraphs toySubsets (3 / 10 : ℝ) = 467 / 100 := by
  have hrat : jwdsScoreRat toyGraphs toySubsets (3 / 10) = 467 / 100 := by
    have hd := toy_totalDensity
    have ⟨hj01, hj02, hj12⟩ := toy_jaccard
    have hjs : jaccardSumRat toySubsets = 19 / 10 := by
      rw [jaccardSumRat_eq_sum]
      have h0 : ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
            jaccard (toySubsets i) (toySubsets j) =
          jaccard (toySubsets 0) (toySubsets 1) +
            jaccard (toySubsets 0) (toySubsets 2) +
            jaccard (toySubsets 1) (toySubsets 2) := by
        rw [Fin.sum_univ_three]
        have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
        have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
        have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
        rw [hf0, hf1, hf2]
        simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
          Finset.sum_empty, add_zero]
      change ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
          jaccard (toySubsets i) (toySubsets j) = 19 / 10
      rw [h0, hj01, hj02, hj12]
      norm_num
    rw [jwdsScoreRat_eq, hd, hjs]
    norm_num
  have hcast : (jwdsScoreRat toyGraphs toySubsets (3 / 10) : ℝ) =
      jwdsScore toyGraphs toySubsets ((3 / 10 : ℚ) : ℝ) := jwdsScoreRat_cast _ _ _
  rw [hrat] at hcast
  push_cast at hcast
  exact hcast.symm

/-- Vertex `0` belongs to `toySubsets 0` in Example 1. -/
theorem zero_mem_toySubsets_zero : (0 : Fin 6) ∈ toySubsets 0 := by
  decide

/-- Example 1 provides a concrete non-degenerate positive witness for `JWDS`. -/
theorem toyInstance_mem_JWDS : toyInstance ∈ JWDS := by
  rw [mem_JWDS_iff_real]
  refine ⟨toySubsets, ?_⟩
  have hscore := toy_score
  have hle : ((467 / 100 : ℚ) : ℝ) ≤ jwdsScore toyGraphs toySubsets ((3 / 10 : ℚ) : ℝ) := by
    push_cast
    exact hscore.ge
  exact hle

end ToyExample

end Papers.arxiv_2308_15936
