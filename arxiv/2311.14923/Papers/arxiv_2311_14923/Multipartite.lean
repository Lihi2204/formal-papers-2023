module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, Yukio Takahashi, "A method to compute the strength using bounds",
   arXiv:2311.14923, https://arxiv.org/abs/2311.14923. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2311_14923.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Complete Multipartite Stability and Kneser Boundary Cases for `arXiv:2311.14923`

Formalizes Section 2's complete `k`-partite edge-deletion stability theorem
(`\label{theorem_Francesc2}`, repaired to avoid edges incident to the largest part `V₀`, as used
in line 288 of `main.tex`; see `Errata.lean`), together with
a concrete `K_{4,2,1} - e` non-vacuity witness and Section 3's Kneser-graph strength remarks
(`paperStrength_kneserGraph_succ` for `k ≥ 2` and `paperStrength_compl_kneserGraph_one`).

## Main declarations

- `Papers.arxiv_2311_14923.theorem_Francesc2`,
- `Papers.arxiv_2311_14923.theorem_Francesc2_witness`,
- `Papers.arxiv_2311_14923.paperStrength_kneserGraph_succ`,
- `Papers.arxiv_2311_14923.paperStrength_compl_kneserGraph_one`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14923

open SimpleGraph

/-- **Complete multipartite edge-deletion stability** (`\label{theorem_Francesc2}`, repaired so
`H'` avoids part `0`, matching line 288 of the source proof): if `k ≥ 3`, `p i ≥ 1` for all `i`,
`∑ i ≠ 0, p i ≤ p 0`, and `H'` is a subgraph of `G = completeMultipartiteGraphFin p` induced on
the complement of part `0`, then `G' = G - E(H')` has the same strength as `G`:
`paperStrength G' = paperStrength G` and `G'.strength = G.strength`. -/
theorem theorem_Francesc2 {k : ℕ} (hk : 3 ≤ k) (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i)
    (hle : (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, p i) ≤ p ⟨0, by omega⟩)
    {H' : (completeMultipartiteGraphFin p).Subgraph}
    (hH' : H' ≤
      (⊤ : (completeMultipartiteGraphFin p).Subgraph).induce {v | v.1 ≠ ⟨0, by omega⟩}) :
    paperStrength (completeMultipartiteGraphFin p \ H'.spanningCoe) =
        paperStrength (completeMultipartiteGraphFin p) ∧
      (completeMultipartiteGraphFin p \ H'.spanningCoe).strength =
        (completeMultipartiteGraphFin p).strength := by
  have hstr : (completeMultipartiteGraphFin p \ H'.spanningCoe).strength =
      (completeMultipartiteGraphFin p).strength :=
    strength_sdiff_completeMultipartiteGraphFin_eq (by omega) p hp ⟨0, by omega⟩ hle hH'
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let u0 : Σ i : Fin k, Fin (p i) := ⟨i₀, ⟨0, hp i₀⟩⟩
  let u1 : Σ i : Fin k, Fin (p i) := ⟨i₁, ⟨0, hp i₁⟩⟩
  have hG_adj : (completeMultipartiteGraphFin p).Adj u0 u1 := by
    simp [u0, u1, i₀, i₁, Fin.ext_iff]
  have hG_ne : completeMultipartiteGraphFin p ≠ ⊥ := by
    intro hbot
    rw [hbot] at hG_adj
    exact hG_adj
  have hG'_adj : (completeMultipartiteGraphFin p \ H'.spanningCoe).Adj u0 u1 := by
    refine ⟨hG_adj, fun hadj ↦ ?_⟩
    exact (hH'.2 hadj).1 rfl
  have hG'_ne : completeMultipartiteGraphFin p \ H'.spanningCoe ≠ ⊥ := by
    intro hbot
    rw [hbot] at hG'_adj
    exact hG'_adj
  rw [paperStrength_of_ne_bot hG'_ne, paperStrength_of_ne_bot hG_ne, hstr]
  exact ⟨rfl, rfl⟩

/-- **Joint non-vacuity witness for `theorem_Francesc2`**: in `K_{4,2,1}` (`p = ![4, 2, 1]`),
deleting the edge between `⟨1, 0⟩` and `⟨2, 0⟩` (avoiding part `0`) leaves the strength equal
to `10`. -/
theorem theorem_Francesc2_witness :
    let p : Fin 3 → ℕ := ![4, 2, 1]
    let G := completeMultipartiteGraphFin p
    let u : Σ i : Fin 3, Fin (p i) := ⟨1, ⟨0, by decide⟩⟩
    let v : Σ i : Fin 3, Fin (p i) := ⟨2, ⟨0, by decide⟩⟩
    let H' : G.Subgraph := G.subgraphOfAdj (show G.Adj u v by decide)
    H' ≠ ⊥ ∧
      paperStrength (G \ H'.spanningCoe) = paperStrength G ∧
      paperStrength G = (10 : ℕ∞) := by
  intro p G u v H'
  have hH' : H' ≤ (⊤ : G.Subgraph).induce {w | w.1 ≠ 0} := by
    refine ⟨fun w hw ↦ ?_, fun {a b} hab ↦ ?_⟩
    · simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff, H'] at hw
      rcases hw with rfl | rfl <;> simp [u, v]
    · simp only [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff, H'] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp [u], by simp [v], Subgraph.top_adj.mpr (by decide)⟩
      · exact ⟨by simp [v], by simp [u], Subgraph.top_adj.mpr (by decide)⟩
  have hH'_ne : H' ≠ ⊥ := by
    intro hbot
    have hadj : H'.Adj u v := by simp [H']
    rw [hbot] at hadj
    exact hadj
  have hhp : ∀ i, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  have hle : (∑ i ∈ Finset.univ.erase 0, p i) ≤ p 0 := by decide
  obtain ⟨hpeq, _⟩ := theorem_Francesc2 (by omega) p hhp hle hH'
  have hG_str : G.strength = 10 := by
    have h := strength_completeMultipartiteGraphFin_of_le (by omega) p hhp 0 hle
    have hsum : ∑ i : Fin 3, p i = 7 := by decide
    have hp0 : p 0 = 4 := by decide
    rw [hsum, hp0] at h
    exact h
  have hG_ne : G ≠ ⊥ := by
    intro hbot
    rw [hbot, strength_bot] at hG_str
    omega
  refine ⟨hH'_ne, hpeq, ?_⟩
  rw [paperStrength_of_ne_bot hG_ne, hG_str]
  rfl

/-- **Section 3 Kneser remark (repaired for `k ≥ 2`)**: for every `k ≥ 2`, the Kneser graph
`KG_{k+1, k}` is edgeless (`(k+1)K₁`), so `paperStrength (kneserGraph (Fin (k + 1)) k) = ⊤`.
(For `k = 1`, `KG_{2,1} ≃g K₂` has strength `3`; see `Errata.lean`.) -/
theorem paperStrength_kneserGraph_succ {k : ℕ} (hk : 2 ≤ k) :
    paperStrength (kneserGraph (Fin (k + 1)) k) = ⊤ := by
  have hbot : kneserGraph (Fin (k + 1)) k = ⊥ :=
    kneserGraph_eq_bot_of_card_lt_two_mul (V := Fin (k + 1)) (by simp; omega)
  rw [hbot, paperStrength_bot]

/-- **Section 3 complement Kneser remark**: for `k = 1` and every `n : ℕ`, the complement of
`KG_{n,1}` is edgeless (`nK₁`), so `paperStrength (kneserGraph (Fin n) 1)ᶜ = ⊤`. -/
theorem paperStrength_compl_kneserGraph_one (n : ℕ) :
    paperStrength (kneserGraph (Fin n) 1)ᶜ = ⊤ := by
  have hbot : (kneserGraph (Fin n) 1)ᶜ = ⊥ := by
    ext s t
    simp only [compl_adj, bot_adj, iff_false, not_and, not_not]
    intro hne
    rw [kneserGraph_adj_iff_disjoint le_rfl, Finset.disjoint_iff_ne]
    intro a ha b hb heq
    subst heq
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.2
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp t.2
    rw [hx, Finset.mem_singleton] at ha
    rw [hy, Finset.mem_singleton] at hb
    exact hne (Subtype.ext (by rw [hx, hy, ← ha, hb]))
  rw [hbot, paperStrength_bot]

end Papers.arxiv_2311_14923
