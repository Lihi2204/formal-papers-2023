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
public import Papers.arxiv_2311_14923.Bipartite
public import Papers.arxiv_2311_14923.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Counterexamples to Unqualified Source Statements for `arXiv:2311.14923`

Compiles explicit counterexamples on genuine canonical `SimpleGraph` carriers for each of the four
statement discrepancies documented in `README.md#formalization-notes` against
`main.tex`:

1. `erratum_upper_bound`: `\label{upper_bound}` (line 146) omits the `G ≠ ⊥` guard; on
   `(⊥ : SimpleGraph (Fin 2))`, `paperStrength G = ⊤ > 2` and `G.strength = 0 < 1`.
2. `erratum_theorem_Francesc`: `\label{theorem_Francesc}` (line 236) asks for a *perfect*
   matching of order `2n` when `m ≥ n`; on `k32MinusEdge` (`K_{3,2} - e`, `m = 3 > n = 2`),
   no perfect matching exists (`5` vertices is odd), though a matching of order `4 = 2n` does.
3. `erratum_theorem_Francesc2`: `\label{theorem_Francesc2}` (lines 261–271) lets `H` be induced
   by `⋃_{i=1}^k V_i = V(G)` instead of `V(G) \ V₁`; on `K_{2,1,1}` (`p = ![2, 1, 1]`), taking
   `H' = H = ⊤` yields `G' = ⊥` (`paperStrength = ⊤ ≠ 6`), and even deleting a single edge
   incident to part `0` leaves a connected nonempty graph of strength at most `5 ≠ 6`.
4. `erratum_kneser_succ`: Section 3 (line 303) claims `KG_{n,k} = nK₁` and `str(KG_{n,k}) = +∞`
   for all positive integers `k, n` with `n = k + 1`; at `k = 1, n = 2`, `KG_{2,1} ≃g K₂` has
   `paperStrength = 3 ≠ ⊤`.

## Main declarations

- `Papers.arxiv_2311_14923.erratum_upper_bound`,
- `Papers.arxiv_2311_14923.erratum_theorem_Francesc`,
- `Papers.arxiv_2311_14923.erratum_theorem_Francesc2`,
- `Papers.arxiv_2311_14923.erratum_kneser_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14923

open SimpleGraph

/-- **Counterexample for `\label{upper_bound}` (line 146)** without `G ≠ ⊥`:
on `G = (⊥ : SimpleGraph (Fin 2))`, `paperStrength G = ⊤ > 2 = 2|V| - β(G)` and
`G.strength = 0 < 1 = 2|V| - 2β(G) + 1`. -/
theorem erratum_upper_bound :
    let G : SimpleGraph (Fin 2) := ⊥
    ¬ (paperStrength G ≤ ((2 * Fintype.card (Fin 2) - G.indepNum : ℕ) : ℕ∞)) ∧
      ¬ (2 * Fintype.card (Fin 2) - 2 * G.indepNum + 1 ≤ G.strength) := by
  intro G
  have hind : G.indepNum = 2 := by
    simp [G, indepNum_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hstr : G.strength = 0 := strength_bot (Fin 2)
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  refine ⟨?_, ?_⟩
  · rw [paperStrength_bot, hcard, hind]
    simp
  · rw [hcard, hind, hstr]
    omega

/-- **Counterexample for `\label{theorem_Francesc}` (line 236)** literal `"perfect matching of
order 2n"` when `m > n`: `k32MinusEdge` (`K_{3,2} - e` on `Fin 3 ⊕ Fin 2`, `m = 3 > n = 2`)
satisfies all standing hypotheses (connected, bipartite with sizes `3, 2`, not `K_{3,2}`, admits a
matching of order `4`), yet admits no perfect matching at all (and hence no perfect matching of
order `4`). -/
theorem erratum_theorem_Francesc :
    k32MinusEdge.Connected ∧
      k32MinusEdge.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      Nat.card (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2)) = 3 ∧
      Nat.card (Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2)) = 2 ∧
      ¬ Nonempty (k32MinusEdge ≃g
        completeBipartiteGraph (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 2))
          (Set.range (Sum.inr : Fin 2 → Fin 3 ⊕ Fin 2))) ∧
      (k32MinusEdgeMatching.IsMatching ∧ Nat.card k32MinusEdgeMatching.verts = 4) ∧
      ¬ ∃ M : k32MinusEdge.Subgraph, M.IsPerfectMatching := by
  obtain ⟨hb, _, hm, hn⟩ := k32MinusEdge_isBipartiteWith
  refine ⟨k32MinusEdge_connected, hb, hm, hn, k32MinusEdge_not_iso_completeBipartite,
    k32MinusEdgeMatching_isMatching, ?_⟩
  rintro ⟨M, hM⟩
  classical
  have hdeg : ∀ v : M.verts, M.degree v = 1 := fun v ↦ by
    obtain ⟨w, hvw, hw⟩ := hM.1 v.2
    simpa using (degree_eq_one_iff_existsUnique_adj (G := M.coe) (v := v)).mpr
      ⟨⟨w, M.edge_vert hvw.symm⟩, hvw, fun y hy ↦ Subtype.ext (hw y.1 hy)⟩
  have h2 : 2 * M.coe.edgeFinset.card = Fintype.card M.verts := by
    rw [← M.coe.sum_degrees_eq_twice_card_edges]
    simp [hdeg]
  have huniv : M.verts = Set.univ := Set.eq_univ_iff_forall.mpr hM.2
  have hcard : Fintype.card M.verts = 5 := by
    rw [huniv, Fintype.card_subtype, Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _),
      Finset.card_univ]
    decide
  omega

/-- **Counterexample for `\label{theorem_Francesc2}` (lines 261–271)** under the literal
definition `H = G[⋃_{i=1}^k V_i] = G`: on `G = K_{2,1,1}` (`p = ![2, 1, 1]`, `k = 3`,
`n₀ = 2 ≥ 1 + 1`, `paperStrength G = 6`), both `H' = H = ⊤` (giving `G' = ⊥` with
`paperStrength = ⊤` and `strength = 0`) and deleting a single edge incident to part `0`
(giving a connected nonempty graph `G'` with `paperStrength G' ≤ 5`) violate `str(G') = str(G)`. -/
theorem erratum_theorem_Francesc2 :
    let p : Fin 3 → ℕ := ![2, 1, 1]
    let G := completeMultipartiteGraphFin p
    let H : G.Subgraph := (⊤ : G.Subgraph).induce (⋃ i : Fin 3, {v | v.1 = i})
    let H' : G.Subgraph := G.subgraphOfAdj (show G.Adj ⟨0, ⟨0, by decide⟩⟩ ⟨1, ⟨0, by decide⟩⟩
      by decide)
    H = ⊤ ∧
      paperStrength G = (6 : ℕ∞) ∧
      paperStrength (G \ H.spanningCoe) = ⊤ ∧
      (G \ H.spanningCoe).strength = 0 ∧
      H' ≤ H ∧
      (G \ H'.spanningCoe) ≠ ⊥ ∧
      paperStrength (G \ H'.spanningCoe) ≤ (5 : ℕ∞) ∧
      paperStrength (G \ H'.spanningCoe) ≠ paperStrength G := by
  intro p G H H'
  have hH_eq : H = ⊤ := by
    refine Subgraph.ext ?_ ?_
    · ext v
      simp [H]
    · ext u v
      simp [H]
  have hhp : ∀ i, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  have hle : (∑ i ∈ Finset.univ.erase 0, p i) ≤ p 0 := by decide
  have hG_str : G.strength = 6 := by
    have h := strength_completeMultipartiteGraphFin_of_le (by omega) p hhp 0 hle
    have hsum : ∑ i : Fin 3, p i = 4 := by decide
    have hp0 : p 0 = 2 := by decide
    rw [hsum, hp0] at h
    exact h
  have hG_ne : G ≠ ⊥ := by
    intro hbot
    rw [hbot, strength_bot] at hG_str
    omega
  have hG_pstr : paperStrength G = (6 : ℕ∞) := by
    rw [paperStrength_of_ne_bot hG_ne, hG_str]
    rfl
  have hdiff_H : G \ H.spanningCoe = ⊥ := by
    rw [hH_eq]
    ext u v
    simp
  have hH'_le : H' ≤ H := by
    rw [hH_eq]
    exact le_top
  let u00 : Σ i : Fin 3, Fin (p i) := ⟨0, ⟨0, by decide⟩⟩
  let u01 : Σ i : Fin 3, Fin (p i) := ⟨0, ⟨1, by decide⟩⟩
  let u10 : Σ i : Fin 3, Fin (p i) := ⟨1, ⟨0, by decide⟩⟩
  let u20 : Σ i : Fin 3, Fin (p i) := ⟨2, ⟨0, by decide⟩⟩
  have hG'_ne : G \ H'.spanningCoe ≠ ⊥ := by
    intro hbot
    have hadj : (G \ H'.spanningCoe).Adj u00 u20 := by
      refine ⟨by decide, fun h ↦ ?_⟩
      simp only [Subgraph.spanningCoe_adj, SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff, H'] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (congrArg Sigma.fst h2) (by decide)
      · exact absurd (congrArg Sigma.fst h1) (by decide)
    rw [hbot] at hadj
    exact hadj
  let f : (Σ i : Fin 3, Fin (p i)) → ℕ
    | ⟨0, ⟨0, _⟩⟩ => 4
    | ⟨0, ⟨1, _⟩⟩ => 2
    | ⟨1, ⟨0, _⟩⟩ => 3
    | ⟨2, ⟨0, _⟩⟩ => 1
  have hf : IsVertexOrdering (Σ i : Fin 3, Fin (p i)) f := by
    have hcardV : Nat.card (Σ i : Fin 3, Fin (p i)) = 4 := by
      rw [Nat.card_eq_fintype_card]
      decide
    refine ⟨fun v _ ↦ ?_, fun a _ b _ hab ↦ ?_, fun m hm ↦ ?_⟩
    · rw [hcardV]
      rcases v with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [f]
    · rcases a with ⟨ia, ja⟩
      rcases b with ⟨ib, jb⟩
      fin_cases ia <;> fin_cases ib <;> fin_cases ja <;> fin_cases jb <;> simp_all [f]
    · rw [hcardV] at hm
      rcases hm with ⟨hm1, hm4⟩
      interval_cases m
      · exact ⟨u20, Set.mem_univ _, rfl⟩
      · exact ⟨u01, Set.mem_univ _, rfl⟩
      · exact ⟨u10, Set.mem_univ _, rfl⟩
      · exact ⟨u00, Set.mem_univ _, rfl⟩
  have h01 : H'.spanningCoe.Adj u00 u10 := by simp [H', u00, u10]
  have h10 : H'.spanningCoe.Adj u10 u00 := by simp [H', u00, u10]
  have hvert : ∀ v : Σ i : Fin 3, Fin (p i),
      v = u00 ∨ v = u01 ∨ v = u10 ∨ v = u20 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [u00, u01, u10, u20]
  have hord : (G \ H'.spanningCoe).orderingStrength f ≤ 5 := by
    rw [orderingStrength_le_iff]
    intro a b ⟨hadj, hnot⟩
    rcases hvert a with rfl | rfl | rfl | rfl <;>
      rcases hvert b with rfl | rfl | rfl | rfl <;>
      first | exact absurd h01 hnot | exact absurd h10 hnot |
        exact absurd hadj (by decide) | simp [f, u00, u01, u10, u20]
  have hstr_le : (G \ H'.spanningCoe).strength ≤ 5 :=
    ((G \ H'.spanningCoe).strength_le_orderingStrength hf).trans hord
  have hpstr_le : paperStrength (G \ H'.spanningCoe) ≤ (5 : ℕ∞) := by
    rw [paperStrength_of_ne_bot hG'_ne]
    exact Nat.cast_le.mpr hstr_le
  refine ⟨hH_eq, hG_pstr, ?_, ?_, hH'_le, hG'_ne, hpstr_le, ?_⟩
  · rw [hdiff_H, paperStrength_bot]
  · rw [hdiff_H, strength_bot]
  · intro heq
    rw [heq, hG_pstr] at hpstr_le
    exact absurd hpstr_le (by decide)

/-- **Counterexample for Section 3 Kneser remark (line 303)** at `k = 1, n = 2`:
`KG_{2,1} ≃g K₂ ≠ ⊥`, so `paperStrength (kneserGraph (Fin 2) 1) = 3 ≠ ⊤`. -/
theorem erratum_kneser_succ :
    paperStrength (kneserGraph (Fin 2) 1) = (3 : ℕ∞) ∧
      paperStrength (kneserGraph (Fin 2) 1) ≠ ⊤ := by
  have htop_ne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
    intro hbot
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  have hp : paperStrength (kneserGraph (Fin 2) 1) = (3 : ℕ∞) := by
    rw [paperStrength_eq_of_iso (kneserGraphOneIsoTop (Fin 2)),
      paperStrength_of_ne_bot htop_ne, strength_top (by decide)]
    simp
  exact ⟨hp, by rw [hp]; simp⟩

end Papers.arxiv_2311_14923
