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

public import Papers.arxiv_2311_14923.Defs

/-!
# Strength Bounds and Complete Multipartite Identity for `arXiv:2311.14923`

Formalizes the lower and upper strength bounds from Section 1 (`\label{lower_bound}`,
`\label{upper_bound}` with the sharp `G ≠ ⊥` guard, and complete-graph equality) and the
complete `k`-partite equality `n + δ(G) = 2n - β(G)` from Section 2.

## Main declarations

- `Papers.arxiv_2311_14923.lower_bound`,
- `Papers.arxiv_2311_14923.upper_bound`,
- `Papers.arxiv_2311_14923.strength_completeGraph_eq`,
- `Papers.arxiv_2311_14923.upper_bound_eq_iff`,
- `Papers.arxiv_2311_14923.result_1`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14923

open SimpleGraph

private lemma ne_bot_of_one_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) : G ≠ ⊥ := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at hδ
  obtain ⟨v⟩ := hne
  have hdeg : 1 ≤ G.degree v := hδ.trans (G.minDegree_le_degree v)
  intro hbot
  subst hbot
  simp at hdeg

/-- **Minimum-degree lower bound**: for every finite graph `G` of order
`n` with `δ(G) ≥ 1`, `str(G) ≥ n + δ(G)`. -/
theorem lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) :
    ((Fintype.card V + G.minDegree : ℕ) : ℕ∞) ≤ paperStrength G := by
  have hne : G ≠ ⊥ := ne_bot_of_one_le_minDegree hδ
  rw [paperStrength_of_ne_bot hne]
  exact Nat.cast_le.mpr (card_add_minDegree_le_strength hδ)

/-- **Independence-number lower and upper bounds** (`\label{upper_bound}`, guarded with `G ≠ ⊥`):
for every finite nonempty-edge graph `G ≠ ⊥` of order `n`,
`2n - 2β(G) + 1 ≤ str(G) ≤ 2n - β(G)`.
(Without `G ≠ ⊥`, `(⊥ : SimpleGraph (Fin 2))` violates both bounds; see `Errata.lean`.) -/
theorem upper_bound {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ((2 * Fintype.card V - 2 * G.indepNum + 1 : ℕ) : ℕ∞) ≤ paperStrength G ∧
      paperStrength G ≤ ((2 * Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
  rw [paperStrength_of_ne_bot hG]
  exact ⟨Nat.cast_le.mpr (two_mul_card_sub_two_mul_indepNum_add_one_le_strength hG),
    Nat.cast_le.mpr (strength_le_two_mul_card_sub_indepNum G)⟩

/-- For every complete graph `K_n` with `n ≥ 2`, `str(K_n) = 2n - 1` and `β(K_n) = 1`. -/
theorem strength_completeGraph_eq {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    paperStrength (⊤ : SimpleGraph V) = ((2 * Fintype.card V - 1 : ℕ) : ℕ∞) ∧
      (⊤ : SimpleGraph V).indepNum = 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have htop_ne : (⊤ : SimpleGraph V) ≠ ⊥ := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    intro hbot
    have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    rw [hbot] at hadj
    exact hadj
  rw [paperStrength_of_ne_bot htop_ne, strength_top hV, indepNum_eq_one_iff_eq_top.mpr rfl]
  exact ⟨rfl, rfl⟩

/-- For a finite nonempty-edge graph `G ≠ ⊥`, the lower and upper bounds in `upper_bound`
coincide if and only if `G = ⊤` (a complete graph of order at least `2`). -/
theorem upper_bound_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 * Fintype.card V - 2 * G.indepNum + 1 = 2 * Fintype.card V - G.indepNum ↔ G = ⊤ :=
  two_mul_card_sub_two_mul_indepNum_add_one_eq_two_mul_card_sub_indepNum_iff hG

/-- **Complete multipartite identity**: for every finite complete
multipartite graph `G` of order `n`, `n + δ(G) = 2n - β(G)`. -/
theorem result_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsCompleteMultipartite) :
    Fintype.card V + G.minDegree = 2 * Fintype.card V - G.indepNum :=
  hG.card_add_minDegree_eq_two_mul_card_sub_indepNum

end Papers.arxiv_2311_14923
