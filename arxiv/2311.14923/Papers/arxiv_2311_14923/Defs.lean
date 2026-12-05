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

public import PaperLib.Combinatorics.SimpleGraph.StrengthBounds
public import Mathlib.Data.ENat.Basic

/-!
# Definitions for `arXiv:2311.14923`

Paper-specific extended-natural graph strength `paperStrength` (`+∞` on edgeless graphs `nK_1`,
matching `SimpleGraph.strength` on nonempty-edge graphs) and the introductory trivial bounds
`3 ≤ str(G) ≤ 2n - 1` for nonempty graphs (`main.tex`,
Section 1, lines 95–109).

## Main declarations

- `Papers.arxiv_2311_14923.paperStrength`, `paperStrength_def`, `paperStrength_bot`,
  `paperStrength_of_ne_bot`, `paperStrength_eq_of_iso`,
- `Papers.arxiv_2311_14923.three_le_paperStrength_le_two_mul_card_sub_one_of_ne_bot`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14923

open SimpleGraph

/-- Extended-natural strength of a finite simple graph `G`: equal to `⊤` (`+∞`) when `G = ⊥`
(the edgeless graph `nK₁`), and `(G.strength : ℕ∞)` otherwise. -/
noncomputable def paperStrength {V : Type*} (G : SimpleGraph V) [Finite V] : ℕ∞ :=
  @ite ℕ∞ (G = ⊥) (Classical.propDecidable _) ⊤ (G.strength : ℕ∞)

/-- Definitional expansion of `paperStrength`. -/
theorem paperStrength_def {V : Type*} (G : SimpleGraph V) [Finite V] [Decidable (G = ⊥)] :
    paperStrength G = if G = ⊥ then (⊤ : ℕ∞) else (G.strength : ℕ∞) := by
  by_cases hG : G = ⊥
  · simp [paperStrength, hG]
  · simp [paperStrength, hG]

/-- On an edgeless graph `⊥`, `paperStrength (⊥ : SimpleGraph V) = ⊤`. -/
@[simp]
theorem paperStrength_bot (V : Type*) [Finite V] :
    paperStrength (⊥ : SimpleGraph V) = ⊤ := by
  simp [paperStrength]

/-- On a graph with at least one edge (`G ≠ ⊥`), `paperStrength G = G.strength`. -/
@[simp]
theorem paperStrength_of_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    paperStrength G = G.strength := by
  simp [paperStrength, hG]

/-- Graph isomorphisms preserve `paperStrength`. -/
theorem paperStrength_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    paperStrength G = paperStrength H := by
  have hbot : G = ⊥ ↔ H = ⊥ := by
    simp only [SimpleGraph.eq_bot_iff_forall_not_adj]
    refine ⟨fun h a b hadj ↦ ?_, fun h a b hadj ↦ ?_⟩
    · have : G.Adj (e.symm a) (e.symm b) := e.symm.map_adj_iff.mpr hadj
      exact h (e.symm a) (e.symm b) this
    · exact h (e a) (e b) (e.map_adj_iff.mpr hadj)
  by_cases hG : G = ⊥
  · have hH : H = ⊥ := hbot.mp hG
    rw [hG, hH, paperStrength_bot, paperStrength_bot]
  · have hH : H ≠ ⊥ := fun h ↦ hG (hbot.mpr h)
    rw [paperStrength_of_ne_bot hG, paperStrength_of_ne_bot hH, e.strength_eq]

/-- For every finite nonempty-edge graph `G ≠ ⊥` of order `n = Fintype.card V`,
`3 ≤ paperStrength G ≤ 2 * n - 1`. -/
theorem three_le_paperStrength_le_two_mul_card_sub_one_of_ne_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (3 : ℕ∞) ≤ paperStrength G ∧ paperStrength G ≤ ((2 * Fintype.card V - 1 : ℕ) : ℕ∞) := by
  rw [paperStrength_of_ne_bot hG]
  have hlo : 3 ≤ G.strength := three_le_strength_of_ne_bot hG
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hG (Subsingleton.elim G ⊥)
  have hpos : 1 ≤ G.indepNum := by
    obtain ⟨v₀⟩ := hne
    have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp [IsIndepSet]
    simpa using hind.card_le_indepNum
  have hub : G.strength ≤ 2 * Fintype.card V - G.indepNum :=
    strength_le_two_mul_card_sub_indepNum G
  have hhi : G.strength ≤ 2 * Fintype.card V - 1 := by omega
  exact ⟨Nat.cast_le.mpr hlo, Nat.cast_le.mpr hhi⟩

end Papers.arxiv_2311_14923
