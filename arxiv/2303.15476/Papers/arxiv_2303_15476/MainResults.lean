module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Christian Clemen, Adam Zsolt Wagner,
   "A note on balanced edge-colorings avoiding rainbow cliques of size four", arXiv:2303.15476,
   https://arxiv.org/abs/2303.15476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Balanced
public import Papers.arxiv_2303_15476.Construction

/-!
# Balanced 6-Colorings of `K_{13^k}` Avoiding Rainbow `K₄` and Refutation of Erdős–Tuza

This module formalizes the main theorems of Clemen and Wagner (`arXiv:2303.15476`): the iterated
lexicographic blowup lemma, the explicit family of balanced `6`-colorings of `K_{13^k}` (with
monochromatic degree `2 * ∑ i < k, 13 ^ i`) avoiding rainbow `K₄` for all `k ≥ 1`, the concrete
`k = 2` witness on `169` vertices with monochromatic degree `28`, and the resulting negative
resolution of the Erdős–Tuza rainbow subgraph question for `H = K₄`.

## Main declarations

- `Papers.arxiv_2303_15476.iterated_lexicographic_blowup`: iterated lexicographic blowup
  preserving balancedness and rainbow-`K_q`-freeness.
- `Papers.arxiv_2303_15476.exists_isRegularColoring_k13_pow_no_rainbow_k4`: quantitative
  regularity (`2 * ∑ i ∈ Finset.range k, 13 ^ i`) for `K_{13^k}` avoiding rainbow `K₄`.
- `Papers.arxiv_2303_15476.exists_isBalanced_k13_pow_no_rainbow_k4`: existence of a balanced
  `6`-coloring of `K_{13^k}` avoiding rainbow `K₄` for every `k ≥ 1`.
- `Papers.arxiv_2303_15476.exists_isRegularColoring_169_no_rainbow_k4`: concrete `k = 2`
  instance on `K₁₆₉` with monochromatic degree `28`.
- `Papers.arxiv_2303_15476.ncard_edgeSet_top_fin_four`: `|E(K₄)| = 6`.
- `Papers.arxiv_2303_15476.not_hasErdosTuzaRainbowProperty_top_fin_four`: `K₄` fails the
  Erdős–Tuza rainbow property.
- `Papers.arxiv_2303_15476.not_erdosTuzaQuestion`: negative resolution of the general
  Erdős–Tuza rainbow subgraph question.

## Source correspondence

Corresponds to `rainbowK4.tex`:
-  (Axenovich–Clemen iterated lexicographic blowup):
  `iterated_lexicographic_blowup`.
-  (main construction on `K_{13^k}` for `k ≥ 1`):
  `exists_isRegularColoring_k13_pow_no_rainbow_k4`, `exists_isBalanced_k13_pow_no_rainbow_k4`, and
  `exists_isRegularColoring_169_no_rainbow_k4`.
-  (refutation of the Erdős–Tuza question for `H = K₄`):
  `ncard_edgeSet_top_fin_four`, `not_hasErdosTuzaRainbowProperty_top_fin_four`, and
  `not_erdosTuzaQuestion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_15476

/-- Iterating the lexicographic blowup `k ≥ 1` times preserves balancedness and
rainbow-`K_q`-freeness of an `ℓ`-coloring of `K_n`. -/
theorem iterated_lexicographic_blowup {n ℓ q k : ℕ} (hk : 1 ≤ k)
    (h : ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin ℓ),
      C.IsBalanced ∧ SimpleGraph.RainbowCliqueFree q C.labelGraph) :
    ∃ C' : SimpleGraph.TopEdgeLabeling (Fin (n ^ k)) (Fin ℓ),
      C'.IsBalanced ∧ SimpleGraph.RainbowCliqueFree q C'.labelGraph :=
  SimpleGraph.TopEdgeLabeling.exists_isBalanced_rainbowCliqueFree_pow hk h

/-- For every `k ≥ 1`, there exists a `(2 * ∑ i ∈ Finset.range k, 13 ^ i)`-regular `6`-coloring
of `K_{13^k}` containing no rainbow `K₄`. -/
theorem exists_isRegularColoring_k13_pow_no_rainbow_k4 {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin (13 ^ k)) (Fin 6),
      C.IsRegularColoring (2 * ∑ i ∈ Finset.range k, 13 ^ i) ∧
        SimpleGraph.RainbowCliqueFree 4 C.labelGraph :=
  SimpleGraph.TopEdgeLabeling.exists_isRegularColoring_rainbowCliqueFree_pow hk
    ⟨figureOneColoring, figureOneColoring_isRegularColoring,
      figureOneColoring_rainbowCliqueFree_four⟩

/-- For every `k ≥ 1`, there exists a balanced `6`-coloring of `K_{13^k}` containing no rainbow
`K₄`. -/
theorem exists_isBalanced_k13_pow_no_rainbow_k4 {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin (13 ^ k)) (Fin 6),
      C.IsBalanced ∧ SimpleGraph.RainbowCliqueFree 4 C.labelGraph :=
  iterated_lexicographic_blowup hk
    ⟨figureOneColoring, figureOneColoring_isBalanced, figureOneColoring_rainbowCliqueFree_four⟩

/-- Concrete `k = 2` witness: there exists a `28`-regular `6`-coloring of `K₁₆₉` containing no
rainbow `K₄`. -/
theorem exists_isRegularColoring_169_no_rainbow_k4 :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin 169) (Fin 6),
      C.IsRegularColoring 28 ∧ SimpleGraph.RainbowCliqueFree 4 C.labelGraph := by
  obtain ⟨C, hreg, hfree⟩ :=
    exists_isRegularColoring_k13_pow_no_rainbow_k4 (k := 2) (by decide)
  have hdeg : 2 * ∑ i ∈ Finset.range 2, 13 ^ i = 28 := by
    simp [Finset.sum_range_succ]
  rw [hdeg] at hreg
  let e : Fin 169 ≃ Fin (13 ^ 2) := (finCongr (by decide : 13 ^ 2 = 169)).symm
  refine ⟨SimpleGraph.TopEdgeLabeling.pullback C e.toEmbedding, ?_, ?_⟩
  · rwa [SimpleGraph.TopEdgeLabeling.isRegularColoring_pullback_equiv_iff]
  · rwa [SimpleGraph.TopEdgeLabeling.rainbowCliqueFree_pullback_equiv_iff]

/-- The complete graph `K₄` on `Fin 4` has `6` edges. -/
theorem ncard_edgeSet_top_fin_four : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
  rw [SimpleGraph.ncard_edgeSet_eq_card_edgeFinset]
  decide

/-- The complete graph `K₄` fails the Erdős–Tuza rainbow property: arbitrarily large balanced
`6`-colorings of complete graphs exist with no rainbow `K₄`. -/
theorem not_hasErdosTuzaRainbowProperty_top_fin_four :
    ¬ SimpleGraph.HasErdosTuzaRainbowProperty (⊤ : SimpleGraph (Fin 4)) := by
  rw [SimpleGraph.hasErdosTuzaRainbowProperty_iff]
  rintro ⟨_, N, hN⟩
  have hk : 1 ≤ N + 1 := Nat.le_add_left 1 N
  have hN_le : N ≤ 13 ^ (N + 1) := by
    calc N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 13 ^ N := Nat.pow_le_pow_left (by decide) N
      _ ≤ 13 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ N)
  obtain ⟨C, hbal, hfree⟩ := exists_isBalanced_k13_pow_no_rainbow_k4 hk
  let e : Fin 6 ≃ Fin (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard :=
    finCongr ncard_edgeSet_top_fin_four.symm
  have hbal' : (C.compRight e).IsBalanced :=
    (SimpleGraph.EdgeLabeling.isBalanced_compRight_iff e).mpr hbal
  have hcopy := hN (13 ^ (N + 1)) hN_le (C.compRight e) hbal'
  rw [SimpleGraph.TopEdgeLabeling.hasRainbowCopy_compRight_iff_of_injective e.injective] at hcopy
  exact (SimpleGraph.rainbowCliqueFree_iff.mp hfree) hcopy

/-- Negative resolution of the Erdős–Tuza rainbow subgraph question: `K₄` is a finite simple
graph failing the Erdős–Tuza rainbow property. -/
theorem not_erdosTuzaQuestion : ¬ SimpleGraph.ErdosTuzaQuestion := fun hq ↦
  not_hasErdosTuzaRainbowProperty_top_fin_four
    (hq.hasErdosTuzaRainbowProperty (⊤ : SimpleGraph (Fin 4)))

end Papers.arxiv_2303_15476

end
