module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12772.ExtremalTemplates
public import Papers.arxiv_2305_12772.LargeRankBound
public import Papers.arxiv_2305_12772.RankTwoBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Minimum-Degree Rainbow-Triangle Theorems, Forcing Triples, and Concluding Problems

Unconditional assembly of the main theorems, asymptotic forcing-triple classification results,
open concluding questions, and joint non-vacuity/sharpness witnesses for `arXiv:2305.12772`
(`arXiv:2305.12772v1`), proved under standard Lean axioms:

1. **Unconditional Theorem 2.2 (`forcingMinDegreeBound_of_three_le`,
   `minDegree_add_le_two_div_succ_of_three_le`)**: supplies `forcingMinDegreeBound_two` to
   `forcingMinDegreeBound_of_two_and_three_le` to prove the `r ≥ 3` minimum-degree bound.
2. **Main Theorem 1.4 (`forcingMinDegreeBound_all`,
   `minDegree_add_le_and_le_of_not_containsRainbowTriangle`,
   `ColouringTemplate.minDegree_add_le_and_le_of_isGallai`)**: combines `r = 1`, `r = 2`, and
   `r ≥ 3` to establish `δ(G₂) + δ(G₃) ≤ 2|V|/(r + 1)` and `δ(G₃) ≤ |V|/(r + 1)` whenever
   `r ≥ 1`, `G` has no rainbow triangle, `δ(G₁) > (1 - 1/r)|V|`, and `δ(G₂) ≥ δ(G₃) > 0`,
   together with contrapositive rainbow-triangle forcing formulations and the discrete jump
   against `turanTemplate r n`.
3. **Asymptotic forcing triples (`isMinDegreeForcingTriple_of_gt`,
   `isMinDegreeForcingTriple_symm_of_two_le`, `isMinDegreeForcingTriple_one_of_add_ge_one`)**:
   sufficient minimum-degree forcing conditions deduced from Theorem 1.4, contrasted with
   `not_isMinDegreeForcingTriple_of_lt` from `TuranTemplate.lean`.
4. **Concluding open problems (`minDegreeForcingTriples`, `StabilityQuestionFor`,
   `StabilityQuestion`, `ColouringTemplate.ContainsDisjointRainbowTriangles`,
   `IsRainbowTriangleFactorTriple`)**: `Prop`-level definitions formalizing Problem 3.1,
   Question `\ref{stability}`, and Question 3.3.
5. **Intended-domain joint non-vacuity and sharpness witnesses**: verifies all hypotheses of
   Theorem 1.4 jointly on `turanTemplate (r + 1) n` (arbitrary `r ≥ 1`) and on the `K_4`-block
   template `generalTemplate ⊤ SimpleGraph.topFinFourEdgeColoring (4 * m)` (`r = 3`, exact
   equality `δ(G₂) + δ(G₃) = 2n/(r + 1)`).

## Main declarations

* `Papers.arxiv_2305_12772.forcingMinDegreeBound_of_three_le`
* `Papers.arxiv_2305_12772.minDegree_add_le_two_div_succ_of_three_le`
* `Papers.arxiv_2305_12772.forcingMinDegreeBound_all`
* `Papers.arxiv_2305_12772.minDegree_add_le_and_le_of_not_containsRainbowTriangle`
* `Papers.arxiv_2305_12772.ColouringTemplate.minDegree_add_le_and_le_of_isGallai`
* `Papers.arxiv_2305_12772.containsRainbowTriangle_of_minDegree_add_gt`
* `Papers.arxiv_2305_12772.containsRainbowTriangle_of_minDegree_gt`
* `Papers.arxiv_2305_12772.isGallaiEdgeLabeling_of_exists_missing_color`
* `Papers.arxiv_2305_12772.turanTemplate_discrete_jump_witness`
* `Papers.arxiv_2305_12772.isMinDegreeForcingTriple_of_gt`
* `Papers.arxiv_2305_12772.isMinDegreeForcingTriple_symm_of_two_le`
* `Papers.arxiv_2305_12772.isMinDegreeForcingTriple_one_of_add_ge_one`
* `Papers.arxiv_2305_12772.minDegreeForcingTriples`
* `Papers.arxiv_2305_12772.StabilityQuestionFor`,
  `Papers.arxiv_2305_12772.StabilityQuestion`
* `Papers.arxiv_2305_12772.ColouringTemplate.ContainsDisjointRainbowTriangles`,
  `Papers.arxiv_2305_12772.IsRainbowTriangleFactorTriple`
* `Papers.arxiv_2305_12772.theorem_forcing_min_degrees_turan_witness`
* `Papers.arxiv_2305_12772.theorem_forcing_min_degrees_topFinFour_sharpness`

## Source correspondence

* `main.tex` (`arXiv:2305.12772v1`):
  - Theorem  (Theorem 1.4, lines 115–117) and preceding
    discrete-jump paragraph (line 114): `forcingMinDegreeBound_all`,
    `minDegree_add_le_and_le_of_not_containsRainbowTriangle`,
    `ColouringTemplate.minDegree_add_le_and_le_of_isGallai`,
    `containsRainbowTriangle_of_minDegree_add_gt`, `containsRainbowTriangle_of_minDegree_gt`,
    `turanTemplate_discrete_jump_witness`.
  - Theorem  (Theorem 2.2, lines 355–357):
    `forcingMinDegreeBound_of_three_le`, `minDegree_add_le_two_div_succ_of_three_le`.
  - Section 3 (, lines 1205–1221):
    `isMinDegreeForcingTriple_of_gt`, `isMinDegreeForcingTriple_symm_of_two_le`,
    `isMinDegreeForcingTriple_one_of_add_ge_one`, `minDegreeForcingTriples`,
    `StabilityQuestionFor`, `StabilityQuestion`,
    `ColouringTemplate.ContainsDisjointRainbowTriangles`, `IsRainbowTriangleFactorTriple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Unconditional Theorems 2.2 and 1.4 -/

/-- Unconditional `r ≥ 3` inductive bound `ForcingMinDegreeBound.{u} r`, obtained by supplying
`forcingMinDegreeBound_two` to `forcingMinDegreeBound_of_two_and_three_le`. -/
theorem forcingMinDegreeBound_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ForcingMinDegreeBound.{u} r :=
  forcingMinDegreeBound_of_two_and_three_le forcingMinDegreeBound_two hr

/-- Theorem  (Theorem 2.2): if `G` is a Gallai `3`-colouring template
with `3 ≤ r`, `((r - 1) * |V|) / r < δ(G_1)`, `0 < δ(G_2)`, and `0 < δ(G_3)`, then
`δ(G_2) + δ(G_3) ≤ 2|V| / (r + 1)`. -/
theorem minDegree_add_le_two_div_succ_of_three_le {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : ((r : ℝ) - 1) * Fintype.card V / r < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree) :
    ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / (r + 1) := by
  have hr_pos : 0 < r := by omega
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1' : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree := by
    have halg : (1 - (1 : ℝ) / r) * Fintype.card V = ((r : ℝ) - 1) * Fintype.card V / r := by
      field_simp
    rwa [halg]
  exact (forcingMinDegreeBound_iff r).mp (forcingMinDegreeBound_of_three_le hr)
    hr_pos G hG h1' h2_pos h3_pos

/-- `ForcingMinDegreeBound.{u} r` holds unconditionally for all `r : ℕ`. -/
theorem forcingMinDegreeBound_all (r : ℕ) : ForcingMinDegreeBound.{u} r := by
  rcases Nat.lt_trichotomy r 2 with hr_lt2 | rfl | hr_gt2
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [forcingMinDegreeBound_iff]; intro h0; exact absurd h0 (by omega)
    · exact forcingMinDegreeBound_one
  · exact forcingMinDegreeBound_two
  · exact forcingMinDegreeBound_of_three_le hr_gt2

/-- Theorem  (Theorem 1.4): if `r ≥ 1`, `G` contains no
rainbow triangle, `δ(G_1) > (1 - 1/r)|V|`, and `δ(G_2) ≥ δ(G_3) > 0`, then
`δ(G_2) + δ(G_3) ≤ 2|V| / (r + 1)` and in particular `δ(G_3) ≤ |V| / (r + 1)`. -/
theorem minDegree_add_le_and_le_of_not_containsRainbowTriangle {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : ¬ G.ContainsRainbowTriangle) {r : ℕ} (hr : 0 < r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree) (h32 : (G 2).minDegree ≤ (G 1).minDegree) :
    ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / (r + 1) ∧
      ((G 2).minDegree : ℝ) ≤ Fintype.card V / (r + 1) := by
  have hGallai : G.IsGallai := (ColouringTemplate.isGallai_iff G).mpr hG
  have h2_pos : 0 < (G 1).minDegree := lt_of_lt_of_le h3_pos h32
  have hsum : ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / (r + 1) :=
    (forcingMinDegreeBound_iff r).mp (forcingMinDegreeBound_all r)
      hr G hGallai h1 h2_pos h3_pos
  have h32_r : ((G 2).minDegree : ℝ) ≤ (G 1).minDegree := by exact_mod_cast h32
  rw [mul_div_assoc] at hsum
  exact ⟨by rwa [mul_div_assoc], by linarith⟩

/-- `IsGallai` form of Theorem  (Theorem 1.4). -/
theorem ColouringTemplate.minDegree_add_le_and_le_of_isGallai {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 0 < r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree) (h32 : (G 2).minDegree ≤ (G 1).minDegree) :
    ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ 2 * Fintype.card V / (r + 1) ∧
      ((G 2).minDegree : ℝ) ≤ Fintype.card V / (r + 1) :=
  minDegree_add_le_and_le_of_not_containsRainbowTriangle G
    ((ColouringTemplate.isGallai_iff G).mp hG) hr h1 h3_pos h32

/-- Rainbow-triangle forcing contrapositive of `forcingMinDegreeBound_all`: when `r ≥ 1`,
`δ(G_1) > (1 - 1/r)|V|`, `δ(G_2) > 0`, `δ(G_3) > 0`, and `δ(G_2) + δ(G_3) > 2|V| / (r + 1)`,
`G` contains a rainbow triangle. -/
theorem containsRainbowTriangle_of_minDegree_add_gt {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] {r : ℕ} (hr : 0 < r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    G.ContainsRainbowTriangle := by
  by_contra hno
  have hle := (forcingMinDegreeBound_iff r).mp (forcingMinDegreeBound_all r)
    hr G ((ColouringTemplate.isGallai_iff G).mpr hno) h1 h2_pos h3_pos
  linarith

/-- Symmetric rainbow-triangle forcing corollary of Theorem 1.4: when `r ≥ 1`,
`δ(G_1) > (1 - 1/r)|V|`, `δ(G_2) ≥ δ(G_3)`, and `δ(G_3) > |V| / (r + 1)`, `G` contains a
rainbow triangle. -/
theorem containsRainbowTriangle_of_minDegree_gt {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] {r : ℕ} (hr : 0 < r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h3 : (Fintype.card V : ℝ) / (r + 1) < (G 2).minDegree) :
    G.ContainsRainbowTriangle := by
  have h3_pos : 0 < (G 2).minDegree := by
    have hnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) / (r + 1) := by positivity
    exact_mod_cast lt_of_le_of_lt hnonneg h3
  by_contra hno
  have hle := (minDegree_add_le_and_le_of_not_containsRainbowTriangle G hno hr h1 h3_pos h32).2
  linarith

/-- Any `3`-edge-labelling `c` of a graph `H` that omits at least one colour is Gallai. -/
theorem isGallaiEdgeLabeling_of_exists_missing_color {W : Type u} {H : SimpleGraph W}
    (c : H.EdgeLabeling (Fin 3)) (hmiss : ∃ i : Fin 3, ∀ e : H.edgeSet, c e ≠ i) :
    IsGallaiEdgeLabeling c := by
  rw [isGallaiEdgeLabeling_iff, ColouringTemplate.isGallai_three_iff]
  rintro ⟨u, v, w, h0, h1, h2⟩
  simp only [ColouringTemplate.ofEdgeLabeling_apply] at h0 h1 h2
  obtain ⟨i, hi⟩ := hmiss
  fin_cases i
  · obtain ⟨huv, hc0⟩ := h0.1; exact hi ⟨s(u, v), huv⟩ hc0
  · obtain ⟨hvw, hc1⟩ := h1.1; exact hi ⟨s(v, w), hvw⟩ hc1
  · obtain ⟨huw, hc2⟩ := h2.1; exact hi ⟨s(u, w), huw⟩ hc2

/-- Discrete-jump contrast between `turanTemplate r n` and Theorem 1.4: for `r ≥ 1` and
`2 * r * (r + 1) ≤ n`, `turanTemplate r n` is Gallai with `δ(T₁) = ⌊(1 - 1/r)n⌋₊` and
`δ(T₂) = δ(T₃) > n / (r + 1)`, whereas raising `δ(G₁)` above `(1 - 1/r)n` forces
`min(δ(G₂), δ(G₃)) ≤ n / (r + 1)` in every Gallai template. -/
theorem turanTemplate_discrete_jump_witness {r n : ℕ} (hr : 0 < r)
    (hn : 2 * r * (r + 1) ≤ n) :
    (turanTemplate r n).IsGallai ∧
      ((turanTemplate r n) 0).minDegree = Nat.floor ((1 - (1 : ℝ) / r) * n) ∧
      (n : ℝ) / (r + 1) < ((turanTemplate r n) 1).minDegree ∧
      (n : ℝ) / (r + 1) < ((turanTemplate r n) 2).minDegree ∧
      ∀ {V : Type u} [Fintype V] (G : ColouringTemplate V 3)
        [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
        G.IsGallai → (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree →
          0 < (G 1).minDegree → 0 < (G 2).minDegree →
          ((min (G 1).minDegree (G 2).minDegree : ℕ) : ℝ) ≤ Fintype.card V / (r + 1) := by
  have hn_pos : 0 < n := by nlinarith
  have hr_le : r ≤ n := by nlinarith
  refine ⟨isGallai_turanTemplate r n, minDegree_turanTemplate_zero_eq_floor hr hn_pos,
    minDegree_turanTemplate_one_gt_div_succ hr hn, ?_, ?_⟩
  · rw [minDegree_turanTemplate_two hr hr_le, ← minDegree_turanTemplate_one hr hr_le]
    exact minDegree_turanTemplate_one_gt_div_succ hr hn
  · intro V _ G _ _ _ hG h1 h2_pos h3_pos
    have hsum := (forcingMinDegreeBound_iff r).mp (forcingMinDegreeBound_all r)
      hr G hG h1 h2_pos h3_pos
    rw [mul_div_assoc] at hsum
    by_cases h32 : (G 2).minDegree ≤ (G 1).minDegree
    · rw [min_eq_right h32]
      have h32_r : ((G 2).minDegree : ℝ) ≤ (G 1).minDegree := by exact_mod_cast h32
      linarith
    · have h23 : (G 1).minDegree ≤ (G 2).minDegree := le_of_lt (not_le.mp h32)
      rw [min_eq_left h23]
      have h23_r : ((G 1).minDegree : ℝ) ≤ (G 2).minDegree := by exact_mod_cast h23
      linarith

/-! ### 2. Asymptotic Forcing Triples (Section 3) -/

/-- Positive region of asymptotic minimum-degree forcing triples implied by Theorem 1.4:
for every `r ≥ 1`, any triple `(δ₁, δ₂, δ₃)` with `0 ≤ δ₃ ≤ δ₂ ≤ δ₁`, `δ₁ ≥ 1 - 1/r`, and
`δ₂ + δ₃ ≥ 2/(r + 1)` is a minimum-degree forcing triple. -/
theorem isMinDegreeForcingTriple_of_gt {r : ℕ} (hr : 0 < r) {δ₁ δ₂ δ₃ : ℝ}
    (h3_nn : 0 ≤ δ₃) (h32 : δ₃ ≤ δ₂) (h21 : δ₂ ≤ δ₁)
    (h1 : 1 - (1 : ℝ) / r ≤ δ₁) (h23 : 2 / ((r : ℝ) + 1) ≤ δ₂ + δ₃) :
    IsMinDegreeForcingTriple δ₁ δ₂ δ₃ := by
  rw [isMinDegreeForcingTriple_iff]
  refine ⟨h32, h21, 1, fun n hn G _ _ _ hd1 hd2 hd3 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd1' : (1 - (1 : ℝ) / r) * Fintype.card (Fin n) < (G 0).minDegree := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)) hd1
  have h2_pos : 0 < (G 1).minDegree := by
    have hnn : (0 : ℝ) ≤ δ₂ * n := mul_nonneg (le_trans h3_nn h32) (le_of_lt hn_pos)
    exact_mod_cast lt_of_le_of_lt hnn hd2
  have h3_pos : 0 < (G 2).minDegree := by
    have hnn : (0 : ℝ) ≤ δ₃ * n := mul_nonneg h3_nn (le_of_lt hn_pos)
    exact_mod_cast lt_of_le_of_lt hnn hd3
  have hd23 : 2 * (Fintype.card (Fin n) : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree := by
    rw [Fintype.card_fin]
    have hmul : 2 * (n : ℝ) / ((r : ℝ) + 1) ≤ (δ₂ + δ₃) * n := by
      calc 2 * (n : ℝ) / ((r : ℝ) + 1) = (2 / ((r : ℝ) + 1)) * n := by ring
        _ ≤ (δ₂ + δ₃) * n := mul_le_mul_of_nonneg_right h23 (le_of_lt hn_pos)
    linarith
  exact containsRainbowTriangle_of_minDegree_add_gt G hr hd1' h2_pos h3_pos hd23

/-- Symmetric diagonal forcing triple `(1 - 1/r, 1/(r + 1), 1/(r + 1))` for every `r ≥ 2`. -/
theorem isMinDegreeForcingTriple_symm_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    IsMinDegreeForcingTriple (1 - (1 : ℝ) / r) (1 / ((r : ℝ) + 1)) (1 / ((r : ℝ) + 1)) := by
  have hr_pos : 0 < r := by omega
  have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hle : 1 / ((r : ℝ) + 1) ≤ 1 - (1 : ℝ) / r := by
    have hdiff : 1 - (1 : ℝ) / r - 1 / ((r : ℝ) + 1) =
        (((r : ℝ) - 2) * (r + 1) + 1) / (r * ((r : ℝ) + 1)) := by
      field_simp; ring
    have hnn : 0 ≤ (((r : ℝ) - 2) * (r + 1) + 1) / (r * ((r : ℝ) + 1)) := by positivity
    linarith
  exact isMinDegreeForcingTriple_of_gt hr_pos (by positivity) (le_refl _) hle (le_refl _)
    (by ring_nf; rfl)

/-- Base `r = 1` asymptotic forcing triples: any triple `(δ₁, δ₂, δ₃)` with `0 ≤ δ₃ ≤ δ₂ ≤ δ₁`
and `1 ≤ δ₂ + δ₃` is a minimum-degree forcing triple. -/
theorem isMinDegreeForcingTriple_one_of_add_ge_one {δ₁ δ₂ δ₃ : ℝ}
    (h3_nn : 0 ≤ δ₃) (h32 : δ₃ ≤ δ₂) (h21 : δ₂ ≤ δ₁) (h23 : 1 ≤ δ₂ + δ₃) :
    IsMinDegreeForcingTriple δ₁ δ₂ δ₃ :=
  isMinDegreeForcingTriple_of_gt (r := 1) (by decide) h3_nn h32 h21
    (le_trans (by norm_num) (le_trans h3_nn (le_trans h32 h21))) (by norm_num; exact h23)

/-! ### 3. Open Concluding Problems (Section 3) -/

/-- The set of all asymptotic minimum-degree forcing triples `(δ₁, δ₂, δ₃)` (Problem 3.1 of
Section 3). -/
def minDegreeForcingTriples : Set (ℝ × ℝ × ℝ) :=
  {p | IsMinDegreeForcingTriple p.1 p.2.1 p.2.2}

/-- Definitional equation for `minDegreeForcingTriples`. -/
lemma minDegreeForcingTriples_def :
    minDegreeForcingTriples = {p : ℝ × ℝ × ℝ | IsMinDegreeForcingTriple p.1 p.2.1 p.2.2} := by rfl

/-- Membership characterization for `minDegreeForcingTriples`. -/
@[simp, grind =]
lemma mem_minDegreeForcingTriples_iff (δ₁ δ₂ δ₃ : ℝ) :
    (δ₁, δ₂, δ₃) ∈ minDegreeForcingTriples ↔ IsMinDegreeForcingTriple δ₁ δ₂ δ₃ := by rfl

/-- Summary of the known positive and negative regions in `minDegreeForcingTriples` from Theorem 1.4
and `turanTemplate`: for `2 ≤ r`, triples with `1 - 1/r ≤ δ₁` and `2/(r+1) ≤ δ₂ + δ₃` belong to
`minDegreeForcingTriples`, while triples with `δ₁ < 1 - 1/r` and `δ₂, δ₃ < 1/r` do not. -/
theorem mem_and_notMem_minDegreeForcingTriples {r : ℕ} (hr : 2 ≤ r) {δ₁ δ₂ δ₃ : ℝ}
    (h3_nn : 0 ≤ δ₃) (h32 : δ₃ ≤ δ₂) (h21 : δ₂ ≤ δ₁) :
    (1 - (1 : ℝ) / r ≤ δ₁ ∧ 2 / ((r : ℝ) + 1) ≤ δ₂ + δ₃ →
      (δ₁, δ₂, δ₃) ∈ minDegreeForcingTriples) ∧
    (δ₁ < 1 - (1 : ℝ) / r ∧ δ₂ < (1 : ℝ) / r ∧ δ₃ < (1 : ℝ) / r →
      (δ₁, δ₂, δ₃) ∉ minDegreeForcingTriples) :=
  ⟨fun ⟨h1, h23⟩ ↦ isMinDegreeForcingTriple_of_gt (by omega) h3_nn h32 h21 h1 h23,
    fun ⟨h1, h2, h3⟩ ↦ not_isMinDegreeForcingTriple_of_lt hr h1 h2 h3⟩

/-- Question  at fixed integer parameter `r ≥ 2`: does there exist `ε > 0`
such that every Gallai `3`-colouring template on `Fin n` with `δ(G₁) ≥ δ(G₂) ≥ δ(G₃) > 0`,
`δ(G₁) > ((r - 1)/r) n`, and `δ(G₂) > n/(r + 1)` satisfies
`δ(G₂) + δ(G₃) ≤ (1 - ε) * (2 n / (r + 1))`? -/
def StabilityQuestionFor (r : ℕ) : Prop :=
  2 ≤ r ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ ⦃n : ℕ⦄ (G : ColouringTemplate (Fin n) 3)
        [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
        G.IsGallai → 0 < (G 2).minDegree → (G 2).minDegree ≤ (G 1).minDegree →
          (G 1).minDegree ≤ (G 0).minDegree →
          ((r : ℝ) - 1) / r * n < (G 0).minDegree →
          (n : ℝ) / (r + 1) < (G 1).minDegree →
          ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ (1 - ε) * (2 * n / (r + 1))

/-- Definitional equation for `StabilityQuestionFor`. -/
lemma stabilityQuestionFor_def (r : ℕ) :
    StabilityQuestionFor r =
      (2 ≤ r ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ ⦃n : ℕ⦄ (G : ColouringTemplate (Fin n) 3)
            [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
            G.IsGallai → 0 < (G 2).minDegree → (G 2).minDegree ≤ (G 1).minDegree →
              (G 1).minDegree ≤ (G 0).minDegree →
              ((r : ℝ) - 1) / r * n < (G 0).minDegree →
              (n : ℝ) / (r + 1) < (G 1).minDegree →
              ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ (1 - ε) * (2 * n / (r + 1))) := by rfl

/-- Logical characterization for `StabilityQuestionFor`. -/
@[simp]
lemma stabilityQuestionFor_iff (r : ℕ) :
    StabilityQuestionFor r ↔
      (2 ≤ r ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ ⦃n : ℕ⦄ (G : ColouringTemplate (Fin n) 3)
            [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
            G.IsGallai → 0 < (G 2).minDegree → (G 2).minDegree ≤ (G 1).minDegree →
              (G 1).minDegree ≤ (G 0).minDegree →
              ((r : ℝ) - 1) / r * n < (G 0).minDegree →
              (n : ℝ) / (r + 1) < (G 1).minDegree →
              ((G 1).minDegree + (G 2).minDegree : ℝ) ≤ (1 - ε) * (2 * n / (r + 1))) := by rfl

/-- Full statement of Question  across all `r ≥ 2`. -/
def StabilityQuestion : Prop :=
  ∀ r : ℕ, 2 ≤ r → StabilityQuestionFor r

/-- Definitional equation for `StabilityQuestion`. -/
lemma stabilityQuestion_def :
    StabilityQuestion = ∀ r : ℕ, 2 ≤ r → StabilityQuestionFor r := by rfl

/-- Logical characterization for `StabilityQuestion`. -/
@[simp]
lemma stabilityQuestion_iff :
    StabilityQuestion ↔ ∀ r : ℕ, 2 ≤ r → StabilityQuestionFor r := by rfl

namespace ColouringTemplate

/-- `G` contains `k` vertex-disjoint rainbow triangles if there exists an injective map
`f : Fin k × Fin 3 ↪ V` whose `k` triples each form a rainbow triangle in `G`. -/
def ContainsDisjointRainbowTriangles {V : Type u} (G : ColouringTemplate V 3) (k : ℕ) : Prop :=
  ∃ f : Fin k × Fin 3 ↪ V, ∀ t : Fin k,
    (G 0).Adj (f (t, 0)) (f (t, 1)) ∧
      (G 1).Adj (f (t, 1)) (f (t, 2)) ∧
      (G 2).Adj (f (t, 0)) (f (t, 2))

/-- Definitional equation for `ColouringTemplate.ContainsDisjointRainbowTriangles`. -/
lemma containsDisjointRainbowTriangles_def {V : Type u} (G : ColouringTemplate V 3) (k : ℕ) :
    G.ContainsDisjointRainbowTriangles k =
      (∃ f : Fin k × Fin 3 ↪ V, ∀ t : Fin k,
        (G 0).Adj (f (t, 0)) (f (t, 1)) ∧
          (G 1).Adj (f (t, 1)) (f (t, 2)) ∧
          (G 2).Adj (f (t, 0)) (f (t, 2))) := by rfl

/-- Logical characterization for `ColouringTemplate.ContainsDisjointRainbowTriangles`. -/
@[simp, grind =]
lemma containsDisjointRainbowTriangles_iff {V : Type u} (G : ColouringTemplate V 3) (k : ℕ) :
    G.ContainsDisjointRainbowTriangles k ↔
      ∃ f : Fin k × Fin 3 ↪ V, ∀ t : Fin k,
        (G 0).Adj (f (t, 0)) (f (t, 1)) ∧
          (G 1).Adj (f (t, 1)) (f (t, 2)) ∧
          (G 2).Adj (f (t, 0)) (f (t, 2)) := by rfl

/-- Containment of a single disjoint rainbow triangle is equivalent to `ContainsRainbowTriangle`. -/
theorem containsDisjointRainbowTriangles_one_iff {V : Type u} (G : ColouringTemplate V 3) :
    G.ContainsDisjointRainbowTriangles 1 ↔ G.ContainsRainbowTriangle := by
  rw [containsDisjointRainbowTriangles_iff, containsRainbowTriangle_three_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f (0, 0), f (0, 1), f (0, 2), hf 0⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    have huv_ne : u ≠ v := (G 0).ne_of_adj huv
    have hvw_ne : v ≠ w := (G 1).ne_of_adj hvw
    have huw_ne : u ≠ w := (G 2).ne_of_adj huw
    let g : Fin 1 × Fin 3 → V
      | (_, 0) => u
      | (_, 1) => v
      | (_, 2) => w
    have hg_inj : Function.Injective g := by
      rintro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ h
      fin_cases t₁; fin_cases t₂; fin_cases j₁ <;> fin_cases j₂ <;> dsimp [g] at h
      all_goals first
        | rfl
        | exact (huv_ne h).elim
        | exact (huw_ne h).elim
        | exact (huv_ne h.symm).elim
        | exact (hvw_ne h).elim
        | exact (huw_ne h.symm).elim
        | exact (hvw_ne h.symm).elim
    exact ⟨⟨g, hg_inj⟩, fun t ↦ by fin_cases t; exact ⟨huv, hvw, huw⟩⟩

/-- Containing `k > 0` vertex-disjoint rainbow triangles implies `ContainsRainbowTriangle`. -/
theorem containsRainbowTriangle_of_containsDisjointRainbowTriangles_pos {V : Type u}
    (G : ColouringTemplate V 3) {k : ℕ} (hk : 0 < k) (h : G.ContainsDisjointRainbowTriangles k) :
    G.ContainsRainbowTriangle := by
  rw [containsRainbowTriangle_three_iff]
  obtain ⟨f, hf⟩ := (containsDisjointRainbowTriangles_iff G k).mp h
  let t₀ : Fin k := ⟨0, hk⟩
  exact ⟨f (t₀, 0), f (t₀, 1), f (t₀, 2), hf t₀⟩

end ColouringTemplate

/-- A triple `(δ₁, δ₂, δ₃)` with `δ₃ ≤ δ₂ ≤ δ₁` forces a rainbow triangle factor (Question 3.3 of
Section 3) if for all sufficiently large `n`, every `3 * n`-vertex template `G` with
`δ(G_i) > δ_i (3n)` contains `n` vertex-disjoint rainbow triangles. -/
def IsRainbowTriangleFactorTriple (δ₁ δ₂ δ₃ : ℝ) : Prop :=
  δ₃ ≤ δ₂ ∧ δ₂ ≤ δ₁ ∧
    ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ∀ (G : ColouringTemplate (Fin (3 * n)) 3)
        [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
        δ₁ * (3 * n : ℕ) < (G 0).minDegree →
          δ₂ * (3 * n : ℕ) < (G 1).minDegree →
          δ₃ * (3 * n : ℕ) < (G 2).minDegree →
          G.ContainsDisjointRainbowTriangles n

/-- Definitional equation for `IsRainbowTriangleFactorTriple`. -/
lemma isRainbowTriangleFactorTriple_def (δ₁ δ₂ δ₃ : ℝ) :
    IsRainbowTriangleFactorTriple δ₁ δ₂ δ₃ =
      (δ₃ ≤ δ₂ ∧ δ₂ ≤ δ₁ ∧
        ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
          ∀ (G : ColouringTemplate (Fin (3 * n)) 3)
            [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
            δ₁ * (3 * n : ℕ) < (G 0).minDegree →
              δ₂ * (3 * n : ℕ) < (G 1).minDegree →
              δ₃ * (3 * n : ℕ) < (G 2).minDegree →
              G.ContainsDisjointRainbowTriangles n) := by rfl

/-- Logical characterization for `IsRainbowTriangleFactorTriple`. -/
@[simp]
lemma isRainbowTriangleFactorTriple_iff (δ₁ δ₂ δ₃ : ℝ) :
    IsRainbowTriangleFactorTriple δ₁ δ₂ δ₃ ↔
      δ₃ ≤ δ₂ ∧ δ₂ ≤ δ₁ ∧
        ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
          ∀ (G : ColouringTemplate (Fin (3 * n)) 3)
            [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
            δ₁ * (3 * n : ℕ) < (G 0).minDegree →
              δ₂ * (3 * n : ℕ) < (G 1).minDegree →
              δ₃ * (3 * n : ℕ) < (G 2).minDegree →
              G.ContainsDisjointRainbowTriangles n := by rfl

/-- Every rainbow triangle-factor forcing triple forces a rainbow triangle on all sufficiently
large vertex counts divisible by `3`. -/
theorem containsRainbowTriangle_of_isRainbowTriangleFactorTriple {δ₁ δ₂ δ₃ : ℝ}
    (h : IsRainbowTriangleFactorTriple δ₁ δ₂ δ₃) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ∀ (G : ColouringTemplate (Fin (3 * n)) 3)
        [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj],
        δ₁ * (3 * n : ℕ) < (G 0).minDegree →
          δ₂ * (3 * n : ℕ) < (G 1).minDegree →
          δ₃ * (3 * n : ℕ) < (G 2).minDegree →
          G.ContainsRainbowTriangle := by
  obtain ⟨_, _, N₀, hforce⟩ := (isRainbowTriangleFactorTriple_iff δ₁ δ₂ δ₃).mp h
  refine ⟨max N₀ 1, le_max_right _ _, fun n hn G _ _ _ h1 h2 h3 ↦ ?_⟩
  exact ColouringTemplate.containsRainbowTriangle_of_containsDisjointRainbowTriangles_pos G
    (lt_of_lt_of_le (by decide) (le_trans (le_max_right _ _) hn))
    (hforce (le_trans (le_max_left _ _) hn) G h1 h2 h3)

/-! ### 4. Joint Intended-Domain Non-Vacuity and Exact Sharpness Witnesses -/

/-- Joint intended-domain non-vacuity witness for Theorem 1.4 (`turanTemplate (r + 1) n`): for
all `1 ≤ r`, `r * r < n`, and `2 * (r + 1) ≤ n`, `turanTemplate (r + 1) n` jointly satisfies
every hypothesis of `minDegree_add_le_and_le_of_not_containsRainbowTriangle` and its conclusions
hold within `< 4` of `2 * n / (r + 1)`. -/
theorem theorem_forcing_min_degrees_turan_witness {r n : ℕ} (hr : 1 ≤ r) (hn_deg : r * r < n)
    (hn_pos : 2 * (r + 1) ≤ n) :
    ¬ (turanTemplate (r + 1) n).ContainsRainbowTriangle ∧
      (1 - (1 : ℝ) / r) * Fintype.card (Fin n) < ((turanTemplate (r + 1) n) 0).minDegree ∧
      0 < ((turanTemplate (r + 1) n) 2).minDegree ∧
      ((turanTemplate (r + 1) n) 2).minDegree ≤ ((turanTemplate (r + 1) n) 1).minDegree ∧
      (((turanTemplate (r + 1) n) 1).minDegree +
        ((turanTemplate (r + 1) n) 2).minDegree : ℝ) ≤ 2 * Fintype.card (Fin n) / (r + 1) ∧
      (((turanTemplate (r + 1) n) 2).minDegree : ℝ) ≤ Fintype.card (Fin n) / (r + 1) := by
  obtain ⟨hgal, h0, h2_pos, h21, _, _, _⟩ := turanTemplate_succ_tightness hr hn_deg hn_pos
  have hno : ¬ (turanTemplate (r + 1) n).ContainsRainbowTriangle :=
    (ColouringTemplate.isGallai_iff _).mp hgal
  have h0' : (1 - (1 : ℝ) / r) * Fintype.card (Fin n) <
      ((turanTemplate (r + 1) n) 0).minDegree := by simpa only [Fintype.card_fin] using h0
  obtain ⟨hsum, hle⟩ := minDegree_add_le_and_le_of_not_containsRainbowTriangle
    (turanTemplate (r + 1) n) hno hr h0' h2_pos h21
  exact ⟨hno, h0', h2_pos, h21, hsum, hle⟩

/-- Joint non-vacuity and exact sharpness witness on a non-Turán `K_4`-block template: for every
`4 ≤ m`, `generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring (4 * m)`
jointly satisfies all hypotheses of Theorem 1.4 at `r = 3` and attains exact equality
`δ(G_2) + δ(G_3) = 2 * |V| / (3 + 1)` and `δ(G_3) = |V| / (3 + 1)` (explaining why
`δ(G_2) > |V| / (r + 1)` is essential in `StabilityQuestionFor 3`). -/
theorem theorem_forcing_min_degrees_topFinFour_sharpness {m : ℕ} (hm : 4 ≤ m) :
    ¬ (generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)).ContainsRainbowTriangle ∧
      (1 - (1 : ℝ) / (3 : ℕ)) * Fintype.card (Fin (4 * m)) <
        ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
          (4 * m)) 0).minDegree ∧
      0 < ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 2).minDegree ∧
      ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 2).minDegree ≤
        ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
          (4 * m)) 1).minDegree ∧
      (((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
          (4 * m)) 1).minDegree +
        ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
          (4 * m)) 2).minDegree : ℝ) = 2 * Fintype.card (Fin (4 * m)) / (3 + 1) ∧
      (((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 2).minDegree : ℝ) = Fintype.card (Fin (4 * m)) / (3 + 1) := by
  obtain ⟨_, _, hgal, hd0, hd1, hd2⟩ := generalTemplate_topFinFour_witness (m := m) (by omega)
  have hno : ¬ (generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
      (4 * m)).ContainsRainbowTriangle := (ColouringTemplate.isGallai_iff _).mp hgal
  have h0 : (1 - (1 : ℝ) / (3 : ℕ)) * Fintype.card (Fin (4 * m)) <
      ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 0).minDegree := by
    rw [Fintype.card_fin, hd0]
    have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hsub : ((3 * m - 1 : ℕ) : ℝ) = 3 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub, show ((4 * m : ℕ) : ℝ) = 4 * m by push_cast; ring]
    linarith
  have h2_pos : 0 < ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
      (4 * m)) 2).minDegree := by rw [hd2]; omega
  have h21 : ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
      (4 * m)) 2).minDegree ≤
      ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 1).minDegree := by rw [hd1, hd2]
  have hsum : (((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 1).minDegree +
      ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 2).minDegree : ℝ) = 2 * Fintype.card (Fin (4 * m)) / (3 + 1) := by
    rw [Fintype.card_fin, hd1, hd2]
    push_cast
    ring
  have hle : (((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
      (4 * m)) 2).minDegree : ℝ) = Fintype.card (Fin (4 * m)) / (3 + 1) := by
    rw [Fintype.card_fin, hd2]
    push_cast
    ring
  exact ⟨hno, h0, h2_pos, h21, hsum, hle⟩

end Papers.arxiv_2305_12772
