module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cembrano, Svenja M. Griesbach,
   Maximilian J. Stahlberg, "Deterministic Impartial Selection with Weights", arXiv:2310.14991,
   https://arxiv.org/abs/2310.14991, DOI: https://doi.org/10.1145/3677177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14991.Assignment
public import Papers.arxiv_2310_14991.Defs
public import Papers.arxiv_2310_14991.PartitionSystems
public import Papers.arxiv_2310_14991.Selection

import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

This module provides concrete, non-degenerate intended-domain witnesses confirming that the
hypotheses of every main theorem and lemma in `Papers.arxiv_2310_14991` are jointly inhabited
on genuine multi-agent instances from the paper:

- `n = 9, k = 6, b = 3` (Figures 2 and 3 of `arXiv:2310.14991`): witnesses `lemma_graph`,
  `lemma_partitions`, `lemma_bound_nice`, `theorem_main` (yielding `\alpha = 1/3`), and
  `theorem_tightness`.
- `n = 8, k = 7` (odd `k` requiring padding to `\tilde{n} = 9, \tilde{k} = 6`): witnesses
  `theorem_main` and `lemma_bounds_extension` (yielding `\alpha = 2/7`).
- `n = 16, m = 2, k = 8, b = 4` (`K_{4,4}` from Figure 1(d)): witnesses
  `lemma_bound_nice_assignment` and `theorem_assignment` (yielding `\alpha = 1/8`).
- `n = 22, m = 2, k = 11` (smallest odd-`k` assignment instance with `m = 2` requiring padding
  to `\tilde{n} = 25, \tilde{k} = 10`): witnesses `theorem_assignment` and
  `lemma_bounds_extension_assignment` (yielding `\alpha = 1/11`).
- `MultiHypergraph.regularCycleWitness` and `MultiHypergraph.parallelTriangleWitness`: positive
  and negative witnesses separating `IsLinear` and `IsSimpleHypergraph` in `lemma_simple_dual`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2310_14991

/-- Non-vacuity witness for Lemma 3.1 (`lemma_simple_dual`): the `3`-cycle multi-hypergraph
(`MultiHypergraph.regularCycleWitness`) is `2`-regular and linear, and its dual is simple;
the parallel-edge multi-hypergraph (`MultiHypergraph.parallelTriangleWitness`) fails linearity. -/
theorem witness_lemma_simple_dual :
    (MultiHypergraph.regularCycleWitness.IsRegular 2 ∧
        IsLinear MultiHypergraph.regularCycleWitness ∧
        IsSimpleHypergraph MultiHypergraph.regularCycleWitness.dual) ∧
      ¬ IsLinear MultiHypergraph.parallelTriangleWitness := by
  have hreg := MultiHypergraph.regularCycleWitness_spec.2.1
  have hlin : IsLinear MultiHypergraph.regularCycleWitness := by
    rw [isLinear_iff_unique_common_vert]
    obtain ⟨_, _, h0, h1, h2⟩ := MultiHypergraph.regularCycleWitness_def
    have hinc : ∀ e : Fin 3, MultiHypergraph.regularCycleWitness.inc e =
        match e with | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2} := fun e ↦ by
      fin_cases e
      · exact h0
      · exact h1
      · exact h2
    intro e₁ _ e₂ _ hne v₁ hv₁₁ v₂ hv₂₁ hv₁₂ hv₂₂
    rw [hinc e₁] at hv₁₁ hv₂₁
    rw [hinc e₂] at hv₁₂ hv₂₂
    revert e₁ e₂ v₁ v₂ hne hv₁₁ hv₂₁ hv₁₂ hv₂₂
    decide
  have hnot_lin : ¬ IsLinear MultiHypergraph.parallelTriangleWitness := by
    rw [isLinear_iff_unique_common_vert]
    intro h
    have h01 := h 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1) (by decide)
      0 (by decide) 1 (by decide) (by decide) (by decide)
    exact (by decide : (0 : Fin 3) ≠ 1) h01
  exact ⟨⟨hreg, hlin, (lemma_simple_dual _).mp ⟨hreg, hlin⟩⟩, hnot_lin⟩

/-- Non-vacuity witness for Lemma 3.2, Lemma 3.3, Lemma 4.2, Theorem 4.1, and Theorem 4.4 on the
paper's running example `n = 9, k = 6, b = 3` (Figures 2 and 3), yielding guarantee `1 / 3` and
tightness at `1 / 3 + 1 / 10`. -/
theorem witness_selection_nine_six :
    let G := bipartiteRegularGraph 6 3
    (Fintype.card (Fin 6) = 6 ∧ G.IsBipartite ∧ G.IsRegularOfDegree 3 ∧ #G.edgeFinset = 9) ∧
      Nonempty (PartitionSystem (Fin 9) 6 3) ∧
      (∃ f : SelectionMechanism 9 6, f.IsImpartial ∧ f.IsAlphaOptimal (1 / 3)) ∧
      ¬ (selectMech (n := 9) (k := 6) (b := 3) (by omega) (by omega) (by omega) (by omega)
          (by omega)).IsAlphaOptimal (1 / 3 + 1 / 10) := by
  have hgraph := lemma_graph (b := 3) (k := 6) (n := 9) (by omega) (by omega) (by omega)
  have hpart := lemma_partitions (n := 9) (k := 6) (b := 3) (by omega) (by omega) (by omega)
    (Fintype.card_fin 9)
  have hsqrt : 2 * Real.sqrt (9 : ℝ) ≤ ((6 - 6 % 2 : ℕ) : ℝ) := by
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    norm_num
  obtain ⟨f, hf_imp, hf_opt⟩ := theorem_main (n := 9) (k := 6) (by omega) (by omega) hsqrt
  have hceil : Nat.ceil ((2 * (9 : ℝ)) / ((6 - 6 % 2 : ℕ) : ℝ)) = 3 := by
    norm_num
  have hα : (((6 - 6 % 2 : ℕ) : ℝ) /
      ((6 : ℝ) * (Nat.ceil ((2 * (9 : ℝ)) / ((6 - 6 % 2 : ℕ) : ℝ)) : ℝ))) = 1 / 3 := by
    rw [hceil]
    norm_num
  have hf_opt' : f.IsAlphaOptimal (1 / 3) := by
    simpa only [Nat.cast_ofNat, hα] using hf_opt
  have htight := theorem_tightness (n := 9) (k := 6) (b := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (ε := 1 / 10) (by norm_num)
  exact ⟨hgraph, hpart, ⟨f, hf_imp, hf_opt'⟩, by simpa using htight⟩

/-- Non-vacuity witness for Theorem 4.1 and Lemma 4.3 on odd `k = 7, n = 8` (padded to
`\tilde{n} = 9, \tilde{k} = 6`), yielding an impartial `(2 / 7)`-optimal `(8, 7)`-selection
mechanism. -/
theorem witness_selection_odd_eight_seven :
    ∃ f : SelectionMechanism 8 7, f.IsImpartial ∧ f.IsAlphaOptimal (2 / 7) := by
  have hsqrt : 2 * Real.sqrt (8 : ℝ) ≤ ((7 - 7 % 2 : ℕ) : ℝ) := by
    have h8 : Real.sqrt (8 : ℝ) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    norm_num
    linarith
  obtain ⟨f, hf_imp, hf_opt⟩ := theorem_main (n := 8) (k := 7) (by omega) (by omega) hsqrt
  have hceil : Nat.ceil ((2 * (8 : ℝ)) / ((7 - 7 % 2 : ℕ) : ℝ)) = 3 := by
    refine le_antisymm ?_ ?_
    · exact Nat.ceil_le.mpr (by norm_num)
    · have hlt : (2 : ℝ) < (2 * (8 : ℝ)) / ((7 - 7 % 2 : ℕ) : ℝ) := by norm_num
      have hceil_gt : (2 : ℝ) < (Nat.ceil ((2 * (8 : ℝ)) / ((7 - 7 % 2 : ℕ) : ℝ)) : ℝ) :=
        lt_of_lt_of_le hlt (Nat.le_ceil _)
      have hnat : 2 < Nat.ceil ((2 * (8 : ℝ)) / ((7 - 7 % 2 : ℕ) : ℝ)) := by exact_mod_cast hceil_gt
      omega
  have hα : (((7 - 7 % 2 : ℕ) : ℝ) /
      ((7 : ℝ) * (Nat.ceil ((2 * (8 : ℝ)) / ((7 - 7 % 2 : ℕ) : ℝ)) : ℝ))) = 2 / 7 := by
    rw [hceil]
    norm_num
  exact ⟨f, hf_imp, by simpa only [Nat.cast_ofNat, hα] using hf_opt⟩

/-- Non-vacuity witness for Lemma 5.2 and Theorem 5.1 on `n = 16, m = 2, k = 8, b = 4`
(corresponding to `K_{4, 4}` in Figure 1(d)), yielding an impartial `(1 / 8)`-optimal
`(16, 2, 8)`-assignment mechanism. -/
theorem witness_assignment_sixteen_two_eight :
    ∃ f : AssignmentMechanism 16 2 8, f.IsImpartial ∧ f.IsAlphaOptimal (1 / 8) := by
  have hsqrt : 2 * Real.sqrt (16 : ℝ) ≤ ((8 - 8 % 2 : ℕ) : ℝ) := by
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    norm_num
  obtain ⟨f, hf_imp, hf_opt⟩ :=
    theorem_assignment (n := 16) (m := 2) (k := 8) (by omega) (by omega) (by omega) hsqrt
  have hceil : Nat.ceil ((2 * (16 : ℝ)) / ((8 - 8 % 2 : ℕ) : ℝ)) = 4 := by
    norm_num
  have hα : (((8 - 8 % 2 : ℕ) : ℝ) /
      (2 * (8 : ℝ) * (Nat.ceil ((2 * (16 : ℝ)) / ((8 - 8 % 2 : ℕ) : ℝ)) : ℝ))) = 1 / 8 := by
    rw [hceil]
    norm_num
  exact ⟨f, hf_imp, by simpa only [Nat.cast_ofNat, hα] using hf_opt⟩

/-- Non-vacuity witness for Theorem 5.1 and Lemma 5.3 on odd `k = 11, m = 2, n = 22` (padded to
`\tilde{n} = 25, \tilde{k} = 10`), yielding an impartial `(1 / 11)`-optimal `(22, 2, 11)`-assignment
mechanism. -/
theorem witness_assignment_odd_twentytwo_two_eleven :
    ∃ f : AssignmentMechanism 22 2 11, f.IsImpartial ∧ f.IsAlphaOptimal (1 / 11) := by
  have hsqrt : 2 * Real.sqrt (22 : ℝ) ≤ ((11 - 11 % 2 : ℕ) : ℝ) := by
    have h22 : Real.sqrt (22 : ℝ) ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    norm_num
    linarith
  obtain ⟨f, hf_imp, hf_opt⟩ :=
    theorem_assignment (n := 22) (m := 2) (k := 11) (by omega) (by omega) (by omega) hsqrt
  have hceil : Nat.ceil ((2 * (22 : ℝ)) / ((11 - 11 % 2 : ℕ) : ℝ)) = 5 := by
    refine le_antisymm ?_ ?_
    · exact Nat.ceil_le.mpr (by norm_num)
    · have hlt : (4 : ℝ) < (2 * (22 : ℝ)) / ((11 - 11 % 2 : ℕ) : ℝ) := by norm_num
      have hceil_gt : (4 : ℝ) < (Nat.ceil ((2 * (22 : ℝ)) / ((11 - 11 % 2 : ℕ) : ℝ)) : ℝ) :=
        lt_of_lt_of_le hlt (Nat.le_ceil _)
      have hnat : 4 < Nat.ceil ((2 * (22 : ℝ)) / ((11 - 11 % 2 : ℕ) : ℝ)) := by
        exact_mod_cast hceil_gt
      omega
  have hα : (((11 - 11 % 2 : ℕ) : ℝ) /
      (2 * (11 : ℝ) * (Nat.ceil ((2 * (22 : ℝ)) / ((11 - 11 % 2 : ℕ) : ℝ)) : ℝ))) = 1 / 11 := by
    rw [hceil]
    norm_num
  exact ⟨f, hf_imp, by simpa only [Nat.cast_ofNat, hα] using hf_opt⟩

end Papers.arxiv_2310_14991
