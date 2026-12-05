module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, Mohammad Farrokhi Derakhshandeh
   Ghouchan, "Explicit formulas for matrices associated to ladder, circular ladder, and Mobius
   ladder graphs", arXiv:2306.10497, https://arxiv.org/abs/2306.10497v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10497.Sequences
public import Papers.arxiv_2306_10497.Graphs
public import Papers.arxiv_2306_10497.LadderSpanningTrees
public import Papers.arxiv_2306_10497.Ladder
public import Papers.arxiv_2306_10497.CircularLadder
public import Papers.arxiv_2306_10497.CircularLadderSpanningTrees
public import Papers.arxiv_2306_10497.MobiusLadder

/-!
# Source Discrepancy Counterexamples for `arXiv:2306.10497`

This module formalizes explicit counterexamples on the canonical graph and electrical-network
carriers for the compiled-source discrepancies in `main.tex`
(`arXiv:2306.10497v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Recorded discrepancies

1. **Unordered resistance-distance statement on `L_n`** (`main.tex:339-342`): the stated display
omits the ordering
   condition `i ≤ j` assumed in the proof (`main.tex:344`). At `n = 2`, `u_2^+` (`(1, true)`)
   and `u_1^+` (`(0, true)`), `ladder_resistance_unordered_counterexample` shows that
   `R_eff = 3 / 4` whereas the literal unordered formula evaluates to `-1 / 4`.
2. **Kirchhoff-index left-hand side typo** (`main.tex:775-778`): for `n ≥ 3`, the corollary
prints `Kf(CL_n)` on the
   left-hand side in place of `Kf(M_n)`. At `n = 3`, `mobius_kirchhoff_cl_typo_counterexample`
   shows `Kf(CL_3) = 47 / 5` whereas the right-hand side equals `Kf(M_3) = 9`.
3. **Proof-step typographical displays** (`main.tex:490` and `main.tex:573`):
   - In the proof of Theorem `\label{circular ladder: spanning trees}` (`main.tex:490`), the
     intermediate display writes `(1/2) n (a_{n+1} - a_n - 2)` in place of
     `(1/2) n (a_{n+1} + a_n - 2)`. At `n = 3`,
     `circularLadder_spanningTreeCount_proof_typo_counterexample` verifies `s(CL_3) = 75 ≠ 42`.
   - In the proof of the odd/even spanning-tree ratio corollary (`main.tex:573`), the even-case
     (`n = 2k`) display writes denominator `s_{k+1} - s_k` in place of `s_{k+1} - s_{k-1}`.
     At `k = 1`, `circularLadder_even_ratio_proof_typo_counterexample` verifies `3 / 2 ≠ 2`.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork SimpleGraph

private lemma seqA_four : seqA 4 = 41 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, seqA_add_two, seqA_three, seqA_two]
  norm_num

private lemma ladderSimpleGraph_two_connected : (ladderSimpleGraph 2).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach : ∀ x : LadderVertex 2, (ladderSimpleGraph 2).Reachable x (0, true) := by
    intro ⟨i, b⟩
    have hspoke : ∀ k : Fin 2, (ladderSimpleGraph 2).Adj (k, false) (k, true) := fun k ↦
      (ladderSimpleGraph_adj 2 _ _).mpr (.inr ⟨rfl, Bool.false_ne_true⟩)
    have hrim : (ladderSimpleGraph 2).Adj ((1 : Fin 2), true) ((0 : Fin 2), true) :=
      (ladderSimpleGraph_adj 2 _ _).mpr (.inl ⟨by decide, rfl⟩)
    fin_cases i <;> cases b
    · exact SimpleGraph.Adj.reachable (hspoke 0)
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (hspoke 1)).trans (SimpleGraph.Adj.reachable hrim)
    · exact SimpleGraph.Adj.reachable hrim
  exact (hreach u).trans (hreach v).symm

private lemma circularLadderSimpleGraph_three_connected :
    (circularLadderSimpleGraph 3).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach : ∀ x : CircularLadderVertex 3,
      (circularLadderSimpleGraph 3).Reachable x (0, true) := by
    intro ⟨i, b⟩
    have hspoke : ∀ k : Fin 3, (circularLadderSimpleGraph 3).Adj (k, false) (k, true) := fun k ↦
      (circularLadderSimpleGraph_adj 3 _ _).mpr (.inr ⟨rfl, Bool.false_ne_true⟩)
    have h10 : (circularLadderSimpleGraph 3).Adj ((1 : Fin 3), true) ((0 : Fin 3), true) :=
      (circularLadderSimpleGraph_adj 3 _ _).mpr (.inl ⟨by decide, rfl⟩)
    have h20 : (circularLadderSimpleGraph 3).Adj ((2 : Fin 3), true) ((0 : Fin 3), true) :=
      (circularLadderSimpleGraph_adj 3 _ _).mpr (.inl ⟨by decide, rfl⟩)
    fin_cases i <;> cases b
    · exact SimpleGraph.Adj.reachable (hspoke 0)
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (hspoke 1)).trans (SimpleGraph.Adj.reachable h10)
    · exact SimpleGraph.Adj.reachable h10
    · exact (SimpleGraph.Adj.reachable (hspoke 2)).trans (SimpleGraph.Adj.reachable h20)
    · exact SimpleGraph.Adj.reachable h20
  exact (hreach u).trans (hreach v).symm

/-- Counterexample on `L_2` showing that the unordered resistance-distance formula fails without
the `i ≤ j` ordering condition: at `u_2^+` (`(1, true)`) and `u_1^+` (`(0, true)`), the true
effective resistance is `3 / 4`, whereas the unordered expression evaluates to `-1 / 4`. -/
theorem ladder_resistance_unordered_counterexample :
    let rhs : ℝ :=
      ((ladderSimpleGraph 2).dist (1, true) (0, true) : ℝ) / 2 -
        1 * ((seqA (1 + 1) * seqA (2 - 0) : ℤ) : ℝ) / (2 * (seqS 2 : ℝ)) +
        ((((ladderMultigraph 2).contractEdges {Sum.inl (1 : Fin 2)}).spanningTreeCount : ℝ) +
          (((ladderMultigraph 2).contractEdges {Sum.inl (0 : Fin 2)}).spanningTreeCount : ℝ)) /
          (4 * (seqS 2 : ℝ))
    (ladderNet 2).Connected ∧
      (ladderSimpleGraph 2).Connected ∧
      (ladderSimpleGraph 2).dist (1, true) (0, true) = 1 ∧
      (ladderNet 2).effectiveResistance (1, true) (0, true) = 3 / 4 ∧
      (ladderSimpleGraph 2).effectiveResistance 1 (1, true) (0, true) = 3 / 4 ∧
      rhs = -1 / 4 ∧
      (ladderNet 2).effectiveResistance (1, true) (0, true) ≠ rhs ∧
      (ladderSimpleGraph 2).effectiveResistance 1 (1, true) (0, true) ≠ rhs := by
  intro rhs
  have hdist : (ladderSimpleGraph 2).dist (1, true) (0, true) = 1 := by
    rw [ladderSimpleGraph_dist_true 2 1 0]
    rfl
  have hc1 : (((ladderMultigraph 2).contractEdges {Sum.inl (1 : Fin 2)}).spanningTreeCount : ℝ) =
      3 := by
    rw [ladder_contract_spoke_spanningTreeCount_real (by omega : 1 ≤ 2) 1]
    change (seqA (1 + 1) : ℝ) * (seqA (2 - 1) : ℝ) = 3
    rw [seqA_two, seqA_one]
    norm_num
  have hc0 : (((ladderMultigraph 2).contractEdges {Sum.inl (0 : Fin 2)}).spanningTreeCount : ℝ) =
      3 := by
    rw [ladder_contract_spoke_spanningTreeCount_real (by omega : 1 ≤ 2) 0]
    change (seqA (0 + 1) : ℝ) * (seqA (2 - 0) : ℝ) = 3
    rw [seqA_one, seqA_two]
    norm_num
  have hres : (ladderNet 2).effectiveResistance (1, true) (0, true) = 3 / 4 := by
    rw [ladder_effectiveResistance (by omega : 1 ≤ 2) 1 0 true true, hc1, hc0]
    change ((max 1 0 - min 1 0 : ℕ) : ℝ) / 2 -
        (if (true : Bool) = true then (1 : ℝ) else -1) *
          ((seqA (min 1 0 + 1) * seqA (2 - max 1 0) : ℤ) : ℝ) / (2 * (seqS 2 : ℝ)) +
        ((3 : ℝ) + 3) / (4 * (seqS 2 : ℝ)) = 3 / 4
    rw [show min 1 0 = 0 by rfl, show max 1 0 = 1 by rfl, seqA_one, seqS_two]
    norm_num
  have hsres : (ladderSimpleGraph 2).effectiveResistance 1 (1, true) (0, true) = 3 / 4 := by
    rw [← ladderResistance_eq_simple 2 (1, true) (0, true), hres]
  have hrhs : rhs = -1 / 4 := by
    dsimp only [rhs]
    rw [hdist, hc1, hc0, seqA_two, seqS_two]
    norm_num
  refine ⟨ladderNet_connected (by omega : 1 ≤ 2), ladderSimpleGraph_two_connected, hdist, hres,
    hsres, hrhs, ?_, ?_⟩
  · rw [hres, hrhs]
    norm_num
  · rw [hsres, hrhs]
    norm_num

/-- Counterexample at `n = 3` showing that the Kirchhoff-index corollary prints `Kf(CL_n)` on the
left-hand side where `Kf(M_n)` is intended: `Kf(CL_3) = 47 / 5`, whereas the stated right-hand
side evaluates to `Kf(M_3) = 9`. -/
theorem mobius_kirchhoff_cl_typo_counterexample :
    (circularLadderNet 3).Connected ∧
      (circularLadderSimpleGraph 3).Connected ∧
      (circularLadderNet 3).kirchhoffIndex = 47 / 5 ∧
      (circularLadderSimpleGraph 3).kirchhoffIndex = 47 / 5 ∧
      (3 : ℝ) ^ 2 * mlRatio 3 + (1 / 6 : ℝ) * 3 * (3 ^ 2 - 1) = 9 ∧
      (circularLadderNet 3).kirchhoffIndex ≠
        (3 : ℝ) ^ 2 * mlRatio 3 + (1 / 6 : ℝ) * 3 * (3 ^ 2 - 1) ∧
      (circularLadderSimpleGraph 3).kirchhoffIndex ≠
        (3 : ℝ) ^ 2 * mlRatio 3 + (1 / 6 : ℝ) * 3 * (3 ^ 2 - 1) ∧
      (mobiusLadderNet 3).kirchhoffIndex = 9 := by
  have hcl : (circularLadderNet 3).kirchhoffIndex = 47 / 5 := by
    rw [circularLadder_kirchhoffIndex (by omega : 1 ≤ 3), clRatio_def, seqA_four, seqA_three]
    norm_num
  have hcls : (circularLadderSimpleGraph 3).kirchhoffIndex = 47 / 5 := by
    rw [← circularLadderKirchhoff_eq_simple (by omega : 3 ≤ 3), hcl]
  have hml : (3 : ℝ) ^ 2 * mlRatio 3 + (1 / 6 : ℝ) * 3 * (3 ^ 2 - 1) = 9 := by
    rw [mlRatio_def, seqA_four, seqA_three]
    norm_num
  have hmob : (mobiusLadderNet 3).kirchhoffIndex = 9 := by
    rw [mobiusLadder_kirchhoffIndex (by omega : 1 ≤ 3), mlRatio_def, seqA_four, seqA_three]
    norm_num
  refine ⟨circularLadderNet_connected (by omega : 1 ≤ 3),
    circularLadderSimpleGraph_three_connected, hcl, hcls, hml, ?_, ?_, hmob⟩
  · rw [hcl, hml]
    norm_num
  · rw [hcls, hml]
    norm_num

/-- Counterexample at `n = 3` refuting the intermediate proof display
`s(CL_n) = (1 / 2) * n * (a_{n + 1} - a_n - 2)` (with `- a_n` in place of `+ a_n`):
`s(CL_3) = 75`, whereas the displayed expression evaluates to `42`. -/
theorem circularLadder_spanningTreeCount_proof_typo_counterexample :
    ((circularLadderMultigraph 3).spanningTreeCount : ℝ) = 75 ∧
      ((circularLadderSimpleGraph 3).spanningTreeCount : ℝ) = 75 ∧
      (3 : ℝ) / 2 * ((seqA (3 + 1) - seqA 3 - 2 : ℤ) : ℝ) = 42 ∧
      ((circularLadderMultigraph 3).spanningTreeCount : ℝ) ≠
        (3 : ℝ) / 2 * ((seqA (3 + 1) - seqA 3 - 2 : ℤ) : ℝ) := by
  have hcnt : ((circularLadderMultigraph 3).spanningTreeCount : ℝ) = 75 := by
    rw [circularLadder_spanningTreeCount_real 3, seqA_four, seqA_three]
    norm_num
  have hscnt : ((circularLadderSimpleGraph 3).spanningTreeCount : ℝ) = 75 := by
    rw [← circularLadderSpanningTreeCount_eq_simple (by omega : 3 ≤ 3), hcnt]
  have herr : (3 : ℝ) / 2 * ((seqA (3 + 1) - seqA 3 - 2 : ℤ) : ℝ) = 42 := by
    rw [seqA_four, seqA_three]
    norm_num
  refine ⟨hcnt, hscnt, herr, ?_⟩
  rw [hcnt, herr]
  norm_num

/-- Counterexample at `k = 1` (`n = 2`) refuting the even-case denominator `s_{k + 1} - s_k`
printed in the proof of the odd/even spanning-tree ratio corollary (in place of
`s_{k + 1} - s_{k - 1}`): the left-hand side equals `3 / 2`, whereas the printed right-hand
side equals `2`. -/
theorem circularLadder_even_ratio_proof_typo_counterexample :
    ((seqA (2 * 1 + 1) + seqA (2 * 1) - 2 : ℤ) : ℝ) /
        ((seqA (2 * 1 + 1) - seqA (2 * 1) : ℤ) : ℝ) = 3 / 2 ∧
      ((seqS (1 + 1) + 2 * seqS 1 + seqS (1 - 1) : ℤ) : ℝ) /
        ((seqS (1 + 1) - seqS 1 : ℤ) : ℝ) = 2 ∧
      ((seqA (2 * 1 + 1) + seqA (2 * 1) - 2 : ℤ) : ℝ) /
          ((seqA (2 * 1 + 1) - seqA (2 * 1) : ℤ) : ℝ) ≠
        ((seqS (1 + 1) + 2 * seqS 1 + seqS (1 - 1) : ℤ) : ℝ) /
          ((seqS (1 + 1) - seqS 1 : ℤ) : ℝ) := by
  have hlhs :
      ((seqA (2 * 1 + 1) + seqA (2 * 1) - 2 : ℤ) : ℝ) /
        ((seqA (2 * 1 + 1) - seqA (2 * 1) : ℤ) : ℝ) = 3 / 2 := by
    rw [seqA_three, seqA_two]
    norm_num
  have hrhs :
      ((seqS (1 + 1) + 2 * seqS 1 + seqS (1 - 1) : ℤ) : ℝ) /
        ((seqS (1 + 1) - seqS 1 : ℤ) : ℝ) = 2 := by
    rw [seqS_two, seqS_one, seqS_zero]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Papers.arxiv_2306_10497
