module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "Harmonic-Arithmetic Index of (Molecular) Trees",
   arXiv:2302.11099, https://arxiv.org/abs/2302.11099. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11099.Defs
public import Papers.arxiv_2302_11099.TreeExtremals
public import PaperLib.Combinatorics.SimpleGraph.PanDiamondFree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Counterexamples for Statement Discrepancies

Formalizes counterexamples under standard Lean axioms for the two statement discrepancies in
`CM-Template.tex` (`arXiv:2302.11099`):
1. Corollary 2.1 (, lines 326--328), which states that for every `n ≥ 4`,
   among all connected graphs on `n` vertices, only the regular graphs attain the largest
   harmonic-arithmetic (HA) index.
2. Section 1, line 247, which writes `SO_3(G) / √2` (rather than `SO_3(G) / 2^{1/3}`) for the
   BID index with cubic-mean edge weight.

## Main declarations

- **Cycle and complete graph evaluations**: `cycleGraph_connected`,
  `cycleGraph_isRegularOfDegree_two`, `cycleGraph_isRegular`, `harmonicArithmeticIndex_cycleGraph`,
  `harmonicArithmeticIndex_top_fin`.
- **Counterexample for all `n ≥ 4`**:
  `cycleGraph_connected_regular_lt_top`, `not_forall_connected_regular_attains_max_ha`, and
  `not_connected_iff_regular_attains_max_ha`, showing that `cycleGraph n` is connected and
  `2`-regular on `n` vertices with `HA(cycleGraph n) = n`, strictly less than
  `HA(⊤ : SimpleGraph (Fin n)) = n.choose 2`.
- **Explicit non-regular witness for `n = 4`**: `not_isRegular_diamondGraph`,
  `harmonicArithmeticIndex_diamondGraph : harmonicArithmeticIndex diamondGraph = 121 / 25`,
  `harmonicArithmeticIndex_cycleGraph_four_lt_diamondGraph` (`4 < 121 / 25`), and
  `exists_connected_nonregular_ha_gt_cycleGraph_four` using `SimpleGraph.diamondGraph` (`K_4 - e`).
- **Cubic-mean `SO_3` factor witness on `K_2`**:
  `bid_cubicMean_top_fin_two_ne_cubicSombor_div_sqrt_two`.

## Source correspondence

Corresponds to `CM-Template.tex` (`arXiv:2302.11099`):
- Section 1, line 247: `bid_cubicMean_top_fin_two_ne_cubicSombor_div_sqrt_two`.
- Section 2, Corollary  (lines 326--328): refuted for the maximization
  claim for every `n ≥ 4`.

## Formalization Notes

- Corollary  states that among connected `n`-vertex graphs (`n ≥ 4`),
  regular graphs attain the maximum HA index. In fact, `HA(G) ≤ |E(G)| ≤ n.choose 2` with
  equality iff `G = ⊤` (`K_n`). Thus `cycleGraph n` is connected and `2`-regular yet fails to
  attain the maximum (`n < n.choose 2`), and for `n = 4` the non-regular connected graph
  `SimpleGraph.diamondGraph` (`K_4 - e`) satisfies `HA(diamondGraph) = 121 / 25 > 4 = HA(C_4)`.
- Section 1, line 247 writes `SO_3(G) / √2` for the cubic-mean BID index; on `K_2` (`Fin 2`),
  the cubic-mean BID index equals `1` whereas `SO_3(K_2) / √2 = 2^{1/3} / √2 ≠ 1`.
-/

public section

namespace Papers.arxiv_2302_11099

open SimpleGraph
open scoped Finset

/-! ### 1. Cycle and Complete Graph Evaluations -/

section CycleAndComplete

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is connected. -/
theorem cycleGraph_connected {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is `2`-regular. -/
theorem cycleGraph_isRegularOfDegree_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is regular. -/
theorem cycleGraph_isRegular {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsRegular :=
  (cycleGraph_isRegularOfDegree_two hn).isRegular

/-- For `3 ≤ n`, the harmonic-arithmetic index of `cycleGraph n` equals `n`. -/
theorem harmonicArithmeticIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    harmonicArithmeticIndex (cycleGraph n) = (n : ℝ) := by
  rw [IsRegularOfDegree.harmonicArithmeticIndex_eq (by decide)
    (cycleGraph_isRegularOfDegree_two hn), card_edgeFinset_cycleGraph hn]

/-- Closed-form evaluation `HA(K_n) = n * (n - 1) / 2` on `Fin n`. -/
theorem harmonicArithmeticIndex_top_fin (n : ℕ) :
    harmonicArithmeticIndex (⊤ : SimpleGraph (Fin n)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [harmonicArithmeticIndex_top, Fintype.card_fin, Nat.choose_two_right]
  rcases n with _ | m
  · simp
  · have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hdiv : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by rw [hk]; ring⟩
    rw [Nat.cast_div hdiv (by norm_num)]
    push_cast
    ring

end CycleAndComplete

/-! ### 2. Refutation of the Regularity Maximization Claim for `n ≥ 4` -/

section CounterexampleForAllN

/-- For every `n ≥ 4`, `cycleGraph n` is connected and regular on `Fin n`, `(⊤ : SimpleGraph
(Fin n))` is connected, and `HA(cycleGraph n) < HA(⊤)`. -/
theorem cycleGraph_connected_regular_lt_top {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).Connected ∧ (cycleGraph n).IsRegular ∧
      (⊤ : SimpleGraph (Fin n)).Connected ∧
      harmonicArithmeticIndex (cycleGraph n) <
        harmonicArithmeticIndex (⊤ : SimpleGraph (Fin n)) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨cycleGraph_connected (by omega), cycleGraph_isRegular (by omega), connected_top, ?_⟩
  rw [harmonicArithmeticIndex_cycleGraph (by omega), harmonicArithmeticIndex_top,
    Fintype.card_fin]
  have hlt : n < n.choose 2 := by
    rw [Nat.choose_two_right]
    have hm : 3 ≤ n - 1 := by omega
    have hmul : 2 * n + 2 ≤ n * (n - 1) := by nlinarith
    omega
  exact_mod_cast hlt

/-- For every `n ≥ 4`, it is false that every connected regular graph on `Fin n` maximizes the
harmonic-arithmetic index among connected graphs on `Fin n`. -/
theorem not_forall_connected_regular_attains_max_ha {n : ℕ} (hn : 4 ≤ n) :
    ¬ (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → G.IsRegular →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.Connected →
        harmonicArithmeticIndex H ≤ harmonicArithmeticIndex G) := by
  intro h
  rcases cycleGraph_connected_regular_lt_top hn with ⟨hcC, hrC, hcK, hlt⟩
  have hle := h (cycleGraph n) hcC hrC (⊤ : SimpleGraph (Fin n)) hcK
  linarith

/-- For every `n ≥ 4`, regularity does not characterize the connected graphs on `Fin n` that
attain the maximum harmonic-arithmetic index. -/
theorem not_connected_iff_regular_attains_max_ha {n : ℕ} (hn : 4 ≤ n) :
    ¬ (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      (G.IsRegular ↔ ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.Connected →
        harmonicArithmeticIndex H ≤ harmonicArithmeticIndex G)) := by
  intro h
  rcases cycleGraph_connected_regular_lt_top hn with ⟨hcC, hrC, hcK, hlt⟩
  have hle := ((h (cycleGraph n) hcC).mp hrC) (⊤ : SimpleGraph (Fin n)) hcK
  linarith

end CounterexampleForAllN

/-! ### 3. Explicit Non-Regular Counterexample on Four Vertices (`diamondGraph`) -/

section DiamondGraph

private lemma diamondGraph_degree_zero : diamondGraph.degree 0 = 2 := by
  decide

private lemma diamondGraph_degree_one : diamondGraph.degree 1 = 3 := by
  decide

private lemma diamondGraph_degree_two : diamondGraph.degree 2 = 3 := by
  decide

private lemma diamondGraph_degree_three : diamondGraph.degree 3 = 2 := by
  decide

/-- `SimpleGraph.diamondGraph` (`K_4 - e`) is not regular, since vertices `0` and `1` have
distinct degrees `2` and `3`. -/
theorem not_isRegular_diamondGraph : ¬ diamondGraph.IsRegular := by
  rintro ⟨d, hd⟩
  have h0 : diamondGraph.degree 0 = 2 := diamondGraph_degree_zero
  have h1 : diamondGraph.degree 1 = 3 := diamondGraph_degree_one
  have hd0 := hd 0
  have hd1 := hd 1
  omega

private lemma diamondGraph_edgeFinset :
    diamondGraph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

/-- Exact evaluation `HA(diamondGraph) = 121 / 25`. -/
theorem harmonicArithmeticIndex_diamondGraph :
    harmonicArithmeticIndex diamondGraph = 121 / 25 := by
  rw [harmonicArithmeticIndex_eq_sum_edgeFinset, diamondGraph_edgeFinset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Sym2.lift_mk]
  rw [diamondGraph_degree_zero, diamondGraph_degree_one, diamondGraph_degree_two,
    diamondGraph_degree_three]
  simp only [harmonicArithmeticWeight_def]
  norm_num

/-- Exact evaluation `HA(C_4) = 4`. -/
theorem harmonicArithmeticIndex_cycleGraph_four :
    harmonicArithmeticIndex (cycleGraph 4) = 4 := by
  simpa using harmonicArithmeticIndex_cycleGraph (n := 4) (by decide)

/-- On four vertices, the non-regular connected graph `SimpleGraph.diamondGraph` (`K_4 - e`)
strictly exceeds the `2`-regular connected cycle graph `C_4` in harmonic-arithmetic index
(`4 < 121 / 25`). -/
theorem harmonicArithmeticIndex_cycleGraph_four_lt_diamondGraph :
    harmonicArithmeticIndex (cycleGraph 4) < harmonicArithmeticIndex diamondGraph := by
  rw [harmonicArithmeticIndex_cycleGraph_four, harmonicArithmeticIndex_diamondGraph]
  norm_num

/-- Explicit existential witness on `Fin 4` of a connected non-regular graph whose HA index
strictly exceeds that of the connected `2`-regular graph `cycleGraph 4`. -/
theorem exists_connected_nonregular_ha_gt_cycleGraph_four :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      G.Connected ∧ ¬ G.IsRegular ∧
        harmonicArithmeticIndex (cycleGraph 4) < harmonicArithmeticIndex G :=
  ⟨diamondGraph, instDecidableRelDiamondGraph, connected_diamondGraph,
    not_isRegular_diamondGraph, harmonicArithmeticIndex_cycleGraph_four_lt_diamondGraph⟩

end DiamondGraph

/-! ### 4. Counterexample to `SO_3(G) / √2` on `K_2` (Section 1, Line 247) -/

section CubicMeanFactorCounterexample

/-- On the connected nontrivial graph `K_2 = (⊤ : SimpleGraph (Fin 2))`, `SO_3(K_2)` is nonzero
and the cubic-mean BID index (`SO_3(K_2) / 2^{1/3} = 1`) does not equal `SO_3(K_2) / √2`. -/
theorem bid_cubicMean_top_fin_two_ne_cubicSombor_div_sqrt_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      bidIndex (⊤ : SimpleGraph (Fin 2)) (fun x y ↦ cubicMean x y)
        (fun _ _ ↦ cubicMean_comm _ _) ≠
        cubicSomborIndex (⊤ : SimpleGraph (Fin 2)) / Real.sqrt 2 := by
  refine ⟨connected_top, ?_⟩
  rw [bid_cubicMean_eq_cubicSombor_div_cbrt_two]
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using (IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree (2 - 1))
  have hso3_pos : 0 < cubicSomborIndex (⊤ : SimpleGraph (Fin 2)) := by
    rw [cubicSomborIndex_def, hreg.edgeDegreeSum_eq, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    norm_num
    positivity
  intro heq
  have h1 : (2 : ℝ) ^ ((1 : ℝ) / 3) = Real.sqrt 2 := by
    have hc1 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hc2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hdiv := (div_eq_div_iff hc1.ne' hc2.ne').mp heq
    exact mul_left_cancel₀ hso3_pos.ne' hdiv.symm
  rw [Real.sqrt_eq_rpow] at h1
  have hlt : (2 : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  exact hlt.ne h1

end CubicMeanFactorCounterexample

end Papers.arxiv_2302_11099
