module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Weighted Domination and Colouring in Random Graphs", arXiv:2301.05385 (v1),
https://arxiv.org/abs/2301.05385. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2301.05385/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Deterministic Chromatic, Maximum Average Degree, and Weighted Colouring Bounds

This module formalizes the deterministic graph-theoretic definitions and combinatorial estimates
from Ghurumuruhan Ganesan, *Weighted Domination and Colouring in Random Graphs*
(`main.tex`), built on `SimpleGraph.maxAverageDegree` and
`SimpleGraph.degeneracy` from `PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree`:

1. **Chromatic number, independence number, and maximum average degree bounds**:
   - The color-class pigeonhole lower bound $|V| \le \chi(G) \alpha(G)$ and its real-division form.
   - Threshold splitting for `maxAverageDegree` over induced subgraphs of size $> T$.
   - The logarithmic chromatic upper bound
     $\chi(G) \le 2 \max(1, h_{\mathrm{av}}) \log(n e / \max(1, h_{\mathrm{av}}))$ for every
     finite simple graph $G$, together with $d_{\mathrm{av}} \le h_{\mathrm{av}} \le
     \min(\sqrt{2m}, 6 (m \Delta)^{1/3})$ (proved via the sharper $2 (m \Delta)^{1/3}$).
2. **Weighted proper colourings and weighted colouring number**:
   - `SimpleGraph.IsProperWeightedColoring`, `SimpleGraph.weightedColoringSpan`, and
     `SimpleGraph.weightedColoringNumber` ($\chi_w(G) = \min_f \max_{\{u,v\} \in E} |f(u)-f(v)|$).
   - Existence and attainment on all finite graphs, monotonicity in edge weights, behavior on
     edgeless graphs, comparison with $\chi(G) - 1$ under $w \ge 1$ and $K (\chi(G) - 1)$ under
     $w \le K$, exact evaluation $\chi_1(G) = \chi(G) - 1$ for constant unit weight, and an
     explicit $K_2$ witness showing $\chi_1(K_2) = 1 \ne 2 = \chi(K_2)$.
3. **Greedy and probabilistic upper bounds on the weighted colouring number**:
   - Greedy degree-weighted bound $\chi_w(G) \le 1 + \max_v \sum_{u \sim v} (2 w(u,v) - 1)$ for
     natural-number weights (and its real-cast form under $w(e) \ge 1$), its ceiling form
     $1 + \max_v \sum_{u \sim v} (2 \lceil w(u,v)\rceil - 1)$ for arbitrary real weights, and its
     linear relaxation $1 + 3 B$ for real weights $w(e) \ge 1$, plus an explicit $K_3$
     counterexample showing that ceiling rounding is necessary when $w$ is non-integral.
   - Finite-averaging probabilistic bound $\chi_w(G) \le 2 \sqrt{2 K \sum_{e \in E} w(e)}$ for
     integer weights $1 \le w(e) \le K$, its ceiling and $4 \sqrt{2 K \sum_{e \in E} w(e)}$ real
     forms, and the direct color-class pair counting bound $\binom{\chi(G)}{2} \le |E(G)|$ yielding
     $\chi_w(G) \le 2 \lceil K \rceil \sqrt{|E(G)|}$.

## Main declarations

- `SimpleGraph.card_le_chromaticNumber_mul_indepNum`,
  `SimpleGraph.card_div_indepNum_le_chromaticNumber`
- `SimpleGraph.maxAverageDegree_le_max_of_inducedAverageDegree_le`,
  `SimpleGraph.chromaticNumber_toNat_le_floor_maxAverageDegree_add_one`,
  `SimpleGraph.chromaticNumber_le_two_mul_maxAverageDegree_mul_log`,
  `SimpleGraph.maxAverageDegree_le_sqrt_two_mul_card_edgeFinset`,
  `SimpleGraph.maxAverageDegree_le_two_mul_rpow_card_edgeFinset_mul_maxDegree`,
  `SimpleGraph.maxAverageDegree_le_six_mul_rpow_card_edgeFinset_mul_maxDegree`,
  `SimpleGraph.chromaticNumber_and_maxAverageDegree_bounds`
- `SimpleGraph.IsProperWeightedColoring`, `SimpleGraph.isProperWeightedColoring_def`,
  `SimpleGraph.isProperWeightedColoring_iff`, `SimpleGraph.weightedColoringSpan`,
  `SimpleGraph.weightedColoringSpan_def`, `SimpleGraph.weightedColoringSpan_le_iff`,
  `SimpleGraph.weightedColoringSpan_le_of_range`, `SimpleGraph.weightedColoringSpan_bot`
- `SimpleGraph.weightedColoringNumber`, `SimpleGraph.weightedColoringNumber_def`,
  `SimpleGraph.exists_isProperWeightedColoring`, `SimpleGraph.weightedColoringNumber_le_iff`,
  `SimpleGraph.exists_isProperWeightedColoring_eq_weightedColoringNumber`,
  `SimpleGraph.weightedColoringNumber_le_of_isProperWeightedColoring`,
  `SimpleGraph.weightedColoringNumber_mono_weight`,
  `SimpleGraph.weightedColoringNumber_eq_zero_of_edgeFinset_empty`,
  `SimpleGraph.chromaticNumber_sub_one_le_weightedColoringNumber`,
  `SimpleGraph.weightedColoringNumber_le_mul_chromaticNumber_sub_one`,
  `SimpleGraph.weightedColoringNumber_const_one`,
  `SimpleGraph.weightedColoringNumber_const_one_add_one`,
  `SimpleGraph.weightedColoringNumber_top_fin_two_const_one`
- `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat`,
  `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat_real`,
  `SimpleGraph.weightedColoringNumber_le_one_add_max_sum_two_mul_ceil_sub_one`,
  `SimpleGraph.weightedColoringNumber_le_one_add_three_mul_of_sum_le`,
  `SimpleGraph.weightedColoringNumber_top_fin_three_eleven_tenths`,
  `SimpleGraph.exists_real_weight_weightedColoringNumber_gt_greedy_bound`
- `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_nat`,
  `SimpleGraph.weightedColoringNumber_le_two_mul_sqrt_two_mul_ceil_sum`,
  `SimpleGraph.weightedColoringNumber_le_four_mul_sqrt_two_mul_sum`,
  `SimpleGraph.chromaticNumber_choose_two_le_card_edgeFinset`,
  `SimpleGraph.weightedColoringNumber_le_two_mul_ceil_mul_sqrt_card_edgeFinset`

## Source correspondence

Corresponds to `main.tex`:
- Section 3, equation (`\label{chi_alpha}`, line 431):
  `card_le_chromaticNumber_mul_indepNum`, `card_div_indepNum_le_chromaticNumber`.
- Section 3, Definition 1 (`\label{rad_cond}`, `\label{grl_def}`, lines 501–512):
  `IsProperWeightedColoring`, `weightedColoringSpan`, `weightedColoringNumber`,
  `exists_isProperWeightedColoring`, `weightedColoringNumber_le_iff`,
  `exists_isProperWeightedColoring_eq_weightedColoringNumber`,
  `weightedColoringNumber_le_of_isProperWeightedColoring`, `weightedColoringNumber_mono_weight`,
  `weightedColoringNumber_eq_zero_of_edgeFinset_empty`,
  `chromaticNumber_sub_one_le_weightedColoringNumber`,
  `weightedColoringNumber_le_mul_chromaticNumber_sub_one`, `weightedColoringNumber_const_one`,
  `weightedColoringNumber_const_one_add_one`, `weightedColoringNumber_top_fin_two_const_one`.
- Section 4, Lemma 1 (`\label{thm_comb_est}`, `\label{chi_bound}`, `\label{max_ave_2}`,
  lines 619–664):
  `maxAverageDegree_le_max_of_inducedAverageDegree_le`,
  `chromaticNumber_toNat_le_floor_maxAverageDegree_add_one`,
  `chromaticNumber_le_two_mul_maxAverageDegree_mul_log`,
  `maxAverageDegree_le_sqrt_two_mul_card_edgeFinset`,
  `maxAverageDegree_le_two_mul_rpow_card_edgeFinset_mul_maxDegree`,
  `maxAverageDegree_le_six_mul_rpow_card_edgeFinset_mul_maxDegree`,
  `chromaticNumber_and_maxAverageDegree_bounds`.
- Section 4, Lemma 2 (`\label{grl_lem}`, `\label{rk_est_det2}`, `\label{rk_est_det}`, and remark on
  line 687, lines 674–712):
  `weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat`,
  `weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat_real`,
  `weightedColoringNumber_le_one_add_max_sum_two_mul_ceil_sub_one`,
  `weightedColoringNumber_le_one_add_three_mul_of_sum_le`,
  `weightedColoringNumber_top_fin_three_eleven_tenths`,
  `exists_real_weight_weightedColoringNumber_gt_greedy_bound`,
  `weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_nat`,
  `weightedColoringNumber_le_two_mul_sqrt_two_mul_ceil_sum`,
  `weightedColoringNumber_le_four_mul_sqrt_two_mul_sum`,
  `chromaticNumber_choose_two_le_card_edgeFinset`,
  `weightedColoringNumber_le_two_mul_ceil_mul_sqrt_card_edgeFinset`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2301_05385

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Chromatic Number, Independence Number, and Maximum Average Degree Bounds -/

section ChromaticAndMadBounds

variable {V : Type*}

/-- Every finite simple graph `G` on `V` satisfies `|V| ≤ χ(G) * α(G)`. -/
theorem card_le_chromaticNumber_mul_indepNum [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  rw [← Nat.card_eq_fintype_card]
  exact le_mul_indepNum_of_colorable G.colorable_chromaticNumber_of_fintype

/-- Real-division form of the chromatic-independence bound: when `0 < G.indepNum`,
`|V| / α(G) ≤ χ(G)`. -/
theorem card_div_indepNum_le_chromaticNumber [Fintype V] (G : SimpleGraph V)
    (hα : 0 < G.indepNum) :
    (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hα)]
  exact_mod_cast card_le_chromaticNumber_mul_indepNum G

private lemma inducedAverageDegree_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : G.inducedAverageDegree S ≤ (#S : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [inducedAverageDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    have hsum : (∑ v ∈ S, (#(S.filter (G.Adj v)) : ℝ)) ≤ ∑ _v ∈ S, (#S : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (Finset.card_filter_le S (G.Adj v))
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum

private lemma card_edgeFinset_induce_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : #(G.induce (S : Set V)).edgeFinset ≤ #G.edgeFinset := by
  refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v => simpa using he
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq

private lemma inducedAverageDegree_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : G.inducedAverageDegree S ≤ (G.maxDegree : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [inducedAverageDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    have hsum : (∑ v ∈ S, (#(S.filter (G.Adj v)) : ℝ)) ≤ ∑ _v ∈ S, (G.maxDegree : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr ?_
      have hsub : S.filter (G.Adj v) ⊆ G.neighborFinset v := fun w hw ↦
        (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2
      exact (Finset.card_le_card hsub).trans (G.degree_le_maxDegree v)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-- Threshold splitting bound for `SimpleGraph.maxAverageDegree`: if every induced subgraph on
strictly more than `T` vertices has average degree at most `B`, then
`G.maxAverageDegree ≤ max T B`. -/
theorem maxAverageDegree_le_max_of_inducedAverageDegree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : ℕ) (B : ℝ)
    (hB : ∀ S : Finset V, T < S.card → G.inducedAverageDegree S ≤ B) :
    G.maxAverageDegree ≤ max (T : ℝ) B := by
  rw [maxAverageDegree_le_iff (le_max_of_le_left (Nat.cast_nonneg T))]
  intro S hS
  by_cases hTS : T < S.card
  · exact (hB S hTS).trans (le_max_right _ _)
  · push Not at hTS
    exact (inducedAverageDegree_le_card G S).trans
      ((Nat.cast_le.mpr hTS).trans (le_max_left _ _))

/-- Degeneracy chromatic bound in terms of maximum average degree: every finite simple graph `G`
satisfies `G.chromaticNumber.toNat ≤ ⌊G.maxAverageDegree⌋₊ + 1`. -/
theorem chromaticNumber_toNat_le_floor_maxAverageDegree_add_one [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ ⌊G.maxAverageDegree⌋₊ + 1 := by
  have hdeg : G.degeneracy ≤ ⌊G.maxAverageDegree⌋₊ :=
    degeneracy_le_of_maxAverageDegree_lt (Nat.lt_floor_add_one G.maxAverageDegree)
  have hchi : G.chromaticNumber ≤ ((⌊G.maxAverageDegree⌋₊ + 1 : ℕ) : ℕ∞) :=
    G.chromaticNumber_le_degeneracy_add_one.trans (by exact_mod_cast Nat.add_le_add_right hdeg 1)
  exact ENat.toNat_le_of_le_natCast hchi

/-- Logarithmic upper bound on the chromatic number of any finite simple graph `G` in terms of its
maximum average degree:
`χ(G) ≤ 2 * max 1 (mad G) * log (|V| * exp 1 / max 1 (mad G))`. -/
theorem chromaticNumber_le_two_mul_maxAverageDegree_mul_log [Fintype V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℝ) ≤
      2 * max 1 G.maxAverageDegree *
        Real.log ((Fintype.card V : ℝ) * Real.exp 1 / max 1 G.maxAverageDegree) := by
  cases isEmpty_or_nonempty V
  · simp
  · set M : ℝ := max 1 G.maxAverageDegree
    have h1M : 1 ≤ M := le_max_left 1 G.maxAverageDegree
    have hhM : G.maxAverageDegree ≤ M := le_max_right 1 G.maxAverageDegree
    have hM_pos : 0 < M := by positivity
    have htop : G.maxAverageDegree ≤ (Fintype.card V : ℝ) - 1 :=
      (maxAverageDegree_mono (le_top : G ≤ ⊤)).trans (maxAverageDegree_top (V := V)).le
    have h1n : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hMn : M ≤ (Fintype.card V : ℝ) := max_le h1n (by linarith)
    have hexp_le : Real.exp 1 ≤ (Fintype.card V : ℝ) * Real.exp 1 / M := by
      rw [le_div_iff₀ hM_pos]
      nlinarith [Real.exp_pos 1]
    have hlog : 1 ≤ Real.log ((Fintype.card V : ℝ) * Real.exp 1 / M) :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((Fintype.card V : ℝ) * Real.exp 1 / M) :=
          Real.log_le_log (Real.exp_pos 1) hexp_le
    have hchi_nat : (G.chromaticNumber.toNat : ℝ) ≤ (⌊G.maxAverageDegree⌋₊ : ℝ) + 1 := by
      exact_mod_cast chromaticNumber_toNat_le_floor_maxAverageDegree_add_one G
    have hfl : (⌊G.maxAverageDegree⌋₊ : ℝ) ≤ G.maxAverageDegree :=
      Nat.floor_le G.maxAverageDegree_nonneg
    have hchi_2M : (G.chromaticNumber.toNat : ℝ) ≤ 2 * M := by linarith
    nlinarith

/-- Edge-count upper bound on maximum average degree: for every finite simple graph `G`,
`G.maxAverageDegree ≤ √(2 * |E(G)|)`. -/
theorem maxAverageDegree_le_sqrt_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxAverageDegree ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ)) := by
  rw [maxAverageDegree_le_iff (Real.sqrt_nonneg _)]
  intro S hS
  apply Real.le_sqrt_of_sq_le
  have hd_nonneg : 0 ≤ G.inducedAverageDegree S := G.inducedAverageDegree_nonneg S
  have hd_card : G.inducedAverageDegree S ≤ (#S : ℝ) := inducedAverageDegree_le_card G S
  have hd_mul : G.inducedAverageDegree S * (#S : ℝ) =
      2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
    rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  have hedge : (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) :=
    Nat.cast_le.mpr (card_edgeFinset_induce_le G S)
  nlinarith

/-- Sharp cube-root upper bound on maximum average degree in terms of edge count and maximum
degree: `G.maxAverageDegree ≤ 2 * (|E(G)| * Δ(G)) ^ (1 / 3)`. -/
theorem maxAverageDegree_le_two_mul_rpow_card_edgeFinset_mul_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxAverageDegree ≤
      2 * ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ)) ^ ((1 : ℝ) / 3) := by
  set P : ℝ := (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ)
  have hP_nonneg : 0 ≤ P := by positivity
  set R : ℝ := 2 * P ^ ((1 : ℝ) / 3)
  have hR_nonneg : 0 ≤ R := by positivity
  rw [maxAverageDegree_le_iff hR_nonneg]
  intro S hS
  have hd_nonneg : 0 ≤ G.inducedAverageDegree S := G.inducedAverageDegree_nonneg S
  have hd_card : G.inducedAverageDegree S ≤ (#S : ℝ) := inducedAverageDegree_le_card G S
  have hd_max : G.inducedAverageDegree S ≤ (G.maxDegree : ℝ) :=
    inducedAverageDegree_le_maxDegree G S
  have hd_mul : G.inducedAverageDegree S * (#S : ℝ) =
      2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
    rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  have hedge : (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) :=
    Nat.cast_le.mpr (card_edgeFinset_induce_le G S)
  have hd_sq : G.inducedAverageDegree S ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by nlinarith
  have hd_cube : G.inducedAverageDegree S ^ 3 ≤ 2 * P := by
    calc G.inducedAverageDegree S ^ 3
        = G.inducedAverageDegree S ^ 2 * G.inducedAverageDegree S := by ring
      _ ≤ (2 * (#G.edgeFinset : ℝ)) * (G.maxDegree : ℝ) :=
          mul_le_mul hd_sq hd_max hd_nonneg (by positivity)
      _ = 2 * P := by ring
  have hR_cube : R ^ 3 = 8 * P := by
    have hpow3 : (P ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP_nonneg]
      norm_num
    calc R ^ 3 = 8 * (P ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by ring
      _ = 8 * P := by rw [hpow3]
  have hle_cube : G.inducedAverageDegree S ^ 3 ≤ R ^ 3 := by linarith
  exact (pow_le_pow_iff_left₀ hd_nonneg hR_nonneg (by decide : 3 ≠ 0)).mp hle_cube

/-- Cube-root upper bound on maximum average degree with constant `6`:
`G.maxAverageDegree ≤ 6 * (|E(G)| * Δ(G)) ^ (1 / 3)`. -/
theorem maxAverageDegree_le_six_mul_rpow_card_edgeFinset_mul_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxAverageDegree ≤
      6 * ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ)) ^ ((1 : ℝ) / 3) := by
  have h2 := maxAverageDegree_le_two_mul_rpow_card_edgeFinset_mul_maxDegree G
  have hnonneg : 0 ≤ ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (by positivity) _
  linarith

/-- Combined chromatic-number and maximum-average-degree bounds for any finite simple graph `G`:
`χ(G) ≤ 2 * max 1 (mad G) * log (|V| * e / max 1 (mad G))`, `d_av(G) ≤ mad(G)`, and
`mad(G) ≤ min (√(2 * |E(G)|)) (6 * (|E(G)| * Δ(G)) ^ (1 / 3))`. -/
theorem chromaticNumber_and_maxAverageDegree_bounds [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.chromaticNumber.toNat : ℝ) ≤
      2 * max 1 G.maxAverageDegree *
        Real.log ((Fintype.card V : ℝ) * Real.exp 1 / max 1 G.maxAverageDegree) ∧
    G.averageDegree ≤ G.maxAverageDegree ∧
    G.maxAverageDegree ≤
      min (Real.sqrt (2 * (#G.edgeFinset : ℝ)))
        (6 * ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ)) ^ ((1 : ℝ) / 3)) := by
  refine ⟨chromaticNumber_le_two_mul_maxAverageDegree_mul_log G, ?_,
    le_min (maxAverageDegree_le_sqrt_two_mul_card_edgeFinset G)
      (maxAverageDegree_le_six_mul_rpow_card_edgeFinset_mul_maxDegree G)⟩
  cases isEmpty_or_nonempty V
  · simp
  · exact G.averageDegree_le_maxAverageDegree

end ChromaticAndMadBounds

/-! ### 2. Proper Weighted Colourings and the Weighted Colouring Number -/

section WeightedColoringDefs

variable {V : Type*}

/-- A positive-integer vertex labelling `f : V → ℕ` (`∀ v, 1 ≤ f v`) is a *proper `w`-weighted
colouring* of `G` if `w s(u, v) ≤ |f u - f v|` holds along every edge `G.Adj u v`. -/
def IsProperWeightedColoring (G : SimpleGraph V) (w : Sym2 V → ℝ) (f : V → ℕ) : Prop :=
  (∀ v, 1 ≤ f v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)|

/-- Definitional expansion of `SimpleGraph.IsProperWeightedColoring`. -/
theorem isProperWeightedColoring_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (f : V → ℕ) :
    IsProperWeightedColoring G w f =
      ((∀ v, 1 ≤ f v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)|) := rfl

@[simp, grind =]
theorem isProperWeightedColoring_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {f : V → ℕ} :
    IsProperWeightedColoring G w f ↔
      (∀ v, 1 ≤ f v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)| :=
  Iff.rfl

/-- Every vertex label in a proper weighted colouring is at least `1`. -/
theorem IsProperWeightedColoring.one_le {G : SimpleGraph V} {w : Sym2 V → ℝ} {f : V → ℕ}
    (hf : IsProperWeightedColoring G w f) (v : V) : 1 ≤ f v :=
  hf.1 v

/-- Along any edge `G.Adj u v`, a proper `w`-weighted colouring separates labels by at least
`w s(u, v)`. -/
theorem IsProperWeightedColoring.weight_le_abs_sub {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {f : V → ℕ} (hf : IsProperWeightedColoring G w f) {u v : V} (hadj : G.Adj u v) :
    w s(u, v) ≤ |(f u : ℝ) - (f v : ℝ)| :=
  hf.2 hadj

/-- Decreasing edge weights preserves `SimpleGraph.IsProperWeightedColoring`. -/
theorem IsProperWeightedColoring.mono_weight {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    {f : V → ℕ} (hf : IsProperWeightedColoring G w₂ f)
    (hw : ∀ e ∈ G.edgeSet, w₁ e ≤ w₂ e) : IsProperWeightedColoring G w₁ f :=
  ⟨hf.1, fun _ _ hadj ↦ (hw _ hadj).trans (hf.2 hadj)⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsProperWeightedColoring`. -/
theorem IsProperWeightedColoring.anti_graph {H G : SimpleGraph V} {w : Sym2 V → ℝ} {f : V → ℕ}
    (hf : IsProperWeightedColoring G w f) (hHG : H ≤ G) : IsProperWeightedColoring H w f :=
  ⟨hf.1, fun _ _ hadj ↦ hf.2 (hHG hadj)⟩

/-- On the edgeless graph `⊥`, a vertex labelling `f` is a proper `w`-weighted colouring if and
only if every vertex label is at least `1`. -/
theorem isProperWeightedColoring_bot_iff {w : Sym2 V → ℝ} {f : V → ℕ} :
    IsProperWeightedColoring (⊥ : SimpleGraph V) w f ↔ ∀ v, 1 ≤ f v := by
  simp

/-- The maximum absolute endpoint label difference `max_{e ∈ E(G)} |f u - f v|` of a vertex
labelling `f : V → ℕ` across all edges of a finite simple graph `G` (`0` if `G` has no edges). -/
noncomputable def weightedColoringSpan [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) : ℕ :=
  G.edgeFinset.sup (Sym2.lift
    ⟨fun u v ↦ Int.natAbs ((f u : ℤ) - (f v : ℤ)),
      fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩)

/-- Definitional expansion of `SimpleGraph.weightedColoringSpan`. -/
theorem weightedColoringSpan_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) :
    weightedColoringSpan G f =
      G.edgeFinset.sup (Sym2.lift
        ⟨fun u v ↦ Int.natAbs ((f u : ℤ) - (f v : ℤ)),
          fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩) := rfl

/-- Upper-bound characterization of `SimpleGraph.weightedColoringSpan`: it is at most `k` iff every
adjacent pair has label difference at most `k`. -/
@[simp]
theorem weightedColoringSpan_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → ℕ} {k : ℕ} :
    weightedColoringSpan G f ≤ k ↔
      ∀ ⦃u v : V⦄, G.Adj u v → Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ k := by
  rw [weightedColoringSpan_def, Finset.sup_le_iff]
  constructor
  · intro h u v hadj
    exact h s(u, v) (G.mem_edgeFinset.mpr hadj)
  · intro h e he
    induction e using Sym2.ind with
    | _ u v => exact h (G.mem_edgeFinset.mp he)

/-- Every edge's endpoint difference is bounded above by `G.weightedColoringSpan f`. -/
theorem natAbs_sub_le_weightedColoringSpan [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : V → ℕ) {u v : V} (hadj : G.Adj u v) :
    Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ weightedColoringSpan G f :=
  weightedColoringSpan_le_iff.mp le_rfl hadj

/-- If every vertex label of `f` lies in `[a, b]`, then `G.weightedColoringSpan f ≤ b - a`. -/
theorem weightedColoringSpan_le_of_range [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : V → ℕ} {a b : ℕ} (hf : ∀ v, a ≤ f v ∧ f v ≤ b) :
    weightedColoringSpan G f ≤ b - a := by
  rw [weightedColoringSpan_le_iff]
  intro u v _
  have hu := hf u
  have hv := hf v
  omega

/-- On the edgeless graph `⊥`, `weightedColoringSpan` is `0`. -/
@[simp]
theorem weightedColoringSpan_bot [Fintype V] (f : V → ℕ) :
    weightedColoringSpan (⊥ : SimpleGraph V) f = 0 := by
  simp [weightedColoringSpan_def]

/-- Whenever `G.edgeFinset = ∅`, `G.weightedColoringSpan f = 0`. -/
theorem weightedColoringSpan_eq_zero_of_edgeFinset_empty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.edgeFinset = ∅) (f : V → ℕ) :
    weightedColoringSpan G f = 0 := by
  simp [weightedColoringSpan_def, h]

/-- The *weighted colouring number* `χ_w(G)` of a finite simple graph `G` with edge weights
`w : Sym2 V → ℝ`, defined as the minimum of `G.weightedColoringSpan f` over all proper `w`-weighted
colourings `f : V → ℕ`. -/
noncomputable def weightedColoringNumber [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ k}

/-- Definitional expansion of `SimpleGraph.weightedColoringNumber`. -/
theorem weightedColoringNumber_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    weightedColoringNumber G w =
      sInf {k : ℕ | ∃ f : V → ℕ,
        IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ k} :=
  rfl

private lemma abs_sub_natCast_eq_natAbs (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
  have hcast : (a : ℝ) - (b : ℝ) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Every simple graph `G` on a finite vertex type admits a proper `w`-weighted colouring for any
edge-weight function `w : Sym2 V → ℝ`. -/
theorem exists_isProperWeightedColoring [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ f : V → ℕ, IsProperWeightedColoring G w f := by
  cases nonempty_fintype V
  let M : ℕ := (Finset.univ : Finset (V × V)).sup (fun p ↦ Nat.ceil (w s(p.1, p.2))) + 1
  let e := Fintype.equivFin V
  refine ⟨fun v ↦ M * ((e v).val + 1), fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · have hne : (e u).val ≠ (e v).val := fun h ↦ hadj.ne (e.injective (Fin.ext h))
    have hdiff_ge : 1 ≤ Int.natAbs (((e u).val : ℤ) - ((e v).val : ℤ)) := by omega
    have hM_ge : Nat.ceil (w s(u, v)) ≤ M :=
      (Finset.le_sup (f := fun p : V × V ↦ Nat.ceil (w s(p.1, p.2)))
        (Finset.mem_univ (u, v))).trans (Nat.le_succ _)
    have hmul : Nat.ceil (w s(u, v)) ≤
        Int.natAbs ((M * ((e u).val + 1) : ℤ) - (M * ((e v).val + 1) : ℤ)) := by
      have heq : (M * ((e u).val + 1) : ℤ) - (M * ((e v).val + 1) : ℤ) =
          (M : ℤ) * (((e u).val : ℤ) - ((e v).val : ℤ)) := by ring
      rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
      exact hM_ge.trans (Nat.le_mul_of_pos_right M hdiff_ge)
    calc w s(u, v) ≤ (Nat.ceil (w s(u, v)) : ℝ) := Nat.le_ceil _
      _ ≤ (Int.natAbs ((M * ((e u).val + 1) : ℤ) - (M * ((e v).val + 1) : ℤ)) : ℝ) :=
          Nat.cast_le.mpr hmul
      _ = |(↑(M * ((e u).val + 1)) : ℝ) - (↑(M * ((e v).val + 1)) : ℝ)| :=
          (abs_sub_natCast_eq_natAbs _ _).symm

/-- Upper-bound characterization of `SimpleGraph.weightedColoringNumber`: `χ_w(G) ≤ k` holds if and
only if `G` admits a proper `w`-weighted colouring of span at most `k`. -/
theorem weightedColoringNumber_le_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (k : ℕ) :
    weightedColoringNumber G w ≤ k ↔
      ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ k := by
  rw [weightedColoringNumber_def]
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨f₀, hf₀⟩ := exists_isProperWeightedColoring G w
  obtain ⟨f, hf, hspan⟩ := Nat.sInf_mem
    (s := {m : ℕ | ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧ weightedColoringSpan G f ≤ m})
    ⟨weightedColoringSpan G f₀, f₀, hf₀, le_rfl⟩
  exact ⟨f, hf, hspan.trans hle⟩

/-- Any proper `w`-weighted colouring `f` bounds `G.weightedColoringNumber w` by its span. -/
theorem weightedColoringNumber_le_of_isProperWeightedColoring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {f : V → ℕ} (hf : IsProperWeightedColoring G w f) :
    weightedColoringNumber G w ≤ weightedColoringSpan G f :=
  (weightedColoringNumber_le_iff G w _).mpr ⟨f, hf, le_rfl⟩

/-- Attainment of `SimpleGraph.weightedColoringNumber`: every finite simple graph `G` admits an
optimal proper `w`-weighted colouring whose span equals `G.weightedColoringNumber w`. -/
theorem exists_isProperWeightedColoring_eq_weightedColoringNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ f : V → ℕ, IsProperWeightedColoring G w f ∧
      weightedColoringSpan G f = weightedColoringNumber G w := by
  obtain ⟨f, hf, hle⟩ := (weightedColoringNumber_le_iff G w (weightedColoringNumber G w)).mp le_rfl
  exact ⟨f, hf, le_antisymm hle (weightedColoringNumber_le_of_isProperWeightedColoring hf)⟩

/-- Monotonicity of `SimpleGraph.weightedColoringNumber` in the edge-weight function `w`. -/
theorem weightedColoringNumber_mono_weight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w₁ w₂ : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w₁ e ≤ w₂ e) :
    weightedColoringNumber G w₁ ≤ weightedColoringNumber G w₂ := by
  obtain ⟨f, hf, hspan⟩ := exists_isProperWeightedColoring_eq_weightedColoringNumber G w₂
  exact hspan ▸ weightedColoringNumber_le_of_isProperWeightedColoring (hf.mono_weight hw)

/-- Whenever `G` has no edges (`G.edgeFinset = ∅`), `G.weightedColoringNumber w = 0`. -/
theorem weightedColoringNumber_eq_zero_of_edgeFinset_empty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.edgeFinset = ∅) (w : Sym2 V → ℝ) :
    weightedColoringNumber G w = 0 := by
  refine Nat.eq_zero_of_le_zero ((weightedColoringNumber_le_iff G w 0).mpr ⟨fun _ ↦ 1, ?_, ?_⟩)
  · refine ⟨fun _ ↦ le_rfl, fun u v hadj ↦ ?_⟩
    have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    simp [h] at hmem
  · simp [weightedColoringSpan_eq_zero_of_edgeFinset_empty h]

@[simp]
theorem weightedColoringNumber_bot [Fintype V] (w : Sym2 V → ℝ) :
    weightedColoringNumber (⊥ : SimpleGraph V) w = 0 :=
  weightedColoringNumber_eq_zero_of_edgeFinset_empty (by simp) w

private lemma mod_ne_of_pos_of_le {a b k : ℕ} (hlt : b < a) (hle : a - b ≤ k) :
    a % (k + 1) ≠ b % (k + 1) := by
  intro hmod
  have ha := Nat.div_add_mod a (k + 1)
  have hb := Nat.div_add_mod b (k + 1)
  rcases le_or_gt (a / (k + 1)) (b / (k + 1)) with hle_div | hlt_div
  · have hmul := Nat.mul_le_mul_left (k + 1) hle_div
    omega
  · have hmul := Nat.mul_le_mul_left (k + 1) hlt_div
    rw [Nat.mul_succ] at hmul
    omega

/-- Subtraction-free chromatic lower bound: if every edge of `G` has weight at least `1`, then
`G.chromaticNumber.toNat ≤ G.weightedColoringNumber w + 1`. -/
theorem chromaticNumber_toNat_le_weightedColoringNumber_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    G.chromaticNumber.toNat ≤ weightedColoringNumber G w + 1 := by
  set k := weightedColoringNumber G w
  obtain ⟨f, hf, hspan⟩ := exists_isProperWeightedColoring_eq_weightedColoringNumber G w
  have hcol : G.Colorable (k + 1) := by
    refine ⟨Coloring.mk (fun v ↦ ⟨f v % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) ?_⟩
    intro u v hadj heq
    have hmod : f u % (k + 1) = f v % (k + 1) := congrArg Fin.val heq
    have hw_uv : (1 : ℝ) ≤ |(f u : ℝ) - (f v : ℝ)| := (hw s(u, v) hadj).trans (hf.2 hadj)
    rw [abs_sub_natCast_eq_natAbs] at hw_uv
    have h1 : 1 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := Nat.one_le_cast.mp hw_uv
    have hle_k : Int.natAbs ((f u : ℤ) - (f v : ℤ)) ≤ k :=
      (natAbs_sub_le_weightedColoringSpan f hadj).trans hspan.le
    rcases lt_or_gt_of_ne (by omega : f u ≠ f v) with hlt | hgt
    · exact mod_ne_of_pos_of_le hlt (by omega) hmod.symm
    · exact mod_ne_of_pos_of_le hgt (by omega) hmod
  exact ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le

/-- If every edge of `G` has weight at least `1`, then
`G.chromaticNumber.toNat - 1 ≤ G.weightedColoringNumber w`. -/
theorem chromaticNumber_sub_one_le_weightedColoringNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    G.chromaticNumber.toNat - 1 ≤ weightedColoringNumber G w := by
  have h := chromaticNumber_toNat_le_weightedColoringNumber_add_one G hw
  omega

/-- If every edge of `G` has weight at most a natural number `K`, then scaling an optimal proper
vertex colouring gives `G.weightedColoringNumber w ≤ K * (G.chromaticNumber.toNat - 1)`. -/
theorem weightedColoringNumber_le_mul_chromaticNumber_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (K : ℕ) (hw : ∀ e ∈ G.edgeSet, w e ≤ (K : ℝ)) :
    weightedColoringNumber G w ≤ K * (G.chromaticNumber.toNat - 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [zero_mul]
    refine (weightedColoringNumber_le_iff G w 0).mpr ⟨fun _ ↦ 1, ⟨fun _ ↦ le_rfl, ?_⟩, ?_⟩
    · intro u v hadj
      simpa using hw s(u, v) hadj
    · exact weightedColoringSpan_le_of_range G (a := 1) (b := 1) fun _ ↦ ⟨le_rfl, le_rfl⟩
  · set r := G.chromaticNumber.toNat
    obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
    let f : V → ℕ := fun v ↦ K * ((c v).val + 1)
    have hproper : IsProperWeightedColoring G w f := by
      refine ⟨fun v ↦ Nat.mul_pos hK (Nat.succ_pos _), fun u v hadj ↦ ?_⟩
      have hne : (c u).val ≠ (c v).val := fun h ↦ c.valid hadj (Fin.ext h)
      have hdiff : 1 ≤ Int.natAbs (((c u).val : ℤ) - ((c v).val : ℤ)) := by omega
      have hmul : K ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
        have heq : (f u : ℤ) - (f v : ℤ) = (K : ℤ) * (((c u).val : ℤ) - ((c v).val : ℤ)) := by
          dsimp [f]; ring
        rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right K hdiff
      calc w s(u, v) ≤ (K : ℝ) := hw s(u, v) hadj
        _ ≤ (Int.natAbs ((f u : ℤ) - (f v : ℤ)) : ℝ) := Nat.cast_le.mpr hmul
        _ = |(f u : ℝ) - (f v : ℝ)| := (abs_sub_natCast_eq_natAbs _ _).symm
    have hspan : weightedColoringSpan G f ≤ K * (r - 1) := by
      have hrange : weightedColoringSpan G f ≤ K * r - K :=
        weightedColoringSpan_le_of_range G (a := K) (b := K * r) fun v ↦
          ⟨Nat.le_mul_of_pos_right K (Nat.succ_pos _),
            Nat.mul_le_mul_left K (Nat.succ_le_of_lt (c v).isLt)⟩
      have hsub : K * r - K = K * (r - 1) := by
        cases r with
        | zero => simp
        | succ m => simp [Nat.mul_succ]
      exact hsub ▸ hrange
    exact (weightedColoringNumber_le_of_isProperWeightedColoring hproper).trans hspan

/-- For unit constant edge weights `w = 1`, `G.weightedColoringNumber (fun _ ↦ 1)` equals
`G.chromaticNumber.toNat - 1`. -/
@[simp]
theorem weightedColoringNumber_const_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedColoringNumber G (fun _ ↦ 1) = G.chromaticNumber.toNat - 1 := by
  refine le_antisymm ?_ (chromaticNumber_sub_one_le_weightedColoringNumber G fun _ _ ↦ le_rfl)
  simpa using weightedColoringNumber_le_mul_chromaticNumber_sub_one G 1 (fun _ _ ↦ by norm_num)

/-- Subtraction-free unit-weight identity on a nonempty vertex type:
`G.weightedColoringNumber (fun _ ↦ 1) + 1 = G.chromaticNumber.toNat`. -/
theorem weightedColoringNumber_const_one_add_one [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    weightedColoringNumber G (fun _ ↦ 1) + 1 = G.chromaticNumber.toNat := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have hr_pos : 1 ≤ G.chromaticNumber.toNat :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (c (Classical.arbitrary V)).isLt)
  rw [weightedColoringNumber_const_one G, Nat.sub_add_cancel hr_pos]

/-- Concrete evaluation on `⊤ : SimpleGraph (Fin 2)` ($K_2$) with constant unit edge weight:
`(⊤ : SimpleGraph (Fin 2)).weightedColoringNumber (fun _ ↦ 1) = 1`, whereas
`(⊤ : SimpleGraph (Fin 2)).chromaticNumber.toNat = 2`, so the two quantities differ by `1`. -/
theorem weightedColoringNumber_top_fin_two_const_one :
    weightedColoringNumber (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) = 1 ∧
    (⊤ : SimpleGraph (Fin 2)).chromaticNumber.toNat = 2 ∧
    weightedColoringNumber (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) ≠
      (⊤ : SimpleGraph (Fin 2)).chromaticNumber.toNat := by
  let G : SimpleGraph (Fin 2) := ⊤
  have h1 : weightedColoringNumber G (fun _ ↦ 1) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [weightedColoringNumber_le_iff G _ 1]
      let f : Fin 2 → ℕ := ![1, 2]
      refine ⟨f, ⟨fun v ↦ by fin_cases v <;> decide, fun u v hadj ↦ ?_⟩,
        weightedColoringSpan_le_of_range G (a := 1) (b := 2) fun v ↦ by fin_cases v <;> decide⟩
      fin_cases u <;> fin_cases v
      · exact (hadj rfl).elim
      · norm_num [f]
      · norm_num [f]
      · exact (hadj rfl).elim
    · obtain ⟨f, hf, hspan⟩ := exists_isProperWeightedColoring_eq_weightedColoringNumber G
        (fun _ ↦ 1)
      have hadj : G.Adj 0 1 := by decide
      have hle := hf.2 hadj
      rw [abs_sub_natCast_eq_natAbs] at hle
      have hge1 : 1 ≤ Int.natAbs ((f 0 : ℤ) - (f 1 : ℤ)) := Nat.one_le_cast.mp hle
      exact hge1.trans ((natAbs_sub_le_weightedColoringSpan f hadj).trans hspan.le)
  have h2 : G.chromaticNumber.toNat = 2 := by
    rw [← weightedColoringNumber_const_one_add_one G, h1]
  refine ⟨h1, h2, ?_⟩
  change weightedColoringNumber G (fun _ ↦ 1) ≠ G.chromaticNumber.toNat
  rw [h1, h2]
  decide

end WeightedColoringDefs

/-! ### 3. Greedy and Probabilistic Upper Bounds on the Weighted Colouring Number -/

section WeightedColoringBounds

variable {V : Type*}

private lemma natAbs_sub_comm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by omega

private lemma card_filter_natAbs_sub_lt_le (S : Finset ℕ) (a d : ℕ) :
    #(S.filter fun c : ℕ ↦ Int.natAbs ((c : ℤ) - (a : ℤ)) < d) ≤ 2 * d - 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [← Finset.card_range (2 * d - 1)]
    refine Finset.card_le_card_of_injOn
      (fun c : ℕ ↦ ((c : ℤ) - (a : ℤ) + ((d : ℤ) - 1)).toNat) ?_ ?_
    · intro c hc
      have hlt : Int.natAbs ((c : ℤ) - (a : ℤ)) < d :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      have hlt₁ : Int.natAbs ((c₁ : ℤ) - (a : ℤ)) < d :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
      have hlt₂ : Int.natAbs ((c₂ : ℤ) - (a : ℤ)) < d :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
      dsimp only at heq
      omega

private lemma exists_greedy_nat_weighted_coloring [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Sym2 V → ℕ) :
    let L := Finset.univ.sup fun v : V ↦ ∑ u ∈ G.neighborFinset v, (2 * W s(u, v) - 1)
    ∃ f : V → ℕ, (∀ v, 1 ≤ f v ∧ f v ≤ L + 1) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → W s(u, v) ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
  classical
  intro L
  suffices hS : ∀ S : Finset V, ∃ f : V → ℕ,
      (∀ v ∈ S, 1 ≤ f v ∧ f v ≤ L + 1) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → W s(u, v) ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) by
    obtain ⟨f, hrange, hadj⟩ := hS Finset.univ
    exact ⟨f, fun v ↦ hrange v (Finset.mem_univ v),
      fun u v h ↦ hadj u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨f, hrange, hadj⟩ := ih
    let N : Finset V := S.filter fun u ↦ G.Adj u x
    let forb : V → Finset ℕ := fun u ↦
      (Finset.Icc 1 (L + 1)).filter fun c : ℕ ↦ Int.natAbs ((c : ℤ) - (f u : ℤ)) < W s(u, x)
    have hN_sub : N ⊆ G.neighborFinset x := fun u hu ↦
      (G.mem_neighborFinset x u).mpr (Finset.mem_filter.mp hu).2.symm
    have hcard_union : #(N.biUnion forb) < #(Finset.Icc 1 (L + 1)) := by
      have hle_L : #(N.biUnion forb) ≤ L := by
        calc #(N.biUnion forb)
            ≤ ∑ u ∈ N, #(forb u) := Finset.card_biUnion_le
          _ ≤ ∑ u ∈ N, (2 * W s(u, x) - 1) :=
              Finset.sum_le_sum fun u _ ↦ card_filter_natAbs_sub_lt_le _ (f u) (W s(u, x))
          _ ≤ ∑ u ∈ G.neighborFinset x, (2 * W s(u, x) - 1) :=
              Finset.sum_le_sum_of_subset hN_sub
          _ ≤ L := Finset.le_sup
              (f := fun v : V ↦ ∑ u ∈ G.neighborFinset v, (2 * W s(u, v) - 1))
              (Finset.mem_univ x)
      rw [Nat.card_Icc]
      omega
    obtain ⟨c₀, hc₀_mem, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_union
    refine ⟨Function.update f x c₀, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · simpa [Finset.mem_Icc] using hc₀_mem
      · have hvx : v ≠ x := fun h ↦ hx (h ▸ hvS)
        simpa [hvx] using hrange v hvS
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hux_eq | huS <;>
        rcases Finset.mem_insert.mp hv with hvx_eq | hvS
      · exact (huv.ne (hux_eq.trans hvx_eq.symm)).elim
      · have hvx : v ≠ x := fun h ↦ hx (h ▸ hvS)
        have hxv : G.Adj x v := hux_eq ▸ huv
        have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hvS, hxv.symm⟩
        have hnot : c₀ ∉ forb v := fun hmem ↦ hc₀_not (Finset.mem_biUnion.mpr ⟨v, hvN, hmem⟩)
        have hge : ¬ Int.natAbs ((c₀ : ℤ) - (f v : ℤ)) < W s(v, x) := fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨hc₀_mem, hlt⟩)
        rw [hux_eq, Function.update_self, Function.update_of_ne hvx, Sym2.eq_swap]
        exact not_lt.mp hge
      · have hux : u ≠ x := fun h ↦ hx (h ▸ huS)
        have hux_adj : G.Adj u x := hvx_eq ▸ huv
        have huN : u ∈ N := Finset.mem_filter.mpr ⟨huS, hux_adj⟩
        have hnot : c₀ ∉ forb u := fun hmem ↦ hc₀_not (Finset.mem_biUnion.mpr ⟨u, huN, hmem⟩)
        have hge : ¬ Int.natAbs ((c₀ : ℤ) - (f u : ℤ)) < W s(u, x) := fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨hc₀_mem, hlt⟩)
        rw [hvx_eq, Function.update_of_ne hux, Function.update_self, natAbs_sub_comm]
        exact not_lt.mp hge
      · have hux : u ≠ x := fun h ↦ hx (h ▸ huS)
        have hvx : v ≠ x := fun h ↦ hx (h ▸ hvS)
        simpa [hux, hvx] using hadj u huS v hvS huv

/-- Greedy degree-weighted bound on `SimpleGraph.weightedColoringNumber` for natural-number edge
weights `w : Sym2 V → ℕ`:
`χ_w(G) ≤ 1 + max_v ∑_{u ∈ N(v)} (2 * w(u, v) - 1)`. -/
theorem weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) :
    weightedColoringNumber G (fun e ↦ (w e : ℝ)) ≤
      1 + (Finset.univ.sup fun v : V ↦ ∑ u ∈ G.neighborFinset v, (2 * w s(u, v) - 1)) := by
  obtain ⟨f, hrange, hadj⟩ := exists_greedy_nat_weighted_coloring G w
  set L := Finset.univ.sup fun v : V ↦ ∑ u ∈ G.neighborFinset v, (2 * w s(u, v) - 1)
  have hproper : IsProperWeightedColoring G (fun e ↦ (w e : ℝ)) f :=
    ⟨fun v ↦ (hrange v).1, fun u v huv ↦ by
      rw [abs_sub_natCast_eq_natAbs]
      exact Nat.cast_le.mpr (hadj huv)⟩
  have hspan : weightedColoringSpan G f ≤ L := by
    simpa using weightedColoringSpan_le_of_range G (a := 1) (b := L + 1) hrange
  exact (weightedColoringNumber_le_of_isProperWeightedColoring hproper).trans (by omega)

/-- Real-cast form of the greedy degree-weighted bound for positive integer edge weights
`w : Sym2 V → ℕ` (`∀ e ∈ G.edgeSet, 1 ≤ w e`) on a nonempty finite simple graph:
`(χ_w(G) : ℝ) ≤ 1 + max_v ∑_{u ∈ N(v)} (2 * (w(u, v) : ℝ) - 1)`. -/
theorem weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat_real [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    (weightedColoringNumber G (fun e ↦ (w e : ℝ)) : ℝ) ≤
      1 + Finset.univ.sup' Finset.univ_nonempty
        (fun v : V ↦ ∑ u ∈ G.neighborFinset v, (2 * (w s(u, v) : ℝ) - 1)) := by
  let gNat : V → ℕ := fun v ↦ ∑ u ∈ G.neighborFinset v, (2 * w s(u, v) - 1)
  let gReal : V → ℝ := fun v ↦ ∑ u ∈ G.neighborFinset v, (2 * (w s(u, v) : ℝ) - 1)
  have hg_eq : ∀ v : V, (gNat v : ℝ) = gReal v := by
    intro v
    simp only [gNat, gReal, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
    have hw_uv : 1 ≤ w s(u, v) := hw s(u, v) hadj
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty gNat
  have hsup_le : ((Finset.univ.sup gNat : ℕ) : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty gReal := by
    rw [hv₀_eq, hg_eq v₀]
    exact Finset.le_sup' gReal hv₀_mem
  have hnat : (weightedColoringNumber G (fun e ↦ (w e : ℝ)) : ℝ) ≤
      1 + ((Finset.univ.sup gNat : ℕ) : ℝ) := by
    exact_mod_cast weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat G w
  linarith

/-- Sharp greedy degree-weighted bound on `SimpleGraph.weightedColoringNumber` for arbitrary real
edge weights `w : Sym2 V → ℝ`:
`χ_w(G) ≤ 1 + max_v ∑_{u ∈ N(v)} (2 * ⌈w(u, v)⌉₊ - 1)`. -/
theorem weightedColoringNumber_le_one_add_max_sum_two_mul_ceil_sub_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    weightedColoringNumber G w ≤
      1 + (Finset.univ.sup fun v : V ↦
        ∑ u ∈ G.neighborFinset v, (2 * Nat.ceil (w s(u, v)) - 1)) := by
  calc weightedColoringNumber G w
      ≤ weightedColoringNumber G (fun e ↦ (Nat.ceil (w e) : ℝ)) :=
        weightedColoringNumber_mono_weight G fun e _ ↦ Nat.le_ceil (w e)
    _ ≤ 1 + (Finset.univ.sup fun v : V ↦
          ∑ u ∈ G.neighborFinset v, (2 * Nat.ceil (w s(u, v)) - 1)) :=
        weightedColoringNumber_le_one_add_max_sum_two_mul_sub_one_nat G (fun e ↦ Nat.ceil (w e))

/-- Convenient linear greedy bound for real edge weights `w(e) ≥ 1`: if every vertex has incident
edge-weight sum at most `B` (with `0 ≤ B` guarding the empty vertex type), then
`χ_w(G) ≤ 1 + 3 * B`. -/
theorem weightedColoringNumber_le_one_add_three_mul_of_sum_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e)
    (hsum : ∀ v : V, ∑ u ∈ G.neighborFinset v, w s(u, v) ≤ B) :
    (weightedColoringNumber G w : ℝ) ≤ 1 + 3 * B := by
  have hceil_bound := weightedColoringNumber_le_one_add_max_sum_two_mul_ceil_sub_one G w
  let g : V → ℕ := fun v ↦ ∑ u ∈ G.neighborFinset v, (2 * Nat.ceil (w s(u, v)) - 1)
  have hg_le : ∀ v : V, (g v : ℝ) ≤ 3 * B := by
    intro v
    have hterm : ∀ u ∈ G.neighborFinset v,
        ((2 * Nat.ceil (w s(u, v)) - 1 : ℕ) : ℝ) ≤ 3 * w s(u, v) := by
      intro u hu
      have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
      have hw1 : 1 ≤ w s(u, v) := hw s(u, v) hadj
      have hc1 : 1 ≤ Nat.ceil (w s(u, v)) := Nat.ceil_pos.mpr (by linarith)
      have hc_lt : (Nat.ceil (w s(u, v)) : ℝ) < w s(u, v) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    calc (g v : ℝ)
        = ∑ u ∈ G.neighborFinset v, ((2 * Nat.ceil (w s(u, v)) - 1 : ℕ) : ℝ) := by simp [g]
      _ ≤ ∑ u ∈ G.neighborFinset v, 3 * w s(u, v) := Finset.sum_le_sum hterm
      _ = 3 * ∑ u ∈ G.neighborFinset v, w s(u, v) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * B := mul_le_mul_of_nonneg_left (hsum v) (by norm_num)
  have hsup_le : ((Finset.univ.sup g : ℕ) : ℝ) ≤ 3 * B := by
    cases isEmpty_or_nonempty V
    · simp [hB]
    · obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
      rw [hv₀]
      exact hg_le v₀
  have hcast : (weightedColoringNumber G w : ℝ) ≤ 1 + ((Finset.univ.sup g : ℕ) : ℝ) := by
    exact_mod_cast hceil_bound
  linarith

/-- Explicit evaluation on `⊤ : SimpleGraph (Fin 3)` ($K_3$) with constant real weight `11 / 10`:
every edge has weight `≥ 1`, the weighted colouring number equals `4`, and the unrounded real
greedy expression `1 + ∑_{u ∈ N(v)} (2 * w(u, v) - 1)` equals `17 / 5 < 4` at every vertex. -/
theorem weightedColoringNumber_top_fin_three_eleven_tenths :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Sym2 (Fin 3) → ℝ := fun _ ↦ 11 / 10
    (∀ e ∈ G.edgeSet, 1 ≤ w e) ∧
    weightedColoringNumber G w = 4 ∧
    (∀ v : Fin 3, 1 + ∑ u ∈ G.neighborFinset v, (2 * w s(u, v) - 1) = 17 / 5) ∧
    (∀ v : Fin 3,
      1 + ∑ u ∈ G.neighborFinset v, (2 * w s(u, v) - 1) <
        (weightedColoringNumber G w : ℝ)) := by
  intro G w
  have hw1 : ∀ e ∈ G.edgeSet, 1 ≤ w e := fun _ _ ↦ by norm_num [w]
  have hchi4 : weightedColoringNumber G w = 4 := by
    refine le_antisymm ?_ ?_
    · rw [weightedColoringNumber_le_iff G w 4]
      let f : Fin 3 → ℕ := ![1, 3, 5]
      refine ⟨f, ⟨?_, ?_⟩, ?_⟩
      · intro v; fin_cases v <;> decide
      · intro u v hadj
        fin_cases u <;> fin_cases v
        · exact (hadj rfl).elim
        · norm_num [f, w]
        · norm_num [f, w]
        · norm_num [f, w]
        · exact (hadj rfl).elim
        · norm_num [f, w]
        · norm_num [f, w]
        · norm_num [f, w]
        · exact (hadj rfl).elim
      · exact weightedColoringSpan_le_of_range G (a := 1) (b := 5) fun v ↦ by
          fin_cases v <;> decide
    · obtain ⟨f, hf, hspan⟩ := exists_isProperWeightedColoring_eq_weightedColoringNumber G w
      rw [← hspan]
      have hpair : ∀ (u v : Fin 3), u ≠ v → 2 ≤ Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
        intro u v hne
        have hle := hf.2 hne
        rw [abs_sub_natCast_eq_natAbs] at hle
        have hgt : (1 : ℝ) < (Int.natAbs ((f u : ℤ) - (f v : ℤ)) : ℝ) := by
          dsimp [w] at hle; linarith
        have hgt_nat : 1 < Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by exact_mod_cast hgt
        omega
      have h01 := hpair 0 1 (by decide)
      have h02 := hpair 0 2 (by decide)
      have h12 := hpair 1 2 (by decide)
      have hs01 := natAbs_sub_le_weightedColoringSpan (G := G) f (u := 0) (v := 1) (by decide)
      have hs02 := natAbs_sub_le_weightedColoringSpan (G := G) f (u := 0) (v := 2) (by decide)
      have hs12 := natAbs_sub_le_weightedColoringSpan (G := G) f (u := 1) (v := 2) (by decide)
      omega
  have hgreedy : ∀ v : Fin 3, 1 + ∑ u ∈ G.neighborFinset v, (2 * w s(u, v) - 1) = 17 / 5 := by
    intro v
    have hdeg : #(G.neighborFinset v) = 2 := by
      rw [card_neighborFinset_eq_degree]; fin_cases v <;> decide
    simp only [w, Finset.sum_const, hdeg, nsmul_eq_mul]
    norm_num
  refine ⟨hw1, hchi4, hgreedy, fun v ↦ ?_⟩
  rw [hgreedy v, hchi4]
  norm_num

/-- Counterexample showing that for non-integer real edge weights `w(e) ≥ 1`, the unrounded greedy
quantity `1 + max_v ∑_{u ∈ N(v)} (2 * w(u, v) - 1)` can be strictly smaller than
`G.weightedColoringNumber w`. -/
theorem exists_real_weight_weightedColoringNumber_gt_greedy_bound :
    ∃ w : Sym2 (Fin 3) → ℝ,
      (∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, 1 ≤ w e) ∧
      weightedColoringNumber (⊤ : SimpleGraph (Fin 3)) w = 4 ∧
      (∀ v : Fin 3,
        1 + ∑ u ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset v, (2 * w s(u, v) - 1) = 17 / 5) ∧
      (∀ v : Fin 3,
        1 + ∑ u ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset v, (2 * w s(u, v) - 1) <
          (weightedColoringNumber (⊤ : SimpleGraph (Fin 3)) w : ℝ)) :=
  ⟨fun _ ↦ 11 / 10, weightedColoringNumber_top_fin_three_eleven_tenths⟩

/-! ### 4. Probabilistic Averaging and Direct Counting Bounds -/

private def badEdgeDiffBool (w : Sym2 V → ℕ) {θ : ℕ} (f₀ : V → Fin θ) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (Int.natAbs (((f₀ u).val : ℤ) - ((f₀ v).val : ℤ)) < w s(u, v)),
    fun _ _ ↦ by simp [natAbs_sub_comm, Sym2.eq_swap]⟩

private abbrev badEdgeDiff (w : Sym2 V → ℕ) {θ : ℕ} (f₀ : V → Fin θ) (e : Sym2 V) : Prop :=
  badEdgeDiffBool w f₀ e = true

@[simp]
private lemma badEdgeDiff_mk (w : Sym2 V → ℕ) {θ : ℕ} (f₀ : V → Fin θ) (u v : V) :
    badEdgeDiff w f₀ s(u, v) ↔
      Int.natAbs (((f₀ u).val : ℤ) - ((f₀ v).val : ℤ)) < w s(u, v) := by
  simp [badEdgeDiff, badEdgeDiffBool]

private lemma card_fin_pairs_natAbs_lt_le (θ d : ℕ) :
    #((Finset.univ : Finset (Fin θ × Fin θ)).filter
      fun p ↦ Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) < d) ≤ θ * (2 * d) := by
  have hfiber : ∀ a : Fin θ,
      #((Finset.univ : Finset (Fin θ)).filter
        fun b ↦ Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) < d) ≤ 2 * d := by
    intro a
    have hinj :
        #((Finset.univ : Finset (Fin θ)).filter
          fun b ↦ Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) < d) ≤
        #((Finset.range θ).filter fun c : ℕ ↦ Int.natAbs ((c : ℤ) - (a.val : ℤ)) < d) := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ fun _ _ _ _ h ↦ Fin.ext h
      intro b hb
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact ⟨b.isLt, by simpa [natAbs_sub_comm] using hb.2⟩
    exact hinj.trans ((card_filter_natAbs_sub_lt_le (Finset.range θ) a.val d).trans (by omega))
  rw [← Finset.univ_product_univ, Finset.card_filter]
  calc ∑ p ∈ (Finset.univ : Finset (Fin θ)) ×ˢ (Finset.univ : Finset (Fin θ)),
        (if Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) < d then 1 else 0)
      = ∑ a : Fin θ, ∑ b : Fin θ,
          (if Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) < d then 1 else 0) := Finset.sum_product ..
    _ = ∑ a : Fin θ, #((Finset.univ : Finset (Fin θ)).filter
          fun b ↦ Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) < d) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _a : Fin θ, (2 * d) := Finset.sum_le_sum fun a _ ↦ hfiber a
    _ = θ * (2 * d) := by simp

private lemma mul_card_bad_colorings_le [Fintype V] [DecidableEq V] {u v : V} (hne : u ≠ v)
    (θ d : ℕ) :
    θ * #((Finset.univ : Finset (V → Fin θ)).filter
      fun f₀ ↦ Int.natAbs (((f₀ u).val : ℤ) - ((f₀ v).val : ℤ)) < d) ≤
      (2 * d) * Fintype.card (V → Fin θ) := by
  let Rest := {z : V // z ≠ u ∧ z ≠ v} → Fin θ
  let splitEquiv : (V → Fin θ) ≃ (Fin θ × Fin θ) × Rest :=
    { toFun := fun f₀ ↦ ((f₀ u, f₀ v), fun z ↦ f₀ z.1)
      invFun := fun p z ↦
        if hzu : z = u then p.1.1 else if hzv : z = v then p.1.2 else p.2 ⟨z, hzu, hzv⟩
      left_inv := fun f₀ ↦ by
        ext z
        by_cases hzu : z = u
        · subst hzu; simp
        · by_cases hzv : z = v
          · subst hzv; simp [hzu]
          · simp [hzu, hzv]
      right_inv := fun ⟨⟨a, b⟩, r⟩ ↦ by
        ext z
        · simp
        · simp [hne.symm]
        · simp [z.2.1, z.2.2] }
  have hcard_tot : Fintype.card (V → Fin θ) = θ * θ * Fintype.card Rest := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  let P := (Finset.univ : Finset (Fin θ × Fin θ)).filter
    fun p ↦ Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) < d
  have hbij :
      #((Finset.univ : Finset (V → Fin θ)).filter
        fun f₀ ↦ Int.natAbs (((f₀ u).val : ℤ) - ((f₀ v).val : ℤ)) < d) =
      #(P ×ˢ (Finset.univ : Finset Rest)) := by
    refine Finset.card_bij (fun f₀ _ ↦ splitEquiv f₀) ?_ ?_ ?_
    · intro f₀ hf₀
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf₀).2⟩,
        Finset.mem_univ _⟩
    · intro _ _ _ _ h; exact splitEquiv.injective h
    · intro y hy
      refine ⟨splitEquiv.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        splitEquiv.apply_symm_apply y⟩
      have hyP : Int.natAbs ((y.1.1.val : ℤ) - (y.1.2.val : ℤ)) < d :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      have hu_eq : splitEquiv.symm y u = y.1.1 :=
        congrArg (fun p ↦ p.1.1) (splitEquiv.apply_symm_apply y)
      have hv_eq : splitEquiv.symm y v = y.1.2 :=
        congrArg (fun p ↦ p.1.2) (splitEquiv.apply_symm_apply y)
      rwa [hu_eq, hv_eq]
  rw [hbij, Finset.card_product, Finset.card_univ, hcard_tot]
  have hpairs : #P ≤ θ * (2 * d) := card_fin_pairs_natAbs_lt_le θ d
  calc θ * (#P * Fintype.card Rest)
      = (θ * #P) * Fintype.card Rest := by ring
    _ ≤ (θ * (θ * (2 * d))) * Fintype.card Rest :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left θ hpairs)
    _ = (2 * d) * (θ * θ * Fintype.card Rest) := by ring

private lemma exists_initial_coloring_bad_edges_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℕ) {θ : ℕ} (hθ : 1 ≤ θ) :
    ∃ f₀ : V → Fin θ,
      θ * #(G.edgeFinset.filter (badEdgeDiff w f₀)) ≤
        2 * ∑ e ∈ G.edgeFinset, w e := by
  classical
  have hsum_edges :
      θ * ∑ f₀ : V → Fin θ, #(G.edgeFinset.filter (badEdgeDiff w f₀)) ≤
        (2 * ∑ e ∈ G.edgeFinset, w e) * Fintype.card (V → Fin θ) := by
    have hswap :
        (∑ f₀ : V → Fin θ, #(G.edgeFinset.filter (badEdgeDiff w f₀))) =
          ∑ e ∈ G.edgeFinset,
            #((Finset.univ : Finset (V → Fin θ)).filter fun f₀ ↦ badEdgeDiff w f₀ e) := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ e ∈ G.edgeFinset,
          θ * #((Finset.univ : Finset (V → Fin θ)).filter fun f₀ ↦ badEdgeDiff w f₀ e)
        ≤ ∑ e ∈ G.edgeFinset, (2 * w e) * Fintype.card (V → Fin θ) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          induction e using Sym2.ind with
          | _ u v =>
            have hadj : G.Adj u v := G.mem_edgeFinset.mp he
            simp only [badEdgeDiff_mk]
            exact mul_card_bad_colorings_le hadj.ne θ (w s(u, v))
      _ = (∑ e ∈ G.edgeFinset, 2 * w e) * Fintype.card (V → Fin θ) := (Finset.sum_mul ..).symm
      _ = (2 * ∑ e ∈ G.edgeFinset, w e) * Fintype.card (V → Fin θ) := by
          rw [Finset.mul_sum]
  have hne : (Finset.univ : Finset (V → Fin θ)).Nonempty := ⟨fun _ ↦ ⟨0, hθ⟩, Finset.mem_univ _⟩
  by_contra! hgt
  have hstrict :
      ∑ _f₀ ∈ (Finset.univ : Finset (V → Fin θ)), (2 * ∑ e ∈ G.edgeFinset, w e) <
        ∑ f₀ ∈ (Finset.univ : Finset (V → Fin θ)),
          θ * #(G.edgeFinset.filter (badEdgeDiff w f₀)) :=
    Finset.sum_lt_sum_of_nonempty hne fun f₀ _ ↦ hgt f₀
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Finset.mul_sum] at hstrict
  omega

private lemma weightedColoringNumber_le_add_mul_bad_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℕ} {K θ : ℕ} (hθ : 1 ≤ θ) (hK : 1 ≤ K)
    (hw : ∀ e ∈ G.edgeSet, w e ≤ K) (f₀ : V → Fin θ) :
    weightedColoringNumber G (fun e ↦ (w e : ℝ)) ≤
      (θ - 1) + #(G.edgeFinset.filter (badEdgeDiff w f₀)) * K := by
  classical
  let B : Finset (Sym2 V) := G.edgeFinset.filter (badEdgeDiff w f₀)
  let M : Finset V := B.image fun e ↦ (Quot.out e).1
  have hM_card : #M ≤ #B := Finset.card_image_le
  let idx : M ≃ Fin #M := Fintype.equivFinOfCardEq (Fintype.card_coe M)
  let f : V → ℕ := fun v ↦
    if hv : v ∈ M then θ + ((idx ⟨v, hv⟩).val + 1) * K else (f₀ v).val + 1
  have hproper : IsProperWeightedColoring G (fun e ↦ (w e : ℝ)) f := by
    refine ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩
    · dsimp [f]
      split_ifs <;> omega
    · rw [abs_sub_natCast_eq_natAbs, Nat.cast_le]
      have hwK : w s(u, v) ≤ K := hw s(u, v) hadj
      by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
      · have hne_sub : (⟨u, hu⟩ : M) ≠ ⟨v, hv⟩ := fun h ↦ hadj.ne (congrArg Subtype.val h)
        have hne_idx : (idx ⟨u, hu⟩).val ≠ (idx ⟨v, hv⟩).val :=
          fun h ↦ hne_sub (idx.injective (Fin.ext h))
        have hdiff_idx : 1 ≤ Int.natAbs (((idx ⟨u, hu⟩).val : ℤ) - ((idx ⟨v, hv⟩).val : ℤ)) := by
          omega
        have heq : (f u : ℤ) - (f v : ℤ) =
            (K : ℤ) * (((idx ⟨u, hu⟩).val : ℤ) - ((idx ⟨v, hv⟩).val : ℤ)) := by
          simp only [f, hu, hv, ↓reduceDIte]
          push_cast
          ring
        rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
        exact hwK.trans (by nlinarith)
      · have hfu : θ + K ≤ f u := by
          simp only [f, hu, ↓reduceDIte]
          have : 1 * K ≤ ((idx ⟨u, hu⟩).val + 1) * K := Nat.mul_le_mul_right K (Nat.succ_pos _)
          omega
        have hfv : f v ≤ θ := by
          simp only [f, hv, ↓reduceDIte]
          exact Nat.succ_le_of_lt (f₀ v).isLt
        omega
      · have hfv : θ + K ≤ f v := by
          simp only [f, hv, ↓reduceDIte]
          have : 1 * K ≤ ((idx ⟨v, hv⟩).val + 1) * K := Nat.mul_le_mul_right K (Nat.succ_pos _)
          omega
        have hfu : f u ≤ θ := by
          simp only [f, hu, ↓reduceDIte]
          exact Nat.succ_le_of_lt (f₀ u).isLt
        omega
      · have hnotB : s(u, v) ∉ B := by
          intro hmem
          have hout_mem : (Quot.out s(u, v)).1 ∈ s(u, v) := by
            set p := Quot.out s(u, v)
            have hp : s(p.1, p.2) = s(u, v) := Quot.out_eq s(u, v)
            rw [← hp]
            exact Sym2.mem_mk_left p.1 p.2
          have hmemM : (Quot.out s(u, v)).1 ∈ M := Finset.mem_image_of_mem _ hmem
          rcases Sym2.mem_iff.mp hout_mem with heq | heq
          · exact hu (heq ▸ hmemM)
          · exact hv (heq ▸ hmemM)
        have hgood : ¬ badEdgeDiff w f₀ s(u, v) := fun hbad ↦
          hnotB (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hbad⟩)
        rw [badEdgeDiff_mk] at hgood
        simp only [f, hu, hv, ↓reduceDIte]
        have hge := not_lt.mp hgood
        omega
  have hspan : weightedColoringSpan G f ≤ (θ - 1) + #B * K := by
    have hrange : weightedColoringSpan G f ≤ (θ + #B * K) - 1 := by
      refine weightedColoringSpan_le_of_range G (a := 1) (b := θ + #B * K) fun v ↦ ?_
      by_cases hv : v ∈ M
      · simp only [f, hv, ↓reduceDIte]
        have hle_B : (idx ⟨v, hv⟩).val + 1 ≤ #B :=
          (Nat.succ_le_of_lt (idx ⟨v, hv⟩).isLt).trans hM_card
        have hmul : ((idx ⟨v, hv⟩).val + 1) * K ≤ #B * K := Nat.mul_le_mul_right K hle_B
        omega
      · simp only [f, hv, ↓reduceDIte]
        have hlt : (f₀ v).val + 1 ≤ θ := Nat.succ_le_of_lt (f₀ v).isLt
        omega
    omega
  exact (weightedColoringNumber_le_of_isProperWeightedColoring hproper).trans hspan

/-- Probabilistic-method bound on `SimpleGraph.weightedColoringNumber` for integer edge weights
`w : Sym2 V → ℕ` satisfying `1 ≤ w e ≤ K` on every edge:
`χ_w(G) ≤ 2 * √(2 * K * ∑_{e ∈ E(G)} w(e))`. -/
theorem weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_nat [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℕ} {K : ℕ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    (weightedColoringNumber G (fun e ↦ (w e : ℝ)) : ℝ) ≤
      2 * Real.sqrt (2 * (K : ℝ) * ∑ e ∈ G.edgeFinset, (w e : ℝ)) := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
  · rw [weightedColoringNumber_eq_zero_of_edgeFinset_empty hempty, Nat.cast_zero]
    positivity
  · have he₀_mem : e₀ ∈ G.edgeSet := G.mem_edgeFinset.mp he₀
    have hK_pos : 1 ≤ K := (hw e₀ he₀_mem).1.trans (hw e₀ he₀_mem).2
    set S : ℕ := ∑ e ∈ G.edgeFinset, w e
    have hS_pos : 1 ≤ S :=
      (hw e₀ he₀_mem).1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he₀)
    have hS_cast : (S : ℝ) = ∑ e ∈ G.edgeFinset, (w e : ℝ) := by simp [S]
    rw [← hS_cast]
    set x : ℝ := Real.sqrt (2 * (K : ℝ) * (S : ℝ))
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (by
      have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
      positivity)
    set θ : ℕ := Nat.ceil x
    have hθ_pos : 1 ≤ θ := Nat.ceil_pos.mpr hx_pos
    obtain ⟨f₀, hf₀⟩ := exists_initial_coloring_bad_edges_le G w hθ_pos
    have hspan := weightedColoringNumber_le_add_mul_bad_edges G hθ_pos hK_pos
      (fun e he ↦ (hw e he).2) f₀
    set Nbad : ℕ := #(G.edgeFinset.filter (badEdgeDiff w f₀))
    have hθ_lt : ((θ - 1 : ℕ) : ℝ) < x := by
      rw [Nat.cast_sub hθ_pos, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hx_pos.le]
    have hx_le_θ : x ≤ (θ : ℝ) := Nat.le_ceil x
    have hθ_pos_real : (0 : ℝ) < (θ : ℝ) := lt_of_lt_of_le hx_pos hx_le_θ
    have hNbad_real : (θ : ℝ) * (Nbad : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hf₀
    have hx_sq : x ^ 2 = 2 * (K : ℝ) * (S : ℝ) := Real.sq_sqrt (by positivity)
    have hNK_le : (Nbad : ℝ) * (K : ℝ) ≤ x := by
      have hmul : (θ : ℝ) * ((Nbad : ℝ) * (K : ℝ)) ≤ x * (θ : ℝ) := by
        calc (θ : ℝ) * ((Nbad : ℝ) * (K : ℝ))
            = (K : ℝ) * ((θ : ℝ) * (Nbad : ℝ)) := by ring
          _ ≤ (K : ℝ) * (2 * (S : ℝ)) := mul_le_mul_of_nonneg_left hNbad_real (Nat.cast_nonneg K)
          _ = x * x := by rw [← sq, hx_sq]; ring
          _ ≤ x * (θ : ℝ) := mul_le_mul_of_nonneg_left hx_le_θ hx_pos.le
      nlinarith
    have hcast_le : (weightedColoringNumber G (fun e ↦ (w e : ℝ)) : ℝ) ≤
        ((θ - 1 : ℕ) : ℝ) + (Nbad : ℝ) * (K : ℝ) := by exact_mod_cast hspan
    linarith

/-- Ceiling form of the probabilistic upper bound for real edge weights `1 ≤ w e ≤ K`:
`χ_w(G) ≤ 2 * √(2 * ⌈K⌉₊ * ∑_{e ∈ E(G)} ⌈w(e)⌉₊)`. -/
theorem weightedColoringNumber_le_two_mul_sqrt_two_mul_ceil_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    (weightedColoringNumber G w : ℝ) ≤
      2 * Real.sqrt (2 * (Nat.ceil K : ℝ) * ∑ e ∈ G.edgeFinset, (Nat.ceil (w e) : ℝ)) := by
  let W : Sym2 V → ℕ := fun e ↦ Nat.ceil (w e)
  have hW : ∀ e ∈ G.edgeSet, 1 ≤ W e ∧ W e ≤ Nat.ceil K := fun e he ↦
    ⟨Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (hw e he).1), Nat.ceil_mono (hw e he).2⟩
  have hmono : (weightedColoringNumber G w : ℝ) ≤
      (weightedColoringNumber G (fun e ↦ (W e : ℝ)) : ℝ) :=
    Nat.cast_le.mpr (weightedColoringNumber_mono_weight G fun e _ ↦ Nat.le_ceil (w e))
  exact hmono.trans (weightedColoringNumber_le_two_mul_sqrt_two_mul_sum_nat G hW)

/-- Clean real-weight probabilistic bound on `SimpleGraph.weightedColoringNumber`: if every edge
satisfies `1 ≤ w e ≤ K`, then `χ_w(G) ≤ 4 * √(2 * K * ∑_{e ∈ E(G)} w(e))`. -/
theorem weightedColoringNumber_le_four_mul_sqrt_two_mul_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ}
    (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e ∧ w e ≤ K) :
    (weightedColoringNumber G w : ℝ) ≤
      4 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
  · rw [weightedColoringNumber_eq_zero_of_edgeFinset_empty hempty, Nat.cast_zero]
    positivity
  · have he₀_mem : e₀ ∈ G.edgeSet := G.mem_edgeFinset.mp he₀
    have hK1 : 1 ≤ K := (hw e₀ he₀_mem).1.trans (hw e₀ he₀_mem).2
    have hceilK : (Nat.ceil K : ℝ) ≤ 2 * K := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ K)]
    have hceil_sum : (∑ e ∈ G.edgeFinset, (Nat.ceil (w e) : ℝ)) ≤
        2 * ∑ e ∈ G.edgeFinset, w e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hw1 : 1 ≤ w e := (hw e (G.mem_edgeFinset.mp he)).1
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ w e)]
    have hsum_nonneg : 0 ≤ ∑ e ∈ G.edgeFinset, w e :=
      Finset.sum_nonneg fun e he ↦ by linarith [(hw e (G.mem_edgeFinset.mp he)).1]
    have hprod : 2 * (Nat.ceil K : ℝ) * ∑ e ∈ G.edgeFinset, (Nat.ceil (w e) : ℝ) ≤
        4 * (2 * K * ∑ e ∈ G.edgeFinset, w e) := by
      have h1 : (Nat.ceil K : ℝ) * ∑ e ∈ G.edgeFinset, (Nat.ceil (w e) : ℝ) ≤
          (2 * K) * (2 * ∑ e ∈ G.edgeFinset, w e) :=
        mul_le_mul hceilK hceil_sum
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc (weightedColoringNumber G w : ℝ)
        ≤ 2 * Real.sqrt (2 * (Nat.ceil K : ℝ) * ∑ e ∈ G.edgeFinset, (Nat.ceil (w e) : ℝ)) :=
          weightedColoringNumber_le_two_mul_sqrt_two_mul_ceil_sum G hw
      _ ≤ 2 * Real.sqrt (4 * (2 * K * ∑ e ∈ G.edgeFinset, w e)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)
      _ = 4 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, w e) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
          ring

/-- Color-class pair counting bound: in any finite simple graph `G`, at least one edge joins every
pair of distinct color classes of an optimal proper colouring, so
`(G.chromaticNumber.toNat).choose 2 ≤ #G.edgeFinset`. -/
theorem chromaticNumber_choose_two_le_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.chromaticNumber.toNat.choose 2 ≤ #G.edgeFinset := by
  set r := G.chromaticNumber.toNat
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have hsub : (⊤ : SimpleGraph (Fin r)).edgeFinset ⊆ G.edgeFinset.image (Sym2.map c) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := (⊤ : SimpleGraph (Fin r)).mem_edgeFinset.mp he
      by_contra hno
      have hr_ge2 : 2 ≤ r := by
        have := i.isLt
        have := j.isLt
        have := Fin.val_ne_of_ne hij
        omega
      obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      -- Relabel color `j` to `i` and compress `Fin r \ {j}` into `Fin m`.
      let compress : {x : Fin r // x ≠ j} → Fin m := fun x ↦
        if hlt : x.1.val < j.val then ⟨x.1.val, by have := j.isLt; omega⟩
        else ⟨x.1.val - 1, by
          have := x.1.isLt
          have := Fin.val_ne_of_ne x.2
          omega⟩
      have hcomp_inj : Function.Injective compress := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
        have hxne : x.val ≠ j.val := Fin.val_ne_of_ne hx
        have hyne : y.val ≠ j.val := Fin.val_ne_of_ne hy
        dsimp [compress] at heq
        split_ifs at heq with hxj hyj hyj
        · have hval := congrArg Fin.val heq; dsimp at hval
          exact Subtype.ext (Fin.ext hval)
        · have hval := congrArg Fin.val heq; dsimp at hval; omega
        · have hval := congrArg Fin.val heq; dsimp at hval; omega
        · have hval : x.val - 1 = y.val - 1 := congrArg Fin.val heq
          have hxy : x.val = y.val := by omega
          exact Subtype.ext (Fin.ext hxy)
      let c' : V → Fin m := fun v ↦
        if hv : c v = j then compress ⟨i, hij⟩ else compress ⟨c v, hv⟩
      have hcol_m : G.Colorable m := by
        refine ⟨Coloring.mk c' fun {u v} hadj heq ↦ ?_⟩
        have hcuv : c u ≠ c v := c.valid hadj
        dsimp [c'] at heq
        split_ifs at heq with hu hv hv
        · exact hcuv (hu.trans hv.symm)
        · have hcv_i : c v = i := congrArg Subtype.val (hcomp_inj heq.symm)
          exact hno (Finset.mem_image.mpr
            ⟨s(v, u), G.mem_edgeFinset.mpr hadj.symm, by simp [hcv_i, hu]⟩)
        · have hcu_i : c u = i := congrArg Subtype.val (hcomp_inj heq)
          exact hno (Finset.mem_image.mpr
            ⟨s(u, v), G.mem_edgeFinset.mpr hadj, by simp [hcu_i, hv]⟩)
        · exact hcuv (congrArg Subtype.val (hcomp_inj heq))
      have hchi_le : r ≤ m := ENat.toNat_le_of_le_natCast hcol_m.chromaticNumber_le
      omega
  have hcard_top : #(⊤ : SimpleGraph (Fin r)).edgeFinset = r.choose 2 := by
    simpa [Fintype.card_fin] using card_edgeFinset_top_eq_card_choose_two (V := Fin r)
  exact hcard_top ▸ (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Direct color-class counting upper bound on `SimpleGraph.weightedColoringNumber`: if every edge
has weight at most `K`, then `χ_w(G) ≤ 2 * ⌈K⌉₊ * √(|E(G)|)`. -/
theorem weightedColoringNumber_le_two_mul_ceil_mul_sqrt_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ} {K : ℝ}
    (hw : ∀ e ∈ G.edgeSet, w e ≤ K) :
    (weightedColoringNumber G w : ℝ) ≤
      2 * (Nat.ceil K : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) := by
  have hmul : weightedColoringNumber G w ≤ Nat.ceil K * (G.chromaticNumber.toNat - 1) :=
    weightedColoringNumber_le_mul_chromaticNumber_sub_one G (Nat.ceil K) fun e he ↦
      (hw e he).trans (Nat.le_ceil K)
  have hchi_sub : ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) ≤
      2 * Real.sqrt (#G.edgeFinset : ℝ) := by
    have hnat : G.chromaticNumber.toNat - 1 ≤ ⌊G.maxAverageDegree⌋₊ := by
      have := chromaticNumber_toNat_le_floor_maxAverageDegree_add_one G; omega
    have hnn : (0 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ)
        ≤ (⌊G.maxAverageDegree⌋₊ : ℝ) := Nat.cast_le.mpr hnat
      _ ≤ G.maxAverageDegree := Nat.floor_le G.maxAverageDegree_nonneg
      _ ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ)) :=
          maxAverageDegree_le_sqrt_two_mul_card_edgeFinset G
      _ ≤ Real.sqrt (4 * (#G.edgeFinset : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (#G.edgeFinset : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  calc (weightedColoringNumber G w : ℝ)
      ≤ (Nat.ceil K : ℝ) * ((G.chromaticNumber.toNat - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    _ ≤ (Nat.ceil K : ℝ) * (2 * Real.sqrt (#G.edgeFinset : ℝ)) :=
        mul_le_mul_of_nonneg_left hchi_sub (Nat.cast_nonneg _)
    _ = 2 * (Nat.ceil K : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) := by ring

end WeightedColoringBounds

end SimpleGraph

end Papers.arxiv_2301_05385
