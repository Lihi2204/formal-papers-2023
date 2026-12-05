module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138v2,
   https://arxiv.org/abs/2310.04138v2, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.TriangleDecomposition
public import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Combinatorics.Optimization.BipartiteAssignment
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Two-Sided Chernoff Bounds and Bipartite Hall–Dirac Matchings

This module formalizes the concentration inequalities and bipartite perfect-matching criteria from
the preliminaries of *Universality for transversal Hamilton cycles* under standard Lean axioms:

1. **Two-sided Chernoff bounds and unbounded-`ε` disproofs**:
   - Concrete counterexamples `binomial_chernoff_unbounded_eps_counterexample`
     (on `Bin(2, 1 / 10)` at `ε = 9`) and `hypergeometric_chernoff_unbounded_eps_counterexample`
     (on `hypergeometricMeasure 100 2 2` at `ε = 49`) demonstrating that the two-sided tail bound
     `P(|X - μ| ≥ ε μ) ≤ 2 exp (-ε ^ 2 * μ / 3)` fails when `ε > 0` has no upper bound.
   - Repaired two-sided Chernoff bounds for `0 ≤ ε ≤ 3 / 2` on binomial random variables and
     measures (`measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_binomial`,
     `binomial_real_abs_sub_ge_mul_le_exp`) and on hypergeometric measures and random variables
     (`hypergeometricMeasure_real_abs_sub_ge_mul_le_exp`,
     `measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_hypergeometric`).
2. **Bipartite Hall / Dirac perfect-matching criteria**:
   - Cross-degree matching criteria
     `exists_bipartite_perfectMatching_of_half_card_le_crossDegree` and
     `exists_bipartite_perfectMatching_of_card_eq_le_two_mul_crossDegree`.
   - Canonical bipartite matching theorem
     `exists_isPerfectMatching_of_isBipartiteWith_minDegree`
     for `G.IsBipartiteWith (A : Set V) (B : Set V)` with `A ∪ B = Finset.univ`, `A.card = n`,
     `B.card = n`, and `(n : ℝ) / 2 ≤ G.minDegree`, producing both an adjacency-preserving
     bijection `↥A ≃ ↥B` and a spanning perfect-matching subgraph `M : G.Subgraph` satisfying
     `M.IsPerfectMatching`, together with non-complete positive (`bipartiteSixCycle`) and
     sharpness (`bipartiteTwoCherries`) witnesses on `Fin 6`.

## Main declarations

- `Papers.arxiv_2310_04138.binomial_chernoff_unbounded_eps_counterexample`
- `Papers.arxiv_2310_04138.hypergeometric_chernoff_unbounded_eps_counterexample`
- `Papers.arxiv_2310_04138.measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_binomial`
- `Papers.arxiv_2310_04138.binomial_real_abs_sub_ge_mul_le_exp`
- `Papers.arxiv_2310_04138.hypergeometricMeasure_real_abs_sub_ge_mul_le_exp`
- `Papers.arxiv_2310_04138.measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_hypergeometric`
- `Papers.arxiv_2310_04138.exists_bipartite_perfectMatching_of_half_card_le_crossDegree`
- `Papers.arxiv_2310_04138.exists_bipartite_perfectMatching_of_card_eq_le_two_mul_crossDegree`
- `Papers.arxiv_2310_04138.exists_isPerfectMatching_of_isBipartiteWith_minDegree`

## Source correspondence

Corresponds to Section 2 of `arXiv:2310.04138v2`:

- Lemma 2.1 (Chernoff bounds):
  `binomial_chernoff_unbounded_eps_counterexample`,
  `hypergeometric_chernoff_unbounded_eps_counterexample`,
  `measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_binomial`,
  `binomial_real_abs_sub_ge_mul_le_exp`,
  `hypergeometricMeasure_real_abs_sub_ge_mul_le_exp`,
  `measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_hypergeometric`.
- Lemma 2.2 (Dirac's theorem for bipartite graphs):
  `exists_bipartite_perfectMatching_of_half_card_le_crossDegree`,
  `exists_bipartite_perfectMatching_of_card_eq_le_two_mul_crossDegree`,
  `exists_isPerfectMatching_of_isBipartiteWith_minDegree`.

## Formalization notes

- Lemma 2.1: the stated two-sided Chernoff bound `P(|X - μ| ≥ ε μ) ≤ 2 exp(-ε^2 μ / 3)`
  assumes only `ε > 0`, omitting the standard upper bound `ε ≤ 3 / 2` from Frieze–Karoński
  Corollary 21.7. Without an upper bound on `ε`, the inequality fails both for binomial random
  variables (`Bin(2, 1 / 10)` at `ε = 9`) and for hypergeometric random variables
  (`hypergeometricMeasure 100 2 2` at `ε = 49`); adding `ε ≤ 3 / 2` restores the inequality in
  both cases.
-/

public section

namespace Papers.arxiv_2310_04138

open MeasureTheory ProbabilityTheory Real Set SimpleGraph TauCeti.Probability
open scoped ProbabilityTheory ENNReal unitInterval

/-! ### 1. Two-sided Chernoff bounds and unbounded-`ε` counterexamples -/

private lemma bernstein_div_le_div_three {μ ε : ℝ} (hμ : 0 ≤ μ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 3 / 2) :
    Real.exp (-μ * ε ^ 2 / (2 + 2 * ε / 3)) ≤ Real.exp (-ε ^ 2 * μ / 3) := by
  refine Real.exp_le_exp.mpr ?_
  have hle : 2 + 2 * ε / 3 ≤ 3 := by linarith
  have hdiv : μ * ε ^ 2 / 3 ≤ μ * ε ^ 2 / (2 + 2 * ε / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hle
  have h1 : -μ * ε ^ 2 / (2 + 2 * ε / 3) = -(μ * ε ^ 2 / (2 + 2 * ε / 3)) := by ring
  have h2 : -ε ^ 2 * μ / 3 = -(μ * ε ^ 2 / 3) := by ring
  linarith

private lemma neg_div_two_le_neg_div_three {μ ε : ℝ} (hμ : 0 ≤ μ) :
    Real.exp (-μ * ε ^ 2 / 2) ≤ Real.exp (-ε ^ 2 * μ / 3) := by
  refine Real.exp_le_exp.mpr ?_
  have hdiv : μ * ε ^ 2 / 3 ≤ μ * ε ^ 2 / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  have h1 : -μ * ε ^ 2 / 2 = -(μ * ε ^ 2 / 2) := by ring
  have h2 : -ε ^ 2 * μ / 3 = -(μ * ε ^ 2 / 3) := by ring
  linarith

/-- Counterexample showing that the two-sided binomial Chernoff bound
`P(|X - μ| ≥ ε μ) ≤ 2 exp (-ε ^ 2 * μ / 3)` fails without an upper bound on `ε`: for
`X ~ Bin(2, 1 / 10)` (mean `μ = 1 / 5`) and `ε = 9`, the tail event contains `k = 2` with
probability `1 / 100`, whereas `2 * exp (-9 ^ 2 * (1 / 5) / 3) = 2 * exp (-27 / 5) < 1 / 100`. -/
theorem binomial_chernoff_unbounded_eps_counterexample :
    ∃ (n : ℕ) (p : unitInterval) (ε : ℝ),
      0 < n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < ε ∧
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * n) / 3) <
        Bin(n, p).real {k : ℕ | ε * ((p : ℝ) * n) ≤ |(k : ℝ) - (p : ℝ) * n|} := by
  let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  refine ⟨2, p, 9, by omega, by norm_num [p], by norm_num [p], by norm_num, ?_⟩
  have hmem : ({2} : Set ℕ) ⊆
      {k : ℕ | (9 : ℝ) * ((p : ℝ) * (2 : ℕ)) ≤ |(k : ℝ) - (p : ℝ) * (2 : ℕ)|} := by
    intro k hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    norm_num [p]
  have hmono : (1 / 100 : ℝ) ≤
      Bin(2, p).real {k : ℕ | (9 : ℝ) * ((p : ℝ) * (2 : ℕ)) ≤ |(k : ℝ) - (p : ℝ) * (2 : ℕ)|} := by
    calc
      (1 / 100 : ℝ) = Bin(2, p).real {2} := by
        rw [binomial_real_self]
        norm_num [p]
      _ ≤ Bin(2, p).real
          {k : ℕ | (9 : ℝ) * ((p : ℝ) * (2 : ℕ)) ≤ |(k : ℝ) - (p : ℝ) * (2 : ℕ)|} :=
        measureReal_mono hmem
  have hexp_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 5) 10
  have hexp_gt : (200 : ℝ) < Real.exp (27 / 5) := by
    have hsum_gt : (200 : ℝ) < ∑ i ∈ Finset.range 10, (27 / 5 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hsum_gt.trans_le hexp_sum
  have hlhs : 2 * Real.exp (-(9 : ℝ) ^ 2 * ((p : ℝ) * (2 : ℕ)) / 3) < 1 / 100 := by
    have hpow : -(9 : ℝ) ^ 2 * ((p : ℝ) * (2 : ℕ)) / 3 = -(27 / 5) := by norm_num [p]
    rw [hpow, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos (27 / 5))]
    linarith
  exact hlhs.trans_le hmono

/-- Counterexample showing that the two-sided hypergeometric Chernoff bound
`P(|X - μ| ≥ ε μ) ≤ 2 exp (-ε ^ 2 * μ / 3)` also fails without an upper bound on `ε`: for
`hypergeometricMeasure 100 2 2` (mean `μ = 1 / 25`) and `ε = 49`, the tail event contains `k = 2`
with probability `1 / 4950`, whereas `2 * exp (-49 ^ 2 * (1 / 25) / 3) < 1 / 4950`. -/
theorem hypergeometric_chernoff_unbounded_eps_counterexample :
    ∃ (N K n : ℕ) (ε : ℝ),
      0 < K ∧ K < N ∧ 0 < n ∧ n < N ∧ 0 < ε ∧
      2 * Real.exp (-ε ^ 2 * ((K : ℝ) * n / N) / 3) <
        (hypergeometricMeasure N K n).real
          {k : ℕ | ε * ((K : ℝ) * n / N) ≤ |(k : ℝ) - (K : ℝ) * n / N|} := by
  refine ⟨100, 2, 2, 49, by omega, by omega, by omega, by omega, by norm_num, ?_⟩
  have hmem : ({2} : Set ℕ) ⊆
      {k : ℕ | (49 : ℝ) * (((2 : ℕ) : ℝ) * (2 : ℕ) / (100 : ℕ)) ≤
        |(k : ℝ) - ((2 : ℕ) : ℝ) * (2 : ℕ) / (100 : ℕ)|} := by
    intro k hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    norm_num
  have hsing : (hypergeometricMeasure 100 2 2).real {2} = 1 / 4950 := by
    rw [hypergeometricMeasure_real_singleton (by omega : 2 ≤ 100) 2]
    have hc : (100 : ℕ).choose 2 = 4950 := by rw [Nat.choose_two_right]
    simp [hc]
  have hprob : IsProbabilityMeasure (hypergeometricMeasure 100 2 2) :=
    isProbabilityMeasure_hypergeometricMeasure (by omega) (by omega)
  have hmono : (1 / 4950 : ℝ) ≤
      (hypergeometricMeasure 100 2 2).real
        {k : ℕ | (49 : ℝ) * (((2 : ℕ) : ℝ) * (2 : ℕ) / (100 : ℕ)) ≤
          |(k : ℝ) - ((2 : ℕ) : ℝ) * (2 : ℕ) / (100 : ℕ)|} := by
    rw [← hsing]
    exact measureReal_mono hmem
  have hexp_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32) 5
  have hexp32 : (9900 : ℝ) < Real.exp 32 := by
    have hsum_gt : (9900 : ℝ) < ∑ i ∈ Finset.range 5, (32 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hsum_gt.trans_le hexp_sum
  have hexp_gt : (9900 : ℝ) < Real.exp (2401 / 75) :=
    hexp32.trans_le (Real.exp_le_exp.mpr (by norm_num))
  have hlhs :
      2 * Real.exp (-(49 : ℝ) ^ 2 * (((2 : ℕ) : ℝ) * (2 : ℕ) / (100 : ℕ)) / 3) < 1 / 4950 := by
    have hpow : -(49 : ℝ) ^ 2 * (((2 : ℕ) : ℝ) * (2 : ℕ) / (100 : ℕ)) / 3 = -(2401 / 75) := by
      norm_num
    rw [hpow, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos (2401 / 75))]
    linarith
  exact hlhs.trans_le hmono

/-- **Repaired two-sided Chernoff bound for binomial random variables (`0 ≤ ε ≤ 3 / 2`)**: if `X`
has law `Bin(n, p)` under `P` and `ε ∈ [0, 3 / 2]`, then
`P.real {ω | ε * (p * n) ≤ |(X ω : ℝ) - p * n|} ≤ 2 * exp (-ε ^ 2 * (p * n) / 3)`. -/
theorem measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {ε : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 2) :
    P.real {ω | ε * ((p : ℝ) * n) ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * n) / 3) := by
  let μ : ℝ := (p : ℝ) * n
  have hμ : 0 ≤ μ := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hsplit := TauCeti.measureReal_le_abs_le_add (μ := P)
    (f := fun ω ↦ (X ω : ℝ) - μ) (ε := ε * μ)
  have hup_eq : {ω | ε * μ ≤ (X ω : ℝ) - μ} = {ω | (1 + ε) * μ ≤ (X ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hlow_eq : {ω | ε * μ ≤ -((X ω : ℝ) - μ)} = {ω | (X ω : ℝ) ≤ (1 - ε) * μ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hup : P.real {ω | (1 + ε) * μ ≤ (X ω : ℝ)} ≤ Real.exp (-ε ^ 2 * μ / 3) :=
    (measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hX hε0).trans
      (bernstein_div_le_div_three hμ hε0 hε1)
  have hlow : P.real {ω | (X ω : ℝ) ≤ (1 - ε) * μ} ≤ Real.exp (-ε ^ 2 * μ / 3) :=
    (measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hε0).trans
      (neg_div_two_le_neg_div_three hμ)
  rw [hup_eq, hlow_eq] at hsplit
  linarith

/-- **Repaired two-sided Chernoff bound directly on `Bin(n, p)` (`0 ≤ ε ≤ 3 / 2`)**:
`Bin(n, p).real {k : ℕ | ε * (p * n) ≤ |(k : ℝ) - p * n|} ≤ 2 * exp (-ε ^ 2 * (p * n) / 3)`. -/
theorem binomial_real_abs_sub_ge_mul_le_exp (n : ℕ) (p : unitInterval) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 2) :
    Bin(n, p).real {k : ℕ | ε * ((p : ℝ) * n) ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-ε ^ 2 * ((p : ℝ) * n) / 3) :=
  measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_binomial HasLaw.id hε0 hε1

/-- **Repaired two-sided Chernoff bound directly on `hypergeometricMeasure N K n`**
(`K ≤ N`, `n ≤ N`, `0 ≤ ε ≤ 3 / 2`): with `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | ε * μ ≤ |(k : ℝ) - μ|} ≤ 2 * exp (-ε ^ 2 * μ / 3)`. -/
theorem hypergeometricMeasure_real_abs_sub_ge_mul_le_exp
    {N K n : ℕ} {ε : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 2) :
    (hypergeometricMeasure N K n).real
        {k : ℕ | ε * ((K : ℝ) * n / N) ≤ |(k : ℝ) - (K : ℝ) * n / N|} ≤
      2 * Real.exp (-ε ^ 2 * ((K : ℝ) * n / N) / 3) := by
  let μ : ℝ := (K : ℝ) * n / N
  have hμ : 0 ≤ μ := by positivity
  have hsplit := TauCeti.measureReal_le_abs_le_add (μ := hypergeometricMeasure N K n)
    (f := fun k : ℕ ↦ (k : ℝ) - μ) (ε := ε * μ)
  have hup_eq : {k : ℕ | ε * μ ≤ (k : ℝ) - μ} = {k : ℕ | (1 + ε) * μ ≤ (k : ℝ)} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hlow_eq : {k : ℕ | ε * μ ≤ -((k : ℝ) - μ)} = {k : ℕ | (k : ℝ) ≤ (1 - ε) * μ} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hup : (hypergeometricMeasure N K n).real {k : ℕ | (1 + ε) * μ ≤ (k : ℝ)} ≤
      Real.exp (-ε ^ 2 * μ / 3) := by
    refine (hypergeometricMeasure_real_ge_one_add_mul_le_exp_bernstein hK hn hε0).trans ?_
    exact bernstein_div_le_div_three hμ hε0 hε1
  have hlow : (hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ (1 - ε) * μ} ≤
      Real.exp (-ε ^ 2 * μ / 3) := by
    refine (hypergeometricMeasure_real_le_one_sub_mul_le_exp hK hn hε0).trans ?_
    exact neg_div_two_le_neg_div_three hμ
  rw [hup_eq, hlow_eq] at hsplit
  linarith

/-- **Repaired two-sided Chernoff bound for hypergeometric random variables (`0 ≤ ε ≤ 3 / 2`)**:
if `X` has law `hypergeometricMeasure N K n` under `P` with `K ≤ N`, `n ≤ N`, and
`ε ∈ [0, 3 / 2]`, then with `μ = (K : ℝ) * n / N`,
`P.real {ω | ε * μ ≤ |(X ω : ℝ) - μ|} ≤ 2 * exp (-ε ^ 2 * μ / 3)`. -/
theorem measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_hypergeometric
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {N K n : ℕ} {ε : ℝ} (hX : HasLaw X (hypergeometricMeasure N K n) P)
    (hK : K ≤ N) (hn : n ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 2) :
    P.real {ω | ε * ((K : ℝ) * n / N) ≤ |(X ω : ℝ) - (K : ℝ) * n / N|} ≤
      2 * Real.exp (-ε ^ 2 * ((K : ℝ) * n / N) / 3) := by
  rw [hX.measureReal_eq
    (p := fun k : ℕ ↦ ε * ((K : ℝ) * n / N) ≤ |(k : ℝ) - (K : ℝ) * n / N|)
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_abs_sub_ge_mul_le_exp hK hn hε0 hε1

/-! ### 2. Bipartite Hall / Dirac matching criteria -/

/-- **Real half-size bipartite Hall matching criterion**: given finite vertex sets
`X, Y : Finset V` with `X.card = Y.card` such that `(X.card : ℝ) / 2 ≤ G.crossDegree Y x` for all
`x ∈ X` and `(Y.card : ℝ) / 2 ≤ G.crossDegree X y` for all `y ∈ Y`, there is a bijection
`m : ↥X ≃ ↥Y` matching each `x ∈ X` to an adjacent vertex `m x ∈ Y`. -/
theorem exists_bipartite_perfectMatching_of_half_card_le_crossDegree
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (hcard : X.card = Y.card)
    (hX : ∀ x ∈ X, (X.card : ℝ) / 2 ≤ G.crossDegree Y x)
    (hY : ∀ y ∈ Y, (Y.card : ℝ) / 2 ≤ G.crossDegree X y) :
    ∃ m : ↥X ≃ ↥Y, ∀ x : ↥X, G.Adj x.1 (m x).1 := by
  have hX' : ∀ x ∈ X, X.card ≤ 2 * G.crossDegree Y x := fun x hx ↦ by
    have h := hX x hx
    exact_mod_cast (by linarith : (X.card : ℝ) ≤ 2 * (G.crossDegree Y x : ℝ))
  have hY' : ∀ y ∈ Y, Y.card ≤ 2 * G.crossDegree X y := fun y hy ↦ by
    have h := hY y hy
    exact_mod_cast (by linarith : (Y.card : ℝ) ≤ 2 * (G.crossDegree X y : ℝ))
  exact G.exists_bipartite_perfectMatching_of_card_le_two_mul_crossDegree X Y hcard hX' hY'

/-- **Natural-number `n`-parameterized bipartite Hall matching criterion**: given finite vertex
sets `X, Y : Finset V` with `X.card = n` and `Y.card = n` such that `n ≤ 2 * G.crossDegree Y x`
for all `x ∈ X` and `n ≤ 2 * G.crossDegree X y` for all `y ∈ Y`, there is a bijection `m : ↥X ≃ ↥Y`
matching each `x ∈ X` to an adjacent vertex `m x ∈ Y`. -/
theorem exists_bipartite_perfectMatching_of_card_eq_le_two_mul_crossDegree
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (n : ℕ)
    (hXcard : X.card = n) (hYcard : Y.card = n)
    (hX : ∀ x ∈ X, n ≤ 2 * G.crossDegree Y x)
    (hY : ∀ y ∈ Y, n ≤ 2 * G.crossDegree X y) :
    ∃ m : ↥X ≃ ↥Y, ∀ x : ↥X, G.Adj x.1 (m x).1 :=
  G.exists_bipartite_perfectMatching_of_card_le_two_mul_crossDegree X Y (hXcard.trans hYcard.symm)
    (fun x hx ↦ hXcard ▸ hX x hx) (fun y hy ↦ hYcard ▸ hY y hy)

private lemma degree_eq_crossDegree_of_isBipartiteWith_left
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) {v : V} (hv : v ∈ A) :
    G.degree v = G.crossDegree B v := by
  rw [← G.card_neighborFinset_eq_degree, G.isBipartiteWith_neighborFinset hbip hv,
    G.crossDegree_def, G.crossNeighbors_def]

private lemma degree_eq_crossDegree_of_isBipartiteWith_right
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) {w : V} (hw : w ∈ B) :
    G.degree w = G.crossDegree A w :=
  degree_eq_crossDegree_of_isBipartiteWith_left hbip.symm hw

private def subgraphOfBipartiteEquiv
    {V : Type*} {G : SimpleGraph V} {A B : Finset V} (m : ↥A ≃ ↥B)
    (hm : ∀ x : ↥A, G.Adj x.1 (m x).1) : G.Subgraph where
  verts := Set.univ
  Adj u v :=
    (∃ (ha : u ∈ A) (hb : v ∈ B), m ⟨u, ha⟩ = ⟨v, hb⟩) ∨
    (∃ (hb : u ∈ B) (ha : v ∈ A), m ⟨v, ha⟩ = ⟨u, hb⟩)
  adj_sub {u v} h := by
    rcases h with ⟨ha, _, heq⟩ | ⟨_, ha, heq⟩
    · have hval : (m ⟨u, ha⟩).1 = v := congrArg Subtype.val heq
      exact hval ▸ hm ⟨u, ha⟩
    · have hval : (m ⟨v, ha⟩).1 = u := congrArg Subtype.val heq
      exact (hval ▸ hm ⟨v, ha⟩).symm
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦
    h.elim (fun ⟨ha, hb, heq⟩ ↦ Or.inr ⟨hb, ha, heq⟩)
      (fun ⟨hb, ha, heq⟩ ↦ Or.inl ⟨ha, hb, heq⟩)⟩

private lemma subgraphOfBipartiteEquiv_adj
    {V : Type*} {G : SimpleGraph V} {A B : Finset V} (m : ↥A ≃ ↥B)
    (hm : ∀ x : ↥A, G.Adj x.1 (m x).1) (u v : V) :
    (subgraphOfBipartiteEquiv m hm).Adj u v ↔
      (∃ (ha : u ∈ A) (hb : v ∈ B), m ⟨u, ha⟩ = ⟨v, hb⟩) ∨
      (∃ (hb : u ∈ B) (ha : v ∈ A), m ⟨v, ha⟩ = ⟨u, hb⟩) := Iff.rfl

/-- **Dirac / Hall perfect-matching theorem for balanced bipartite graphs**: if `G` is bipartite
on a vertex bipartition `(A, B)` of `V` (`G.IsBipartiteWith (A : Set V) (B : Set V)` and
`A ∪ B = Finset.univ`) with `A.card = n`, `B.card = n`, and `(n : ℝ) / 2 ≤ G.minDegree`, then `G`
admits both an adjacency-preserving bijection `m : ↥A ≃ ↥B` and a spanning perfect-matching
subgraph `M : G.Subgraph` satisfying `M.IsPerfectMatching`. -/
theorem exists_isPerfectMatching_of_isBipartiteWith_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (n : ℕ)
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (huniv : A ∪ B = Finset.univ)
    (hA : A.card = n) (hB : B.card = n)
    (hmin : (n : ℝ) / 2 ≤ G.minDegree) :
    (∃ m : ↥A ≃ ↥B, ∀ x : ↥A, G.Adj x.1 (m x).1) ∧ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  have hX : ∀ x ∈ A, (A.card : ℝ) / 2 ≤ G.crossDegree B x := fun x hx ↦ by
    rw [hA, ← degree_eq_crossDegree_of_isBipartiteWith_left hbip hx]
    exact hmin.trans (Nat.cast_le.mpr (G.minDegree_le_degree x))
  have hY : ∀ y ∈ B, (B.card : ℝ) / 2 ≤ G.crossDegree A y := fun y hy ↦ by
    rw [hB, ← degree_eq_crossDegree_of_isBipartiteWith_right hbip hy]
    exact hmin.trans (Nat.cast_le.mpr (G.minDegree_le_degree y))
  obtain ⟨m, hm⟩ :=
    exists_bipartite_perfectMatching_of_half_card_le_crossDegree G A B (hA.trans hB.symm) hX hY
  refine ⟨⟨m, hm⟩, ⟨subgraphOfBipartiteEquiv m hm, ?_⟩⟩
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  have hvAB : v ∈ A ∨ v ∈ B := by
    have hv : v ∈ A ∪ B := huniv ▸ Finset.mem_univ v
    exact Finset.mem_union.mp hv
  rcases hvAB with hvA | hvB
  · have hvnotB : v ∉ B := Set.disjoint_left.mp hbip.disjoint hvA
    refine ⟨(m ⟨v, hvA⟩).1,
      (subgraphOfBipartiteEquiv_adj m hm v _).mpr (Or.inl ⟨hvA, (m ⟨v, hvA⟩).2, rfl⟩),
      fun w hw ↦ ?_⟩
    rcases (subgraphOfBipartiteEquiv_adj m hm v w).mp hw with ⟨ha, _, heq⟩ | ⟨hb, _, _⟩
    · exact (congrArg Subtype.val heq).symm
    · exact (hvnotB hb).elim
  · have hvnotA : v ∉ A := Set.disjoint_right.mp hbip.disjoint hvB
    refine ⟨(m.symm ⟨v, hvB⟩).1,
      (subgraphOfBipartiteEquiv_adj m hm v _).mpr
        (Or.inr ⟨hvB, (m.symm ⟨v, hvB⟩).2, m.apply_symm_apply ⟨v, hvB⟩⟩),
      fun w hw ↦ ?_⟩
    rcases (subgraphOfBipartiteEquiv_adj m hm v w).mp hw with ⟨ha, _, _⟩ | ⟨hb, ha, heq⟩
    · exact (hvnotA ha).elim
    · have hsymm : ⟨w, ha⟩ = m.symm ⟨v, hb⟩ := m.eq_symm_apply.mpr heq
      exact congrArg Subtype.val hsymm

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

/-- Non-complete `2`-regular bipartite `6`-cycle on `Fin 6` with parts `{0, 1, 2}` and
`{3, 4, 5}`, obtained from the complete bipartite graph by deleting the three parallel edges
`{0, 3}`, `{1, 4}`, and `{2, 5}`. -/
def bipartiteSixCycle : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 < 3 ∧ 3 ≤ v.1 ∧ u.1 + 3 ≠ v.1) ∨ (v.1 < 3 ∧ 3 ≤ u.1 ∧ v.1 + 3 ≠ u.1)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun v h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Adjacency characterization for `bipartiteSixCycle`. -/
@[simp, grind =]
lemma bipartiteSixCycle_adj (u v : Fin 6) :
    bipartiteSixCycle.Adj u v ↔
      (u.1 < 3 ∧ 3 ≤ v.1 ∧ u.1 + 3 ≠ v.1) ∨ (v.1 < 3 ∧ 3 ≤ u.1 ∧ v.1 + 3 ≠ u.1) := Iff.rfl

/-- Unapplied definition of `bipartiteSixCycle`. -/
lemma bipartiteSixCycle_def :
    bipartiteSixCycle =
      { Adj := fun u v : Fin 6 ↦
          (u.1 < 3 ∧ 3 ≤ v.1 ∧ u.1 + 3 ≠ v.1) ∨ (v.1 < 3 ∧ 3 ≤ u.1 ∧ v.1 + 3 ≠ u.1)
        symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
        loopless := ⟨fun v h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩ } := by
  ext u v
  exact bipartiteSixCycle_adj u v

/-- Computable `DecidableRel` instance on `bipartiteSixCycle.Adj`. -/
scoped instance instDecidableRelBipartiteSixCycle : DecidableRel bipartiteSixCycle.Adj :=
  fun u v ↦ decidable_of_iff _ (bipartiteSixCycle_adj u v).symm

/-- Non-complete positive witness for `exists_isPerfectMatching_of_isBipartiteWith_minDegree` at
`n = 3`: `bipartiteSixCycle` on `A = {0, 1, 2}` and `B = {3, 4, 5}` is bipartite, non-complete
(`¬ Adj 0 3`), has minimum degree `2 ≥ 3 / 2`, and admits a perfect matching. -/
theorem exists_nontrivial_bipartiteSixCycle_perfectMatching :
    let A : Finset (Fin 6) := {0, 1, 2}
    let B : Finset (Fin 6) := {3, 4, 5}
    bipartiteSixCycle.IsBipartiteWith (A : Set (Fin 6)) (B : Set (Fin 6)) ∧
      A ∪ B = Finset.univ ∧ A.card = 3 ∧ B.card = 3 ∧
      ¬ bipartiteSixCycle.Adj 0 3 ∧
      bipartiteSixCycle.minDegree = 2 ∧
      ((3 : ℝ) / 2 ≤ bipartiteSixCycle.minDegree) ∧
      (∃ M : bipartiteSixCycle.Subgraph, M.IsPerfectMatching) := by
  dsimp only
  let A : Finset (Fin 6) := {0, 1, 2}
  let B : Finset (Fin 6) := {3, 4, 5}
  have hbip : bipartiteSixCycle.IsBipartiteWith (A : Set (Fin 6)) (B : Set (Fin 6)) := by
    refine ⟨Finset.disjoint_coe.mpr (by decide), ?_⟩
    intro u v huv
    simp only [Finset.mem_coe]
    revert u v huv
    decide
  have huniv : A ∪ B = Finset.univ := by decide
  have hA : A.card = 3 := by decide
  have hB : B.card = 3 := by decide
  have hmin_eq : bipartiteSixCycle.minDegree = 2 := by decide
  have hmin : (3 : ℝ) / 2 ≤ bipartiteSixCycle.minDegree := by
    rw [hmin_eq]
    norm_num
  refine ⟨hbip, huniv, hA, hB, by decide, hmin_eq, hmin, ?_⟩
  exact (exists_isPerfectMatching_of_isBipartiteWith_minDegree
    bipartiteSixCycle A B 3 hbip huniv hA hB hmin).2

/-- Bipartite graph on `Fin 6` with parts `{0, 1, 2}` and `{3, 4, 5}` consisting of two disjoint
cherries `0 - 3 - 1` and `4 - 2 - 5`, achieving minimum degree `1 = ⌈3 / 2⌉ - 1 < 3 / 2` with no
perfect matching. -/
def bipartiteTwoCherries : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∨ u = 1) ∧ v = 3) ∨ (u = 2 ∧ (v = 4 ∨ v = 5)) ∨
    ((v = 0 ∨ v = 1) ∧ u = 3) ∨ (v = 2 ∧ (u = 4 ∨ u = 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨rfl | rfl, h3⟩ | ⟨rfl, h4 | h5⟩ | ⟨rfl | rfl, h3⟩ | ⟨rfl, h4 | h5⟩ <;>
      omega⟩

/-- Adjacency characterization for `bipartiteTwoCherries`. -/
@[simp, grind =]
lemma bipartiteTwoCherries_adj (u v : Fin 6) :
    bipartiteTwoCherries.Adj u v ↔
      ((u = 0 ∨ u = 1) ∧ v = 3) ∨ (u = 2 ∧ (v = 4 ∨ v = 5)) ∨
      ((v = 0 ∨ v = 1) ∧ u = 3) ∨ (v = 2 ∧ (u = 4 ∨ u = 5)) := Iff.rfl

/-- Unapplied definition of `bipartiteTwoCherries`. -/
lemma bipartiteTwoCherries_def :
    bipartiteTwoCherries =
      { Adj := fun u v : Fin 6 ↦
          ((u = 0 ∨ u = 1) ∧ v = 3) ∨ (u = 2 ∧ (v = 4 ∨ v = 5)) ∨
          ((v = 0 ∨ v = 1) ∧ u = 3) ∨ (v = 2 ∧ (u = 4 ∨ u = 5))
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun v h ↦ by
          rcases h with ⟨rfl | rfl, h3⟩ | ⟨rfl, h4 | h5⟩ | ⟨rfl | rfl, h3⟩ | ⟨rfl, h4 | h5⟩ <;>
            omega⟩ } := by
  ext u v
  exact bipartiteTwoCherries_adj u v

/-- Computable `DecidableRel` instance on `bipartiteTwoCherries.Adj`. -/
scoped instance instDecidableRelBipartiteTwoCherries : DecidableRel bipartiteTwoCherries.Adj :=
  fun u v ↦ decidable_of_iff _ (bipartiteTwoCherries_adj u v).symm

private lemma eq_three_of_bipartiteTwoCherries_adj_zero {w : Fin 6}
    (h : bipartiteTwoCherries.Adj 0 w) : w = 3 := by
  rw [bipartiteTwoCherries_adj] at h
  rcases h with ⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ | ⟨_, h0⟩ <;> omega

private lemma eq_three_of_bipartiteTwoCherries_adj_one {w : Fin 6}
    (h : bipartiteTwoCherries.Adj 1 w) : w = 3 := by
  rw [bipartiteTwoCherries_adj] at h
  rcases h with ⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ | ⟨_, h1⟩ <;> omega

/-- Sharpness of the `n / 2` minimum-degree threshold in
`exists_isPerfectMatching_of_isBipartiteWith_minDegree`: at `n = 3`, `bipartiteTwoCherries` is
bipartite on `{0, 1, 2}` and `{3, 4, 5}` with `minDegree = 1 < 3 / 2`, and admits neither an
adjacency-preserving bijection `↥A ≃ ↥B` nor a spanning perfect-matching subgraph. -/
theorem bipartiteTwoCherries_sharpness :
    let A : Finset (Fin 6) := {0, 1, 2}
    let B : Finset (Fin 6) := {3, 4, 5}
    bipartiteTwoCherries.IsBipartiteWith (A : Set (Fin 6)) (B : Set (Fin 6)) ∧
      A ∪ B = Finset.univ ∧ A.card = 3 ∧ B.card = 3 ∧
      bipartiteTwoCherries.minDegree = 1 ∧
      (¬ ∃ m : ↥A ≃ ↥B, ∀ x : ↥A, bipartiteTwoCherries.Adj x.1 (m x).1) ∧
      (¬ ∃ M : bipartiteTwoCherries.Subgraph, M.IsPerfectMatching) := by
  dsimp only
  let A : Finset (Fin 6) := {0, 1, 2}
  let B : Finset (Fin 6) := {3, 4, 5}
  have hbip : bipartiteTwoCherries.IsBipartiteWith (A : Set (Fin 6)) (B : Set (Fin 6)) := by
    refine ⟨Finset.disjoint_coe.mpr (by decide), ?_⟩
    intro u v huv
    simp only [Finset.mem_coe]
    revert u v huv
    decide
  refine ⟨hbip, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hm0 : (m ⟨0, by decide⟩).1 = 3 :=
      eq_three_of_bipartiteTwoCherries_adj_zero (hm ⟨0, by decide⟩)
    have hm1 : (m ⟨1, by decide⟩).1 = 3 :=
      eq_three_of_bipartiteTwoCherries_adj_one (hm ⟨1, by decide⟩)
    have heq : m ⟨0, by decide⟩ = m ⟨1, by decide⟩ := Subtype.ext (hm0.trans hm1.symm)
    have h01 : (⟨0, by decide⟩ : ↥A) = ⟨1, by decide⟩ := m.injective heq
    exact absurd (congrArg Subtype.val h01) (by decide)
  · rintro ⟨M, hM⟩
    rw [Subgraph.isPerfectMatching_iff] at hM
    obtain ⟨w₀, hw₀, _⟩ := hM 0
    obtain ⟨w₁, hw₁, _⟩ := hM 1
    obtain ⟨w₃, _, hw₃uniq⟩ := hM 3
    have hw₀3 : w₀ = 3 := eq_three_of_bipartiteTwoCherries_adj_zero (M.adj_sub hw₀)
    have hw₁3 : w₁ = 3 := eq_three_of_bipartiteTwoCherries_adj_one (M.adj_sub hw₁)
    subst hw₀3 hw₁3
    have h0eq : (0 : Fin 6) = w₃ := hw₃uniq 0 hw₀.symm
    have h1eq : (1 : Fin 6) = w₃ := hw₃uniq 1 hw₁.symm
    exact absurd (h0eq.trans h1eq.symm) (by decide)

end Papers.arxiv_2310_04138
