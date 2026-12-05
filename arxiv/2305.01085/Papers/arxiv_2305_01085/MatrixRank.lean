module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Serial Exchanges in
   Random Bases", arXiv:2305.01085 (v1), https://arxiv.org/abs/2305.01085v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Matrix Nonsingularity, Euler's Pentagonal Lower Bound, and Sequential Full Rank

This module formalizes the finite-field matrix rank and determinant probability formulas and
associated infinite-product bounds from Section 3 of Sean McGuinness,
*Serial Exchanges in Random Bases* (`arXiv:2305.01085v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_01085.nonsingularProb`: the finite product
  $\alpha_k = \prod_{i=1}^k (1 - q^{-i})$ giving the probability that a uniform $k \times k$
  matrix over $\mathbb{F}_q$ is nonsingular.
- `Papers.arxiv_2305_01085.eulerAlpha`: the infinite product
  $\alpha = \prod_{i=1}^\infty (1 - q^{-i})$, together with `multipliable_eulerAlpha_term`,
  `eulerAlpha_gt` ($\alpha > 1 - q^{-1} - q^{-2}$ for $q > 1$), `five_ninths_lt_eulerAlpha`
  ($\alpha > 5/9$ for $q > 2$), and `eulerAlpha_lt_nonsingularProb` ($\alpha < \alpha_k$).
- `Papers.arxiv_2305_01085.seqFullRankProb`: the parameter $\beta_k = (1 - q^{-1})^k$ giving the
  probability that a uniform $k \times k$ matrix over $\mathbb{F}_q$ has sequential full rank.
- `Papers.arxiv_2305_01085.natCard_nonsingular`, `Papers.arxiv_2305_01085.card_nonsingular`,
  `Papers.arxiv_2305_01085.card_nonsingular_div`, and
  `Papers.arxiv_2305_01085.uniformOn_nonsingular`: exact count and uniform probability $\alpha_k$
  of nonsingular $k \times k$ matrices over a finite field.
- `Papers.arxiv_2305_01085.HasSeqFullRank`: sequential full rank of a $k \times k$ matrix,
  requiring all leading principal submatrices $A_{[i],[i]}$ ($1 \le i \le k$) to be nonsingular.
- `Papers.arxiv_2305_01085.natCard_hasSeqFullRank`,
  `Papers.arxiv_2305_01085.card_hasSeqFullRank`,
  `Papers.arxiv_2305_01085.card_hasSeqFullRank_div`, and
  `Papers.arxiv_2305_01085.uniformOn_hasSeqFullRank`: exact count $(q - 1)^k q^{k^2 - k}$ and
  uniform probability $\beta_k = (1 - q^{-1})^k$ of sequential-full-rank matrices, plus invariance
  under left invertible lower-triangular and right invertible upper-triangular multiplication.

## Source correspondence

-  (Section 3, lines 367–376): `isUnit_det_iff_rank_eq`,
  `natCard_nonsingular`, `natCard_rank_eq`, `card_nonsingular`, `card_rank_eq`,
  `card_nonsingular_div`, `uniformOn_nonsingular`, `uniformOfFinset_nonsingular`.
- Euler pentagonal lower bound (Section 3, lines 378 and 551): `one_sub_sub_sq_lt_tprod`,
  `eulerAlpha_gt`, `five_ninths_lt_eulerAlpha`, `eulerAlpha_lt_nonsingularProb`.
- Sequential full rank definition and  (Section 3, lines 380–398): `HasSeqFullRank`,
  `seqFullRankProb`, `natCard_hasSeqFullRank`, `card_hasSeqFullRank`, `card_hasSeqFullRank_div`,
  `uniformOn_hasSeqFullRank`, `uniformOfFinset_hasSeqFullRank`,
  `hasSeqFullRank_mul_left_of_lowerTriangular`, `hasSeqFullRank_mul_right_of_upperTriangular`.
-/

public section

namespace Papers.arxiv_2305_01085

open scoped Matrix

/-! ### Section 1: Probability parameters $\alpha_k$, $\alpha$, and $\beta_k$ -/

/-- Probability $\alpha_k = \prod_{i=1}^k (1 - q^{-i})$ that a uniformly chosen $k \times k$
matrix over a finite field of order $q$ is nonsingular. -/
noncomputable def nonsingularProb (q k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, (1 - 1 / (q : ℝ) ^ i)

/-- Explicit unfolding of `nonsingularProb`. -/
theorem nonsingularProb_def (q k : ℕ) :
    nonsingularProb q k = ∏ i ∈ Finset.Icc 1 k, (1 - 1 / (q : ℝ) ^ i) := by
  rfl

/-- `nonsingularProb` reindexed over `Finset.range k`. -/
theorem nonsingularProb_eq_prod_range (q k : ℕ) :
    nonsingularProb q k = ∏ i ∈ Finset.range k, (1 - 1 / (q : ℝ) ^ (i + 1)) := by
  rw [nonsingularProb_def]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), Finset.prod_range_succ, ih]

/-- `nonsingularProb` reindexed over `Fin k`. -/
theorem nonsingularProb_eq_prod_fin (q k : ℕ) :
    nonsingularProb q k = ∏ i : Fin k, (1 - 1 / (q : ℝ) ^ (i.val + 1)) := by
  rw [nonsingularProb_eq_prod_range, ← Fin.prod_univ_eq_prod_range]

@[simp, grind =]
theorem nonsingularProb_zero (q : ℕ) : nonsingularProb q 0 = 1 := by
  simp [nonsingularProb_eq_prod_range]

theorem nonsingularProb_succ (q k : ℕ) :
    nonsingularProb q (k + 1) = nonsingularProb q k * (1 - 1 / (q : ℝ) ^ (k + 1)) := by
  rw [nonsingularProb_eq_prod_range, Finset.prod_range_succ, ← nonsingularProb_eq_prod_range]

@[simp, grind =]
theorem nonsingularProb_one (q : ℕ) : nonsingularProb q 1 = 1 - 1 / (q : ℝ) := by
  simp [nonsingularProb_succ]

/-- Infinite product $\alpha = \prod_{i=1}^\infty (1 - q^{-i})$ bounding `nonsingularProb q k`
strictly from below for all $k$ when $q > 1$. -/
noncomputable def eulerAlpha (q : ℕ) : ℝ :=
  ∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (i + 1))

/-- Explicit unfolding of `eulerAlpha`. -/
theorem eulerAlpha_def (q : ℕ) :
    eulerAlpha q = ∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (i + 1)) := by
  rfl

/-- Parameter $\beta_k = (1 - q^{-1})^k$ giving the probability that a uniformly chosen $k \times k$
matrix over a finite field of order $q$ has sequential full rank. -/
noncomputable def seqFullRankProb (q k : ℕ) : ℝ :=
  (1 - 1 / (q : ℝ)) ^ k

/-- Explicit unfolding of `seqFullRankProb`. -/
theorem seqFullRankProb_def (q k : ℕ) :
    seqFullRankProb q k = (1 - 1 / (q : ℝ)) ^ k := by
  rfl

@[simp, grind =]
theorem seqFullRankProb_zero (q : ℕ) : seqFullRankProb q 0 = 1 := by
  rw [seqFullRankProb_def, pow_zero]

theorem seqFullRankProb_succ (q k : ℕ) :
    seqFullRankProb q (k + 1) = seqFullRankProb q k * (1 - 1 / (q : ℝ)) := by
  rw [seqFullRankProb_def, seqFullRankProb_def, pow_succ]

@[simp, grind =]
theorem seqFullRankProb_one (q : ℕ) : seqFullRankProb q 1 = 1 - 1 / (q : ℝ) := by
  rw [seqFullRankProb_def, pow_one]

private lemma eulerAlpha_factor_pos {q : ℕ} (hq : 1 < q) (i : ℕ) :
    0 < 1 - 1 / (q : ℝ) ^ (i + 1) := by
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow : (1 : ℝ) < (q : ℝ) ^ (i + 1) := one_lt_pow₀ hq_real (Nat.succ_ne_zero i)
  have hdiv : 1 / (q : ℝ) ^ (i + 1) < 1 := (div_lt_one (zero_lt_one.trans hpow)).mpr hpow
  linarith

private lemma eulerAlpha_factor_nonneg {q : ℕ} (hq : 0 < q) (i : ℕ) :
    0 ≤ 1 - 1 / (q : ℝ) ^ (i + 1) := by
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow : (1 : ℝ) ≤ (q : ℝ) ^ (i + 1) := one_le_pow₀ hq_one
  have hdiv : 1 / (q : ℝ) ^ (i + 1) ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
  linarith

private lemma eulerAlpha_factor_lt_one {q : ℕ} (hq : 0 < q) (i : ℕ) :
    1 - 1 / (q : ℝ) ^ (i + 1) < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv_pos : 0 < 1 / (q : ℝ) ^ (i + 1) := one_div_pos.mpr (pow_pos hq_pos _)
  linarith

/-- For $q > 1$, every factor $1 - q^{-(i+1)}$ is multipliable over $i \in \mathbb{N}$. -/
theorem multipliable_eulerAlpha_term {q : ℕ} (hq : 1 < q) :
    Multipliable (fun i : ℕ ↦ 1 - 1 / (q : ℝ) ^ (i + 1)) := by
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hx0 : 0 < ((q : ℝ)⁻¹ : ℝ) := inv_pos.mpr (zero_lt_one.trans hq_real)
  have hnorm : ‖((q : ℝ)⁻¹ : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx0]
    exact inv_lt_one_of_one_lt₀ hq_real
  have hmp := (hasProd_eulerFunction hnorm).multipliable
  refine hmp.congr fun i ↦ ?_
  rw [inv_pow, one_div]

/-- For $q > 1$, $\alpha_k > 0$ for all $k$. -/
theorem nonsingularProb_pos {q : ℕ} (hq : 1 < q) (k : ℕ) :
    0 < nonsingularProb q k := by
  rw [nonsingularProb_eq_prod_range]
  exact Finset.prod_pos fun i _ ↦ eulerAlpha_factor_pos hq i

/-- For $q > 0$, $0 \le \alpha_k$ for all $k$. -/
theorem nonsingularProb_nonneg {q : ℕ} (hq : 0 < q) (k : ℕ) :
    0 ≤ nonsingularProb q k := by
  rw [nonsingularProb_eq_prod_range]
  exact Finset.prod_nonneg fun i _ ↦ eulerAlpha_factor_nonneg hq i

/-- For $q > 0$, $\alpha_k \le 1$ for all $k$. -/
theorem nonsingularProb_le_one {q : ℕ} (hq : 0 < q) (k : ℕ) :
    nonsingularProb q k ≤ 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [nonsingularProb_succ]
    have h0 := eulerAlpha_factor_nonneg hq m
    have h1 := (eulerAlpha_factor_lt_one hq m).le
    have hp := nonsingularProb_nonneg hq m
    nlinarith

/-- For $q > 1$ and $k > 0$, $\alpha_k < 1$. -/
theorem nonsingularProb_lt_one {q k : ℕ} (hq : 1 < q) (hk : 0 < k) :
    nonsingularProb q k < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [nonsingularProb_succ]
  have hm_pos : 0 < nonsingularProb q m := nonsingularProb_pos hq m
  have hm_le : nonsingularProb q m ≤ 1 := nonsingularProb_le_one (zero_lt_one.trans hq) m
  have hf_pos : 0 < 1 - 1 / (q : ℝ) ^ (m + 1) := eulerAlpha_factor_pos hq m
  have hf_lt : 1 - 1 / (q : ℝ) ^ (m + 1) < 1 := eulerAlpha_factor_lt_one (zero_lt_one.trans hq) m
  nlinarith

/-- For $q > 1$, $k \mapsto \alpha_k$ is strictly decreasing. -/
theorem nonsingularProb_strictAnti {q : ℕ} (hq : 1 < q) :
    StrictAnti (nonsingularProb q) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [nonsingularProb_succ]
  have hk_pos : 0 < nonsingularProb q k := nonsingularProb_pos hq k
  have hf_lt : 1 - 1 / (q : ℝ) ^ (k + 1) < 1 := eulerAlpha_factor_lt_one (zero_lt_one.trans hq) k
  nlinarith

/-- For $q > 1$, $k \mapsto \alpha_k$ is antitone. -/
theorem nonsingularProb_antitone {q : ℕ} (hq : 1 < q) :
    Antitone (nonsingularProb q) :=
  (nonsingularProb_strictAnti hq).antitone

/-- For $q > 1$, $\beta_k > 0$ for all $k$. -/
theorem seqFullRankProb_pos {q : ℕ} (hq : 1 < q) (k : ℕ) :
    0 < seqFullRankProb q k := by
  rw [seqFullRankProb_def]
  have h0 : 0 < 1 - 1 / (q : ℝ) := by
    simpa only [zero_add, pow_one] using eulerAlpha_factor_pos hq 0
  exact pow_pos h0 k

/-- For $q > 0$, $0 \le \beta_k$ for all $k$. -/
theorem seqFullRankProb_nonneg {q : ℕ} (hq : 0 < q) (k : ℕ) :
    0 ≤ seqFullRankProb q k := by
  rw [seqFullRankProb_def]
  have h0 : 0 ≤ 1 - 1 / (q : ℝ) := by
    simpa only [zero_add, pow_one] using eulerAlpha_factor_nonneg hq 0
  exact pow_nonneg h0 k

/-- For $q > 0$, $\beta_k \le 1$ for all $k$. -/
theorem seqFullRankProb_le_one {q : ℕ} (hq : 0 < q) (k : ℕ) :
    seqFullRankProb q k ≤ 1 := by
  rw [seqFullRankProb_def]
  have h0 : 0 ≤ 1 - 1 / (q : ℝ) := by
    simpa only [zero_add, pow_one] using eulerAlpha_factor_nonneg hq 0
  have h1 : 1 - 1 / (q : ℝ) ≤ 1 := by
    simpa only [zero_add, pow_one] using (eulerAlpha_factor_lt_one hq 0).le
  exact pow_le_one₀ h0 h1

/-- For $q > 1$ and $k > 0$, $\beta_k < 1$. -/
theorem seqFullRankProb_lt_one {q k : ℕ} (hq : 1 < q) (hk : 0 < k) :
    seqFullRankProb q k < 1 := by
  rw [seqFullRankProb_def]
  have h0 : 0 ≤ 1 - 1 / (q : ℝ) := by
    simpa only [zero_add, pow_one] using (eulerAlpha_factor_pos hq 0).le
  have h1 : 1 - 1 / (q : ℝ) < 1 := by
    simpa only [zero_add, pow_one] using eulerAlpha_factor_lt_one (zero_lt_one.trans hq) 0
  exact pow_lt_one₀ h0 h1 hk.ne'

/-- For $q > 0$, $\beta_k \le \alpha_k$ for all $k$. -/
theorem seqFullRankProb_le_nonsingularProb {q : ℕ} (hq : 0 < q) (k : ℕ) :
    seqFullRankProb q k ≤ nonsingularProb q k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [seqFullRankProb_succ, nonsingularProb_succ]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hpow : (q : ℝ) ≤ (q : ℝ) ^ (m + 1) := le_self_pow₀ hq1 (Nat.succ_ne_zero m)
    have hdiv : 1 / (q : ℝ) ^ (m + 1) ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hfac : 1 - 1 / (q : ℝ) ≤ 1 - 1 / (q : ℝ) ^ (m + 1) := by linarith
    have h0 : 0 ≤ 1 - 1 / (q : ℝ) := by
      simpa only [zero_add, pow_one] using eulerAlpha_factor_nonneg hq 0
    exact mul_le_mul ih hfac h0 (nonsingularProb_nonneg hq m)

/-! ### Section 2: Euler's pentagonal lower bound for $\alpha$ -/

private lemma negOnePow_natCast_real_of_even {n : ℕ} (hn : Even n) :
    (((n : ℤ).negOnePow : ℤ) : ℝ) = 1 := by
  have hz : ((n : ℤ).negOnePow : ℤ) = 1 := by
    rw [Int.coe_negOnePow_natCast]
    exact hn.neg_one_pow
  exact_mod_cast hz

private lemma negOnePow_natCast_real_of_odd {n : ℕ} (hn : Odd n) :
    (((n : ℤ).negOnePow : ℤ) : ℝ) = -1 := by
  have hz : ((n : ℤ).negOnePow : ℤ) = -1 := by
    rw [Int.coe_negOnePow_natCast]
    exact hn.neg_one_pow
  exact_mod_cast hz

/-- For every $x \in (0, 1)$, Euler's pentagonal number theorem yields the strict lower bound
$\prod_{n=0}^\infty (1 - x^{n+1}) > 1 - x - x^2$. -/
theorem one_sub_sub_sq_lt_tprod {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - x - x ^ 2 < ∏' n : ℕ, (1 - x ^ (n + 1)) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hx0]
  rw [← eulerFunction_eq_tprod hnorm, eulerFunction_eq_tsum_pentagonal x]
  let f : ℤ → ℝ := fun k ↦ (k.negOnePow : ℝ) * x ^ pentagonal k
  have habs : Summable (fun k : ℤ ↦ x ^ pentagonal k) :=
    (summable_geometric_of_lt_one hx0.le hx1).comp_injective pentagonal_injective
  have hf_of_inj : ∀ {g : ℕ → ℤ}, Function.Injective g → Summable (fun n : ℕ ↦ f (g n)) := by
    intro g hg
    refine Summable.of_norm_bounded (habs.comp_injective hg) fun a ↦ ?_
    simp only [f, Function.comp_apply, norm_mul, Int.cast_negOnePow, Real.norm_eq_abs]
    have hsign : |((-1 : ℝ) ^ g a)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [hsign, one_mul, abs_of_pos (pow_pos hx0 _)]
  have hsum_pos : Summable (fun n : ℕ ↦ f n) := hf_of_inj Nat.cast_injective
  have hsum_neg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hf_of_inj (by intro a b h; dsimp only at h; omega)
  change 1 - x - x ^ 2 < ∑' k : ℤ, f k
  rw [tsum_of_nat_of_neg_add_one hsum_pos hsum_neg]
  -- Nonnegative indices: split off `n = 0, 1` and pair `(2m + 2, 2m + 3)`.
  have hpos_split := hsum_pos.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hpos_split
  let g_pos : ℕ → ℝ := fun n ↦ f ((n + 2 : ℕ) : ℤ)
  have hg_pos_even : Summable (fun m : ℕ ↦ g_pos (2 * m)) :=
    hf_of_inj (by intro a b h; dsimp only at h; omega)
  have hg_pos_odd : Summable (fun m : ℕ ↦ g_pos (2 * m + 1)) :=
    hf_of_inj (by intro a b h; dsimp only at h; omega)
  have hpos_pair_pos : ∀ m : ℕ, 0 < g_pos (2 * m) + g_pos (2 * m + 1) := fun m ↦ by
    have hev := negOnePow_natCast_real_of_even (n := 2 * m + 2) ⟨m + 1, by ring⟩
    have hod := negOnePow_natCast_real_of_odd (n := 2 * m + 1 + 2) ⟨m + 1, by ring⟩
    have hlt : pentagonal ((2 * m + 2 : ℕ) : ℤ) < pentagonal ((2 * m + 1 + 2 : ℕ) : ℤ) :=
      pentagonal_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have hpow := pow_lt_pow_right_of_lt_one₀ hx0 hx1 hlt
    dsimp only [g_pos, f]
    rw [hev, hod, one_mul, neg_one_mul]
    linarith
  have hpos_tail_pos : 0 < ∑' n : ℕ, g_pos n := by
    rw [← tsum_even_add_odd (f := g_pos) hg_pos_even hg_pos_odd, ← hg_pos_even.tsum_add hg_pos_odd]
    exact (hg_pos_even.add hg_pos_odd).tsum_pos (fun m ↦ (hpos_pair_pos m).le) 0 (hpos_pair_pos 0)
  -- Negative indices: split off `k = -1` and pair `(-(2m + 2), -(2m + 3))`.
  have hneg_split := hsum_neg.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hneg_split
  let g_neg : ℕ → ℝ := fun n ↦ f (-(((n + 1 : ℕ) : ℤ) + 1))
  have hg_neg_even : Summable (fun m : ℕ ↦ g_neg (2 * m)) :=
    hf_of_inj (by intro a b h; dsimp only at h; omega)
  have hg_neg_odd : Summable (fun m : ℕ ↦ g_neg (2 * m + 1)) :=
    hf_of_inj (by intro a b h; dsimp only at h; omega)
  have hneg_pair_pos : ∀ m : ℕ, 0 < g_neg (2 * m) + g_neg (2 * m + 1) := fun m ↦ by
    have hc1 : -(((2 * m + 1 : ℕ) : ℤ) + 1) = -((2 * m + 2 : ℕ) : ℤ) := by push_cast; ring
    have hc2 : -(((2 * m + 1 + 1 : ℕ) : ℤ) + 1) = -((2 * m + 3 : ℕ) : ℤ) := by push_cast; ring
    have hev : ((-((2 * m + 2 : ℕ) : ℤ)).negOnePow : ℝ) = 1 := by
      rw [Int.negOnePow_neg]
      exact negOnePow_natCast_real_of_even ⟨m + 1, by ring⟩
    have hod : ((-((2 * m + 3 : ℕ) : ℤ)).negOnePow : ℝ) = -1 := by
      rw [Int.negOnePow_neg]
      exact negOnePow_natCast_real_of_odd ⟨m + 1, by ring⟩
    have hlt : pentagonal (-((2 * m + 2 : ℕ) : ℤ)) < pentagonal (-((2 * m + 3 : ℕ) : ℤ)) :=
      pentagonal_strictAntiOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
    have hpow := pow_lt_pow_right_of_lt_one₀ hx0 hx1 hlt
    dsimp only [g_neg, f]
    rw [hc1, hc2, hev, hod, one_mul, neg_one_mul]
    linarith
  have hneg_tail_pos : 0 < ∑' n : ℕ, g_neg n := by
    rw [← tsum_even_add_odd (f := g_neg) hg_neg_even hg_neg_odd, ← hg_neg_even.tsum_add hg_neg_odd]
    exact (hg_neg_even.add hg_neg_odd).tsum_pos (fun m ↦ (hneg_pair_pos m).le) 0 (hneg_pair_pos 0)
  -- Leading pentagonal terms `k = 0, 1, -1`.
  have hf0 : f ((0 : ℕ) : ℤ) = 1 := by simp [f, pentagonal_def]
  have hf1 : f ((1 : ℕ) : ℤ) = -x := by
    have hp1 : pentagonal 1 = 1 := by grind [pentagonal_def]
    simp [f, hp1]
  have hfm1 : f (-(((0 : ℕ) : ℤ) + 1)) = -x ^ 2 := by
    have hpm1 : pentagonal (-1) = 2 := by grind [pentagonal_def]
    simp [f, hpm1]
  change f ((0 : ℕ) : ℤ) + f ((1 : ℕ) : ℤ) + ∑' n : ℕ, g_pos n = ∑' n : ℕ, f n at hpos_split
  change f (-(((0 : ℕ) : ℤ) + 1)) + ∑' n : ℕ, g_neg n =
    ∑' n : ℕ, f (-((n : ℤ) + 1)) at hneg_split
  linarith

/-- For every integer $q > 1$, Euler's pentagonal number theorem implies
$\alpha = \prod_{i=1}^\infty (1 - q^{-i}) > 1 - q^{-1} - q^{-2}$. -/
theorem eulerAlpha_gt {q : ℕ} (hq : 1 < q) :
    1 - 1 / (q : ℝ) - 1 / (q : ℝ) ^ 2 < eulerAlpha q := by
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hx0 : 0 < (1 / (q : ℝ) : ℝ) := one_div_pos.mpr (zero_lt_one.trans hq_real)
  have hx1 : (1 / (q : ℝ) : ℝ) < 1 := (div_lt_one (zero_lt_one.trans hq_real)).mpr hq_real
  have h := one_sub_sub_sq_lt_tprod hx0 hx1
  rw [one_div_pow] at h
  refine h.trans_eq ?_
  rw [eulerAlpha_def]
  congr 1
  ext n
  rw [one_div_pow]

/-- For $q > 1$ (so $q \ge 2$), $\alpha > 1/4$. -/
theorem one_fourth_lt_eulerAlpha {q : ℕ} (hq : 1 < q) :
    1 / 4 < eulerAlpha q := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
  have hpow : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
  linarith [eulerAlpha_gt hq]

/-- For $q > 2$ (so $q \ge 3$), $\alpha > 5/9$. -/
theorem five_ninths_lt_eulerAlpha {q : ℕ} (hq : 2 < q) :
    5 / 9 < eulerAlpha q := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
  have hpow : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hpow
  linarith [eulerAlpha_gt (by omega : 1 < q)]

/-- For $q > 1$, $\alpha > 0$. -/
theorem eulerAlpha_pos {q : ℕ} (hq : 1 < q) : 0 < eulerAlpha q :=
  by linarith [one_fourth_lt_eulerAlpha hq]

private lemma multipliable_eulerAlpha_shift {q : ℕ} (hq : 1 < q) (k : ℕ) :
    Multipliable (fun j : ℕ ↦ 1 - 1 / (q : ℝ) ^ (j + k + 1)) := by
  apply multipliable_one_sub_of_summable
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hx0 : 0 ≤ (1 / (q : ℝ) : ℝ) := by positivity
  have hx1 : (1 / (q : ℝ) : ℝ) < 1 := (div_lt_one (zero_lt_one.trans hq_real)).mpr hq_real
  have hg := (summable_geometric_of_lt_one hx0 hx1).mul_right ((1 / (q : ℝ)) ^ (k + 1))
  refine hg.congr fun j ↦ ?_
  rw [← pow_add, ← Nat.add_assoc, one_div_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Product-splitting formula $\alpha = \alpha_k \cdot \prod_{j=0}^\infty (1 - q^{-(j + k + 1)})$
for $q > 1$. -/
theorem eulerAlpha_eq_nonsingularProb_mul_tail {q : ℕ} (hq : 1 < q) (k : ℕ) :
    eulerAlpha q =
      nonsingularProb q k * ∏' j : ℕ, (1 - 1 / (q : ℝ) ^ (j + k + 1)) := by
  have hmp := multipliable_eulerAlpha_shift hq k
  have hsplit := hmp.prod_mul_tprod_nat_mul' (f := fun i : ℕ ↦ 1 - 1 / (q : ℝ) ^ (i + 1))
  rw [eulerAlpha_def, nonsingularProb_eq_prod_range]
  exact hsplit.symm

/-- For $q > 1$ and every $k \in \mathbb{N}$, $\alpha < \alpha_k$. -/
theorem eulerAlpha_lt_nonsingularProb {q : ℕ} (hq : 1 < q) (k : ℕ) :
    eulerAlpha q < nonsingularProb q k := by
  rw [eulerAlpha_eq_nonsingularProb_mul_tail hq k]
  let g : ℕ → ℝ := fun j ↦ 1 - 1 / (q : ℝ) ^ (j + k + 1)
  have hg1_mp : Multipliable (fun j : ℕ ↦ g (j + 1)) := by
    refine (multipliable_eulerAlpha_shift hq (k + 1)).congr fun j ↦ ?_
    dsimp only [g]; rw [show j + (k + 1) + 1 = j + 1 + k + 1 by omega]
  have htail_eq : (∏' j : ℕ, g j) = g 0 * ∏' j : ℕ, g (j + 1) := tprod_eq_zero_mul' (f := g) hg1_mp
  have hsub_nonneg : 0 ≤ ∏' j : ℕ, g (j + 1) :=
    tprod_nonneg fun j ↦ (eulerAlpha_factor_pos hq (j + 1 + k)).le
  have hsub_le_one : (∏' j : ℕ, g (j + 1)) ≤ 1 := by
    refine le_of_tendsto' hg1_mp.hasProd.tendsto_prod_nat fun n ↦ ?_
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hp : 0 ≤ ∏ j ∈ Finset.range m, g (j + 1) :=
        Finset.prod_nonneg fun j _ ↦ (eulerAlpha_factor_pos hq (j + 1 + k)).le
      have h0 := (eulerAlpha_factor_pos hq (m + 1 + k)).le
      have h1 := (eulerAlpha_factor_lt_one (zero_lt_one.trans hq) (m + 1 + k)).le
      dsimp only [g] at hp ⊢; nlinarith
  have hg0_pos : 0 < g 0 := by simpa only [g, zero_add] using eulerAlpha_factor_pos hq k
  have hg0_lt_one : g 0 < 1 := by
    simpa only [g, zero_add] using eulerAlpha_factor_lt_one (zero_lt_one.trans hq) k
  have htail_lt_one : (∏' j : ℕ, g j) < 1 := by rw [htail_eq]; nlinarith
  have hns_pos : 0 < nonsingularProb q k := nonsingularProb_pos hq k
  change nonsingularProb q k * (∏' j : ℕ, g j) < nonsingularProb q k
  nlinarith

/-- For $q > 1$, $\alpha < 1$. -/
theorem eulerAlpha_lt_one {q : ℕ} (hq : 1 < q) : eulerAlpha q < 1 := by
  simpa using eulerAlpha_lt_nonsingularProb hq 0

/-- For $q > 1$, $\alpha \le 1$. -/
theorem eulerAlpha_le_one {q : ℕ} (hq : 1 < q) : eulerAlpha q ≤ 1 :=
  (eulerAlpha_lt_one hq).le

/-! ### Section 3: Nonsingular matrices over a finite field -/

section Nonsingular

variable {𝔽 : Type*} [Field 𝔽]

/-- Over a field, a $k \times k$ matrix has unit determinant if and only if its rank is $k$. -/
theorem isUnit_det_iff_rank_eq {k : ℕ} {A : Matrix (Fin k) (Fin k) 𝔽} :
    IsUnit A.det ↔ A.rank = k := by
  refine ⟨fun h ↦ by simpa using Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr h),
    fun hrank ↦ isUnit_iff_ne_zero.mpr fun hdet ↦ ?_⟩
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hfin : Module.finrank 𝔽 (LinearMap.range A.mulVecLin) = Module.finrank 𝔽 (Fin k → 𝔽) := by
    simpa [Matrix.rank] using hrank
  have hinj : Function.Injective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin))
  exact hv_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hv0))

private noncomputable def glEquivNonsingular (k : ℕ) :
    Matrix.GeneralLinearGroup (Fin k) 𝔽 ≃ {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} where
  toFun g := ⟨g.val, (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit⟩
  invFun A := ((Matrix.isUnit_iff_isUnit_det A.1).mpr A.2).unit
  left_inv g := Units.ext (by cases g; rfl)
  right_inv A := Subtype.ext (by cases A; rfl)

variable [Fintype 𝔽]

/-- Exact `Nat.card` of $k \times k$ nonsingular matrices over a finite field $\mathbb{F}_q$. -/
theorem natCard_nonsingular (k : ℕ) :
    Nat.card {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} =
      ∏ i : Fin k, (Fintype.card 𝔽 ^ k - Fintype.card 𝔽 ^ i.val) := by
  rw [← Nat.card_congr (glEquivNonsingular (𝔽 := 𝔽) k), Matrix.card_GL_field]

/-- Exact `Nat.card` of $k \times k$ rank-$k$ matrices over a finite field $\mathbb{F}_q$. -/
theorem natCard_rank_eq (k : ℕ) :
    Nat.card {A : Matrix (Fin k) (Fin k) 𝔽 // A.rank = k} =
      ∏ i : Fin k, (Fintype.card 𝔽 ^ k - Fintype.card 𝔽 ^ i.val) := by
  have heq : {A : Matrix (Fin k) (Fin k) 𝔽 // A.rank = k} ≃
      {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} :=
    Equiv.subtypeEquivRight fun _ ↦ isUnit_det_iff_rank_eq.symm
  rw [Nat.card_congr heq, natCard_nonsingular]

/-- Exact `Fintype.card` of $k \times k$ nonsingular matrices over a finite field $\mathbb{F}_q$. -/
theorem card_nonsingular (k : ℕ) [Fintype {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det}] :
    Fintype.card {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} =
      ∏ i : Fin k, (Fintype.card 𝔽 ^ k - Fintype.card 𝔽 ^ i.val) := by
  rw [← Nat.card_eq_fintype_card, natCard_nonsingular]

/-- Exact `Fintype.card` of $k \times k$ rank-$k$ matrices over a finite field $\mathbb{F}_q$. -/
theorem card_rank_eq (k : ℕ) [Fintype {A : Matrix (Fin k) (Fin k) 𝔽 // A.rank = k}] :
    Fintype.card {A : Matrix (Fin k) (Fin k) 𝔽 // A.rank = k} =
      ∏ i : Fin k, (Fintype.card 𝔽 ^ k - Fintype.card 𝔽 ^ i.val) := by
  rw [← Nat.card_eq_fintype_card, natCard_rank_eq]

private lemma prod_nonsingular_cast_eq (q k : ℕ) (hq : 0 < q) :
    ((∏ i : Fin k, (q ^ k - q ^ i.val) : ℕ) : ℝ) =
      ((q : ℝ) ^ (k * k)) * nonsingularProb q k := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  rw [Nat.cast_prod, nonsingularProb_eq_prod_fin]
  have hrev :
      (∏ j : Fin k, (1 - 1 / (q : ℝ) ^ (j.val + 1))) =
        ∏ i : Fin k, (1 - 1 / (q : ℝ) ^ ((Fin.rev i).val + 1)) :=
    (Equiv.prod_comp Fin.revPerm fun j : Fin k ↦ 1 - 1 / (q : ℝ) ^ (j.val + 1)).symm
  rw [hrev]
  have hpow_kk : ((q : ℝ) ^ (k * k)) = ∏ _i : Fin k, (q : ℝ) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hpow_kk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : q ^ i.val ≤ q ^ k := Nat.pow_le_pow_right hq i.isLt.le
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
  have hexp : i.val + ((Fin.rev i).val + 1) = k := by
    rw [Fin.val_rev]
    omega
  have hsplit : (q : ℝ) ^ k = (q : ℝ) ^ i.val * (q : ℝ) ^ ((Fin.rev i).val + 1) := by
    rw [← pow_add, hexp]
  have hpow_ne : (q : ℝ) ^ ((Fin.rev i).val + 1) ≠ 0 := pow_ne_zero _ hq_ne
  rw [mul_sub, mul_one, hsplit, mul_one_div, mul_div_cancel_right₀ _ hpow_ne]

/-- Normalized cardinality ratio of nonsingular $k \times k$ matrices over $\mathbb{F}_q$. -/
theorem card_nonsingular_div (k : ℕ)
    [Fintype {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det}] :
    (Fintype.card {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} : ℝ) /
        (Fintype.card (Matrix (Fin k) (Fin k) 𝔽) : ℝ) =
      nonsingularProb (Fintype.card 𝔽) k := by
  have hq_pos : 0 < Fintype.card 𝔽 := Fintype.card_pos
  have hmat_card : Fintype.card (Matrix (Fin k) (Fin k) 𝔽) = Fintype.card 𝔽 ^ (k * k) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card, Nat.card_fin]
  have hden_ne : ((Fintype.card (Matrix (Fin k) (Fin k) 𝔽) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  rw [card_nonsingular, prod_nonsingular_cast_eq (Fintype.card 𝔽) k hq_pos, hmat_card,
    Nat.cast_pow]
  rw [hmat_card, Nat.cast_pow] at hden_ne
  exact mul_div_cancel_left₀ _ hden_ne

/-- Uniform probability (`ProbabilityTheory.uniformOn`) that a randomly chosen $k \times k$ matrix
over $\mathbb{F}_q$ is nonsingular equals $\alpha_k = \prod_{i=1}^k (1 - q^{-i})$. -/
theorem uniformOn_nonsingular (k : ℕ)
    [MeasurableSpace (Matrix (Fin k) (Fin k) 𝔽)]
    [MeasurableSingletonClass (Matrix (Fin k) (Fin k) 𝔽)] :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Matrix (Fin k) (Fin k) 𝔽))).real
        {A | IsUnit A.det} =
      nonsingularProb (Fintype.card 𝔽) k := by
  classical
  let s : Finset (Matrix (Fin k) (Fin k) 𝔽) := Finset.univ.filter fun A ↦ IsUnit A.det
  have hs : ({A : Matrix (Fin k) (Fin k) 𝔽 | IsUnit A.det} : Set _) = (s : Set _) := by
    ext A
    simp [s]
  have hcard : s.card = Fintype.card {A : Matrix (Fin k) (Fin k) 𝔽 // IsUnit A.det} := by
    rw [← Fintype.card_coe s]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun A ↦ by simp [s])
  rw [hs, Finset.uniformOn_univ_real_finset, hcard, card_nonsingular_div]

/-- Uniform probability (`MeasureTheory.Measure.uniformOfFinset`) that a randomly chosen
$k \times k$ matrix over $\mathbb{F}_q$ is nonsingular equals $\alpha_k$. -/
theorem uniformOfFinset_nonsingular (k : ℕ)
    [MeasurableSpace (Matrix (Fin k) (Fin k) 𝔽)]
    [MeasurableSingletonClass (Matrix (Fin k) (Fin k) 𝔽)] :
    (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset (Matrix (Fin k) (Fin k) 𝔽))).real {A | IsUnit A.det} =
      nonsingularProb (Fintype.card 𝔽) k := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  exact uniformOn_nonsingular k

end Nonsingular

/-! ### Section 4: Sequential full rank and its exact enumeration -/

section SeqFullRank

/-- A $k \times k$ matrix $A$ has **sequential full rank** if every leading principal submatrix
$A_{[i],[i]}$ ($1 \le i \le k$) has unit determinant (equivalently, full rank over a field). -/
@[expose]
def HasSeqFullRank {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) : Prop :=
  ∀ j : Fin k, IsUnit (A.submatrix (Fin.castLE j.isLt) (Fin.castLE j.isLt)).det

/-- Explicit unfolding of `HasSeqFullRank`. -/
theorem hasSeqFullRank_def {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    HasSeqFullRank A ↔
      ∀ j : Fin k, IsUnit (A.submatrix (Fin.castLE j.isLt) (Fin.castLE j.isLt)).det := by
  rfl

/-- Decidability of `HasSeqFullRank` over a finite decidable commutative ring. -/
instance instDecidableHasSeqFullRank {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {k : ℕ} (A : Matrix (Fin k) (Fin k) R) : Decidable (HasSeqFullRank A) := by
  unfold HasSeqFullRank
  infer_instance

@[simp]
theorem hasSeqFullRank_fin_zero {R : Type*} [CommRing R] (A : Matrix (Fin 0) (Fin 0) R) :
    HasSeqFullRank A :=
  fun j ↦ j.elim0

/-- Equivalence of `HasSeqFullRank` with invertibility of all $m \times m$ leading principal
submatrices for $0 \le m \le k$. -/
@[simp]
theorem hasSeqFullRank_iff_forall_le {R : Type*} [CommRing R] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} :
    HasSeqFullRank A ↔
      ∀ (m : ℕ) (hm : m ≤ k), IsUnit (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
  constructor
  · intro hA m hm
    rcases m with _ | j
    · simp
    · exact hA ⟨j, hm⟩
  · intro hA j
    exact hA (j.val + 1) j.isLt

/-- Recursive characterization of `HasSeqFullRank` on $(k + 1) \times (k + 1)$ matrices in terms of
the leading $k \times k$ principal submatrix and the full determinant. -/
theorem hasSeqFullRank_succ_iff {R : Type*} [CommRing R] {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) R} :
    HasSeqFullRank A ↔
      HasSeqFullRank (A.submatrix Fin.castSucc Fin.castSucc) ∧ IsUnit A.det := by
  rw [hasSeqFullRank_def, Fin.forall_fin_succ']
  refine and_congr ?_ ?_
  · refine forall_congr' fun j ↦ ?_
    have hsub : A.submatrix (Fin.castLE (Fin.castSucc j).isLt) (Fin.castLE (Fin.castSucc j).isLt) =
        (A.submatrix Fin.castSucc Fin.castSucc).submatrix (Fin.castLE j.isLt)
          (Fin.castLE j.isLt) := by
      ext r s
      rfl
    rw [hsub]
  · have hlast : A.submatrix (Fin.castLE (Fin.last k).isLt) (Fin.castLE (Fin.last k).isLt) = A := by
      ext r s
      simp
    rw [hlast]

/-- Every matrix with sequential full rank has unit determinant. -/
theorem HasSeqFullRank.isUnit_det {R : Type*} [CommRing R] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} (hA : HasSeqFullRank A) : IsUnit A.det := by
  have h := (hasSeqFullRank_iff_forall_le.mp hA) k le_rfl
  have hid : A.submatrix (Fin.castLE le_rfl) (Fin.castLE le_rfl) = A := by
    ext r s
    simp
  rwa [hid] at h

/-- Every matrix with sequential full rank is a unit in the matrix ring. -/
theorem HasSeqFullRank.isUnit {R : Type*} [CommRing R] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} (hA : HasSeqFullRank A) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit_det

/-- The identity matrix has sequential full rank. -/
theorem hasSeqFullRank_one {R : Type*} [CommRing R] (k : ℕ) :
    HasSeqFullRank (1 : Matrix (Fin k) (Fin k) R) := by
  rw [hasSeqFullRank_iff_forall_le]
  intro m hm
  have hsub : (1 : Matrix (Fin k) (Fin k) R).submatrix (Fin.castLE hm) (Fin.castLE hm) = 1 := by
    ext i j
    simp [Matrix.one_apply, (Fin.castLE_injective hm).eq_iff]
  rw [hsub, Matrix.det_one]
  exact isUnit_one

/-- Transposition preserves `HasSeqFullRank`. -/
@[grind =]
theorem hasSeqFullRank_transpose_iff {R : Type*} [CommRing R] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} :
    HasSeqFullRank Aᵀ ↔ HasSeqFullRank A := by
  refine forall_congr' fun j ↦ ?_
  have hsub : Aᵀ.submatrix (Fin.castLE j.isLt) (Fin.castLE j.isLt) =
      (A.submatrix (Fin.castLE j.isLt) (Fin.castLE j.isLt))ᵀ := rfl
  rw [hsub, Matrix.det_transpose]

/-- Rank characterization of `HasSeqFullRank` over a field: every $i \times i$ leading principal
submatrix has rank $i$. -/
theorem hasSeqFullRank_iff_rank {𝔽 : Type*} [Field 𝔽] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) 𝔽} :
    HasSeqFullRank A ↔
      ∀ j : Fin k,
        (A.submatrix (Fin.castLE j.isLt) (Fin.castLE j.isLt)).rank = j.val + 1 :=
  forall_congr' fun _ ↦ isUnit_det_iff_rank_eq

/-- Every sequential-full-rank $k \times k$ matrix over a field has rank $k$. -/
theorem HasSeqFullRank.rank_eq {𝔽 : Type*} [Field 𝔽] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) 𝔽} (hA : HasSeqFullRank A) : A.rank = k :=
  isUnit_det_iff_rank_eq.mp hA.isUnit_det

/-! #### Invariance under triangular multiplication -/

private lemma submatrix_castLE_mul_of_lowerTriangular {R : Type*} [CommRing R] {k m : ℕ}
    (hm : m ≤ k) {L A : Matrix (Fin k) (Fin k) R} (hL : ∀ i j : Fin k, i < j → L i j = 0) :
    (L * A).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      L.submatrix (Fin.castLE hm) (Fin.castLE hm) *
        A.submatrix (Fin.castLE hm) (Fin.castLE hm) := by
  ext i j
  change ∑ r : Fin k, L (Fin.castLE hm i) r * A r (Fin.castLE hm j) =
    ∑ s : Fin m, L (Fin.castLE hm i) (Fin.castLE hm s) * A (Fin.castLE hm s) (Fin.castLE hm j)
  have hmap :
      (∑ s : Fin m,
          L (Fin.castLE hm i) (Fin.castLE hm s) * A (Fin.castLE hm s) (Fin.castLE hm j)) =
        ∑ r ∈ Finset.univ.map (Fin.castLEEmb hm),
          L (Fin.castLE hm i) r * A r (Fin.castLE hm j) :=
    (Finset.sum_map Finset.univ (Fin.castLEEmb hm)
      (fun r : Fin k ↦ L (Fin.castLE hm i) r * A r (Fin.castLE hm j))).symm
  rw [hmap]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
  have hmr : m ≤ r.val := by
    by_contra hlt
    push Not at hlt
    exact hr (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
  have hir : Fin.castLE hm i < r := Fin.lt_def.mpr (i.isLt.trans_le hmr)
  rw [hL _ _ hir, zero_mul]

private lemma isUnit_submatrix_det_of_lowerTriangular {R : Type*} [CommRing R] {k m : ℕ}
    (hm : m ≤ k) {L : Matrix (Fin k) (Fin k) R} (hL : ∀ i j : Fin k, i < j → L i j = 0)
    (hdet : IsUnit L.det) :
    IsUnit (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
  have hL_tri : L.IsLowerTriangular := fun _ _ hij ↦ hL _ _ hij
  have hsub_tri : (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).IsLowerTriangular :=
    fun i j hij ↦ hL _ _ (Fin.lt_def.mpr hij)
  rw [Matrix.det_of_isLowerTriangular L hL_tri] at hdet
  rw [Matrix.det_of_isLowerTriangular _ hsub_tri]
  have hdiag : ∀ r : Fin k, IsUnit (L r r) :=
    fun r ↦ isUnit_of_mul_isUnit_left
      (Finset.mul_prod_erase Finset.univ (fun s ↦ L s s) (Finset.mem_univ r) ▸ hdet)
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ ↦ h₁.mul h₂) isUnit_one
    fun i _ ↦ hdiag (Fin.castLE hm i)

/-- Left-multiplying by an invertible lower-triangular matrix preserves `HasSeqFullRank` (as an
equivalence). -/
theorem hasSeqFullRank_mul_left_iff_of_lowerTriangular {R : Type*} [CommRing R] {k : ℕ}
    {L A : Matrix (Fin k) (Fin k) R} (hL : ∀ i j : Fin k, i < j → L i j = 0)
    (hdet : IsUnit L.det) :
    HasSeqFullRank (L * A) ↔ HasSeqFullRank A := by
  simp only [hasSeqFullRank_iff_forall_le]
  refine forall₂_congr fun m hm ↦ ?_
  rw [submatrix_castLE_mul_of_lowerTriangular hm hL, Matrix.det_mul]
  exact (isUnit_submatrix_det_of_lowerTriangular hm hL hdet).mul_left_iff

/-- Left-multiplying by an invertible lower-triangular matrix preserves `HasSeqFullRank`. -/
theorem hasSeqFullRank_mul_left_of_lowerTriangular {R : Type*} [CommRing R] {k : ℕ}
    {L A : Matrix (Fin k) (Fin k) R} (hL : ∀ i j : Fin k, i < j → L i j = 0)
    (hdet : IsUnit L.det) (hA : HasSeqFullRank A) :
    HasSeqFullRank (L * A) :=
  (hasSeqFullRank_mul_left_iff_of_lowerTriangular hL hdet).mpr hA

/-- Right-multiplying by an invertible upper-triangular matrix preserves `HasSeqFullRank` (as an
equivalence). -/
theorem hasSeqFullRank_mul_right_iff_of_upperTriangular {R : Type*} [CommRing R] {k : ℕ}
    {A U : Matrix (Fin k) (Fin k) R} (hU : ∀ i j : Fin k, j < i → U i j = 0)
    (hdet : IsUnit U.det) :
    HasSeqFullRank (A * U) ↔ HasSeqFullRank A := by
  rw [← hasSeqFullRank_transpose_iff, Matrix.transpose_mul]
  have hUt : ∀ i j : Fin k, i < j → Uᵀ i j = 0 := fun i j hij ↦ hU j i hij
  have hUt_det : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
  rw [hasSeqFullRank_mul_left_iff_of_lowerTriangular hUt hUt_det, hasSeqFullRank_transpose_iff]

/-- Right-multiplying by an invertible upper-triangular matrix preserves `HasSeqFullRank`. -/
theorem hasSeqFullRank_mul_right_of_upperTriangular {R : Type*} [CommRing R] {k : ℕ}
    {A U : Matrix (Fin k) (Fin k) R} (hU : ∀ i j : Fin k, j < i → U i j = 0)
    (hdet : IsUnit U.det) (hA : HasSeqFullRank A) :
    HasSeqFullRank (A * U) :=
  (hasSeqFullRank_mul_right_iff_of_upperTriangular hU hdet).mpr hA

/-! #### Bordered Schur-complement decomposition and exact count -/

/-- The $(j + 1) \times (j + 1)$ matrix formed by bordering a $j \times j$ leading principal
block $A_0$ with column vector $u$, row vector $v$, and bottom-right corner entry $d$. -/
def borderMatrix {R : Type*} (j : ℕ) (A₀ : Matrix (Fin j) (Fin j) R)
    (u v : Fin j → R) (d : R) : Matrix (Fin (j + 1)) (Fin (j + 1)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A₀ (Matrix.of fun i _ ↦ u i) (Matrix.of fun _ i ↦ v i)
      (Matrix.of fun _ _ ↦ d))

/-- Explicit unfolding of `borderMatrix`. -/
theorem borderMatrix_def {R : Type*} (j : ℕ) (A₀ : Matrix (Fin j) (Fin j) R)
    (u v : Fin j → R) (d : R) :
    borderMatrix j A₀ u v d =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A₀ (Matrix.of fun i _ ↦ u i) (Matrix.of fun _ i ↦ v i)
          (Matrix.of fun _ _ ↦ d)) := by
  rfl

private def borderDecompEquiv {R : Type*} (j : ℕ) :
    Matrix (Fin (j + 1)) (Fin (j + 1)) R ≃
      Matrix (Fin j) (Fin j) R × (Fin j → R) × (Fin j → R) × R where
  toFun A :=
    let M := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm A
    (M.toBlocks₁₁, fun i ↦ M.toBlocks₁₂ i 0, fun i ↦ M.toBlocks₂₁ 0 i, M.toBlocks₂₂ 0 0)
  invFun t := borderMatrix j t.1 t.2.1 t.2.2.1 t.2.2.2
  left_inv A := by
    let M := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm A
    have h₁₂ : (Matrix.of fun (i : Fin j) (_ : Fin 1) ↦ M.toBlocks₁₂ i 0) = M.toBlocks₁₂ := by
      ext i r; rw [Fin.eq_zero r]; rfl
    have h₂₁ : (Matrix.of fun (_ : Fin 1) (i : Fin j) ↦ M.toBlocks₂₁ 0 i) = M.toBlocks₂₁ := by
      ext r i; rw [Fin.eq_zero r]; rfl
    have h₂₂ : (Matrix.of fun (_ _ : Fin 1) ↦ M.toBlocks₂₂ 0 0) = M.toBlocks₂₂ := by
      ext r s; rw [Fin.eq_zero r, Fin.eq_zero s]; rfl
    change borderMatrix j M.toBlocks₁₁ (fun i ↦ M.toBlocks₁₂ i 0) (fun i ↦ M.toBlocks₂₁ 0 i)
      (M.toBlocks₂₂ 0 0) = A
    rw [borderMatrix_def, h₁₂, h₂₁, h₂₂, Matrix.fromBlocks_toBlocks]
    simp [M]
  right_inv := by rintro ⟨A₀, u, v, d⟩; simp [borderMatrix]

@[simp]
theorem borderMatrix_submatrix_castSucc {R : Type*} (j : ℕ)
    (A₀ : Matrix (Fin j) (Fin j) R) (u v : Fin j → R) (d : R) :
    (borderMatrix j A₀ u v d).submatrix Fin.castSucc Fin.castSucc = A₀ := by
  ext i r
  have hi_fwd : finSumFinEquiv (Sum.inl (α := Fin j) (β := Fin 1) i) = Fin.castSucc i := by
    ext; simp
  have hr_fwd : finSumFinEquiv (Sum.inl (α := Fin j) (β := Fin 1) r) = Fin.castSucc r := by
    ext; simp
  have hi : finSumFinEquiv.symm (Fin.castSucc i) = Sum.inl i := by
    rw [← hi_fwd, Equiv.symm_apply_apply]
  have hr : finSumFinEquiv.symm (Fin.castSucc r) = Sum.inl r := by
    rw [← hr_fwd, Equiv.symm_apply_apply]
  simp [borderMatrix, hi, hr]

private noncomputable def schurShift {𝔽 : Type*} [Field 𝔽] {j : ℕ}
    (A₀ : Matrix (Fin j) (Fin j) 𝔽) (u v : Fin j → 𝔽) : 𝔽 :=
  ((Matrix.of fun _ : Fin 1 ↦ v) * A₀⁻¹ * (Matrix.of fun i (_ : Fin 1) ↦ u i)) 0 0

private lemma det_borderMatrix_of_isUnit {𝔽 : Type*} [Field 𝔽] {j : ℕ}
    {A₀ : Matrix (Fin j) (Fin j) 𝔽} (hA₀ : IsUnit A₀.det) (u v : Fin j → 𝔽) (d : 𝔽) :
    (borderMatrix j A₀ u v d).det = A₀.det * (d - schurShift A₀ u v) := by
  let _ : Invertible A₀ := A₀.invertibleOfIsUnitDet hA₀
  simp only [borderMatrix, Matrix.reindex_apply, Matrix.det_submatrix_equiv_self]
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one]
  rfl

private noncomputable def neSingletonEquivUnits {𝔽 : Type*} [Field 𝔽] (c : 𝔽) :
    {d : 𝔽 // d ≠ c} ≃ 𝔽ˣ where
  toFun d := Units.mk0 (d.1 - c) (sub_ne_zero.mpr d.2)
  invFun u := ⟨(u : 𝔽) + c, by simp [u.ne_zero]⟩
  left_inv d := Subtype.ext (sub_add_cancel d.1 c)
  right_inv u := Units.ext (add_sub_cancel_right (u : 𝔽) c)

/-- For any fixed nonsingular $j \times j$ matrix $A_0$ and border vectors
$u, v \in \mathbb{F}_q^j$, there are $q - 1$ choices of the corner entry $d \in \mathbb{F}_q$
making the bordered $(j + 1) \times (j + 1)$ matrix nonsingular. -/
theorem natCard_border_lastEntry_isUnit {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {j : ℕ}
    {A₀ : Matrix (Fin j) (Fin j) 𝔽} (hA₀ : IsUnit A₀.det) (u v : Fin j → 𝔽) :
    Nat.card {d : 𝔽 // IsUnit (borderMatrix j A₀ u v d).det} = Fintype.card 𝔽 - 1 := by
  have heq : {d : 𝔽 // IsUnit (borderMatrix j A₀ u v d).det} ≃
      {d : 𝔽 // d ≠ schurShift A₀ u v} :=
    Equiv.subtypeEquivRight fun d ↦ by
      rw [det_borderMatrix_of_isUnit hA₀ u v d, IsUnit.mul_iff, and_iff_right hA₀,
        isUnit_iff_ne_zero, sub_ne_zero]
  rw [Nat.card_congr (heq.trans (neSingletonEquivUnits (schurShift A₀ u v))), Nat.card_units,
    Nat.card_eq_fintype_card]

private lemma hasSeqFullRank_borderMatrix_iff {𝔽 : Type*} [Field 𝔽] {j : ℕ}
    {A₀ : Matrix (Fin j) (Fin j) 𝔽} {u v : Fin j → 𝔽} {d : 𝔽} :
    HasSeqFullRank (borderMatrix j A₀ u v d) ↔
      HasSeqFullRank A₀ ∧ d ≠ schurShift A₀ u v := by
  rw [hasSeqFullRank_succ_iff, borderMatrix_submatrix_castSucc]
  refine ⟨fun ⟨hA₀, hdet⟩ ↦ ⟨hA₀, ?_⟩, fun ⟨hA₀, hd⟩ ↦ ⟨hA₀, ?_⟩⟩
  · rwa [det_borderMatrix_of_isUnit hA₀.isUnit_det, IsUnit.mul_iff,
      and_iff_right hA₀.isUnit_det, isUnit_iff_ne_zero, sub_ne_zero] at hdet
  · rw [det_borderMatrix_of_isUnit hA₀.isUnit_det, IsUnit.mul_iff]
    exact ⟨hA₀.isUnit_det, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hd)⟩

private noncomputable def seqFullRankSuccEquiv {𝔽 : Type*} [Field 𝔽] (j : ℕ) :
    {A : Matrix (Fin (j + 1)) (Fin (j + 1)) 𝔽 // HasSeqFullRank A} ≃
      ({A₀ : Matrix (Fin j) (Fin j) 𝔽 // HasSeqFullRank A₀} ×
        (Fin j → 𝔽) × (Fin j → 𝔽)) × 𝔽ˣ :=
  let e₁ : {A : Matrix (Fin (j + 1)) (Fin (j + 1)) 𝔽 // HasSeqFullRank A} ≃
      {t : Matrix (Fin j) (Fin j) 𝔽 × (Fin j → 𝔽) × (Fin j → 𝔽) × 𝔽 //
        HasSeqFullRank t.1 ∧ t.2.2.2 ≠ schurShift t.1 t.2.1 t.2.2.1} :=
    (borderDecompEquiv j).subtypeEquiv fun A ↦ by
      have h := (borderDecompEquiv j).left_inv A
      conv_lhs => rw [← h]
      exact hasSeqFullRank_borderMatrix_iff
  let Base := {A₀ : Matrix (Fin j) (Fin j) 𝔽 // HasSeqFullRank A₀} × (Fin j → 𝔽) × (Fin j → 𝔽)
  let e₂ : {t : Matrix (Fin j) (Fin j) 𝔽 × (Fin j → 𝔽) × (Fin j → 𝔽) × 𝔽 //
        HasSeqFullRank t.1 ∧ t.2.2.2 ≠ schurShift t.1 t.2.1 t.2.2.1} ≃
      (p : Base) × {d : 𝔽 // d ≠ schurShift p.1.1 p.2.1 p.2.2} :=
    { toFun := fun t ↦ ⟨(⟨t.1.1, t.2.1⟩, t.1.2.1, t.1.2.2.1), ⟨t.1.2.2.2, t.2.2⟩⟩
      invFun := fun s ↦ ⟨(s.1.1.1, s.1.2.1, s.1.2.2, s.2.1), ⟨s.1.1.2, s.2.2⟩⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let e₃ : ((p : Base) × {d : 𝔽 // d ≠ schurShift p.1.1 p.2.1 p.2.2}) ≃ Base × 𝔽ˣ :=
    (Equiv.sigmaCongrRight fun p : Base ↦
      neSingletonEquivUnits (schurShift p.1.1 p.2.1 p.2.2)).trans (Equiv.sigmaEquivProd Base 𝔽ˣ)
  (e₁.trans e₂).trans e₃

/-- Exact `Nat.card` of $k \times k$ matrices with sequential full rank over a finite field
$\mathbb{F}_q$: there are $(q - 1)^k q^{k^2 - k}$ such matrices. -/
theorem natCard_hasSeqFullRank {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (k : ℕ) :
    Nat.card {A : Matrix (Fin k) (Fin k) 𝔽 // HasSeqFullRank A} =
      (Fintype.card 𝔽 - 1) ^ k * Fintype.card 𝔽 ^ (k ^ 2 - k) := by
  induction k with
  | zero =>
    have hsub : Subsingleton {A : Matrix (Fin 0) (Fin 0) 𝔽 // HasSeqFullRank A} :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have hne : Nonempty {A : Matrix (Fin 0) (Fin 0) 𝔽 // HasSeqFullRank A} :=
      ⟨⟨0, hasSeqFullRank_fin_zero 0⟩⟩
    rw [Nat.card_unique]
    simp
  | succ j ih =>
    rw [Nat.card_congr (seqFullRankSuccEquiv (𝔽 := 𝔽) j)]
    simp only [Nat.card_prod, ih, Nat.card_units, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    set q := Fintype.card 𝔽
    have hexp : (j ^ 2 - j) + j + j = (j + 1) ^ 2 - (j + 1) := by
      have hj : j ≤ j ^ 2 := Nat.le_self_pow two_ne_zero j
      have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      omega
    calc
      (q - 1) ^ j * q ^ (j ^ 2 - j) * (q ^ j * q ^ j) * (q - 1) =
          ((q - 1) ^ j * (q - 1)) * (q ^ (j ^ 2 - j) * q ^ j * q ^ j) := by ring
      _ = (q - 1) ^ (j + 1) * q ^ ((j ^ 2 - j) + j + j) := by rw [← pow_succ, ← pow_add, ← pow_add]
      _ = (q - 1) ^ (j + 1) * q ^ ((j + 1) ^ 2 - (j + 1)) := by rw [hexp]

/-- Exact `Fintype.card` of $k \times k$ matrices with sequential full rank over $\mathbb{F}_q$. -/
theorem card_hasSeqFullRank {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (k : ℕ)
    [Fintype {A : Matrix (Fin k) (Fin k) 𝔽 // HasSeqFullRank A}] :
    Fintype.card {A : Matrix (Fin k) (Fin k) 𝔽 // HasSeqFullRank A} =
      (Fintype.card 𝔽 - 1) ^ k * Fintype.card 𝔽 ^ (k ^ 2 - k) := by
  rw [← Nat.card_eq_fintype_card, natCard_hasSeqFullRank]

/-- Normalized cardinality ratio of $k \times k$ matrices with sequential full rank over
$\mathbb{F}_q$, equal to $\beta_k = (1 - q^{-1})^k$. -/
theorem card_hasSeqFullRank_div {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (k : ℕ)
    [Fintype {A : Matrix (Fin k) (Fin k) 𝔽 // HasSeqFullRank A}] :
    (Fintype.card {A : Matrix (Fin k) (Fin k) 𝔽 // HasSeqFullRank A} : ℝ) /
        (Fintype.card (Matrix (Fin k) (Fin k) 𝔽) : ℝ) =
      seqFullRankProb (Fintype.card 𝔽) k := by
  set q := Fintype.card 𝔽
  have hq_pos : 1 ≤ q := Fintype.card_pos
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hmat_card : Fintype.card (Matrix (Fin k) (Fin k) 𝔽) = q ^ (k ^ 2) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card, Nat.card_fin,
      sq]
  have hk_sq : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hpow_split : (q : ℝ) ^ (k ^ 2) = (q : ℝ) ^ k * (q : ℝ) ^ (k ^ 2 - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_sq]
  have htail_ne : (q : ℝ) ^ (k ^ 2 - k) ≠ 0 := pow_ne_zero _ hq_ne
  rw [card_hasSeqFullRank, hmat_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub hq_pos, Nat.cast_one, Nat.cast_pow, hpow_split,
    mul_div_mul_right _ _ htail_ne, ← div_pow, seqFullRankProb_def]
  congr 1
  rw [sub_div, div_self hq_ne]

/-- Uniform probability (`ProbabilityTheory.uniformOn`) that a randomly chosen $k \times k$ matrix
over $\mathbb{F}_q$ has sequential full rank equals $\beta_k = (1 - q^{-1})^k$. -/
theorem uniformOn_hasSeqFullRank {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (k : ℕ)
    [MeasurableSpace (Matrix (Fin k) (Fin k) 𝔽)]
    [MeasurableSingletonClass (Matrix (Fin k) (Fin k) 𝔽)] :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Matrix (Fin k) (Fin k) 𝔽))).real
        {A | HasSeqFullRank A} =
      seqFullRankProb (Fintype.card 𝔽) k := by
  classical
  let s : Finset (Matrix (Fin k) (Fin k) 𝔽) := Finset.univ.filter fun A ↦ HasSeqFullRank A
  have hs : ({A : Matrix (Fin k) (Fin k) 𝔽 | HasSeqFullRank A} : Set _) = (s : Set _) := by
    ext A
    simp [s]
  have hcard : s.card = Fintype.card {A : Matrix (Fin k) (Fin k) 𝔽 // HasSeqFullRank A} := by
    rw [← Fintype.card_coe s]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun A ↦ by simp [s])
  rw [hs, Finset.uniformOn_univ_real_finset, hcard, card_hasSeqFullRank_div]

/-- Uniform probability (`MeasureTheory.Measure.uniformOfFinset`) that a randomly chosen
$k \times k$ matrix over $\mathbb{F}_q$ has sequential full rank equals $\beta_k$. -/
theorem uniformOfFinset_hasSeqFullRank {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (k : ℕ)
    [MeasurableSpace (Matrix (Fin k) (Fin k) 𝔽)]
    [MeasurableSingletonClass (Matrix (Fin k) (Fin k) 𝔽)] :
    (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset (Matrix (Fin k) (Fin k) 𝔽))).real {A | HasSeqFullRank A} =
      seqFullRankProb (Fintype.card 𝔽) k := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  exact uniformOn_hasSeqFullRank k

end SeqFullRank

end Papers.arxiv_2305_01085
