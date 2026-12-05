module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Erdélyi, Pál Hegedűs, Sándor Z.
   Kiss, Gábor P. Nagy, "On Linear Codes with Random Multiplier Vectors and the Maximum Trace
   Dimension Property", arXiv:2309.00687 (v1), https://arxiv.org/abs/2309.00687v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Papers.arxiv_2309_00687.TraceCode
public import TauCeti.InformationTheory.Coding.DirectSum
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

import Mathlib.FieldTheory.Perfect
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Random Matrix Rank Probabilities, Repetition Direct Sums, and Asymptotic Sharpness

This module formalizes the probabilistic matrix-rank benchmarks, the repetition-code and direct-sum
trace dimension probability formulas, the iterated repetition direct-sum family, and the asymptotic
sharpness construction from Sections 1 and 3 of M. Erdélyi, P. Hegedűs, S. Z. Kiss, and
G. P. Nagy, *On Linear Codes with Random Multiplier Vectors and the Maximum Trace Dimension
Property* (`arXiv:2309.00687v1`).

## Main declarations

* `Papers.arxiv_2309_00687.randomMatrixFullRankProb`,
  `Papers.arxiv_2309_00687.qPochhammerInfty`,
  `Papers.arxiv_2309_00687.tendsto_randomMatrixFullRankProb_qPochhammerInfty`: the full-rank
  probability $S_1(n, q) = \prod_{i=1}^n (1 - q^{-i})$, its infinite $q$-Pochhammer limit
  $S(q) = (1/q; 1/q)_\infty = \prod_{i=1}^\infty (1 - q^{-i})$, and $S_1(n, q) \to S(q)$.
* `Papers.arxiv_2309_00687.randomNonzeroVecLinIndepProb`,
  `Papers.arxiv_2309_00687.randomNonzeroVecLinIndepProb_eq_mul`,
  `Papers.arxiv_2309_00687.natCard_linearIndependent_eq_prod_range`,
  `Papers.arxiv_2309_00687.proportion_linearIndependent_nonzeroVec`: the probability
  $S_2(n, q) = \prod_{j=0}^{n-1} \frac{q^n - q^j}{q^n - 1}$, its factorization
  $S_2(n, q) = S_1(n, q) (1 + \frac{1}{q^n - 1})^n$, and its realization as the proportion of
  linearly independent $n$-tuples of nonzero vectors in an $n$-dimensional $\mathbb{F}_q$-space.
* `Papers.arxiv_2309_00687.hasMaxTraceDim_multiplierCode_repetitionCode_iff`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_repetitionCode`: maximum trace dimension
  characterization and $P_C = S_2(m, q)$ for the $m$-fold repetition code over $\mathbb{F}_{q^m}$.
* `Papers.arxiv_2309_00687.hasMaxTraceDim_multiplierCode_directSum_iff`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_directSum`: multiplicativity $P_{C_1 \oplus C_2} =
  P_{C_1} P_{C_2}$ of the maximum trace dimension probability under direct sums of linear codes.
* `Papers.arxiv_2309_00687.iteratedRepetitionCode`,
  `Papers.arxiv_2309_00687.finrank_iteratedRepetitionCode`,
  `Papers.arxiv_2309_00687.hammingMinDist_iteratedRepetitionCode`,
  `Papers.arxiv_2309_00687.generalizedHammingWeight_iteratedRepetitionCode`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_iteratedRepetitionCode`: the $k$-fold direct sum of
  the $m$-fold repetition code, its parameters $[mk, k, m]$, generalized Hamming weights
  $d_i(C) = im$, and maximum trace dimension probability $S_2(m, q)^k > 0$.
* `Papers.arxiv_2309_00687.sharpnessGeneratorMatrix`,
  `Papers.arxiv_2309_00687.sharpnessCode`,
  `Papers.arxiv_2309_00687.finrank_sharpnessCode`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_sharpnessCode`,
  `Papers.arxiv_2309_00687.hammingMinDist_sharpnessCode`,
  `Papers.arxiv_2309_00687.singletonDefect_sharpnessCode`,
  `Papers.arxiv_2309_00687.exists_code_singletonDefect_eq_and_maxTraceDimProb_eq_zero`:
  the modified Vandermonde code $C'(q, m, k)$ of length $n = mk$, dimension $k$, minimum distance
  $(m - 1)(k - 1)$, Singleton defect $h = m$, and maximum trace dimension probability $P_{C'} = 0$.

## Source correspondence

* Section 1 (`max_trace_dim_0809.tex`, lines 133–140) and Section 3 (`max_trace_dim_0809.tex`,
  lines 242–255): `randomMatrixFullRankProb`, `qPochhammerInfty`, `randomNonzeroVecLinIndepProb`,
  `randomNonzeroVecLinIndepProb_eq_mul`, `proportion_linearIndependent_nonzeroVec`.
* Section 3, Lemma 3 (`max_trace_dim_0809.tex`, lines 294–296):
  `hasMaxTraceDim_multiplierCode_repetitionCode_iff`, `maxTraceDimProb_repetitionCode`.
* Section 3, Lemma 4 and $k$-fold repetition sum (`max_trace_dim_0809.tex`, lines 298–305):
  `maxTraceDimProb_directSum`, `iteratedRepetitionCode`,
  `generalizedHammingWeight_iteratedRepetitionCode`, `maxTraceDimProb_iteratedRepetitionCode`.
* Section 3, Proposition 1 (`max_trace_dim_0809.tex`, lines 308–329):
  `sharpnessCode`, `finrank_sharpnessCode`, `maxTraceDimProb_sharpnessCode`,
  `hammingMinDist_sharpnessCode`, `singletonDefect_sharpnessCode`,
  `exists_code_singletonDefect_eq_and_maxTraceDimProb_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section
open Filter Finset Matrix Submodule TauCeti
open scoped Topology NNReal

namespace Papers.arxiv_2309_00687

/-! ### Random matrix full-rank and linear-independence probabilities -/
section MatrixRankProbabilities

/-- The probability $S_1(n, q) = \prod_{i=1}^n (1 - q^{-i})$ that a uniform random $n \times n$
matrix over $\mathbb{F}_q$ has full rank $n$. -/
def randomMatrixFullRankProb (n q : ℕ) : ℝ := ∏ i ∈ Finset.Icc 1 n, (1 - 1 / (q : ℝ) ^ i)

/-- Defining equation for `randomMatrixFullRankProb`. -/
theorem randomMatrixFullRankProb_def (n q : ℕ) :
    randomMatrixFullRankProb n q = ∏ i ∈ Finset.Icc 1 n, (1 - 1 / (q : ℝ) ^ i) := (rfl)

/-- Reindexed range-product form of `randomMatrixFullRankProb`:
$S_1(n, q) = \prod_{i=0}^{n-1} (1 - q^{-(i+1)})$. -/
theorem randomMatrixFullRankProb_eq_prod_range (n q : ℕ) :
    randomMatrixFullRankProb n q = ∏ i ∈ Finset.range n, (1 - 1 / (q : ℝ) ^ (i + 1)) := by
  rw [randomMatrixFullRankProb_def, show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl,
    Finset.prod_Ico_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [add_comm 1 i]

/-- At dimension $n = 0$, $S_1(0, q) = 1$. -/
@[simp, grind =]
theorem randomMatrixFullRankProb_zero (q : ℕ) :
    randomMatrixFullRankProb 0 q = 1 := by simp [randomMatrixFullRankProb_eq_prod_range]

/-- One-step recurrence for `randomMatrixFullRankProb`:
$S_1(n + 1, q) = S_1(n, q) (1 - q^{-(n+1)})$. -/
theorem randomMatrixFullRankProb_succ (n q : ℕ) :
    randomMatrixFullRankProb (n + 1) q =
      randomMatrixFullRankProb n q * (1 - 1 / (q : ℝ) ^ (n + 1)) := by
  rw [randomMatrixFullRankProb_eq_prod_range, randomMatrixFullRankProb_eq_prod_range,
    Finset.prod_range_succ]
private lemma one_sub_one_div_pow_nonneg (q i : ℕ) : 0 ≤ 1 - 1 / (q : ℝ) ^ (i + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hpow : (1 : ℝ) ≤ (q : ℝ) ^ (i + 1) := one_le_pow₀ (by exact_mod_cast hq)
    have hdiv : 1 / (q : ℝ) ^ (i + 1) ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
    linarith
private lemma one_sub_one_div_pow_le_one (q i : ℕ) : 1 - 1 / (q : ℝ) ^ (i + 1) ≤ 1 := by
  have hdiv : 0 ≤ 1 / (q : ℝ) ^ (i + 1) := by positivity
  linarith
private lemma one_sub_one_div_pow_pos {q : ℕ} (hq : 2 ≤ q) (i : ℕ) :
    0 < 1 - 1 / (q : ℝ) ^ (i + 1) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow : (1 : ℝ) < (q : ℝ) ^ (i + 1) :=
    calc (1 : ℝ) < 2 := one_lt_two
      _ ≤ (q : ℝ) ^ 1 := by simpa using hq2
      _ ≤ (q : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hdiv : 1 / (q : ℝ) ^ (i + 1) < 1 := (div_lt_one (by positivity)).mpr hpow
  linarith

/-- For every $n$ and $q$, $0 \le S_1(n, q)$. -/
theorem randomMatrixFullRankProb_nonneg (n q : ℕ) : 0 ≤ randomMatrixFullRankProb n q := by
  rw [randomMatrixFullRankProb_eq_prod_range]
  exact Finset.prod_nonneg fun i _ ↦ one_sub_one_div_pow_nonneg q i

/-- For $q \ge 2$, $S_1(n, q) > 0$. -/
theorem randomMatrixFullRankProb_pos {n q : ℕ} (hq : 2 ≤ q) : 0 < randomMatrixFullRankProb n q := by
  rw [randomMatrixFullRankProb_eq_prod_range]
  exact Finset.prod_pos fun i _ ↦ one_sub_one_div_pow_pos hq i

/-- The full-rank probability $S_1(n, q)$ is antitone (non-increasing) in $n$. -/
theorem randomMatrixFullRankProb_antitone (q : ℕ) :
    Antitone (fun n ↦ randomMatrixFullRankProb n q) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [randomMatrixFullRankProb_succ]
    exact mul_le_of_le_one_right (randomMatrixFullRankProb_nonneg n q)
      (one_sub_one_div_pow_le_one q n)

/-- For every $n$ and $q$, $S_1(n, q) \le 1$. -/
theorem randomMatrixFullRankProb_le_one (n q : ℕ) : randomMatrixFullRankProb n q ≤ 1 := by
  simpa using randomMatrixFullRankProb_antitone q (Nat.zero_le n)

/-- The infinite $q$-Pochhammer symbol $S(q) = (1/q; 1/q)_\infty = \prod_{i=1}^\infty (1 - q^{-i})$,
representing the limiting full-rank probability of a random $n \times n$ matrix over $\mathbb{F}_q$
as $n \to \infty$. -/
def qPochhammerInfty (q : ℕ) : ℝ := ∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (i + 1))

/-- Defining equation for `qPochhammerInfty`. -/
theorem qPochhammerInfty_def (q : ℕ) :
    qPochhammerInfty q = ∏' i : ℕ, (1 - 1 / (q : ℝ) ^ (i + 1)) := (rfl)

/-- The sequence $i \mapsto 1 - q^{-(i+1)}$ is unconditionally multipliable in $\mathbb{R}$. -/
theorem multipliable_one_sub_one_div_pow (q : ℕ) :
    Multipliable (fun i : ℕ ↦ 1 - 1 / (q : ℝ) ^ (i + 1)) := by
  let g : ℕ → ℝ≥0 := fun i ↦ ⟨1 - 1 / (q : ℝ) ^ (i + 1), one_sub_one_div_pow_nonneg q i⟩
  have hg1 : ∀ i, g i ≤ 1 := fun i ↦ Subtype.mk_le_mk.mpr (one_sub_one_div_pow_le_one q i)
  have hprod_nn : HasProd g (⨅ s : Finset ℕ, ∏ i ∈ s, g i) :=
    tendsto_atTop_ciInf (Finset.prod_anti_set_of_le_one hg1) (OrderBot.bddBelow _)
  have hprod_real : HasProd (fun i : ℕ ↦ 1 - 1 / (q : ℝ) ^ (i + 1))
      ((⨅ s : Finset ℕ, ∏ i ∈ s, g i : ℝ≥0) : ℝ) :=
    ((NNReal.continuous_coe.tendsto _).comp hprod_nn).congr fun s ↦ by
      rw [Function.comp_apply, NNReal.coe_prod]; rfl
  exact hprod_real.multipliable

/-- As $n \to \infty$, the full-rank probability $S_1(n, q)$ converges to $S(q)$. -/
theorem tendsto_randomMatrixFullRankProb_qPochhammerInfty (q : ℕ) :
    Tendsto (fun n ↦ randomMatrixFullRankProb n q) atTop (𝓝 (qPochhammerInfty q)) := by
  simp_rw [randomMatrixFullRankProb_eq_prod_range, qPochhammerInfty_def]
  exact (multipliable_one_sub_one_div_pow q).tendsto_prod_tprod_nat

/-- The probability $S_2(n, q) = \prod_{j=0}^{n-1} \frac{q^n - q^j}{q^n - 1}$ that $n$ nonzero
vectors chosen uniformly and independently at random from $\mathbb{F}_q^n \setminus \{0\}$ are
linearly independent over $\mathbb{F}_q$. -/
def randomNonzeroVecLinIndepProb (n q : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (((q : ℝ) ^ n - (q : ℝ) ^ j) / ((q : ℝ) ^ n - 1))

/-- Defining equation for `randomNonzeroVecLinIndepProb`. -/
theorem randomNonzeroVecLinIndepProb_def (n q : ℕ) :
    randomNonzeroVecLinIndepProb n q =
      ∏ j ∈ Finset.range n, (((q : ℝ) ^ n - (q : ℝ) ^ j) / ((q : ℝ) ^ n - 1)) := (rfl)

/-- At dimension $n = 0$, $S_2(0, q) = 1$. -/
@[simp, grind =]
theorem randomNonzeroVecLinIndepProb_zero (q : ℕ) :
    randomNonzeroVecLinIndepProb 0 q = 1 := by simp [randomNonzeroVecLinIndepProb_def]

/-- For $q \ge 2$, $S_2(n, q) > 0$. -/
theorem randomNonzeroVecLinIndepProb_pos {n q : ℕ} (hq : 2 ≤ q) :
    0 < randomNonzeroVecLinIndepProb n q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [randomNonzeroVecLinIndepProb_def]; refine Finset.prod_pos fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hq1 : (1 : ℝ) < (q : ℝ) := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
    exact div_pos (sub_pos.mpr (pow_lt_pow_right₀ hq1 hj)) (sub_pos.mpr (one_lt_pow₀ hq1 hn.ne'))

/-- Exact factorization relating $S_2(n, q)$ and $S_1(n, q)$: for $n \ge 1$ and $q \ge 2$,
$S_2(n, q) = S_1(n, q) \left(1 + \frac{1}{q^n - 1}\right)^n$. -/
theorem randomNonzeroVecLinIndepProb_eq_mul {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    randomNonzeroVecLinIndepProb n q =
      randomMatrixFullRankProb n q * (1 + 1 / ((q : ℝ) ^ n - 1)) ^ n := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have hqn1 : (q : ℝ) ^ n - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq1 (by omega)).ne'
  rw [randomNonzeroVecLinIndepProb_def, randomMatrixFullRankProb_eq_prod_range,
    ← Finset.prod_range_reflect (fun i ↦ 1 - 1 / (q : ℝ) ^ (i + 1)) n]
  have hfactor : ∀ j ∈ Finset.range n,
      ((q : ℝ) ^ n - (q : ℝ) ^ j) / ((q : ℝ) ^ n - 1) =
        (1 - 1 / (q : ℝ) ^ (n - 1 - j + 1)) * (1 + 1 / ((q : ℝ) ^ n - 1)) := by
    intro j hj; rw [Finset.mem_range] at hj; rw [show n - 1 - j + 1 = n - j by omega]
    have hpow_split : (q : ℝ) ^ j * (q : ℝ) ^ (n - j) = (q : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    have hpow_ne : (q : ℝ) ^ (n - j) ≠ 0 := pow_ne_zero _ hq0
    field_simp [hqn1, hpow_ne]
    calc ((q : ℝ) ^ n - (q : ℝ) ^ j) * (q : ℝ) ^ (n - j)
        = (q : ℝ) ^ n * (q : ℝ) ^ (n - j) - (q : ℝ) ^ j * (q : ℝ) ^ (n - j) := by ring
      _ = (q : ℝ) ^ n * (q : ℝ) ^ (n - j) - (q : ℝ) ^ n := by rw [hpow_split]
      _ = ((q : ℝ) ^ (n - j) - 1) * ((q : ℝ) ^ n - 1 + 1) := by ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- The cardinality of the set of linearly independent $n$-tuples of vectors in an $n$-dimensional
vector space $V$ over a finite field $F$ equals $\prod_{j=0}^{n-1} (|F|^n - |F|^j)$. -/
theorem natCard_linearIndependent_eq_prod_range {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n) :
    Nat.card {v : Fin n → V // LinearIndependent F v} =
      ∏ j ∈ Finset.range n, (Fintype.card F ^ n - Fintype.card F ^ j) := by
  have : Finite V := Module.finite_of_finite F
  rw [card_linearIndependent hn.symm.le, hn, ← Fin.prod_univ_eq_prod_range]

/-- In an $n$-dimensional vector space $V$ over a finite field $F$, the cardinality of the set of
$n$-tuples of nonzero vectors $\{v : \mathrm{Fin}\, n \to V \mid \forall i, v_i \ne 0\}$ is
$(|F|^n - 1)^n$. -/
theorem natCard_nonzeroVec_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n) :
    Nat.card {v : Fin n → V // ∀ i, v i ≠ 0} = (Fintype.card F ^ n - 1) ^ n := by
  classical
  have : Finite V := Module.finite_of_finite F; let _ : Fintype V := Fintype.ofFinite V
  have e : {v : Fin n → V // ∀ i, v i ≠ 0} ≃ (Fin n → {x : V // x ≠ 0}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin n ↦ V) (p := fun _ x ↦ x ≠ 0)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : V),
    Module.card_eq_pow_finrank (K := F) (V := V), hn]

/-- In an $n$-dimensional vector space $V$ over a finite field $F$, the proportion of $n$-tuples
of nonzero vectors that are linearly independent over $F$ is
`randomNonzeroVecLinIndepProb n (Fintype.card F)` ($S_2(n, |F|)$). -/
theorem proportion_linearIndependent_nonzeroVec {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n) :
    (Nat.card {v : Fin n → V // LinearIndependent F v} : ℝ) /
        (Nat.card {v : Fin n → V // ∀ i, v i ≠ 0} : ℝ) =
      randomNonzeroVecLinIndepProb n (Fintype.card F) := by
  rw [natCard_linearIndependent_eq_prod_range hn, natCard_nonzeroVec_eq hn,
    randomNonzeroVecLinIndepProb_def]
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hpow1 : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n (Fintype.card F) hq1
  rw [Nat.cast_pow, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one, Nat.cast_prod]
  have hdenom : ((Fintype.card F : ℝ) ^ n - 1) ^ n =
      ∏ _j ∈ Finset.range n, ((Fintype.card F : ℝ) ^ n - 1) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hdenom, ← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjle : Fintype.card F ^ j ≤ Fintype.card F ^ n :=
    Nat.pow_le_pow_right hq1 (Finset.mem_range.mp hj).le
  rw [Nat.cast_sub hjle, Nat.cast_pow, Nat.cast_pow]
end MatrixRankProbabilities

/-! ### Section 3 Lemma 3: $m$-fold repetition code over $\mathbb{F}_{q^m}$ -/
section RepetitionCode

/-- For any finite separable extension $E / F$, finite coordinate type $\iota$, and multiplier
vector $\bm{a} : \iota \to E^\times$, a word $w : \iota \to F$ lies in the Euclidean dual of
$\mathrm{Tr}_{E/F}((\mathrm{Rep}_E(\iota))_{\bm{a}})$ if and only if
$\sum_{i \in \iota} w_i a_i = 0$. -/
theorem mem_euclideanDual_traceCode_multiplierCode_repetitionCode_iff
    {F E ι : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [Fintype ι] (a : ι → Eˣ) (w : ι → F) :
    w ∈ (traceCode F (multiplierCode (TauCeti.repetitionCode E ι) a)).euclideanDual ↔
      ∑ i : ι, w i • (a i : E) = 0 := by
  rw [euclideanDual_traceCode, euclideanDual_multiplierCode,
    TauCeti.euclideanDual_repetitionCode, mem_subfieldSubcode, mem_multiplierCode_iff_inv]
  simp only [Pi.inv_apply, inv_inv, TauCeti.mem_singleParityCheckCode]
  exact Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_comm])

/-- For a finite separable field extension $E / F$ and a finite coordinate set $\iota$, the trace
code of the multiplier repetition code $(\mathrm{Rep}_E(\iota))_{\bm{a}}$ equals the full subfield
word space $\top \le (\iota \to F)$ if and only if the multiplier entries $(a_i)_{i \in \iota}$ are
linearly independent over $F$. -/
theorem traceCode_multiplierCode_repetitionCode_eq_top_iff
    {F E ι : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [Finite ι] (a : ι → Eˣ) :
    traceCode F (multiplierCode (TauCeti.repetitionCode E ι) a) = ⊤ ↔
      LinearIndependent F (fun i : ι ↦ (a i : E)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Submodule.euclideanDual_injective.eq_iff, Submodule.euclideanDual_top_eq_bot,
    Submodule.eq_bot_iff, Fintype.linearIndependent_iff]
  refine forall_congr' fun w ↦ ?_
  rw [mem_euclideanDual_traceCode_multiplierCode_repetitionCode_iff, funext_iff]; rfl

/-- Over a field $E$ and a nonempty coordinate type $\iota$, the repetition code
`TauCeti.repetitionCode E ι` has $E$-dimension $1$. -/
theorem finrank_repetitionCode (E ι : Type*) [Field E] [Nonempty ι] :
    Module.finrank E (TauCeti.repetitionCode E ι) = 1 := by
  have hinj : Function.Injective (LinearMap.const (R := E) (ι := ι) (M₂ := E)) :=
    Function.const_injective
  have heq : LinearMap.range (LinearMap.const (R := E) (ι := ι) (M₂ := E)) =
      TauCeti.repetitionCode E ι := by ext x; simp [TauCeti.mem_repetitionCode, LinearMap.mem_range]
  rw [← heq, ← (LinearEquiv.ofInjective _ hinj).finrank_eq, Module.finrank_self]

/-- For a finite separable field extension $E / F$ and a coordinate set $\iota$ of cardinality
$|\iota| = [E : F]$, the multiplier repetition code $(\mathrm{Rep}_E(\iota))_{\bm{a}}$ has maximum
trace dimension over $F$ if and only if the multiplier entries $(a_i)_{i \in \iota}$ are linearly
independent over $F$ (and thus form an $F$-basis of $E$). -/
theorem hasMaxTraceDim_multiplierCode_repetitionCode_iff
    {F E ι : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [Fintype ι] (hι : Fintype.card ι = Module.finrank F E)
    (a : ι → Eˣ) :
    HasMaxTraceDim F (multiplierCode (TauCeti.repetitionCode E ι) a) ↔
      LinearIndependent F (fun i : ι ↦ (a i : E)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hι.symm ▸ Module.finrank_pos)
  rw [← traceCode_multiplierCode_repetitionCode_eq_top_iff, hasMaxTraceDim_iff,
    finrank_multiplierCode, finrank_repetitionCode, mul_one, ← hι]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq
    (h.trans (Module.finrank_fintype_fun_eq_card F).symm),
    fun h ↦ by rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]⟩

/-- For the $m$-fold repetition code over a finite extension field $E / F$ of degree
$m = [E : F] = |\iota|$, the proportion $P_C$ of multiplier vectors $\bm{a} \in (E^\times)^\iota$
such that $C_{\bm{a}}$ has maximum trace dimension over $F$ equals $S_2(m, |F|)$
(`randomNonzeroVecLinIndepProb (Module.finrank F E) (Fintype.card F)`). -/
theorem maxTraceDimProb_repetitionCode
    (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] [Fintype ι] (hι : Fintype.card ι = Module.finrank F E) :
    maxTraceDimProb F (TauCeti.repetitionCode E ι) =
      randomNonzeroVecLinIndepProb (Module.finrank F E) (Fintype.card F) := by
  classical
  let m := Module.finrank F E; let eι : ι ≃ Fin m := Fintype.equivFinOfCardEq hι
  let eUnits : (ι → Eˣ) ≃ {v : Fin m → E // ∀ i, v i ≠ 0} :=
    (eι.arrowCongr (unitsEquivNeZero : Eˣ ≃ {x : E // x ≠ 0})).trans
      (Equiv.subtypePiEquivPi (β := fun _ : Fin m ↦ E) (p := fun _ x ↦ x ≠ 0)).symm
  have hcard_denom : Fintype.card (ι → Eˣ) = Nat.card {v : Fin m → E // ∀ i, v i ≠ 0} := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr eUnits
  have hcard_num : (maxTraceDimMultipliers F (TauCeti.repetitionCode E ι)).card =
      Nat.card {v : Fin m → E // LinearIndependent F v} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun a ↦ ⟨fun i ↦ (a.1 (eι.symm i) : E), ?_⟩
        invFun := fun v ↦ ⟨fun i ↦ Units.mk0 (v.1 (eι i)) (v.2.ne_zero (eι i)), ?_⟩
        left_inv := fun a ↦ by ext i; simp
        right_inv := fun v ↦ by ext i; simp }
    · have ha := (mem_maxTraceDimMultipliers.mp a.2)
      rw [hasMaxTraceDim_multiplierCode_repetitionCode_iff hι] at ha
      exact (linearIndependent_equiv eι.symm).mpr ha
    · rw [mem_maxTraceDimMultipliers, hasMaxTraceDim_multiplierCode_repetitionCode_iff hι]
      have hv : LinearIndependent F (v.1 ∘ eι) := (linearIndependent_equiv eι).mpr v.2
      convert hv using 1; ext i; simp
  rw [maxTraceDimProb_def, hcard_num, hcard_denom,
    proportion_linearIndependent_nonzeroVec (F := F) (V := E) rfl]
end RepetitionCode

/-! ### Section 3 Lemma 4: Direct sum of linear codes and $k$-fold repetition code -/
section DirectSumAndIteratedRepetition

/-- The trace code of a direct sum of two linear codes is the direct sum of their trace codes:
$\mathrm{Tr}_{E/F}(C_1 \oplus C_2) = \mathrm{Tr}_{E/F}(C_1) \oplus \mathrm{Tr}_{E/F}(C_2)$. -/
@[simp]
theorem traceCode_directSum (F : Type*) {E ι₁ ι₂ : Type*} [Field F] [Field E] [Algebra F E]
    (C₁ : LinearCode E ι₁) (C₂ : LinearCode E ι₂) :
    traceCode F (Submodule.directSum C₁ C₂) =
      Submodule.directSum (traceCode F C₁) (traceCode F C₂) := by
  ext y; simp only [Submodule.mem_directSum_iff, mem_traceCode]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨⟨fun i ↦ x (.inl i), hx₁, by ext i; simp [wordTraceMap_apply]⟩,
      ⟨fun j ↦ x (.inr j), hx₂, by ext j; simp [wordTraceMap_apply]⟩⟩
  · rintro ⟨⟨x₁, hx₁, hx₁y⟩, ⟨x₂, hx₂, hx₂y⟩⟩
    refine ⟨Sum.elim x₁ x₂, ⟨hx₁, hx₂⟩, ?_⟩
    ext (i | j)
    · rw [wordTraceMap_apply, Sum.elim_inl, ← wordTraceMap_apply]; exact congrFun hx₁y i
    · rw [wordTraceMap_apply, Sum.elim_inr, ← wordTraceMap_apply]; exact congrFun hx₂y j

/-- The direct sum $C_1 \oplus C_2$ of two linear codes has maximum trace dimension over $F$ if and
only if both $C_1$ and $C_2$ have maximum trace dimension over $F$. -/
theorem hasMaxTraceDim_directSum_iff (F : Type*) {E ι₁ ι₂ : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι₁] [Finite ι₂]
    (C₁ : LinearCode E ι₁) (C₂ : LinearCode E ι₂) :
    HasMaxTraceDim F (Submodule.directSum C₁ C₂) ↔ HasMaxTraceDim F C₁ ∧ HasMaxTraceDim F C₂ := by
  rw [hasMaxTraceDim_iff, hasMaxTraceDim_iff, hasMaxTraceDim_iff,
    traceCode_directSum, Submodule.finrank_directSum, Submodule.finrank_directSum, mul_add]
  have h₁ := finrank_traceCode_le F C₁; have h₂ := finrank_traceCode_le F C₂; omega

/-- Rescaling a direct sum $C_1 \oplus C_2$ by a multiplier vector
$\bm{a} : \iota_1 \oplus \iota_2 \to E^\times$ decomposes as the direct sum of the rescaled summand
codes. -/
@[simp]
theorem multiplierCode_directSum {E ι₁ ι₂ : Type*} [Field E]
    (C₁ : LinearCode E ι₁) (C₂ : LinearCode E ι₂) (a : ι₁ ⊕ ι₂ → Eˣ) :
    multiplierCode (Submodule.directSum C₁ C₂) a =
      Submodule.directSum (multiplierCode C₁ (fun i ↦ a (.inl i)))
        (multiplierCode C₂ (fun j ↦ a (.inr j))) := by
  ext y; simp only [Submodule.mem_directSum_iff, mem_multiplierCode]
  refine ⟨fun ⟨x, ⟨hx₁, hx₂⟩, hxy⟩ ↦ hxy ▸ ⟨⟨fun i ↦ x (.inl i), hx₁, rfl⟩,
    ⟨fun j ↦ x (.inr j), hx₂, rfl⟩⟩, ?_⟩
  rintro ⟨⟨x₁, hx₁, hx₁y⟩, ⟨x₂, hx₂, hx₂y⟩⟩
  refine ⟨Sum.elim x₁ x₂, ⟨hx₁, hx₂⟩, ?_⟩
  ext (i | j)
  · exact congrFun hx₁y i
  · exact congrFun hx₂y j

/-- For a direct sum $C_1 \oplus C_2$ and a multiplier vector
$\bm{a} : \iota_1 \oplus \iota_2 \to E^\times$, the multiplier code $(C_1 \oplus C_2)_{\bm{a}}$ has
maximum trace dimension over $F$ if and only if both component multiplier codes have maximum trace
dimension over $F$. -/
theorem hasMaxTraceDim_multiplierCode_directSum_iff (F : Type*) {E ι₁ ι₂ : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι₁] [Finite ι₂]
    (C₁ : LinearCode E ι₁) (C₂ : LinearCode E ι₂) (a : ι₁ ⊕ ι₂ → Eˣ) :
    HasMaxTraceDim F (multiplierCode (Submodule.directSum C₁ C₂) a) ↔
      HasMaxTraceDim F (multiplierCode C₁ (fun i ↦ a (.inl i))) ∧
        HasMaxTraceDim F (multiplierCode C₂ (fun j ↦ a (.inr j))) := by
  rw [multiplierCode_directSum, hasMaxTraceDim_directSum_iff]

/-- **Multiplicativity of the maximum trace dimension probability under direct sums**: for any two
$E$-linear codes $C_1 \le (\iota_1 \to E)$ and $C_2 \le (\iota_2 \to E)$ over a finite field
extension $E / F$, $P_{C_1 \oplus C_2} = P_{C_1} P_{C_2}$. -/
theorem maxTraceDimProb_directSum (F : Type*) {E ι₁ ι₂ : Type*}
    [Field F] [Field E] [Fintype E] [Algebra F E] [Fintype ι₁] [Fintype ι₂]
    (C₁ : LinearCode E ι₁) (C₂ : LinearCode E ι₂) :
    maxTraceDimProb F (Submodule.directSum C₁ C₂) =
      maxTraceDimProb F C₁ * maxTraceDimProb F C₂ := by
  classical
  have hcard_denom :
      Fintype.card (ι₁ ⊕ ι₂ → Eˣ) = Fintype.card (ι₁ → Eˣ) * Fintype.card (ι₂ → Eˣ) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr (Equiv.sumArrowEquivProdArrow ι₁ ι₂ Eˣ)
  have hcard_num : (maxTraceDimMultipliers F (Submodule.directSum C₁ C₂)).card =
      (maxTraceDimMultipliers F C₁).card * (maxTraceDimMultipliers F C₂).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun a _ ↦ (fun i ↦ a (.inl i), fun j ↦ a (.inr j))) ?_ ?_ ?_
    · intro a ha
      rw [mem_maxTraceDimMultipliers, hasMaxTraceDim_multiplierCode_directSum_iff] at ha
      rwa [Finset.mem_product, mem_maxTraceDimMultipliers, mem_maxTraceDimMultipliers]
    · intro a₁ _ a₂ _ h
      rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨h₁, h₂⟩
      exact funext fun | .inl i => congrFun h₁ i | .inr j => congrFun h₂ j
    · rintro ⟨a₁, a₂⟩ ha
      rw [Finset.mem_product, mem_maxTraceDimMultipliers, mem_maxTraceDimMultipliers] at ha
      refine ⟨Sum.elim a₁ a₂, ?_, rfl⟩
      rwa [mem_maxTraceDimMultipliers, hasMaxTraceDim_multiplierCode_directSum_iff]
  rw [maxTraceDimProb_def, maxTraceDimProb_def, maxTraceDimProb_def, hcard_num, hcard_denom,
    Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- Block-constant encoding linear map $(\mathrm{Fin}\, k \to E) \to_E (\mathrm{Fin}\, k \times
\iota \to E)$ sending a message vector $c : \mathrm{Fin}\, k \to E$ to the block-repeated word
$(j, i) \mapsto c_j$. -/
def iteratedRepetitionEncode (E : Type*) [Semiring E] (k : ℕ) (ι : Type*) :
    (Fin k → E) →ₗ[E] (Fin k × ι → E) where
  toFun c p := c p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining equation for `iteratedRepetitionEncode`. -/
theorem iteratedRepetitionEncode_def (E : Type*) [Semiring E] (k : ℕ) (ι : Type*)
    (c : Fin k → E) : iteratedRepetitionEncode E k ι c = fun p ↦ c p.1 := (rfl)

/-- Coordinate evaluation of `iteratedRepetitionEncode`. -/
@[simp, grind =]
theorem iteratedRepetitionEncode_apply (E : Type*) [Semiring E] (k : ℕ) (ι : Type*)
    (c : Fin k → E) (p : Fin k × ι) : iteratedRepetitionEncode E k ι c p = c p.1 := (rfl)

/-- Over a nonempty block coordinate type $\iota$, `iteratedRepetitionEncode E k ι` is injective. -/
theorem injective_iteratedRepetitionEncode (E : Type*) [Semiring E] (k : ℕ) (ι : Type*)
    [Nonempty ι] : Function.Injective (iteratedRepetitionEncode E k ι) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; exact fun _ _ h ↦ funext fun j ↦ congrFun h (j, i₀)

/-- The **$k$-fold direct sum of the $\iota$-repetition code** over $E$, realized on the product
coordinate space $\mathrm{Fin}\, k \times \iota$ as the submodule of words that are constant on each
block $\{j\} \times \iota$. -/
def iteratedRepetitionCode (E : Type*) [Semiring E] (k : ℕ) (ι : Type*) :
    LinearCode E (Fin k × ι) := LinearMap.range (iteratedRepetitionEncode E k ι)

/-- Defining equation for `iteratedRepetitionCode`. -/
theorem iteratedRepetitionCode_def (E : Type*) [Semiring E] (k : ℕ) (ι : Type*) :
    iteratedRepetitionCode E k ι = LinearMap.range (iteratedRepetitionEncode E k ι) := (rfl)

/-- A word $x : \mathrm{Fin}\, k \times \iota \to E$ belongs to `iteratedRepetitionCode E k ι` if
and only if $x(j, i) = c_j$ for some block-value vector $c : \mathrm{Fin}\, k \to E$. -/
@[simp, grind =]
theorem mem_iteratedRepetitionCode {E : Type*} [Semiring E] {k : ℕ} {ι : Type*}
    {x : Fin k × ι → E} :
    x ∈ iteratedRepetitionCode E k ι ↔ ∃ c : Fin k → E, ∀ j i, x (j, i) = c j := by
  rw [iteratedRepetitionCode_def, LinearMap.mem_range]
  exact exists_congr fun c ↦ by simp [Prod.forall, funext_iff, eq_comm]

/-- Blockwise constant characterization of membership in `iteratedRepetitionCode E k ι`. -/
theorem mem_iteratedRepetitionCode_iff_forall_exists {E : Type*} [Semiring E] {k : ℕ} {ι : Type*}
    {x : Fin k × ι → E} :
    x ∈ iteratedRepetitionCode E k ι ↔ ∀ j : Fin k, ∃ c : E, ∀ i : ι, x (j, i) = c := by
  rw [mem_iteratedRepetitionCode]
  exact ⟨fun ⟨c, hc⟩ j ↦ ⟨c j, hc j⟩, fun h ↦ by choose c hc using h; exact ⟨c, hc⟩⟩

/-- Over a field $E$ and a nonempty block coordinate type $\iota$, the $k$-fold repetition sum
`iteratedRepetitionCode E k ι` has dimension $k$. -/
@[simp]
theorem finrank_iteratedRepetitionCode (E : Type*) [Field E] (k : ℕ) (ι : Type*)
    [Nonempty ι] : Module.finrank E (iteratedRepetitionCode E k ι) = k := by
  rw [iteratedRepetitionCode_def,
    ← (LinearEquiv.ofInjective _ (injective_iteratedRepetitionEncode E k ι)).finrank_eq,
    Module.finrank_fin_fun]

/-- For $k \ge 1$ and nonempty $\iota$, `iteratedRepetitionCode E k ι` is nonzero. -/
theorem iteratedRepetitionCode_ne_bot (E : Type*) [Field E] {k : ℕ} (hk : 1 ≤ k)
    (ι : Type*) [Nonempty ι] : iteratedRepetitionCode E k ι ≠ ⊥ := by
  intro h; have hdim := finrank_iteratedRepetitionCode E k ι; rw [h, finrank_bot] at hdim; omega
private lemma subcodeSupport_map_iteratedRepetitionEncode {E : Type*} [Semiring E]
    {k : ℕ} {ι : Type*} (D₀ : LinearCode E (Fin k)) :
    TauCeti.subcodeSupport (D₀.map (iteratedRepetitionEncode E k ι)) =
      (TauCeti.subcodeSupport D₀) ×ˢ (Set.univ : Set ι) := by
  ext ⟨j, i⟩
  simp only [TauCeti.mem_subcodeSupport, Submodule.mem_map, Set.mem_prod, Set.mem_univ, and_true]
  exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, hne⟩ ↦ ⟨c, hc, hne⟩,
    fun ⟨c, hc, hne⟩ ↦ ⟨iteratedRepetitionEncode E k ι c, ⟨c, hc, rfl⟩, hne⟩⟩

/-- **Generalized Hamming weights of the $k$-fold repetition sum** (sharpness of the generalized
Hamming weight lower bound): for every $i \le k$,
$d_i(\mathrm{iteratedRepetitionCode}(E, k, \iota)) = i |\iota|$. -/
theorem generalizedHammingWeight_iteratedRepetitionCode (E : Type*) [Field E]
    (k : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] {i : ℕ} (hi : i ≤ k) :
    TauCeti.generalizedHammingWeight (iteratedRepetitionCode E k ι) i = i * Fintype.card ι := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp
  have hdim_code : i ≤ Module.finrank E (iteratedRepetitionCode E k ι) := by
    rwa [finrank_iteratedRepetitionCode]
  apply le_antisymm
  · classical
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hi1 hi)
    have htop_dim : Module.finrank E (⊤ : LinearCode E (Fin k)) = k := by
      rw [finrank_top, Module.finrank_fin_fun]
    have hi_top : i ≤ Module.finrank E (⊤ : LinearCode E (Fin k)) := htop_dim.symm ▸ hi
    obtain ⟨D₀, _, hD₀_dim, hD₀_supp⟩ :=
      TauCeti.exists_subcode_ncard_subcodeSupport_eq (⊤ : LinearCode E (Fin k)) hi_top
    have hghw_top : TauCeti.generalizedHammingWeight (⊤ : LinearCode E (Fin k)) i = i := by
      rw [TauCeti.generalizedHammingWeight_eq_of_isMDS TauCeti.isMDS_top hi1 hi_top,
        htop_dim, Fintype.card_fin, Nat.sub_self, zero_add]
    rw [hghw_top] at hD₀_supp
    let D : LinearCode E (Fin k × ι) := D₀.map (iteratedRepetitionEncode E k ι)
    have hD_dim : Module.finrank E D = i := by
      rw [← hD₀_dim]
      exact (D₀.equivMapOfInjective _ (injective_iteratedRepetitionEncode E k ι)).symm.finrank_eq
    calc TauCeti.generalizedHammingWeight (iteratedRepetitionCode E k ι) i
        ≤ (TauCeti.subcodeSupport D).ncard :=
          TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport LinearMap.map_le_range hD_dim
      _ = i * Fintype.card ι := by
          rw [subcodeSupport_map_iteratedRepetitionEncode, Set.ncard_prod, hD₀_supp,
            Set.ncard_univ, Nat.card_eq_fintype_card]
  · rw [TauCeti.le_generalizedHammingWeight_iff hdim_code]; intro D hDC hD_dim
    let D₀ : LinearCode E (Fin k) := D.comap (iteratedRepetitionEncode E k ι)
    have hmap : D₀.map (iteratedRepetitionEncode E k ι) = D := Submodule.map_comap_eq_self hDC
    have hD₀_dim : Module.finrank E D₀ = i := by
      have := (D₀.equivMapOfInjective _ (injective_iteratedRepetitionEncode E k ι)).finrank_eq
      rwa [hmap, hD_dim] at this
    rw [← hmap, subcodeSupport_map_iteratedRepetitionEncode, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_right (Fintype.card ι) (hD₀_dim ▸ finrank_le_ncard_subcodeSupport D₀)

/-- The coordinate support of `iteratedRepetitionCode E k ι` has cardinality $k |\iota|$. -/
@[simp]
theorem ncard_subcodeSupport_iteratedRepetitionCode (E : Type*) [Field E]
    (k : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] :
    (TauCeti.subcodeSupport (iteratedRepetitionCode E k ι)).ncard = k * Fintype.card ι := by
  rw [← TauCeti.generalizedHammingWeight_finrank_eq_ncard_subcodeSupport,
    finrank_iteratedRepetitionCode, generalizedHammingWeight_iteratedRepetitionCode E k ι le_rfl]

/-- **Minimum distance of the $k$-fold repetition sum**: for $k \ge 1$ and nonempty $\iota$,
$d(\mathrm{iteratedRepetitionCode}(E, k, \iota)) = |\iota|$. -/
@[simp]
theorem hammingMinDist_iteratedRepetitionCode (E : Type*) [Field E] [DecidableEq E]
    {k : ℕ} (hk : 1 ≤ k) (ι : Type*) [Fintype ι] [Nonempty ι] :
    (iteratedRepetitionCode E k ι : Set (Fin k × ι → E)).hammingMinDist = Fintype.card ι := by
  rw [← TauCeti.generalizedHammingWeight_one_eq_hammingMinDist
    (iteratedRepetitionCode_ne_bot E hk ι),
    generalizedHammingWeight_iteratedRepetitionCode E k ι hk, one_mul]

/-- A multiplier code of the $k$-fold repetition sum has maximum trace dimension over $F$ if and
only if each of its $k$ constituent block repetition multiplier codes has maximum trace dimension
over $F$. -/
theorem hasMaxTraceDim_multiplierCode_iteratedRepetitionCode_iff
    (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (k : ℕ) {ι : Type*} [Finite ι] [Nonempty ι] (a : Fin k × ι → Eˣ) :
    HasMaxTraceDim F (multiplierCode (iteratedRepetitionCode E k ι) a) ↔
      ∀ j : Fin k,
        HasMaxTraceDim F (multiplierCode (TauCeti.repetitionCode E ι) (fun i ↦ a (j, i))) := by
  simp_rw [hasMaxTraceDim_iff_wordTraceMap_ne_zero]
  obtain ⟨i₀⟩ := ‹Nonempty ι›; constructor
  · intro h j y hy hy0 htr
    rcases mem_multiplierCode.mp hy with ⟨x, hx, rfl⟩
    rcases (TauCeti.mem_repetitionCode E ι).mp hx with ⟨d, rfl⟩
    have hd0 : d ≠ 0 := fun hd ↦ hy0 (by ext i; simp [hd])
    classical
    let c : Fin k → E := Pi.single j d
    let z : Fin k × ι → E := fun p ↦ (a p : E) * c p.1
    have hz_mem : z ∈ multiplierCode (iteratedRepetitionCode E k ι) a :=
      mem_multiplierCode.mpr ⟨iteratedRepetitionEncode E k ι c, ⟨c, rfl⟩, rfl⟩
    have hz0 : z ≠ 0 := fun h0 ↦ by simpa [z, c, hd0] using congrFun h0 (j, i₀)
    refine h z hz_mem hz0 ?_; ext ⟨j', i⟩; by_cases hjj' : j' = j
    · subst hjj'; simpa [z, c] using congrFun htr i
    · simp [z, c, hjj']
  · intro h z hz hz0 htr
    rcases mem_multiplierCode.mp hz with ⟨x, hx, rfl⟩
    rcases mem_iteratedRepetitionCode.mp hx with ⟨c, hc⟩
    have hc0 : ∃ j : Fin k, c j ≠ 0 := by
      by_contra! h0; exact hz0 (by ext ⟨j, i⟩; simp [hc j i, h0 j])
    rcases hc0 with ⟨j, hcj⟩
    let y : ι → E := fun i ↦ (a (j, i) : E) * c j
    have hy_mem : y ∈ multiplierCode (TauCeti.repetitionCode E ι) (fun i ↦ a (j, i)) :=
      mem_multiplierCode.mpr
        ⟨Function.const ι (c j), (TauCeti.mem_repetitionCode E ι).mpr ⟨c j, rfl⟩, rfl⟩
    have hy0 : y ≠ 0 := fun h0 ↦ by simpa [y, hcj] using congrFun h0 i₀
    refine h j y hy_mem hy0 ?_; ext i; simpa [y, hc j i] using congrFun htr (j, i)

/-- The maximum trace dimension probability of the $k$-fold repetition sum equals the $k$-th power
of the maximum trace dimension probability of the single repetition code. -/
theorem maxTraceDimProb_iteratedRepetitionCode_eq_pow
    (F : Type*) {E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]
    (k : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] :
    maxTraceDimProb F (iteratedRepetitionCode E k ι) =
      (maxTraceDimProb F (TauCeti.repetitionCode E ι)) ^ k := by
  classical
  have hcard_denom : Fintype.card (Fin k × ι → Eˣ) = (Fintype.card (ι → Eˣ)) ^ k := by
    rw [Fintype.card_congr (Equiv.curry (Fin k) ι Eˣ), Fintype.card_fun, Fintype.card_fin]
  have hcard_num : (maxTraceDimMultipliers F (iteratedRepetitionCode E k ι)).card =
      (maxTraceDimMultipliers F (TauCeti.repetitionCode E ι)).card ^ k := by
    calc (maxTraceDimMultipliers F (iteratedRepetitionCode E k ι)).card
        = Fintype.card (maxTraceDimMultipliers F (iteratedRepetitionCode E k ι)) :=
          (Fintype.card_coe _).symm
      _ = Fintype.card (Fin k → maxTraceDimMultipliers F (TauCeti.repetitionCode E ι)) := by
          refine Fintype.card_congr
            { toFun := fun a j ↦ ⟨fun i ↦ a.1 (j, i), ?_⟩
              invFun := fun f ↦ ⟨fun p ↦ (f p.1).1 p.2, ?_⟩
              left_inv := fun a ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
              right_inv := fun f ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
          · have ha := mem_maxTraceDimMultipliers.mp a.2
            rw [hasMaxTraceDim_multiplierCode_iteratedRepetitionCode_iff] at ha
            exact mem_maxTraceDimMultipliers.mpr (ha j)
          · rw [mem_maxTraceDimMultipliers,
              hasMaxTraceDim_multiplierCode_iteratedRepetitionCode_iff]
            exact fun j ↦ mem_maxTraceDimMultipliers.mp (f j).2
      _ = (maxTraceDimMultipliers F (TauCeti.repetitionCode E ι)).card ^ k := by
          rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [maxTraceDimProb_def, maxTraceDimProb_def, hcard_num, hcard_denom,
    Nat.cast_pow, Nat.cast_pow, div_pow]

/-- For the $k$-fold direct sum of the $m$-fold repetition code over $\mathbb{F}_{q^m}$
($|\iota| = [E : F] = m$), the proportion $P_C$ of multiplier vectors with maximum trace dimension
equals $S_2(m, q)^k$. -/
theorem maxTraceDimProb_iteratedRepetitionCode
    (F : Type*) {E : Type*} [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] (k : ℕ) {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank F E) :
    maxTraceDimProb F (iteratedRepetitionCode E k ι) =
      (randomNonzeroVecLinIndepProb (Module.finrank F E) (Fintype.card F)) ^ k := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hι.symm ▸ Module.finrank_pos)
  rw [maxTraceDimProb_iteratedRepetitionCode_eq_pow, maxTraceDimProb_repetitionCode F hι]

/-- For the $k$-fold direct sum of the $m$-fold repetition code over $\mathbb{F}_{q^m}$, the
maximum trace dimension probability is strictly positive: $P_C > 0$. -/
theorem maxTraceDimProb_iteratedRepetitionCode_pos
    (F : Type*) {E : Type*} [Field F] [Field E] [Finite F] [Fintype E]
    [Algebra F E] (k : ℕ) {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank F E) :
    0 < maxTraceDimProb F (iteratedRepetitionCode E k ι) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [maxTraceDimProb_iteratedRepetitionCode F k hι]
  exact pow_pos (randomNonzeroVecLinIndepProb_pos Fintype.one_lt_card) k

/-- For the $k$-fold direct sum of the $m$-fold repetition code over $\mathbb{F}_{q^m}$, there
exists a multiplier vector $\bm{a}$ such that $C_{\bm{a}}$ has maximum trace dimension over $F$. -/
theorem exists_hasMaxTraceDim_multiplierCode_iteratedRepetitionCode
    (F : Type*) {E : Type*} [Field F] [Field E] [Finite F] [Finite E]
    [Algebra F E] (k : ℕ) {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank F E) :
    ∃ a : Fin k × ι → Eˣ, HasMaxTraceDim F (multiplierCode (iteratedRepetitionCode E k ι) a) := by
  let _ : Fintype E := Fintype.ofFinite E
  exact (maxTraceDimProb_pos_iff F _).mp (maxTraceDimProb_iteratedRepetitionCode_pos F k hι)
end DirectSumAndIteratedRepetition

/-! ### Section 3 Proposition 1: Asymptotic sharpness construction $C'(q, m, k)$ -/
section AsymptoticSharpness

/-- The modified Vandermonde generator matrix $G' \in E^{\mathrm{Fin}\, k \times \mathrm{Fin}(mk)}$
for the asymptotic sharpness code $C'(q, m, k)$: for row $r < k - 1$, the entry at column $j$ is
$x_j^r$ when $j < m(k - 1) - 1$ and $0$ when $j \ge m(k - 1) - 1$; for the last row $r = k - 1$,
the entry at column $j$ is $x_j^{k-1}$ for all $j < mk$. -/
def sharpnessGeneratorMatrix {E : Type*} [Semiring E] (m k : ℕ) (x : Fin (m * k) → E) :
    Matrix (Fin k) (Fin (m * k)) E :=
  Matrix.of fun (r : Fin k) (j : Fin (m * k)) ↦
    if (r : ℕ) < k - 1 then if (j : ℕ) < m * (k - 1) - 1 then x j ^ (r : ℕ) else 0
    else x j ^ (r : ℕ)

/-- Defining equation for `sharpnessGeneratorMatrix`. -/
theorem sharpnessGeneratorMatrix_def {E : Type*} [Semiring E] (m k : ℕ) (x : Fin (m * k) → E) :
    sharpnessGeneratorMatrix m k x = Matrix.of fun (r : Fin k) (j : Fin (m * k)) ↦
      if (r : ℕ) < k - 1 then if (j : ℕ) < m * (k - 1) - 1 then x j ^ (r : ℕ) else 0
      else x j ^ (r : ℕ) := (rfl)

/-- Entry evaluation of `sharpnessGeneratorMatrix`. -/
@[simp, grind =]
theorem sharpnessGeneratorMatrix_apply {E : Type*} [Semiring E] (m k : ℕ)
    (x : Fin (m * k) → E) (r : Fin k) (j : Fin (m * k)) :
    sharpnessGeneratorMatrix m k x r j =
      if (r : ℕ) < k - 1 then if (j : ℕ) < m * (k - 1) - 1 then x j ^ (r : ℕ) else 0
      else x j ^ (r : ℕ) := (rfl)

/-- The linear code $C'(q, m, k) \le (\mathrm{Fin}(mk) \to E)$ generated by the rows of
`sharpnessGeneratorMatrix m k x`. -/
def sharpnessCode {E : Type*} [Field E] (m k : ℕ) (x : Fin (m * k) → E) :
    LinearCode E (Fin (m * k)) := (sharpnessGeneratorMatrix m k x).generatedBy

/-- Defining equation for `sharpnessCode`. -/
theorem sharpnessCode_def {E : Type*} [Field E] (m k : ℕ) (x : Fin (m * k) → E) :
    sharpnessCode m k x = (sharpnessGeneratorMatrix m k x).generatedBy := (rfl)
private lemma sharpness_arith {m k : ℕ} (hm : 2 < m) (hk : 2 ≤ k) :
    k ≤ m * (k - 1) - 1 ∧ m * (k - 1) - 1 < m * k ∧
      m * k - (m * (k - 1) - 1) = m + 1 ∧
      (m * (k - 1) - 1) - (k - 1) + 1 = (m - 1) * (k - 1) ∧
      ((m * (k - 1) - 1) - k + 1) + (m + 1) = (m - 1) * (k - 1) + m ∧
      m * k + 1 - k - (m - 1) * (k - 1) = m := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ m)
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h4 : 2 + k₀ - 1 = 1 + k₀ := by omega
  have h5 : 3 + m₀ - 1 = 2 + m₀ := by omega
  have h1 : (3 + m₀) * (2 + k₀ - 1) = 3 + 3 * k₀ + m₀ + m₀ * k₀ := by rw [h4]; ring
  have h2 : (3 + m₀) * (2 + k₀) = 6 + 3 * k₀ + 2 * m₀ + m₀ * k₀ := by ring
  have h3 : (3 + m₀ - 1) * (2 + k₀ - 1) = 2 + 2 * k₀ + m₀ + m₀ * k₀ := by rw [h4, h5]; ring
  rw [h1, h2, h3, h4]; clear h1 h2 h3 h4 h5 hm hk
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
private def sharpnessPrefixEmb {m k : ℕ} (hm : 2 < m) (hk : 2 ≤ k) :
    Fin (m * (k - 1) - 1) ↪ Fin (m * k) where
  toFun i := ⟨i.1, lt_trans i.2 (sharpness_arith hm hk).2.1⟩
  inj' _ _ h := Fin.ext (Fin.mk.injEq _ _ _ _ |>.mp h)
private lemma vecMul_sharpnessGeneratorMatrix_of_lt {E : Type*} [Field E] {m k : ℕ}
    (x : Fin (m * k) → E) (u : Fin k → E) {j : Fin (m * k)} (hj : (j : ℕ) < m * (k - 1) - 1) :
    (u ᵥ* sharpnessGeneratorMatrix m k x) j =
      ((Polynomial.degreeLTEquiv E k).symm u).1.eval (x j) := by
  let f := (Polynomial.degreeLTEquiv E k).symm u
  rw [Polynomial.eval_eq_sum_degreeLTEquiv f.2, LinearEquiv.apply_symm_apply,
    Matrix.vecMul_apply, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [sharpnessGeneratorMatrix_apply, hj]
private lemma vecMul_sharpnessGeneratorMatrix_of_ge {E : Type*} [Field E] {m k : ℕ}
    (hk : 1 ≤ k) (x : Fin (m * k) → E) (u : Fin k → E) {j : Fin (m * k)}
    (hj : ¬ (j : ℕ) < m * (k - 1) - 1) :
    (u ᵥ* sharpnessGeneratorMatrix m k x) j =
      u ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ * x j ^ (k - 1) := by
  rw [Matrix.vecMul_apply, dotProduct]
  let rLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  rw [Finset.sum_eq_single rLast]
  · simp [rLast, sharpnessGeneratorMatrix_apply]
  · intro r _ hne
    have hr_lt : (r : ℕ) < k - 1 := by
      have : (r : ℕ) ≠ k - 1 := fun h ↦ hne (Fin.ext h)
      omega
    simp [sharpnessGeneratorMatrix_apply, hr_lt, hj]
  · exact fun h ↦ absurd (Finset.mem_univ rLast) h
private lemma comp_sharpnessPrefixEmb_vecMul {E : Type*} [Field E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) (x : Fin (m * k) → E) (u : Fin k → E) :
    (u ᵥ* sharpnessGeneratorMatrix m k x) ∘ sharpnessPrefixEmb hm hk =
      TauCeti.grsEvalLinearMap (x ∘ sharpnessPrefixEmb hm hk) 1 k
        ((Polynomial.degreeLTEquiv E k).symm u) := by
  ext i; have hi : ((sharpnessPrefixEmb hm hk i : Fin (m * k)) : ℕ) < m * (k - 1) - 1 := i.2
  simp [Function.comp_apply, vecMul_sharpnessGeneratorMatrix_of_lt x u hi]

/-- When $m > 2$, $k \ge 2$, and $x : \mathrm{Fin}(mk) \to E$ is injective, vector-matrix
multiplication by `sharpnessGeneratorMatrix m k x` is injective. -/
theorem injective_vecMulLinear_sharpnessGeneratorMatrix {E : Type*} [Field E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) {x : Fin (m * k) → E} (hx : Function.Injective x) :
    Function.Injective (sharpnessGeneratorMatrix m k x).vecMulLinear := by
  intro u₁ u₂ h
  have hcomp : (u₁ ᵥ* sharpnessGeneratorMatrix m k x) ∘ sharpnessPrefixEmb hm hk =
      (u₂ ᵥ* sharpnessGeneratorMatrix m k x) ∘ sharpnessPrefixEmb hm hk :=
    congrArg (· ∘ sharpnessPrefixEmb hm hk) h
  rw [comp_sharpnessPrefixEmb_vecMul hm hk, comp_sharpnessPrefixEmb_vecMul hm hk] at hcomp
  have hx' : Function.Injective (x ∘ sharpnessPrefixEmb hm hk) :=
    hx.comp (sharpnessPrefixEmb hm hk).injective
  have hkle : k ≤ Fintype.card (Fin (m * (k - 1) - 1)) :=
    (Fintype.card_fin _).symm ▸ (sharpness_arith hm hk).1
  exact (Polynomial.degreeLTEquiv E k).symm.injective
    (TauCeti.injective_grsEvalLinearMap hx' 1 hkle hcomp)

/-- **Dimension of the asymptotic sharpness code $C'(q, m, k)$**: when $m > 2$, $k \ge 2$, and
$x : \mathrm{Fin}(mk) \to E$ is injective, $\dim_E(C') = k$. -/
@[simp]
theorem finrank_sharpnessCode {E : Type*} [Field E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) {x : Fin (m * k) → E} (hx : Function.Injective x) :
    Module.finrank E (sharpnessCode m k x) = k := by
  rw [sharpnessCode_def, Matrix.generatedBy_def, ← (LinearEquiv.ofInjective _
    (injective_vecMulLinear_sharpnessGeneratorMatrix hm hk hx)).finrank_eq, Module.finrank_fin_fun]

/-- Under $m > 2$, $k \ge 2$, and injective $x$, `sharpnessCode m k x` is nonzero. -/
theorem sharpnessCode_ne_bot {E : Type*} [Field E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) {x : Fin (m * k) → E} (hx : Function.Injective x) :
    sharpnessCode m k x ≠ ⊥ := by
  intro h; have hdim := finrank_sharpnessCode hm hk hx; rw [h, finrank_bot] at hdim; omega
private def sharpnessPrefixRowExtend (E : Type*) [Semiring E] (k : ℕ) :
    (Fin (k - 1) → E) →ₗ[E] (Fin k → E) where
  toFun v r := if h : (r : ℕ) < k - 1 then v ⟨(r : ℕ), h⟩ else 0
  map_add' _ _ := by ext r; by_cases hr : (r : ℕ) < k - 1 <;> simp [hr]
  map_smul' _ _ := by ext r; by_cases hr : (r : ℕ) < k - 1 <;> simp [hr]
private lemma injective_sharpnessPrefixRowExtend (E : Type*) [Semiring E] {k : ℕ}
    (hk : 1 ≤ k) : Function.Injective (sharpnessPrefixRowExtend E k) :=
  fun _ _ h ↦ funext fun ⟨i, hi⟩ ↦ by
    simpa [sharpnessPrefixRowExtend, hi] using congrFun h ⟨i, by omega⟩
private lemma sharpnessPrefixRowExtend_last (E : Type*) [Semiring E] {k : ℕ}
    (hk : 1 ≤ k) (v : Fin (k - 1) → E) :
    sharpnessPrefixRowExtend E k v ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = 0 := by
  simp [sharpnessPrefixRowExtend]
private lemma comp_sharpnessPrefixEmb_vecMul_extend {E : Type*} [Field E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) (x : Fin (m * k) → E) (v : Fin (k - 1) → E) :
    ((sharpnessPrefixRowExtend E k v) ᵥ* sharpnessGeneratorMatrix m k x) ∘
        sharpnessPrefixEmb hm hk =
      v ᵥ* TauCeti.grsVandermonde (x ∘ sharpnessPrefixEmb hm hk) 1 (k - 1) := by
  ext i; have hi : ((sharpnessPrefixEmb hm hk i : Fin (m * k)) : ℕ) < m * (k - 1) - 1 := i.2
  rw [Function.comp_apply, Matrix.vecMul_apply, Matrix.vecMul_apply, dotProduct, dotProduct]
  simp only [Matrix.col_apply]
  let rLast : Fin k := ⟨k - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast),
    sharpnessPrefixRowExtend_last E (by omega) v, zero_mul, zero_add]
  refine Finset.sum_bij (fun r hr ↦ ⟨(r : ℕ), by
      have : (r : ℕ) ≠ k - 1 := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
      omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.injEq _ _ _ _ |>.mp h)) ?_ ?_
  · intro s _
    refine ⟨⟨s.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, rfl⟩
    have : s.1 = k - 1 := Fin.mk.injEq _ _ _ _ |>.mp h; omega
  · intro r hr
    have hr_lt : (r : ℕ) < k - 1 := by
      have : (r : ℕ) ≠ k - 1 := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
      omega
    simp [sharpnessPrefixRowExtend, hr_lt, sharpnessGeneratorMatrix_apply, hi,
      TauCeti.grsVandermonde_apply]

/-- The $(k - 1)$-th generalized Hamming weight of `sharpnessCode m k x` is at most
$n' = m(k - 1) - 1$, because the subcode $D'$ generated by the first $k - 1$ rows has dimension
$k - 1$ and vanishes on the last $m + 1$ coordinates. -/
theorem generalizedHammingWeight_sub_one_sharpnessCode_le {E : Type*} [Field E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) {x : Fin (m * k) → E} (hx : Function.Injective x) :
    TauCeti.generalizedHammingWeight (sharpnessCode m k x) (k - 1) ≤ m * (k - 1) - 1 := by
  let φ : (Fin (k - 1) → E) →ₗ[E] (Fin (m * k) → E) :=
    (sharpnessGeneratorMatrix m k x).vecMulLinear.comp (sharpnessPrefixRowExtend E k)
  let D' : LinearCode E (Fin (m * k)) := LinearMap.range φ
  have hD'C : D' ≤ sharpnessCode m k x := by
    rw [sharpnessCode_def, Matrix.generatedBy_def]; exact LinearMap.range_comp_le_range _ _
  have hφ_inj : Function.Injective φ :=
    (injective_vecMulLinear_sharpnessGeneratorMatrix hm hk hx).comp
      (injective_sharpnessPrefixRowExtend E (by omega))
  have hD'_dim : Module.finrank E D' = k - 1 := by
    rw [← (LinearEquiv.ofInjective φ hφ_inj).finrank_eq, Module.finrank_fin_fun]
  have hsupp_sub : TauCeti.subcodeSupport D' ⊆ Set.range (sharpnessPrefixEmb hm hk) := by
    intro j hj_supp; rcases TauCeti.mem_subcodeSupport.mp hj_supp with ⟨_, ⟨v, rfl⟩, hne⟩
    by_contra hj; refine hne ?_
    change ((sharpnessPrefixRowExtend E k v) ᵥ* sharpnessGeneratorMatrix m k x) j = 0
    rw [vecMul_sharpnessGeneratorMatrix_of_ge (by omega) x _ (fun hlt ↦ hj ⟨⟨(j : ℕ), hlt⟩, rfl⟩),
      sharpnessPrefixRowExtend_last E (by omega) v, zero_mul]
  calc TauCeti.generalizedHammingWeight (sharpnessCode m k x) (k - 1)
      ≤ (TauCeti.subcodeSupport D').ncard :=
        TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hD'C hD'_dim
    _ ≤ (Set.range (sharpnessPrefixEmb hm hk)).ncard := Set.ncard_le_ncard hsupp_sub
    _ = m * (k - 1) - 1 := by
        rw [Set.ncard_range_of_injective (sharpnessPrefixEmb hm hk).injective, Nat.card_fin]

/-- **Vanishing of the maximum trace dimension probability for $C'(q, m, k)$**: when
$m = [E : F] > 2$, $k \ge 2$, and $x : \mathrm{Fin}(mk) \to E$ is injective, $P_{C'} = 0$. -/
theorem maxTraceDimProb_sharpnessCode
    (F : Type*) {E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E]
    {m k : ℕ} (hm_eq : Module.finrank F E = m) (hm : 2 < m) (hk : 2 ≤ k)
    {x : Fin (m * k) → E} (hx : Function.Injective x) :
    maxTraceDimProb F (sharpnessCode m k x) = 0 := by
  rw [maxTraceDimProb_eq_zero_iff]; intro a ha
  have hdim := finrank_sharpnessCode hm hk hx
  have hghw_lb := mul_le_generalizedHammingWeight_of_hasMaxTraceDim ha
    (i := k - 1) (by omega) (by omega)
  have hghw_ub := generalizedHammingWeight_sub_one_sharpnessCode_le hm hk hx
  rw [hm_eq, mul_comm (k - 1) m] at hghw_lb
  have : 3 * (k - 1) ≤ m * (k - 1) := Nat.mul_le_mul_right (k - 1) hm; omega
private lemma hammingNorm_sharpness_split {E : Type*} [Zero E] [DecidableEq E]
    {m k : ℕ} (hm : 2 < m) (hk : 2 ≤ k) (c : Fin (m * k) → E) :
    hammingNorm c = hammingNorm (c ∘ sharpnessPrefixEmb hm hk) +
      ((Finset.univ.filter fun j : Fin (m * k) ↦ c j ≠ 0).filter
        fun j : Fin (m * k) ↦ ¬ (j : ℕ) < m * (k - 1) - 1).card := by
  let A : Finset (Fin (m * k)) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hpart := Finset.card_filter_add_card_filter_not (s := A)
    (fun j : Fin (m * k) ↦ (j : ℕ) < m * (k - 1) - 1)
  change (A.filter _).card + (A.filter _).card = hammingNorm c at hpart
  rw [← hpart]; congr 1
  have hmap : Finset.map (sharpnessPrefixEmb hm hk)
      (Finset.univ.filter fun i : Fin (m * (k - 1) - 1) ↦
        (c ∘ sharpnessPrefixEmb hm hk) i ≠ 0) =
      A.filter fun j : Fin (m * k) ↦ (j : ℕ) < m * (k - 1) - 1 := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, A]
    exact ⟨fun ⟨i, hci, hj⟩ ↦ hj ▸ ⟨hci, i.2⟩, fun ⟨hcj, hj_lt⟩ ↦ ⟨⟨(j : ℕ), hj_lt⟩, hcj, rfl⟩⟩
  rw [← hmap, Finset.card_map]; rfl
private lemma card_filter_not_lt_sharpness {m k : ℕ} (hm : 2 < m) (hk : 2 ≤ k) :
    (Finset.univ.filter fun j : Fin (m * k) ↦ ¬ (j : ℕ) < m * (k - 1) - 1).card = m + 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m * k))))
    (fun j : Fin (m * k) ↦ (j : ℕ) < m * (k - 1) - 1)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hmap : Finset.map (sharpnessPrefixEmb hm hk) (Finset.univ : Finset (Fin (m * (k - 1) - 1))) =
      Finset.univ.filter fun j : Fin (m * k) ↦ (j : ℕ) < m * (k - 1) - 1 := by
    ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hj ↦ ⟨⟨(j : ℕ), hj⟩, rfl⟩⟩
  have hcard1 : (Finset.univ.filter fun j : Fin (m * k) ↦ (j : ℕ) < m * (k - 1) - 1).card =
      m * (k - 1) - 1 := by rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have harith := (sharpness_arith hm hk).2.2.1; omega

/-- **Minimum distance of the asymptotic sharpness code $C'(q, m, k)$**: when $m > 2$, $k \ge 2$,
$x : \mathrm{Fin}(mk) \to E$ is injective, and $x_j \ne 0$ for all $j \ge m(k - 1) - 1$,
$d(C') = (m - 1)(k - 1)$. -/
theorem hammingMinDist_sharpnessCode {E : Type*} [Field E] [DecidableEq E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) {x : Fin (m * k) → E} (hx : Function.Injective x)
    (hx_nz : ∀ j : Fin (m * k), m * (k - 1) - 1 ≤ (j : ℕ) → x j ≠ 0) :
    (sharpnessCode m k x : Set (Fin (m * k) → E)).hammingMinDist = (m - 1) * (k - 1) := by
  have harith := sharpness_arith hm hk
  let x' : Fin (m * (k - 1) - 1) → E := x ∘ sharpnessPrefixEmb hm hk
  have hx' : Function.Injective x' := hx.comp (sharpnessPrefixEmb hm hk).injective
  have hk1_le : k - 1 ≤ Fintype.card (Fin (m * (k - 1) - 1)) := by rw [Fintype.card_fin]; omega
  have hrs_dist :
      (TauCeti.reedSolomonCode x' (k - 1) : Set (Fin (m * (k - 1) - 1) → E)).hammingMinDist =
      (m - 1) * (k - 1) := by
    rw [TauCeti.hammingMinDist_reedSolomonCode hx' (by omega) hk1_le, Fintype.card_fin,
      harith.2.2.2.1]
  have hrs_ne : (TauCeti.reedSolomonCode x' (k - 1)).toAddSubgroup ≠ ⊥ := by
    intro h
    have := TauCeti.grsCode_ne_bot hx' 1 (k := k - 1) (by omega) hk1_le
    rw [← TauCeti.reedSolomonCode_def] at this; exact this (Submodule.toAddSubgroup_injective h)
  apply le_antisymm
  · obtain ⟨w, hw, hw0, hwd⟩ := Set.exists_hammingNorm_eq_hammingMinDist
      (E := (TauCeti.reedSolomonCode x' (k - 1)).toAddSubgroup) hrs_ne
    rw [Submodule.mem_toAddSubgroup, TauCeti.reedSolomonCode_def,
      ← TauCeti.generatedBy_grsVandermonde, Matrix.mem_generatedBy_iff] at hw
    rcases hw with ⟨v, rfl⟩
    let u : Fin k → E := sharpnessPrefixRowExtend E k v
    let c : Fin (m * k) → E := u ᵥ* sharpnessGeneratorMatrix m k x
    have hc_mem : c ∈ sharpnessCode m k x := by
      rw [sharpnessCode_def, Matrix.mem_generatedBy_iff]; exact ⟨u, rfl⟩
    have hc_comp : c ∘ sharpnessPrefixEmb hm hk = v ᵥ* TauCeti.grsVandermonde x' 1 (k - 1) :=
      comp_sharpnessPrefixEmb_vecMul_extend hm hk x v
    have hc0 : c ≠ 0 := fun h ↦ hw0 (by simpa [h] using hc_comp.symm)
    have htail0 : ((Finset.univ.filter fun j : Fin (m * k) ↦ c j ≠ 0).filter
        fun j : Fin (m * k) ↦ ¬ (j : ℕ) < m * (k - 1) - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j hj hj_ge; refine (Finset.mem_filter.mp hj).2 ?_
      change ((sharpnessPrefixRowExtend E k v) ᵥ* sharpnessGeneratorMatrix m k x) j = 0
      rw [vecMul_sharpnessGeneratorMatrix_of_ge (by omega) x _ hj_ge,
        sharpnessPrefixRowExtend_last E (by omega) v, zero_mul]
    rw [Submodule.coe_toAddSubgroup] at hwd
    have hwt : hammingNorm c = (m - 1) * (k - 1) := by
      rw [hammingNorm_sharpness_split hm hk c, hc_comp, htail0, Finset.card_empty, add_zero,
        hwd, hrs_dist]
    exact hwt ▸ Set.hammingMinDist_le_hammingNorm (sharpnessCode m k x).zero_mem hc_mem hc0
  · have hC_ne : (sharpnessCode m k x).toAddSubgroup ≠ ⊥ :=
      fun h ↦ sharpnessCode_ne_bot hm hk hx (Submodule.toAddSubgroup_injective h)
    have hlb : (m - 1) * (k - 1) ≤
        ((sharpnessCode m k x).toAddSubgroup : Set (Fin (m * k) → E)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hC_ne]; intro c hc hc0
      rw [Submodule.mem_toAddSubgroup, sharpnessCode_def, Matrix.mem_generatedBy_iff] at hc
      rcases hc with ⟨u, rfl⟩
      have hu0 : u ≠ 0 := fun h ↦ hc0 (by simp [h])
      rw [hammingNorm_sharpness_split hm hk]
      let rLast : Fin k := ⟨k - 1, by omega⟩
      by_cases hulast : u rLast = 0
      · let v : Fin (k - 1) → E := fun r ↦ u ⟨r.1, by omega⟩
        have hu_eq : u = sharpnessPrefixRowExtend E k v := by
          ext r; by_cases hr : (r : ℕ) < k - 1
          · simp [sharpnessPrefixRowExtend, v, hr]
          · have hreq : r = rLast := Fin.ext (by change (r : ℕ) = k - 1; have := r.2; omega)
            subst hreq; simp [sharpnessPrefixRowExtend, hulast, hr]
        have hcomp_eq : (u ᵥ* sharpnessGeneratorMatrix m k x) ∘ sharpnessPrefixEmb hm hk =
            v ᵥ* TauCeti.grsVandermonde x' 1 (k - 1) :=
          hu_eq ▸ comp_sharpnessPrefixEmb_vecMul_extend hm hk x v
        have hw_mem : v ᵥ* TauCeti.grsVandermonde x' 1 (k - 1) ∈
            TauCeti.reedSolomonCode x' (k - 1) := by
          rw [TauCeti.reedSolomonCode_def, ← TauCeti.generatedBy_grsVandermonde,
            Matrix.mem_generatedBy_iff]; exact ⟨v, rfl⟩
        have hw_ne : v ᵥ* TauCeti.grsVandermonde x' 1 (k - 1) ≠ 0 := by
          intro h0; apply hc0; ext j; by_cases hj : (j : ℕ) < m * (k - 1) - 1
          · exact congrFun (hcomp_eq.trans h0) ⟨(j : ℕ), hj⟩
          · rw [vecMul_sharpnessGeneratorMatrix_of_ge (by omega) x u hj, hulast, zero_mul,
              Pi.zero_apply]
        have h1 : (m - 1) * (k - 1) ≤
            hammingNorm ((u ᵥ* sharpnessGeneratorMatrix m k x) ∘ sharpnessPrefixEmb hm hk) := by
          rw [hcomp_eq, ← hrs_dist]
          exact Set.hammingMinDist_le_hammingNorm
            (TauCeti.reedSolomonCode x' (k - 1)).zero_mem hw_mem hw_ne
        omega
      · have hcomp_eq := comp_sharpnessPrefixEmb_vecMul hm hk x u
        have hf0 : (Polynomial.degreeLTEquiv E k).symm u ≠ 0 :=
          (LinearEquiv.map_ne_zero_iff _).mpr hu0
        have hk_le : k ≤ Fintype.card (Fin (m * (k - 1) - 1)) :=
          (Fintype.card_fin _).symm ▸ harith.1
        have h1 : (m * (k - 1) - 1) - k + 1 ≤
            hammingNorm ((u ᵥ* sharpnessGeneratorMatrix m k x) ∘ sharpnessPrefixEmb hm hk) := by
          rw [hcomp_eq]
          simpa only [Fintype.card_fin] using
            TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap hx' 1 (by omega) hk_le hf0
        have htail_eq :
            ((Finset.univ.filter fun j : Fin (m * k) ↦
                (u ᵥ* sharpnessGeneratorMatrix m k x) j ≠ 0).filter
              fun j : Fin (m * k) ↦ ¬ (j : ℕ) < m * (k - 1) - 1) =
            Finset.univ.filter fun j : Fin (m * k) ↦ ¬ (j : ℕ) < m * (k - 1) - 1 := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hj_ge; rw [vecMul_sharpnessGeneratorMatrix_of_ge (by omega) x u hj_ge]
          exact mul_ne_zero hulast (pow_ne_zero _ (hx_nz j (not_lt.mp hj_ge)))
        rw [htail_eq, card_filter_not_lt_sharpness hm hk]; omega
    simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- **Singleton defect of the asymptotic sharpness code $C'(q, m, k)$**: under $m > 2$, $k \ge 2$,
injective $x : \mathrm{Fin}(mk) \to E$, and $x_j \ne 0$ for $j \ge m(k - 1) - 1$, the Singleton
defect $h = n + 1 - \dim_E(C') - d(C')$ equals $m$. -/
theorem singletonDefect_sharpnessCode {E : Type*} [Field E] [DecidableEq E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) {x : Fin (m * k) → E} (hx : Function.Injective x)
    (hx_nz : ∀ j : Fin (m * k), m * (k - 1) - 1 ≤ (j : ℕ) → x j ≠ 0) :
    Fintype.card (Fin (m * k)) + 1 - Module.finrank E (sharpnessCode m k x) -
        (sharpnessCode m k x : Set (Fin (m * k) → E)).hammingMinDist = m := by
  rw [Fintype.card_fin, finrank_sharpnessCode hm hk hx,
    hammingMinDist_sharpnessCode hm hk hx hx_nz, (sharpness_arith hm hk).2.2.2.2.2]

/-- Existence of an evaluation vector $x : \mathrm{Fin}(mk) \to E$ with distinct entries such that
$x_j \ne 0$ for all $j \ge m(k - 1) - 1$, whenever $m > 2$, $k \ge 2$, and $mk \le |E|$. -/
theorem exists_injective_and_ne_zero_of_ge {E : Type*} [Zero E] [Fintype E] {m k : ℕ}
    (hm : 2 < m) (hk : 2 ≤ k) (hcard : m * k ≤ Fintype.card E) :
    ∃ x : Fin (m * k) → E, Function.Injective x ∧
      ∀ j : Fin (m * k), m * (k - 1) - 1 ≤ (j : ℕ) → x j ≠ 0 := by
  classical
  have harith := sharpness_arith hm hk
  let eE : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let x₀ : Fin (m * k) → E := fun j ↦ eE (Fin.castLE hcard j)
  have hx₀ : Function.Injective x₀ := eE.injective.comp (Fin.castLE_injective hcard)
  by_cases h0 : ∃ j₀ : Fin (m * k), x₀ j₀ = 0
  · rcases h0 with ⟨j₀, hj₀⟩
    let z₀ : Fin (m * k) := ⟨0, by omega⟩
    let x : Fin (m * k) → E := x₀ ∘ Equiv.swap j₀ z₀
    have hx : Function.Injective x := hx₀.comp (Equiv.injective _)
    refine ⟨x, hx, fun j hj hxj ↦ ?_⟩
    have hj_eq : j = z₀ := hx (hxj.trans (by simp [x, hj₀] : x z₀ = 0).symm)
    have : (j : ℕ) = 0 := congrArg Fin.val hj_eq; omega
  · push Not at h0; exact ⟨x₀, hx₀, fun j _ ↦ h0 j⟩

/-- **Asymptotic sharpness of the Singleton-defect threshold**: for any finite field extension
$E / F$ of degree $m = [E : F] > 2$ and any integer $k$ with $2 \le k$ and $mk \le |E|$, there
exists an $E$-linear code $C' \le (\mathrm{Fin}(mk) \to E)$ of length $n = mk$, dimension $k$,
minimum distance $(m - 1)(k - 1)$, and Singleton defect $h = m$ such that $P_{C'} = 0$. -/
theorem exists_code_singletonDefect_eq_and_maxTraceDimProb_eq_zero
    (F E : Type*) [Field F] [Field E] [DecidableEq E] [Fintype E] [Algebra F E]
    {m k : ℕ} (hm_eq : Module.finrank F E = m) (hm : 2 < m) (hk : 2 ≤ k)
    (hcard : m * k ≤ Fintype.card E) :
    ∃ C' : LinearCode E (Fin (m * k)),
      Module.finrank E C' = k ∧
        (C' : Set (Fin (m * k) → E)).hammingMinDist = (m - 1) * (k - 1) ∧
        Fintype.card (Fin (m * k)) + 1 - Module.finrank E C' -
          (C' : Set (Fin (m * k) → E)).hammingMinDist = m ∧
        maxTraceDimProb F C' = 0 := by
  obtain ⟨x, hx, hx_nz⟩ := exists_injective_and_ne_zero_of_ge hm hk hcard
  exact ⟨sharpnessCode m k x, finrank_sharpnessCode hm hk hx,
    hammingMinDist_sharpnessCode hm hk hx hx_nz, singletonDefect_sharpnessCode hm hk hx hx_nz,
    maxTraceDimProb_sharpnessCode F hm_eq hm hk hx⟩
end AsymptoticSharpness
end Papers.arxiv_2309_00687

end
