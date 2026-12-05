module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10099.BayesianHistogram
public import Papers.arxiv_2307_10099.ConcentrationBounds
public import Papers.arxiv_2307_10099.DyadicPartitions
public import Papers.arxiv_2307_10099.UnitCube
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Independence.Basic

/-! # Frequentist Wasserstein Convergence Rate (Theorem 1)

This module formalizes Theorem 1 (`\label{frequentistDwasser}`) of `arXiv:2307.10099v1` under
standard Lean axioms: the three-regime minimax frequentist Wasserstein convergence rate of the
posterior mean histogram $\bar{P}_n$ over $\mathcal{P}_d$.

## Main declarations

- `frequentistRate`: the three-regime minimax frequentist Wasserstein rate
  $n^{-1/(2v)}$ ($d < 2v$), $n^{-1/(2v)} (\log n)^{1/v}$ ($d = 2v$), and $n^{-1/d}$ ($d > 2v$).
- `dyadicCell_abs_diff_le`, `sum_dyadicCell_shrinkage_term`, `sum_dyadicCell_prior_term`,
  `integral_sum_dyadicCell_empirical_diff_le`, `expected_wassersteinDist_rpow_le_dyadic`,
  `expected_wassersteinDist_rpow_le_fourthMultiRes`: the multiresolution risk decomposition
  matching Appendix B Equations (B.4)–(B.9).
- `integrable_wasserstein_of_measurable`, `sum_Icc_two_rpow_pos_le`,
  `expected_wassersteinDist_uniform_of_cell_eq`: reusable integrability, geometric-sum, and
  uniform cell-mass risk bounds shared with `MemoryEfficiency`.
- `frequentistDwasser_rpow`, `frequentistDwasser_uniform`, `frequentistDwasser_uniform_pi`,
  `frequentistDwasser`, `frequentistDwasser_pi`: Theorem 1 in $W_v^v$ form, $P_0$-uniform form,
  and fixed-$P_0$ asymptotic form.

## Source correspondence

- Theorem 1 (`4ddim_bayes_hist.tex:91-117`, `appendix.tex:74-162`, `\label{frequentistDwasser}`):
  `frequentistRate`, `frequentistDwasser_rpow`, `frequentistDwasser_uniform`,
  `frequentistDwasser_uniform_pi`, `frequentistDwasser`, `frequentistDwasser_pi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Frequentist Wasserstein convergence rate -/

/-- Three-regime frequentist Wasserstein convergence rate: $n^{-1/(2v)}$ when $d < 2v$,
$n^{-1/(2v)} (\log n)^{1/v}$ when $d = 2v$, and $n^{-1/d}$ when $d > 2v$. -/
def frequentistRate (d : ℕ) (v : ℝ) (n : ℕ) : ℝ :=
  if (d : ℝ) < 2 * v then
    (n : ℝ) ^ (-(1 / (2 * v)))
  else if (d : ℝ) = 2 * v then
    (n : ℝ) ^ (-(1 / (2 * v))) * (Real.log (n : ℝ)) ^ (1 / v)
  else
    (n : ℝ) ^ (-(1 / (d : ℝ)))

/-- Unapplied definition of `frequentistRate`. -/
theorem frequentistRate_def (d : ℕ) (v : ℝ) :
    frequentistRate d v = fun n : ℕ ↦
      if (d : ℝ) < 2 * v then
        (n : ℝ) ^ (-(1 / (2 * v)))
      else if (d : ℝ) = 2 * v then
        (n : ℝ) ^ (-(1 / (2 * v))) * (Real.log (n : ℝ)) ^ (1 / v)
      else
        (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  rfl

/-- Pointwise evaluation of `frequentistRate`. -/
@[simp]
theorem frequentistRate_apply (d : ℕ) (v : ℝ) (n : ℕ) :
    frequentistRate d v n =
      if (d : ℝ) < 2 * v then
        (n : ℝ) ^ (-(1 / (2 * v)))
      else if (d : ℝ) = 2 * v then
        (n : ℝ) ^ (-(1 / (2 * v))) * (Real.log (n : ℝ)) ^ (1 / v)
      else
        (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  rfl

/-- Nonnegativity of `frequentistRate d v n` for every sample size $n \ge 1$. -/
theorem frequentistRate_nonneg (d : ℕ) (v : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ frequentistRate d v n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [frequentistRate_apply]
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg hlog _)
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Exact $v$-th power of `frequentistRate d v n` for $v \ge 1$ and $n \ge 1$. -/
theorem frequentistRate_rpow_v (d : ℕ) {v : ℝ} (hv : 1 ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    (frequentistRate d v n) ^ v =
      if (d : ℝ) < 2 * v then
        (n : ℝ) ^ (-(1 / 2 : ℝ))
      else if (d : ℝ) = 2 * v then
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)
      else
        (n : ℝ) ^ (-(v / (d : ℝ))) := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [frequentistRate_apply]
  split_ifs with hlt heq
  · rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp [hv_pos.ne']
  · rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg hlog _),
      ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul hlog]
    have h1 : -(1 / (2 * v)) * v = -(1 / 2 : ℝ) := by field_simp [hv_pos.ne']
    have h2 : (1 / v) * v = 1 := by field_simp [hv_pos.ne']
    rw [h1, h2, Real.rpow_one]
  · rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring

/-! ### 2. Dyadic cell decomposition and multiresolution risk bounds -/

/-- Summing fine level-$K$ bin counts over `dyadicSubIndices` recovers the coarse level-$k$ bin
count for every $k \le K$. -/
theorem sum_binCount_dyadicSubIndices (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K)
    {n : ℕ} (Y : Fin n → UnitCube d p) (i : GridIdx d (2 ^ k)) :
    ∑ j ∈ dyadicSubIndices d k K hk i, binCount d p Nat.one_le_two_pow Y j =
      binCount d p Nat.one_le_two_pow Y i := by
  have hmem : ∀ t : Fin n,
      binIndex d p (2 ^ k) Nat.one_le_two_pow (Y t) = i ↔
        ∃ j ∈ dyadicSubIndices d k K hk i, binIndex d p (2 ^ K) Nat.one_le_two_pow (Y t) = j := by
    intro t
    rw [← mem_gridCell_iff_binIndex_eq d p Nat.one_le_two_pow, ← dyadicCell_eq_gridCell,
      dyadicCell_eq_biUnion_dyadicSubIndices d p hk i, Set.mem_iUnion₂]
    refine exists_congr fun j ↦ by
      rw [exists_prop, dyadicCell_eq_gridCell, mem_gridCell_iff_binIndex_eq d p Nat.one_le_two_pow]
  have hfilt :
      Finset.univ.filter (fun t : Fin n ↦ binIndex d p (2 ^ k) Nat.one_le_two_pow (Y t) = i) =
        (dyadicSubIndices d k K hk i).biUnion fun j ↦
          Finset.univ.filter fun t : Fin n ↦
            binIndex d p (2 ^ K) Nat.one_le_two_pow (Y t) = j := by
    ext t
    simp [hmem t]
  have hdisj : Set.PairwiseDisjoint (dyadicSubIndices d k K hk i : Set (GridIdx d (2 ^ K)))
      (fun j ↦ Finset.univ.filter fun t : Fin n ↦
        binIndex d p (2 ^ K) Nat.one_le_two_pow (Y t) = j) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  rw [binCount_eq_filter_binIndex, hfilt, Finset.card_biUnion hdisj]
  simp_rw [binCount_eq_filter_binIndex]

/-- Pointwise dyadic cell deviation split into prior-shrinkage, empirical-minus-true, and
prior-mass terms for any probability measure matching posterior-mean cell masses at level $K$. -/
theorem dyadicCell_abs_diff_le (d : ℕ) (p : ℝ≥0∞) {k K : ℕ} (hk : k ≤ K)
    {α : GridIdx d (2 ^ K) → ℝ} (hα : ∀ j, 0 ≤ α j)
    {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → UnitCube d p)
    (P₀ est : ProbSpace d p)
    (hcell : ∀ j : GridIdx d (2 ^ K),
      ((est : Measure (UnitCube d p)) (dyadicCell d p K j)).toReal =
        (α j + (binCount d p Nat.one_le_two_pow Y j : ℝ)) /
          ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j'))
    (i : GridIdx d (2 ^ k)) :
    |((est : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal -
        ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| ≤
      |(n : ℝ) / ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j') - 1| *
          ((binCount d p Nat.one_le_two_pow Y i : ℝ) / (n : ℝ)) +
        |(binCount d p Nat.one_le_two_pow Y i : ℝ) / (n : ℝ) -
            ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| +
        (∑ j ∈ dyadicSubIndices d k K hk i, α j) /
          ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j') := by
  let A : ℝ := ∑ j' : GridIdx d (2 ^ K), α j'
  let Ai : ℝ := ∑ j ∈ dyadicSubIndices d k K hk i, α j
  let ci : ℝ := (binCount d p Nat.one_le_two_pow Y i : ℝ)
  let pi : ℝ := ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ hα j
  have hAi_nn : 0 ≤ Ai := Finset.sum_nonneg fun j _ ↦ hα j
  have hden_pos : 0 < (n : ℝ) + A := by linarith
  have hest : ((est : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal =
      (Ai + ci) / ((n : ℝ) + A) := by
    rw [measure_dyadicCell_eq_sum_dyadicSubIndices d p hk (est : Measure (UnitCube d p)) i,
      ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)]
    simp_rw [hcell, ← Finset.sum_div, Finset.sum_add_distrib, ← Nat.cast_sum,
      sum_binCount_dyadicSubIndices d p hk Y i]
    rfl
  rw [hest]
  have hsplit : (Ai + ci) / ((n : ℝ) + A) - pi =
      (((n : ℝ) / ((n : ℝ) + A) - 1) * (ci / (n : ℝ)) + (ci / (n : ℝ) - pi)) +
        Ai / ((n : ℝ) + A) := by
    field_simp [hn_pos.ne', hden_pos.ne']
    ring
  rw [hsplit]
  have htri1 := abs_add_le
    (((n : ℝ) / ((n : ℝ) + A) - 1) * (ci / (n : ℝ)) + (ci / (n : ℝ) - pi))
    (Ai / ((n : ℝ) + A))
  have htri2 := abs_add_le
    (((n : ℝ) / ((n : ℝ) + A) - 1) * (ci / (n : ℝ))) (ci / (n : ℝ) - pi)
  have hAi_abs : |Ai / ((n : ℝ) + A)| = Ai / ((n : ℝ) + A) :=
    abs_of_nonneg (div_nonneg hAi_nn hden_pos.le)
  have hci_abs : |((n : ℝ) / ((n : ℝ) + A) - 1) * (ci / (n : ℝ))| =
      |(n : ℝ) / ((n : ℝ) + A) - 1| * (ci / (n : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
  linarith

/-- Sum of the prior-shrinkage term across all level-$k$ dyadic cells equals
$\bar{\alpha} / (n + \bar{\alpha})$. -/
theorem sum_dyadicCell_shrinkage_term (d : ℕ) (p : ℝ≥0∞) (k K : ℕ)
    {α : GridIdx d (2 ^ K) → ℝ} (hα : ∀ j, 0 ≤ α j)
    {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → UnitCube d p) :
    ∑ i : GridIdx d (2 ^ k),
      |(n : ℝ) / ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j') - 1| *
        ((binCount d p Nat.one_le_two_pow Y i : ℝ) / (n : ℝ)) =
      (∑ j' : GridIdx d (2 ^ K), α j') / ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j') := by
  let A : ℝ := ∑ j' : GridIdx d (2 ^ K), α j'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ hα j
  have hden_pos : 0 < (n : ℝ) + A := by linarith
  have habs : |(n : ℝ) / ((n : ℝ) + A) - 1| = A / ((n : ℝ) + A) := by
    have heq : (n : ℝ) / ((n : ℝ) + A) - 1 = -(A / ((n : ℝ) + A)) := by
      field_simp [hden_pos.ne']
      ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hA_nn hden_pos.le)]
  rw [← Finset.mul_sum, habs, ← Finset.sum_div, ← Nat.cast_sum,
    sum_binCount d p Nat.one_le_two_pow Y, div_self hn_pos.ne', mul_one]

/-- Sum of the prior-mass term across all level-$k$ dyadic cells equals
$\bar{\alpha} / (n + \bar{\alpha})$. -/
theorem sum_dyadicCell_prior_term (d k K : ℕ) (hk : k ≤ K)
    (α : GridIdx d (2 ^ K) → ℝ) (n : ℕ) :
    ∑ i : GridIdx d (2 ^ k),
      (∑ j ∈ dyadicSubIndices d k K hk i, α j) /
        ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j') =
      (∑ j' : GridIdx d (2 ^ K), α j') / ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j') := by
  rw [← Finset.sum_div, sum_over_dyadicSubIndices hk α]

/-- Expected $L^1$ empirical deviation across level-$k$ dyadic cells is bounded by
$\sqrt{2^{kd} / n}$ via multinomial concentration. -/
theorem integral_sum_dyadicCell_empirical_diff_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d : ℕ) (p : ℝ≥0∞) (k : ℕ) (P₀ : ProbSpace d p)
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → UnitCube d p}
    (hind : iIndepFun Y μ)
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) :
    (∫ ω, ∑ i : GridIdx d (2 ^ k),
        |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
          ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| ∂μ) ≤
      Real.sqrt (((2 ^ k) ^ d : ℝ) / (n : ℝ)) := by
  let _ : Nonempty (GridIdx d (2 ^ k)) := ⟨fun _ ↦ ⟨0, Nat.one_le_two_pow⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlaw := hasLaw_binCount_multinomial d p (b := 2 ^ k) Nat.one_le_two_pow P₀ hind hY
  have hmult := HasLaw.multinomial_l1_expectation_le_sqrt_card hlaw hn
  have hcard : (Fintype.card (GridIdx d (2 ^ k)) : ℝ) = ((2 ^ k) ^ d : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_cast
  have hcongr :
      (fun ω : Ω ↦ ∑ i : GridIdx d (2 ^ k),
        |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
          ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal|) =
      fun ω : Ω ↦
        (∑ i : GridIdx d (2 ^ k),
          |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) -
            (n : ℝ) * ((cellProbSimplex d p Nat.one_le_two_pow P₀).weights i : ℝ)|) /
          (n : ℝ) := by
    ext ω
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cellProbSimplex_weights_coe, ← dyadicCell_eq_gridCell]
    have hrew : (binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
        ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal =
      ((binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) -
        (n : ℝ) * ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hrew, abs_div, abs_of_pos hn_pos]
  rw [hcongr, ← hcard]
  exact hmult

/-- Integrability of $W_v(P_0, \mathrm{est}(Y))$ and $W_v(P_0, \mathrm{est}(Y))^v$ for any
measurable histogram estimator. -/
theorem integrable_wasserstein_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {v : ℝ} (hv : 1 ≤ v)
    (P₀ : ProbSpace d p) {n : ℕ} {Y : Fin n → Ω → UnitCube d p}
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ)
    (est : (Fin n → UnitCube d p) → ProbSpace d p) (hest : Measurable est) :
    Integrable (fun ω ↦ wassersteinDist d p v P₀ (est (fun t ↦ Y t ω))) μ ∧
    Integrable (fun ω ↦ wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v) μ := by
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) μ :=
    AEMeasurable.of_eval fun t ↦ (hY t).aemeasurable
  have hw_meas : Measurable (fun y : Fin n → UnitCube d p ↦ wassersteinDist d p v P₀ (est y)) :=
    (measurable_wassersteinDist d p v).comp (measurable_const.prodMk hest)
  have h1_aem : AEStronglyMeasurable
      (fun ω ↦ wassersteinDist d p v P₀ (est (fun t ↦ Y t ω))) μ :=
    (hw_meas.comp_aemeasurable hY_meas).aestronglyMeasurable
  have h2_aem : AEStronglyMeasurable
      (fun ω ↦ wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v) μ :=
    ((hw_meas.pow_const v).comp_aemeasurable hY_meas).aestronglyMeasurable
  have h1 : Integrable (fun ω ↦ wassersteinDist d p v P₀ (est (fun t ↦ Y t ω))) μ := by
    refine Integrable.of_bound h1_aem ((d : ℝ) ^ (1 / p.toReal))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (wassersteinDist_nonneg d p v P₀ _)]
    exact wassersteinDist_le_diam d p hp hv P₀ _
  have h2 : Integrable (fun ω ↦ wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v) μ := by
    refine Integrable.of_bound h2_aem (((d : ℝ) ^ (1 / p.toReal)) ^ v)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (wassersteinDist_nonneg d p v P₀ _) _)]
    exact Real.rpow_le_rpow (wassersteinDist_nonneg d p v P₀ _)
      (wassersteinDist_le_diam d p hp hv P₀ _) (zero_le_one.trans hv)
  exact ⟨h1, h2⟩

private lemma integrable_empirical_l1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) (k : ℕ) (P₀ : ProbSpace d p)
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → UnitCube d p}
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) :
    Integrable (fun ω ↦ ∑ i : GridIdx d (2 ^ k),
      |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
        ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal|) μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) μ :=
    AEMeasurable.of_eval fun t ↦ (hY t).aemeasurable
  have hf_meas : Measurable (fun y : Fin n → UnitCube d p ↦ ∑ i : GridIdx d (2 ^ k),
      |(binCount d p Nat.one_le_two_pow y i : ℝ) / (n : ℝ) -
        ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal|) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact continuous_abs.measurable.comp
      ((((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_binCount_apply d p Nat.one_le_two_pow n i)).div_const _).sub
        measurable_const)
  refine Integrable.of_bound (hf_meas.comp_aemeasurable hY_meas).aestronglyMeasurable
    (2 * (Fintype.card (GridIdx d (2 ^ k)) : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  calc
    ∑ i : GridIdx d (2 ^ k),
        |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
          ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal|
      ≤ ∑ _i : GridIdx d (2 ^ k), (2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcnt_le : (binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          have hle : binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i ≤ n := by
            rw [binCount_eq_filter_binIndex]
            exact (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (by simp)
          exact_mod_cast hle
        have hpi_le : ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal ≤ 1 := by
          have hle : (P₀ : Measure (UnitCube d p)) (dyadicCell d p k i) ≤ 1 :=
            (measure_mono (Set.subset_univ (dyadicCell d p k i))).trans_eq measure_univ
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hle
        have hcnt_nn : 0 ≤ (binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hn_pos.le
        have hpi_nn : 0 ≤ ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal :=
          ENNReal.toReal_nonneg
        rw [abs_le]
        constructor <;> linarith
    _ = 2 * (Fintype.card (GridIdx d (2 ^ k)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Non-asymptotic multiresolution expectation bound on $\mathbb{E}[W_v^v(P_0, \text{est})]$ for
any measurable estimator matching posterior-mean cell masses at dyadic level $K$. -/
theorem expected_wassersteinDist_rpow_le_dyadic
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {v : ℝ} (hv : 1 ≤ v)
    (K : ℕ) {α : GridIdx d (2 ^ K) → ℝ} (hα : ∀ j, 0 ≤ α j)
    {n : ℕ} (hn : 1 ≤ n) (P₀ : ProbSpace d p) {Y : Fin n → Ω → UnitCube d p}
    (hind : iIndepFun Y μ)
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ)
    (est : (Fin n → UnitCube d p) → ProbSpace d p) (hest : Measurable est)
    (hcell : ∀ (y : Fin n → UnitCube d p) (j : GridIdx d (2 ^ K)),
      ((est y : Measure (UnitCube d p)) (dyadicCell d p K j)).toReal =
        (α j + (binCount d p Nat.one_le_two_pow y j : ℝ)) /
          ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j')) :
    (∫ ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v ∂μ) ≤
      (d : ℝ) ^ (v / p.toReal) *
        ((1 / 2 : ℝ) ^ ((K : ℝ) * v) +
          2 * ((∑ j' : GridIdx d (2 ^ K), α j') /
                ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α j')) *
            (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v)) +
          ∑ k ∈ Finset.Icc 1 K,
            (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) * Real.sqrt (((2 ^ k) ^ d : ℝ) / (n : ℝ))) := by
  let A : ℝ := ∑ j' : GridIdx d (2 ^ K), α j'
  let q : ℝ := A / ((n : ℝ) + A)
  let G : Ω → ℝ := fun ω ↦
    (d : ℝ) ^ (v / p.toReal) *
      ((1 / 2 : ℝ) ^ ((K : ℝ) * v) +
        ∑ k ∈ Finset.Icc 1 K,
          (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) *
            (2 * q +
              ∑ i : GridIdx d (2 ^ k),
                |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
                  ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal|))
  have hpt : ∀ ω : Ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v ≤ G ω := by
    intro ω
    refine (wassersteinDist_rpow_le_dyadic d p hp hv K P₀ (est (fun t ↦ Y t ω))).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    calc
      ∑ i : GridIdx d (2 ^ k),
          |((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal -
            ((est (fun t ↦ Y t ω) : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal|
        = ∑ i : GridIdx d (2 ^ k),
            |((est (fun t ↦ Y t ω) : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal -
              ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
      _ ≤ ∑ i : GridIdx d (2 ^ k),
            (|(n : ℝ) / ((n : ℝ) + A) - 1| *
                ((binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ)) +
              |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
                ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| +
              (∑ j ∈ dyadicSubIndices d k K hkK i, α j) / ((n : ℝ) + A)) :=
          Finset.sum_le_sum fun i _ ↦
            dyadicCell_abs_diff_le d p hkK hα hn (fun t ↦ Y t ω) P₀ (est (fun t ↦ Y t ω))
              (hcell (fun t ↦ Y t ω)) i
      _ = 2 * q + ∑ i : GridIdx d (2 ^ k),
            |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
              ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_dyadicCell_shrinkage_term d p k K hα hn (fun t ↦ Y t ω),
            sum_dyadicCell_prior_term d k K hkK α n]
          ring
  have hG_int : Integrable G μ := by
    refine Integrable.const_mul ?_ _
    refine (integrable_const _).add ?_
    refine integrable_finsetSum _ fun k _ ↦ ?_
    exact ((integrable_const _).add (integrable_empirical_l1 d p k P₀ hn hY)).const_mul _
  have hW_int : Integrable (fun ω ↦ wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v) μ :=
    (integrable_wasserstein_of_measurable d p hp hv P₀ hY est hest).2
  have hmono := integral_mono hW_int hG_int hpt
  have hG_eq : ∫ ω, G ω ∂μ =
      (d : ℝ) ^ (v / p.toReal) *
        ((1 / 2 : ℝ) ^ ((K : ℝ) * v) +
          ∑ k ∈ Finset.Icc 1 K,
            (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) *
              (2 * q +
                ∫ ω, ∑ i : GridIdx d (2 ^ k),
                  |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
                    ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| ∂μ)) := by
    simp only [G]
    rw [integral_const_mul, integral_add (integrable_const _)]
    · rw [integral_const, probReal_univ, one_smul, integral_finsetSum]
      · congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_add (integrable_const _)
          (integrable_empirical_l1 d p k P₀ hn hY), integral_const, probReal_univ, one_smul]
      · intro k _
        exact ((integrable_const _).add (integrable_empirical_l1 d p k P₀ hn hY)).const_mul _
    · exact integrable_finsetSum _ fun k _ ↦
        ((integrable_const _).add (integrable_empirical_l1 d p k P₀ hn hY)).const_mul _
  refine hmono.trans ?_
  rw [hG_eq]
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 K,
        (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) *
          (2 * q +
            ∫ ω, ∑ i : GridIdx d (2 ^ k),
              |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
                ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| ∂μ)) ≤
      2 * q * (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v)) +
        ∑ k ∈ Finset.Icc 1 K,
          (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) * Real.sqrt (((2 ^ k) ^ d : ℝ) / (n : ℝ)) := by
    calc
      _ = ∑ k ∈ Finset.Icc 1 K,
            ((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) * (2 * q) +
              (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) *
                ∫ ω, ∑ i : GridIdx d (2 ^ k),
                  |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
                    ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| ∂μ) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 2 * q * (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v)) +
            ∑ k ∈ Finset.Icc 1 K,
              (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) *
                ∫ ω, ∑ i : GridIdx d (2 ^ k),
                  |(binCount d p Nat.one_le_two_pow (fun t ↦ Y t ω) i : ℝ) / (n : ℝ) -
                    ((P₀ : Measure (UnitCube d p)) (dyadicCell d p k i)).toReal| ∂μ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (2 * q)]
      _ ≤ _ := by
          refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
          exact mul_le_mul_of_nonneg_left
            (integral_sum_dyadicCell_empirical_diff_le d p k P₀ hn hind hY)
            (Real.rpow_nonneg (by positivity) _)
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hsum_split _)
    (Real.rpow_nonneg (Nat.cast_nonneg d) _)

private lemma sum_Icc_geom_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, r ^ (k - 1) ≤ (1 - r)⁻¹ := by
  have h1 : ∑ k ∈ Finset.Icc 1 K, r ^ (k - 1) = ∑ m ∈ Finset.range K, r ^ m := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [h1, geom_sum_eq hr1.ne]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
    field_simp [hden.ne', (sub_ne_zero.mpr hr1.ne)]
    ring
  rw [hrew, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 K]) hden.le

private lemma sum_Icc_half_rpow_le_two {v : ℝ} (hv : 1 ≤ v) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) ≤ 2 := by
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) = ((1 / 2 : ℝ) ^ v) ^ (k - 1) := by
    intro k _
    rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [Finset.sum_congr rfl hterm]
  have hr_le : (1 / 2 : ℝ) ^ v ≤ (1 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hv
  have hbound := sum_Icc_geom_le_inv (r := (1 / 2 : ℝ) ^ v)
    (Real.rpow_nonneg (by positivity) v) (by linarith) K
  refine hbound.trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

private lemma dyadic_summand_eq (d : ℕ) (v : ℝ) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) * Real.sqrt (((2 ^ k) ^ d : ℝ) / (n : ℝ)) =
      (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have h1 : (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) = (2 : ℝ) ^ v * (2 : ℝ) ^ (-((k : ℝ) * v)) := by
    rw [hsub, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have hexp : -(((k : ℝ) - 1) * v) = v + -((k : ℝ) * v) := by ring
    rw [hexp, Real.rpow_add (by norm_num)]
  have h2 : Real.sqrt (((2 ^ k) ^ d : ℝ) / (n : ℝ)) =
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← pow_mul, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num)]
    congr 2
    push_cast
    ring
  rw [h1, h2]
  calc
    (2 : ℝ) ^ v * (2 : ℝ) ^ (-((k : ℝ) * v)) *
        ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      = (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2)) * (2 : ℝ) ^ (-((k : ℝ) * v))) := by ring
    _ = (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 2
        ring

/-- Non-asymptotic multiresolution expectation bound on $\mathbb{E}[W_v^v(P_0, \text{est})]$ in
terms of $k_n^{-v}$, $\bar{\alpha}/(n + \bar{\alpha})$, and the dyadic geometric sum. -/
theorem expected_wassersteinDist_rpow_le_fourthMultiRes
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    {n : ℕ} (hn : 1 ≤ n)
    {α : GridIdx d (bnSeq (knSeq d v) n) → ℝ} (hα : ∀ j, 0 ≤ α j)
    (P₀ : ProbSpace d p) {Y : Fin n → Ω → UnitCube d p}
    (hind : iIndepFun Y μ)
    (hY : ∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ)
    (est : (Fin n → UnitCube d p) → ProbSpace d p) (hest : Measurable est)
    (hcell : ∀ (y : Fin n → UnitCube d p) (j : GridIdx d (bnSeq (knSeq d v) n)),
      ((est y : Measure (UnitCube d p)) (gridCell d p (bnSeq (knSeq d v) n) j)).toReal =
        (α j + (binCount d p (one_le_bnSeq (knSeq d v) n) y j : ℝ)) /
          ((n : ℝ) + ∑ j' : GridIdx d (bnSeq (knSeq d v) n), α j')) :
    (∫ ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v ∂μ) ≤
      (d : ℝ) ^ (v / p.toReal) *
        ((knSeq d v n) ^ (-v) +
          4 * ((∑ j' : GridIdx d (bnSeq (knSeq d v) n), α j') /
                ((n : ℝ) + ∑ j' : GridIdx d (bnSeq (knSeq d v) n), α j')) +
          (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
              (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v))) := by
  let K := KnSeq (knSeq d v) n
  have haux : ∀ (b : ℕ) (hb : b = 2 ^ K) (hb1 : 1 ≤ b) (α' : GridIdx d b → ℝ),
      (∀ j, 0 ≤ α' j) →
      (∀ (y : Fin n → UnitCube d p) (j : GridIdx d b),
        ((est y : Measure (UnitCube d p)) (gridCell d p b j)).toReal =
          (α' j + (binCount d p hb1 y j : ℝ)) / ((n : ℝ) + ∑ j' : GridIdx d b, α' j')) →
      (∫ ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v ∂μ) ≤
        (d : ℝ) ^ (v / p.toReal) *
          ((knSeq d v n) ^ (-v) +
            4 * ((∑ j' : GridIdx d b, α' j') / ((n : ℝ) + ∑ j' : GridIdx d b, α' j')) +
            (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v))) := by
    intro b hb hb1 α' hα' hcell'
    subst hb
    have hbase := expected_wassersteinDist_rpow_le_dyadic d p hp hv K hα' hn P₀ hind hY
      est hest (fun y j ↦ by rw [dyadicCell_eq_gridCell]; exact hcell' y j)
    refine hbase.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    have h1 : (1 / 2 : ℝ) ^ ((K : ℝ) * v) ≤ (knSeq d v n) ^ (-v) :=
      inv_two_pow_KnSeq_le hd hv hn
    have hA_nn : 0 ≤ ∑ j' : GridIdx d (2 ^ K), α' j' := Finset.sum_nonneg fun j _ ↦ hα' j
    have hq_nn : 0 ≤ (∑ j' : GridIdx d (2 ^ K), α' j') /
        ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α' j') :=
      div_nonneg hA_nn (by linarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn])
    have h2 : 2 * ((∑ j' : GridIdx d (2 ^ K), α' j') /
          ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α' j')) *
        (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v)) ≤
        4 * ((∑ j' : GridIdx d (2 ^ K), α' j') /
          ((n : ℝ) + ∑ j' : GridIdx d (2 ^ K), α' j')) := by
      have hs := sum_Icc_half_rpow_le_two hv K
      nlinarith
    have h3 : (∑ k ∈ Finset.Icc 1 K,
        (1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * v) * Real.sqrt (((2 ^ k) ^ d : ℝ) / (n : ℝ))) =
      (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ dyadic_summand_eq d v hn (Finset.mem_Icc.mp hk).1
    linarith
  exact haux (bnSeq (knSeq d v) n) (bnSeq_apply (knSeq d v) n) (one_le_bnSeq (knSeq d v) n)
    α hα hcell

/-- Upper bound on the finite geometric sum $\sum_{k=1}^K 2^{k q}$ for $q > 0$. -/
theorem sum_Icc_two_rpow_pos_le {q : ℝ} (hq : 0 < q) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ ((k : ℝ) * q) ≤
      ((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * ((2 : ℝ) ^ K) ^ q := by
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
  have hden : 0 < (2 : ℝ) ^ q - 1 := sub_pos.mpr hr_gt
  have hterm : ∀ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ ((k : ℝ) * q) = ((2 : ℝ) ^ q) ^ k := by
    intro k _
    rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [Finset.sum_congr rfl hterm]
  have hshift : ∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ q) ^ k =
      (2 : ℝ) ^ q * ∑ m ∈ Finset.range K, ((2 : ℝ) ^ q) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ, mul_comm]
  rw [hshift, geom_sum_eq hr_gt.ne']
  have hpow : ((2 : ℝ) ^ q) ^ K = ((2 : ℝ) ^ K) ^ q := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ q), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity), mul_comm]
  rw [hpow, ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by positivity) hden.le)

private lemma expected_wassersteinDist_rpow_uniform_of_cell_eq
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α) :
    ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ (P₀ : ProbSpace d p)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (n : ℕ), N ≤ n →
      ∀ (Y : Fin n → Ω → UnitCube d p)
      (est : (Fin n → UnitCube d p) → ProbSpace d p),
      iIndepFun Y μ →
      (∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) →
      Measurable est →
      (∀ (y : Fin n → UnitCube d p) (j : GridIdx d (bnSeq (knSeq d v) n)),
        ((est y : Measure (UnitCube d p)) (gridCell d p (bnSeq (knSeq d v) n) j)).toReal =
          (α n j + (binCount d p (one_le_bnSeq (knSeq d v) n) y j : ℝ)) /
            ((n : ℝ) + ∑ j' : GridIdx d (bnSeq (knSeq d v) n), α n j')) →
      (∫ ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v ∂μ) ≤
        C * (frequentistRate d v n) ^ v := by
  rcases asymptoticLe_iff.mp ((priorTotalBound_iff d v (knSeq d v) α).mp hα_bound) with
    ⟨Cα, hCα, Nα, hA_le⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv_pos : (0 : ℝ) < v := zero_lt_one.trans_le hv
  have hdp_pos : (0 : ℝ) < (d : ℝ) ^ (v / p.toReal) := Real.rpow_pos_of_pos hd_pos _
  let N : ℕ := max Nα (max 3 (2 ^ d))
  have hN3 : 3 ≤ N := le_trans (le_max_left 3 (2 ^ d)) (le_max_right Nα _)
  by_cases hlt : (d : ℝ) < 2 * v
  · let r : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 - v)
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    let C : ℝ := (d : ℝ) ^ (v / p.toReal) * (1 + 4 * Cα + (2 : ℝ) ^ v * (1 - r)⁻¹)
    have hC_pos : 0 < C := mul_pos hdp_pos (by positivity)
    refine ⟨C, hC_pos, N, hN3, fun P₀ Ω _ μ _ n hn Y est hind hY hest hcell ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h4 := expected_wassersteinDist_rpow_le_fourthMultiRes d p hp hd hv hn1
      (hα_nonneg n) P₀ hind hY est hest hcell
    have hk_eq : (knSeq d v n) ^ (-v) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [knSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h),
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; field_simp [hv_pos.ne']
    have hA_step : (∑ j', α n j') / ((n : ℝ) + ∑ j', α n j') ≤
        Cα * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hAn := hA_le n (le_trans (le_max_left _ _) hn)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)] at hAn
      have hAnn : 0 ≤ ∑ j', α n j' := Finset.sum_nonneg fun j _ ↦ hα_nonneg n j
      calc
        (∑ j', α n j') / ((n : ℝ) + ∑ j', α n j')
          ≤ (∑ j', α n j') / (n : ℝ) := div_le_div_of_nonneg_left hAnn hn_pos (by linarith)
        _ ≤ (Cα * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hAn hn_pos.le
        _ = Cα * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
            congr 2; norm_num
    have hsum_le : ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
        (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) ≤ (1 - r)⁻¹ := by
      have hterm : ∀ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
          (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) = r * r ^ (k - 1) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      calc
        r * ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), r ^ (k - 1)
          ≤ 1 * (1 - r)⁻¹ := mul_le_mul hr_lt.le
            (sum_Icc_geom_le_inv hr_pos.le hr_lt _)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _) zero_le_one
        _ = (1 - r)⁻¹ := one_mul _
    rw [frequentistRate_rpow_v d hv hn1, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    refine h4.trans ?_
    rw [hk_eq]
    have h3 : (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) ≤
      (2 : ℝ) ^ v * (1 - r)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsum_le
        (by positivity : 0 ≤ (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      linarith
    have hinner : (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        4 * ((∑ j', α n j') / ((n : ℝ) + ∑ j', α n j')) +
        (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) ≤
      (1 + 4 * Cα + (2 : ℝ) ^ v * (1 - r)⁻¹) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      linarith
    calc
      (d : ℝ) ^ (v / p.toReal) * _
        ≤ (d : ℝ) ^ (v / p.toReal) *
            ((1 + 4 * Cα + (2 : ℝ) ^ v * (1 - r)⁻¹) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner hdp_pos.le
      _ = C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  · by_cases heq : (d : ℝ) = 2 * v
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let C : ℝ := (d : ℝ) ^ (v / p.toReal) *
        (1 + 4 * Cα + (2 : ℝ) ^ v * (2 / ((d : ℝ) * Real.log 2)))
      have hC_pos : 0 < C := mul_pos hdp_pos (by positivity)
      refine ⟨C, hC_pos, N, hN3, fun P₀ Ω _ μ _ n hn Y est hind hY hest hcell ↦ ?_⟩
      have hn1 : 1 ≤ n := by omega
      have hn3 : 3 ≤ n := le_trans hN3 hn
      have hn2d : 2 ^ d ≤ n := le_trans (le_trans (le_max_right 3 (2 ^ d)) (le_max_right Nα _)) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have hexp : Real.exp 1 ≤ (n : ℝ) := by
          have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith [Real.exp_one_lt_d9]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
      have h4 := expected_wassersteinDist_rpow_le_fourthMultiRes d p hp hd hv hn1
        (hα_nonneg n) P₀ hind hY est hest hcell
      have hk_eq : (knSeq d v n) ^ (-v) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [knSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd heq.le h),
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1; field_simp [hv_pos.ne']
      have hA_step : (∑ j', α n j') / ((n : ℝ) + ∑ j', α n j') ≤
          Cα * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hAn := hA_le n (le_trans (le_max_left _ _) hn)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq.le h)] at hAn
        have hAnn : 0 ≤ ∑ j', α n j' := Finset.sum_nonneg fun j _ ↦ hα_nonneg n j
        calc
          (∑ j', α n j') / ((n : ℝ) + ∑ j', α n j')
            ≤ (∑ j', α n j') / (n : ℝ) := div_le_div_of_nonneg_left hAnn hn_pos (by linarith)
          _ ≤ (Cα * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hAn hn_pos.le
          _ = Cα * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
              congr 2; norm_num
      have hsum_eq : ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n),
          (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) / 2 - v)) = (KnSeq (knSeq d v) n : ℝ) := by
        have hzero : (d : ℝ) / 2 - v = 0 := by linarith
        simp [hzero, Nat.card_Icc]
      have hKn_le := KnSeq_le_two_div_d_log_two_mul_log hd heq hn2d
      rw [frequentistRate_rpow_v d hv hn1, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      refine h4.trans ?_
      rw [hk_eq, hsum_eq]
      have hn_rpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
      have h1_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) :=
        le_mul_of_one_le_right hn_rpow_nn hlog_ge
      have h2_le : Cα * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          Cα * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_le hCα.le
      have h3_le : (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (KnSeq (knSeq d v) n : ℝ) ≤
          (2 : ℝ) ^ v * (2 / ((d : ℝ) * Real.log 2)) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hKn_le
          (by positivity : 0 ≤ (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        linarith
      have hinner : (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          4 * ((∑ j', α n j') / ((n : ℝ) + ∑ j', α n j')) +
          (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (KnSeq (knSeq d v) n : ℝ) ≤
        (1 + 4 * Cα + (2 : ℝ) ^ v * (2 / ((d : ℝ) * Real.log 2))) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) := by
        linarith
      calc
        (d : ℝ) ^ (v / p.toReal) * _
          ≤ (d : ℝ) ^ (v / p.toReal) *
              ((1 + 4 * Cα + (2 : ℝ) ^ v * (2 / ((d : ℝ) * Real.log 2))) *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner hdp_pos.le
        _ = C * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) := by ring
    · have hgt : 2 * v < (d : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hnot_le : ¬ (d : ℝ) ≤ 2 * v := not_le.mpr hgt
      let q : ℝ := (d : ℝ) / 2 - v
      have hq_pos : 0 < q := by dsimp [q]; linarith
      have h2q_gt : 1 < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq_pos
      have h2q_sub : 0 < (2 : ℝ) ^ q - 1 := sub_pos.mpr h2q_gt
      let C : ℝ := (d : ℝ) ^ (v / p.toReal) *
        (1 + 4 * Cα + (2 : ℝ) ^ v * (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * (2 : ℝ) ^ q))
      have hC_pos : 0 < C := mul_pos hdp_pos (by positivity)
      refine ⟨C, hC_pos, N, hN3, fun P₀ Ω _ μ _ n hn Y est hind hY hest hcell ↦ ?_⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have h4 := expected_wassersteinDist_rpow_le_fourthMultiRes d p hp hd hv hn1
        (hα_nonneg n) P₀ hind hY est hest hcell
      have hk_eq : (knSeq d v n) ^ (-v) = (n : ℝ) ^ (-(v / (d : ℝ))) := by
        rw [knSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le),
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1; ring
      have hA_step : (∑ j', α n j') / ((n : ℝ) + ∑ j', α n j') ≤
          Cα * (n : ℝ) ^ (-(v / (d : ℝ))) := by
        have hAn := hA_le n (le_trans (le_max_left _ _) hn)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le)] at hAn
        have hAnn : 0 ≤ ∑ j', α n j' := Finset.sum_nonneg fun j _ ↦ hα_nonneg n j
        calc
          (∑ j', α n j') / ((n : ℝ) + ∑ j', α n j')
            ≤ (∑ j', α n j') / (n : ℝ) := div_le_div_of_nonneg_left hAnn hn_pos (by linarith)
          _ ≤ (Cα * (n : ℝ) ^ (1 - v / (d : ℝ))) / (n : ℝ) :=
              div_le_div_of_nonneg_right hAn hn_pos.le
          _ = Cα * (n : ℝ) ^ (-(v / (d : ℝ))) := by
              rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
              congr 2; ring
      have hbn_le : ((2 : ℝ) ^ KnSeq (knSeq d v) n) ^ q ≤
          (2 : ℝ) ^ q * (n : ℝ) ^ (q / (d : ℝ)) := by
        have hbn := bnSeq_le_two_mul_knSeq hd hv hn1
        rw [bnSeq_apply, knSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le)] at hbn
        have hbn' : (2 : ℝ) ^ KnSeq (knSeq d v) n ≤ 2 * (n : ℝ) ^ (1 / (d : ℝ)) := by
          simpa using hbn
        calc
          ((2 : ℝ) ^ KnSeq (knSeq d v) n) ^ q
            ≤ (2 * (n : ℝ) ^ (1 / (d : ℝ))) ^ q :=
              Real.rpow_le_rpow (by positivity) hbn' hq_pos.le
          _ = (2 : ℝ) ^ q * ((n : ℝ) ^ (1 / (d : ℝ))) ^ q :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _)
          _ = (2 : ℝ) ^ q * (n : ℝ) ^ (q / (d : ℝ)) := by
              rw [← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
      have h3_le : (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), (2 : ℝ) ^ ((k : ℝ) * q) ≤
        (2 : ℝ) ^ v * (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * (2 : ℝ) ^ q) *
          (n : ℝ) ^ (-(v / (d : ℝ))) := by
        have hgeo := sum_Icc_two_rpow_pos_le hq_pos (KnSeq (knSeq d v) n)
        have hprod : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (q / (d : ℝ)) =
            (n : ℝ) ^ (-(v / (d : ℝ))) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          dsimp [q]
          field_simp [hd_pos.ne']
          ring
        calc
          (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), (2 : ℝ) ^ ((k : ℝ) * q)
            ≤ (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
                (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * ((2 : ℝ) ^ KnSeq (knSeq d v) n) ^ q) :=
              mul_le_mul_of_nonneg_left hgeo (by positivity)
          _ ≤ (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
                (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * ((2 : ℝ) ^ q * (n : ℝ) ^ (q / (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbn_le (div_nonneg (by positivity) h2q_sub.le))
                (by positivity)
          _ = (2 : ℝ) ^ v * (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * (2 : ℝ) ^ q) *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (q / (d : ℝ))) := by ring
          _ = (2 : ℝ) ^ v * (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * (2 : ℝ) ^ q) *
                (n : ℝ) ^ (-(v / (d : ℝ))) := by rw [hprod]
      rw [frequentistRate_rpow_v d hv hn1, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      refine h4.trans ?_
      rw [hk_eq]
      have hinner : (n : ℝ) ^ (-(v / (d : ℝ))) +
          4 * ((∑ j', α n j') / ((n : ℝ) + ∑ j', α n j')) +
          (2 : ℝ) ^ v * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (KnSeq (knSeq d v) n), (2 : ℝ) ^ ((k : ℝ) * q) ≤
        (1 + 4 * Cα + (2 : ℝ) ^ v * (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * (2 : ℝ) ^ q)) *
          (n : ℝ) ^ (-(v / (d : ℝ))) := by
        linarith
      calc
        (d : ℝ) ^ (v / p.toReal) * _
          ≤ (d : ℝ) ^ (v / p.toReal) *
              ((1 + 4 * Cα + (2 : ℝ) ^ v * (((2 : ℝ) ^ q / ((2 : ℝ) ^ q - 1)) * (2 : ℝ) ^ q)) *
                (n : ℝ) ^ (-(v / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hinner hdp_pos.le
        _ = C * (n : ℝ) ^ (-(v / (d : ℝ))) := by ring

private lemma integral_le_integral_rpow_inv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : ℝ} (hv : 1 ≤ v) {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hXv_int : Integrable (fun ω ↦ X ω ^ v) μ) :
    (∫ ω, X ω ∂μ) ≤ (∫ ω, X ω ^ v ∂μ) ^ (1 / v) := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ v) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hjensen : (∫ ω, X ω ∂μ) ^ v ≤ ∫ ω, X ω ^ v ∂μ :=
    (convexOn_rpow hv).map_integral_le hcont isClosed_Ici
      (Filter.Eventually.of_forall hX_nn) hX_int hXv_int
  have hI_nn : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg hX_nn
  calc
    ∫ ω, X ω ∂μ = ((∫ ω, X ω ∂μ) ^ v) ^ (1 / v) := by
      rw [← Real.rpow_mul hI_nn, mul_one_div_cancel hv_pos.ne', Real.rpow_one]
    _ ≤ (∫ ω, X ω ^ v ∂μ) ^ (1 / v) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hI_nn v) hjensen (by positivity)

/-- Uniform frequentist Wasserstein risk bound for any measurable estimator whose grid-cell
masses agree with the posterior mean weights at resolution $b_n$. -/
theorem expected_wassersteinDist_uniform_of_cell_eq
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α) :
    ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ (P₀ : ProbSpace d p)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (n : ℕ), N ≤ n →
      ∀ (Y : Fin n → Ω → UnitCube d p)
      (est : (Fin n → UnitCube d p) → ProbSpace d p),
      iIndepFun Y μ →
      (∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) →
      Measurable est →
      (∀ (y : Fin n → UnitCube d p) (j : GridIdx d (bnSeq (knSeq d v) n)),
        ((est y : Measure (UnitCube d p)) (gridCell d p (bnSeq (knSeq d v) n) j)).toReal =
          (α n j + (binCount d p (one_le_bnSeq (knSeq d v) n) y j : ℝ)) /
            ((n : ℝ) + ∑ j' : GridIdx d (bnSeq (knSeq d v) n), α n j')) →
      (∫ ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ∂μ) ≤
        C * frequentistRate d v n := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  obtain ⟨Cv, hCv, N, hN3, hbound⟩ :=
    expected_wassersteinDist_rpow_uniform_of_cell_eq d p hp hd hv α hα_nonneg hα_bound
  refine ⟨Cv ^ (1 / v), Real.rpow_pos_of_pos hCv _, N, hN3,
    fun P₀ Ω _ μ _ n hn Y est hind hY hest hcell ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hint := integrable_wasserstein_of_measurable d p hp hv P₀ hY est hest
  have hjensen := integral_le_integral_rpow_inv hv
    (fun ω ↦ wassersteinDist_nonneg d p v P₀ _) hint.1 hint.2
  have hv_le := hbound P₀ n hn Y est hind hY hest hcell
  have hrate_nn := frequentistRate_nonneg d v hn1
  calc
    ∫ ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ∂μ
      ≤ (∫ ω, wassersteinDist d p v P₀ (est (fun t ↦ Y t ω)) ^ v ∂μ) ^ (1 / v) := hjensen
    _ ≤ (Cv * (frequentistRate d v n) ^ v) ^ (1 / v) :=
        Real.rpow_le_rpow
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (wassersteinDist_nonneg d p v P₀ _) _)
          hv_le (by positivity)
    _ = Cv ^ (1 / v) * ((frequentistRate d v n) ^ v) ^ (1 / v) :=
        Real.mul_rpow hCv.le (Real.rpow_nonneg hrate_nn _)
    _ = Cv ^ (1 / v) * frequentistRate d v n := by
        rw [← Real.rpow_mul hrate_nn, mul_one_div_cancel hv_pos.ne', Real.rpow_one]

/-! ### 3. Frequentist Wasserstein convergence rate of the posterior mean histogram -/

/-- Uniform $W_v^v$ risk bound for the posterior mean histogram $\bar{P}_n$, with constant and
threshold independent of the true distribution $P_0 \in \mathcal{P}_d$. -/
theorem frequentistDwasser_rpow
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α) :
    ∃ C > 0, ∃ N : ℕ, ∀ (P₀ : ProbSpace d p)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (n : ℕ), N ≤ n →
      ∀ (Y : Fin n → Ω → UnitCube d p),
      iIndepFun Y μ →
      (∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) →
        (∫ ω, wassersteinDist d p v P₀
          (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (fun t ↦ Y t ω)) ^ v
          ∂μ) ≤ C * (frequentistRate d v n) ^ v := by
  obtain ⟨C, hC, N, hN3, hbound⟩ :=
    expected_wassersteinDist_rpow_uniform_of_cell_eq d p hp hd hv α hα_nonneg hα_bound
  refine ⟨C, hC, N, fun P₀ Ω _ μ _ n hn Y hind hY ↦ ?_⟩
  exact hbound P₀ n hn Y (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n))
    hind hY (measurable_posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) n)
    (fun y j ↦ posteriorMeanHistogram_gridCell d p (one_le_bnSeq (knSeq d v) n) (hα_nonneg n)
      (by omega) y j)

/-- Uniform frequentist Wasserstein convergence rate for the posterior mean histogram $\bar{P}_n$:
there exist $C > 0$ and $N \in \mathbb{N}$ independent of $P_0 \in \mathcal{P}_d$ such that
$\mathbb{E}_{P_0}[W_v(P_0, \bar{P}_n)] \le C \cdot \mathrm{frequentistRate}(d, v, n)$ for all
$n \ge N$ and all i.i.d. samples $Y_1, \dots, Y_n \sim P_0$. -/
theorem frequentistDwasser_uniform
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α) :
    ∃ C > 0, ∃ N : ℕ, ∀ (P₀ : ProbSpace d p)
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (n : ℕ), N ≤ n →
      ∀ (Y : Fin n → Ω → UnitCube d p),
      iIndepFun Y μ →
      (∀ t : Fin n, HasLaw (Y t) (P₀ : Measure (UnitCube d p)) μ) →
        (∫ ω, wassersteinDist d p v P₀
          (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (fun t ↦ Y t ω))
          ∂μ) ≤ C * frequentistRate d v n := by
  obtain ⟨C, hC, N, hN3, hbound⟩ :=
    expected_wassersteinDist_uniform_of_cell_eq d p hp hd hv α hα_nonneg hα_bound
  refine ⟨C, hC, N, fun P₀ Ω _ μ _ n hn Y hind hY ↦ ?_⟩
  exact hbound P₀ n hn Y (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n))
    hind hY (measurable_posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) n)
    (fun y j ↦ posteriorMeanHistogram_gridCell d p (one_le_bnSeq (knSeq d v) n) (hα_nonneg n)
      (by omega) y j)

/-- Canonical product-measure form of the uniform frequentist Wasserstein convergence rate for
$\bar{P}_n$ over all $P_0 \in \mathcal{P}_d$. -/
theorem frequentistDwasser_uniform_pi
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α) :
    ∃ C > 0, ∃ N : ℕ, ∀ (P₀ : ProbSpace d p) (n : ℕ), N ≤ n →
      (∫ Y, wassersteinDist d p v P₀
        (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) Y)
        ∂Measure.pi (fun _ : Fin n ↦ (P₀ : Measure (UnitCube d p)))) ≤
        C * frequentistRate d v n := by
  obtain ⟨C, hC, N, hbound⟩ := frequentistDwasser_uniform d p hp hd hv α hα_nonneg hα_bound
  refine ⟨C, hC, N, fun P₀ n hn ↦ ?_⟩
  have hind : iIndepFun (fun (t : Fin n) (Y : Fin n → UnitCube d p) ↦ Y t)
      (Measure.pi fun _ : Fin n ↦ (P₀ : Measure (UnitCube d p))) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hY : ∀ t : Fin n, HasLaw (fun Y : Fin n → UnitCube d p ↦ Y t)
      (P₀ : Measure (UnitCube d p))
      (Measure.pi fun _ : Fin n ↦ (P₀ : Measure (UnitCube d p))) := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ (P₀ : Measure (UnitCube d p))) t).map_eq⟩
  exact hbound P₀ n hn (fun (t : Fin n) (Y : Fin n → UnitCube d p) ↦ Y t) hind hY

/-- Asymptotic frequentist Wasserstein convergence rate of the posterior mean histogram $\bar{P}_n$
for any fixed distribution $P_0 \in \mathcal{P}_d$ and i.i.d. sample sequence on $(\Omega, \mu)$. -/
theorem frequentistDwasser
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hind : ∀ n, iIndepFun (Y n) μ)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    AsymptoticLe
      (fun n ↦ ∫ ω, wassersteinDist d p v P₀
        (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) (fun t ↦ Y n t ω)) ∂μ)
      (frequentistRate d v) := by
  obtain ⟨C, hC, N, hbound⟩ := frequentistDwasser_uniform d p hp hd hv α hα_nonneg hα_bound
  exact asymptoticLe_iff.mpr ⟨C, hC, N, fun n hn ↦ hbound P₀ n hn (Y n) (hind n) (hY n)⟩

/-- Canonical product-measure asymptotic frequentist Wasserstein rate of $\bar{P}_n$ for any fixed
distribution $P_0 \in \mathcal{P}_d$. -/
theorem frequentistDwasser_pi
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα_nonneg : ∀ n j, 0 ≤ α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α) :
    AsymptoticLe
      (fun n ↦ ∫ Y, wassersteinDist d p v P₀
        (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n) Y)
        ∂Measure.pi (fun _ : Fin n ↦ (P₀ : Measure (UnitCube d p))))
      (frequentistRate d v) := by
  obtain ⟨C, hC, N, hbound⟩ := frequentistDwasser_uniform_pi d p hp hd hv α hα_nonneg hα_bound
  exact asymptoticLe_iff.mpr ⟨C, hC, N, fun n hn ↦ hbound P₀ n hn⟩

end Papers.arxiv_2307_10099
