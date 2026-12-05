module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11402.Recurrence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Expected Duration of the Bond Percolation Game on Rooted Galton–Watson Trees

This module formalizes the measurability, almost-sure finiteness, tail-sum expectation formula,
mean-value exponential-decay estimates, and sufficient derivative conditions guaranteeing finite
expected game duration for the two-player bond percolation game on a rooted Galton–Watson tree
$T_\chi$, together with a concrete non-vacuity verification on the binary tree $T_2$, in Lean
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11402.measurable_bondDuration`,
  `Papers.arxiv_2303_11402.ae_bondDuration_lt_top_iff_bondDrawProb_eq_zero`: measurability of
  `bondDuration` and equivalence between almost-sure finiteness of root game duration and zero
  draw probability.
- `Papers.arxiv_2303_11402.lintegral_bondDuration_eq_tsum`,
  `Papers.arxiv_2303_11402.measureReal_bondDrawBy_eq`,
  `Papers.arxiv_2303_11402.lintegral_bondDuration_eq_one_add_tsum`,
  `Papers.arxiv_2303_11402.integral_bondDuration_eq`: layer-cake tail-sum representation of
  $\mathbb{E}[\mathcal{T}]$ in terms of $D_n$, $1 - w_n - \ell_n$, and the transformed differences
  $w' - w'_n$ and $\ell' - \ell'_n$.
- `Papers.arxiv_2303_11402.deriv_gwGameMap_iter_two_bondWinTrans_le_one`,
  `Papers.arxiv_2303_11402.deriv_gwGameMap_iter_two_eq_sq_of_bondDrawProb_eq_zero`,
  `Papers.arxiv_2303_11402.deriv_gwGameMap_iter_two_lt_one_iff_abs_lt_one`: general upper bound
  $\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} \le 1$ at the least positive fixed point $w'$, and
  chain-rule identity $\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} = (g'_{p,q}(w'))^2$ when the draw
  probability vanishes.
- `Papers.arxiv_2303_11402.expected_bondDuration_lt_top`,
  `Papers.arxiv_2303_11402.expected_bondDuration_lt_top_of_abs_deriv_lt_one`,
  `Papers.arxiv_2303_11402.expected_bondDuration_lt_top_of_iter_two_deriv_lt_one`: finiteness of
  the expected duration and Bochner integrability of optimal duration in the zero-draw regime.
- `Papers.arxiv_2303_11402.expected_bondDuration_lt_top_dirac_two`: concrete verification of all
  hypotheses and finite expected duration on the binary tree $T_2$ at $(p, q) = (1/2, 1/4)$.

## Source correspondence

- `Paper_draft_4.tex`:
  - §1.3, Theorem 1.7 (`\label{thm:avg_dur}`, lines 145–149): `expected_bondDuration_lt_top`.
  - §6 (`\label{sec:finite_expected_duration}`, lines 800–837):
    - Line 801: `ae_bondDuration_lt_top_iff_bondDrawProb_eq_zero`.
    - Eq. (6.1) (`\label{avg_dur_0}`, lines 805–810): `lintegral_bondDuration_eq_tsum`,
      `measureReal_bondDrawBy_eq`, `one_sub_bondWinByProb_sub_bondLoseByProb_eq`,
      `lintegral_bondDuration_eq_one_add_tsum`, `integral_bondDuration_eq`.
    - Eqs. (6.2)–(6.3) (`\label{avg_dur_1}`–`\label{avg_dur_2}`, lines 813–818):
      `exists_deriv_iter_two_bondWinByTrans_sub`, `exists_deriv_gwGameMap_bondLoseByTrans_sub`.
    - Line 821: `deriv_gwGameMap_iter_two_bondWinTrans_le_one`.
    - Eqs. (6.4)–(6.5) (`\label{assumption_finite_expectation_duration}`,
      lines 824–837): `summable_bondWinTrans_sub_and_bondLoseTrans_sub`,
      `expected_bondDuration_lt_top_of_abs_deriv_lt_one`,
      `expected_bondDuration_lt_top_of_iter_two_deriv_lt_one`,
      `expected_bondDuration_lt_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Measurability and almost-sure finiteness of optimal game duration -/

/-- Measurability of the sublevel event $\{(\tau, \omega) \mid \mathcal{T}(v) \le n\}$ on the bond
percolation probability space. -/
theorem measurableSet_bondDuration_le (v : List ℕ) (n : ℕ) :
    MeasurableSet {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      bondDuration x.1 x.2 v ≤ n} := by
  have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      bondDuration x.1 x.2 v ≤ n} =
      {x | v ∈ bondWinBy x.1 x.2 n} ∪ {x | v ∈ bondLoseBy x.1 x.2 n} := by
    ext x
    simp [bondDuration_le_iff]
  rw [hset]
  exact (measurableSet_bondWinBy v n).union (measurableSet_bondLoseBy v n)

/-- Measurability of the optimal minimax duration `fun x ↦ bondDuration x.1 x.2 v` into `ℕ∞`. -/
theorem measurable_bondDuration (v : List ℕ) :
    Measurable (fun x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) ↦
      bondDuration x.1 x.2 v) := by
  refine measurable_to_countable' fun y ↦ ?_
  cases y with
  | top =>
    have hset : ((fun x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) ↦
        bondDuration x.1 x.2 v) ⁻¹' {⊤}) = {x | v ∈ bondDraw x.1 x.2} := by
      ext x
      simp [bondDuration_eq_top_iff]
    rw [hset]
    exact measurableSet_bondDraw v
  | coe n =>
    cases n with
    | zero =>
      have hset : ((fun x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) ↦
          bondDuration x.1 x.2 v) ⁻¹' {((0 : ℕ) : ℕ∞)}) =
          {x | bondDuration x.1 x.2 v ≤ (0 : ℕ)} := by
        ext x
        simp
      rw [hset]
      exact measurableSet_bondDuration_le v 0
    | succ m =>
      have hset : ((fun x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) ↦
          bondDuration x.1 x.2 v) ⁻¹' {((m + 1 : ℕ) : ℕ∞)}) =
          {x | bondDuration x.1 x.2 v ≤ (m + 1 : ℕ)} \
            {x | bondDuration x.1 x.2 v ≤ m} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
        cases bondDuration x.1 x.2 v with
        | top =>
          exact iff_of_false (ENat.top_ne_natCast _) fun h ↦
            ENat.top_ne_natCast _ (top_le_iff.mp h.1).symm
        | coe k =>
          norm_cast
          omega
      rw [hset]
      exact (measurableSet_bondDuration_le v (m + 1)).diff (measurableSet_bondDuration_le v m)

/-- Measurability of the `ℝ≥0∞`-valued optimal game duration
`fun x ↦ (bondDuration x.1 x.2 v : ℝ≥0∞)`. -/
theorem measurable_bondDuration_toENNReal (v : List ℕ) :
    Measurable (fun x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) ↦
      (bondDuration x.1 x.2 v : ℝ≥0∞)) :=
  (measurable_of_countable ENat.toENNReal).comp (measurable_bondDuration v)

/-- The optimal duration of the bond percolation game starting at the root is finite almost surely
if and only if the probability of draw is $0$. -/
theorem ae_bondDuration_lt_top_iff_bondDrawProb_eq_zero (χ : Measure ℕ)
    [IsProbabilityMeasure χ] {p q : ℝ} (hpq : MemGameParams p q) :
    (∀ᵐ x ∂(bondGameMeasure χ p q), bondDuration x.1 x.2 [] < ⊤) ↔
      bondDrawProb χ p q = 0 := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  rw [ae_iff, bondDrawProb_def, Measure.real, ENNReal.toReal_eq_zero_iff]
  have hset : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      ¬ bondDuration x.1 x.2 [] < ⊤} = {x | [] ∈ bondDraw x.1 x.2} := by
    ext x
    simp [lt_top_iff_ne_top, bondDuration_eq_top_iff]
  rw [hset]
  exact (or_iff_left (measure_ne_top (bondGameMeasure χ p q) _)).symm

/-! ### 2. Layer-cake tail-sum representation of expected duration -/

/-- Layer-cake identity on `ℕ∞`: every extended natural number `z` equals the series of indicators
of `{(n + 1 : ℕ∞) ≤ z}` in `ℝ≥0∞`. -/
theorem enat_toENNReal_eq_tsum_indicator (z : ℕ∞) :
    (z : ℝ≥0∞) = ∑' n : ℕ, ({u : ℕ∞ | (n + 1 : ℕ∞) ≤ u}.indicator (1 : ℕ∞ → ℝ≥0∞) z) := by
  cases z with
  | top =>
    have hind : ∀ n : ℕ,
        ({u : ℕ∞ | (n + 1 : ℕ∞) ≤ u}.indicator (1 : ℕ∞ → ℝ≥0∞) ⊤) = 1 := fun n ↦
      indicator_of_mem (le_top : (n + 1 : ℕ∞) ≤ ⊤) 1
    rw [ENat.toENNReal_top, tsum_congr hind, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe m =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range m)]
    · have hmem : ∀ n ∈ Finset.range m,
          ({u : ℕ∞ | (n + 1 : ℕ∞) ≤ u}.indicator (1 : ℕ∞ → ℝ≥0∞) (m : ℕ∞)) = 1 := by
        intro n hn
        rw [Finset.mem_range] at hn
        have hle : (n + 1 : ℕ∞) ≤ (m : ℕ∞) := by
          rw [← Nat.cast_add_one]
          exact Nat.cast_le.mpr (Nat.succ_le_of_lt hn)
        exact indicator_of_mem hle 1
      rw [Finset.sum_congr rfl hmem]
      simp
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hnle : ¬ (n + 1 : ℕ∞) ≤ (m : ℕ∞) := by
        rw [← Nat.cast_add_one, Nat.cast_le]
        omega
      exact indicator_of_notMem hnle 1

/-- Tail-sum identity for the Lebesgue integral of root game duration:
$\mathbb{E}[\mathcal{T}] = \sum_{n=0}^\infty \mathbb{P}(\phi \in D_n)$. -/
theorem lintegral_bondDuration_eq_tsum (χ : Measure ℕ) (p q : ℝ) :
    ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) =
      ∑' n : ℕ, (bondGameMeasure χ p q) {x | [] ∈ bondDrawBy x.1 x.2 n} := by
  let Ω := (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel)
  have hpt : ∀ x : Ω,
      (bondDuration x.1 x.2 [] : ℝ≥0∞) =
        ∑' n : ℕ, ({y : Ω | [] ∈ bondDrawBy y.1 y.2 n}.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) x) :=
    fun x ↦ enat_toENNReal_eq_tsum_indicator (bondDuration x.1 x.2 [])
  simp_rw [hpt]
  rw [lintegral_tsum fun n ↦
    (Measurable.indicator measurable_const (measurableSet_bondDrawBy [] n)).aemeasurable]
  congr 1; ext n
  exact lintegral_indicator_one (measurableSet_bondDrawBy [] n)

/-- Continuation probability at round $n$ in terms of $w_n$ and $\ell_n$:
$\mathbb{P}(\phi \in D_n) = 1 - w_n - \ell_n$. -/
theorem measureReal_bondDrawBy_eq (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) (n : ℕ) :
    (bondGameMeasure χ p q).real {x | [] ∈ bondDrawBy x.1 x.2 n} =
      1 - bondWinByProb χ p q n - bondLoseByProb χ p q n := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have hcompl : {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) |
      [] ∈ bondDrawBy x.1 x.2 n} =
      ({x | [] ∈ bondWinBy x.1 x.2 n} ∪ {x | [] ∈ bondLoseBy x.1 x.2 n})ᶜ := by
    ext x
    simp [mem_bondDrawBy_iff]
  have hdisj : Disjoint
      {x : (List ℕ → ℕ) × (List ℕ × ℕ → PercolationLabel) | [] ∈ bondWinBy x.1 x.2 n}
      {x | [] ∈ bondLoseBy x.1 x.2 n} := by
    rw [Set.disjoint_left]
    intro x hW hL
    exact Set.disjoint_left.mp (disjoint_bondWinBy_bondLoseBy x.1 x.2 n n) hW hL
  rw [hcompl, measureReal_compl ((measurableSet_bondWinBy [] n).union
    (measurableSet_bondLoseBy [] n)), measureReal_union hdisj (measurableSet_bondLoseBy [] n),
    ← bondWinByProb_def, ← bondLoseByProb_def]
  simp
  ring

/-- Monotone upper bound $w'_n \le w'$ for all $n \in \mathbb{N}$. -/
theorem bondWinByTrans_le_bondWinTrans (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) (n : ℕ) :
    bondWinByTrans χ p q n ≤ bondWinTrans χ p q := by
  have ht := bondWinByProb_tendsto χ hpq
  have hle : bondWinByProb χ p q n ≤ bondWinProb χ p q :=
    ht.1.ge_of_tendsto ht.2.2.1 n
  rw [bondWinByTrans_def, bondWinTrans_def]
  linarith [mul_le_mul_of_nonneg_left hle hpq.safe_nonneg]

/-- Monotone upper bound $\ell'_n \le \ell'$ for all $n \in \mathbb{N}$. -/
theorem bondLoseByTrans_le_bondLoseTrans (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) (n : ℕ) :
    bondLoseByTrans χ p q n ≤ bondLoseTrans χ p q := by
  have ht := bondWinByProb_tendsto χ hpq
  have hle : bondLoseByProb χ p q n ≤ bondLoseProb χ p q :=
    ht.2.1.ge_of_tendsto ht.2.2.2.1 n
  rw [bondLoseByTrans_def, bondLoseTrans_def]
  exact mul_le_mul_of_nonneg_left hle hpq.safe_nonneg

/-- In the zero-draw regime, the transformed probabilities satisfy $w' + \ell' = 1 - q$. -/
theorem bondWinTrans_add_bondLoseTrans_of_bondDrawProb_eq_zero (χ : Measure ℕ)
    [IsProbabilityMeasure χ] {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0) :
    bondWinTrans χ p q + bondLoseTrans χ p q = 1 - q := by
  have ht := (bondWinByProb_tendsto χ hpq).2.2.2.2.2.2.2.2.2
  have hsum : bondWinProb χ p q + bondLoseProb χ p q = 1 := by linarith
  rw [bondWinTrans_def, bondLoseTrans_def]
  linear_combination (1 - p - q) * hsum

/-- In the zero-draw regime, $1 - w_n - \ell_n = (1 - p - q)^{-1}((w' - w'_n) + (\ell' - \ell'_n))$
for every $n \in \mathbb{N}$. -/
theorem one_sub_bondWinByProb_sub_bondLoseByProb_eq (χ : Measure ℕ)
    [IsProbabilityMeasure χ] {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0) (n : ℕ) :
    1 - bondWinByProb χ p q n - bondLoseByProb χ p q n =
      (1 - p - q)⁻¹ *
        ((bondWinTrans χ p q - bondWinByTrans χ p q n) +
          (bondLoseTrans χ p q - bondLoseByTrans χ p q n)) := by
  have hsum := bondWinTrans_add_bondLoseTrans_of_bondDrawProb_eq_zero χ hpq hdraw
  have hs := hpq.safe_pos.ne'
  rw [bondWinByTrans_def, bondLoseByTrans_def]
  have hnum : (bondWinTrans χ p q - (p + (1 - p - q) * bondWinByProb χ p q n)) +
      (bondLoseTrans χ p q - (1 - p - q) * bondLoseByProb χ p q n) =
      (1 - p - q) * (1 - bondWinByProb χ p q n - bondLoseByProb χ p q n) := by
    linear_combination hsum
  rw [hnum, inv_mul_cancel_left₀ hs]

private lemma ennreal_add_iSup_le (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    c + (⨆ k : ℕ, u k) ≤ ⨆ k : ℕ, (c + u k) := by
  by_cases hc : c = ⊤
  · rw [hc, top_add]
    exact le_of_eq_of_le (top_add (u 0)).symm (le_iSup (fun k ↦ ⊤ + u k) 0)
  · let M : ℝ≥0∞ := ⨆ k : ℕ, (c + u k)
    have hc_le : c ≤ M := le_self_add.trans (le_iSup (fun k ↦ c + u k) 0)
    have hsup_le : (⨆ k : ℕ, u k) ≤ M - c :=
      iSup_le fun k ↦ ENNReal.le_sub_of_add_le_left hc (le_iSup (fun j ↦ c + u j) k)
    exact (add_le_add_right hsup_le c).trans_eq (add_tsub_cancel_of_le hc_le)

private lemma ennreal_tsum_eq_zero_add (g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, g (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm ?_ ((ennreal_add_iSup_le (g 0) _).trans (iSup_le fun m ↦ ?_))
  · refine iSup_le fun k ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', add_comm]
      exact add_le_add_right (le_iSup (fun j ↦ ∑ i ∈ Finset.range j, g (i + 1)) m) (g 0)
  · have hm : g 0 + ∑ i ∈ Finset.range m, g (i + 1) = ∑ i ∈ Finset.range (m + 1), g i := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hm]
    exact le_iSup (fun k ↦ ∑ i ∈ Finset.range k, g i) (m + 1)

private lemma ennreal_tsum_add (f g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, (f n + g n)) = (∑' n : ℕ, f n) + ∑' n : ℕ, g n := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · rw [Finset.sum_add_distrib]
    exact add_le_add (le_iSup (fun j ↦ ∑ i ∈ Finset.range j, f i) k)
      (le_iSup (fun j ↦ ∑ i ∈ Finset.range j, g i) k)
  · refine (ennreal_add_iSup_le _ _).trans (iSup_le fun k ↦ ?_)
    rw [add_comm]
    refine (ennreal_add_iSup_le _ _).trans (iSup_le fun j ↦ ?_)
    have hsub_j : Finset.range j ⊆ Finset.range (max j k) := Finset.range_mono (le_max_left j k)
    have hsub_k : Finset.range k ⊆ Finset.range (max j k) := Finset.range_mono (le_max_right j k)
    have hle : (∑ i ∈ Finset.range k, g i) + ∑ i ∈ Finset.range j, f i ≤
        ∑ i ∈ Finset.range (max j k), (f i + g i) := by
      rw [add_comm, Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_sum_of_subset hsub_j) (Finset.sum_le_sum_of_subset hsub_k)
    exact hle.trans (le_iSup (fun m ↦ ∑ i ∈ Finset.range m, (f i + g i)) (max j k))

/-- Transformed tail-sum formula in `ℝ≥0∞` when `bondDrawProb χ p q = 0`:
$\mathbb{E}[\mathcal{T}] = 1 + \frac{1}{1 - p - q}\sum_{n=1}^\infty (w' - w'_n) +
\frac{1}{1 - p - q}\sum_{n=1}^\infty (\ell' - \ell'_n)$. -/
theorem lintegral_bondDuration_eq_one_add_tsum (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) (hdraw : bondDrawProb χ p q = 0) :
    ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) =
      1 + ENNReal.ofReal (1 - p - q)⁻¹ *
          (∑' n : ℕ, ENNReal.ofReal (bondWinTrans χ p q - bondWinByTrans χ p q (n + 1))) +
        ENNReal.ofReal (1 - p - q)⁻¹ *
          (∑' n : ℕ, ENNReal.ofReal (bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1))) := by
  have := isProbabilityMeasure_bondGameMeasure χ hpq
  have hterm : ∀ n : ℕ,
      (bondGameMeasure χ p q) {x | [] ∈ bondDrawBy x.1 x.2 n} =
        ENNReal.ofReal (1 - bondWinByProb χ p q n - bondLoseByProb χ p q n) := fun n ↦ by
    rw [← measureReal_bondDrawBy_eq χ hpq n, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [lintegral_bondDuration_eq_tsum, tsum_congr hterm, ennreal_tsum_eq_zero_add]
  have h0 : ENNReal.ofReal (1 - bondWinByProb χ p q 0 - bondLoseByProb χ p q 0) = 1 := by
    simp
  have hsucc : ∀ n : ℕ,
      ENNReal.ofReal (1 - bondWinByProb χ p q (n + 1) - bondLoseByProb χ p q (n + 1)) =
        ENNReal.ofReal (1 - p - q)⁻¹ *
          ENNReal.ofReal (bondWinTrans χ p q - bondWinByTrans χ p q (n + 1)) +
        ENNReal.ofReal (1 - p - q)⁻¹ *
          ENNReal.ofReal (bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1)) := fun n ↦ by
    have hWnn : 0 ≤ bondWinTrans χ p q - bondWinByTrans χ p q (n + 1) :=
      sub_nonneg.mpr (bondWinByTrans_le_bondWinTrans χ hpq (n + 1))
    have hLnn : 0 ≤ bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1) :=
      sub_nonneg.mpr (bondLoseByTrans_le_bondLoseTrans χ hpq (n + 1))
    rw [one_sub_bondWinByProb_sub_bondLoseByProb_eq χ hpq hdraw (n + 1),
      ENNReal.ofReal_mul (inv_nonneg.mpr hpq.safe_nonneg), ENNReal.ofReal_add hWnn hLnn, mul_add]
  rw [h0, tsum_congr hsucc, ennreal_tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    add_assoc]

/-- Summability of the transformed tails $w' - w'_n$ and $\ell' - \ell'_n$ in the zero-draw regime
implies finite expected duration, Bochner integrability, and the real expectation formula. -/
theorem integral_bondDuration_eq_of_summable (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) (hdraw : bondDrawProb χ p q = 0)
    (hsW : Summable (fun n : ℕ ↦ bondWinTrans χ p q - bondWinByTrans χ p q n))
    (hsL : Summable (fun n : ℕ ↦ bondLoseTrans χ p q - bondLoseByTrans χ p q n)) :
    ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) < ⊤ ∧
      Integrable (fun x ↦ (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal) (bondGameMeasure χ p q) ∧
      ∫ x, (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal ∂(bondGameMeasure χ p q) =
        1 + (1 - p - q)⁻¹ *
            (∑' n : ℕ, (bondWinTrans χ p q - bondWinByTrans χ p q (n + 1))) +
          (1 - p - q)⁻¹ *
            (∑' n : ℕ, (bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1))) := by
  have hsW1 : Summable (fun n : ℕ ↦ bondWinTrans χ p q - bondWinByTrans χ p q (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsW
  have hsL1 : Summable (fun n : ℕ ↦ bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsL
  have hWnn : ∀ n : ℕ, 0 ≤ bondWinTrans χ p q - bondWinByTrans χ p q (n + 1) := fun n ↦
    sub_nonneg.mpr (bondWinByTrans_le_bondWinTrans χ hpq (n + 1))
  have hLnn : ∀ n : ℕ, 0 ≤ bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1) := fun n ↦
    sub_nonneg.mpr (bondLoseByTrans_le_bondLoseTrans χ hpq (n + 1))
  have hW_tsum : 0 ≤ ∑' n : ℕ, (bondWinTrans χ p q - bondWinByTrans χ p q (n + 1)) :=
    tsum_nonneg hWnn
  have hL_tsum : 0 ≤ ∑' n : ℕ, (bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1)) :=
    tsum_nonneg hLnn
  have hinv_nn : 0 ≤ (1 - p - q)⁻¹ := inv_nonneg.mpr hpq.safe_nonneg
  let val : ℝ := 1 + (1 - p - q)⁻¹ *
      (∑' n : ℕ, (bondWinTrans χ p q - bondWinByTrans χ p q (n + 1))) +
    (1 - p - q)⁻¹ *
      (∑' n : ℕ, (bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1)))
  have hval_nn : 0 ≤ val := by positivity
  have hlint : ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) =
      ENNReal.ofReal val := by
    rw [lintegral_bondDuration_eq_one_add_tsum χ hpq hdraw,
      ← ENNReal.ofReal_tsum_of_nonneg hWnn hsW1, ← ENNReal.ofReal_tsum_of_nonneg hLnn hsL1,
      ← ENNReal.ofReal_mul hinv_nn, ← ENNReal.ofReal_mul hinv_nn]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    rw [h1, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hinv_nn hW_tsum),
      ← ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg hinv_nn hW_tsum))
        (mul_nonneg hinv_nn hL_tsum)]
  have hlt_top : ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) < ⊤ := by
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ x ∂(bondGameMeasure χ p q), (bondDuration x.1 x.2 [] : ℝ≥0∞) < ⊤ := by
    filter_upwards [(ae_bondDuration_lt_top_iff_bondDrawProb_eq_zero χ hpq).mpr hdraw] with x hx
    exact ENat.toENNReal_lt_top.mpr hx
  have hae_ne : ∀ᵐ x ∂(bondGameMeasure χ p q), (bondDuration x.1 x.2 [] : ℝ≥0∞) ≠ ⊤ :=
    hae_lt.mono fun _ hx ↦ hx.ne
  have hint : Integrable (fun x ↦ (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal)
      (bondGameMeasure χ p q) :=
    (integrable_toReal_iff (measurable_bondDuration_toENNReal []).aemeasurable hae_ne).mpr
      hlt_top.ne
  have heq : ∫ x, (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal ∂(bondGameMeasure χ p q) = val := by
    rw [integral_toReal (measurable_bondDuration_toENNReal []).aemeasurable hae_lt, hlint,
      ENNReal.toReal_ofReal hval_nn]
  exact ⟨hlt_top, hint, heq⟩

/-! ### 3. Slope bound at $w'$ and derivative identity in the zero-draw regime -/

/-- Strictly below the least positive fixed point $w'$, the curve $y = g_{p,q}^{(2)}(x)$ lies
strictly above the diagonal $y = x$. -/
theorem lt_gwGameMap_iter_two_of_mem_Ico (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (bondWinTrans χ p q)) :
    x < (gwGameMap χ p q)^[2] x := by
  by_contra hle
  push Not at hle
  have hw' := bondWinTrans_mem_Ioo χ hχ0 hpq
  have hx_Icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans hw'.2.le⟩
  linarith [bondWinTrans_le_of_gwGameMap_iter_two_le χ hχ0 hpq hx_Icc hle, hx.2]

/-- At the least positive fixed point $w'$, the slope of $g_{p,q}^{(2)}$ satisfies
$\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} \le 1$. -/
theorem deriv_gwGameMap_iter_two_bondWinTrans_le_one (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) ≤ 1 := by
  let w' := bondWinTrans χ p q
  have hw' : w' ∈ Ioo (0 : ℝ) 1 := bondWinTrans_mem_Ioo χ hχ0 hpq
  let h : ℝ → ℝ := fun x ↦ (gwGameMap χ p q)^[2] x - x
  have hd : HasDerivAt h (deriv ((gwGameMap χ p q)^[2]) w' - 1) w' :=
    (analyticOnNhd_gwGameMap_iter_two χ hχ0 hpq w' hw').differentiableAt.hasDerivAt.fun_sub
      (hasDerivAt_id w')
  have hw'0 : h w' = 0 := sub_eq_zero.mpr (gwGameMap_iter_two_bondWinTrans χ hpq)
  let t : ℕ → ℝ := fun n ↦ -(w' / (n + 2 : ℝ))
  have ht_neg : ∀ n : ℕ, t n < 0 := fun n ↦
    neg_lt_zero.mpr (div_pos hw'.1 (by positivity))
  have ht_zero : Filter.Tendsto t Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ w' / (n + 2 : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [t] using hdiv.neg
  have ht_nhds : Filter.Tendsto t Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_zero
      (Filter.Eventually.of_forall fun n ↦ (ht_neg n).ne)
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht_nhds
  have hle_zero : ∀ n : ℕ, (t n)⁻¹ • (h (w' + t n) - h w') ≤ 0 := fun n ↦ by
    have hn2 : (1 : ℝ) < n + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hdiv_pos : 0 < w' / (n + 2 : ℝ) := div_pos hw'.1 (by positivity)
    have hdiv_lt : w' / (n + 2 : ℝ) < w' :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hw'.1])
    have hx_mem : w' + t n ∈ Ico (0 : ℝ) w' :=
      ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hh_pos : 0 < h (w' + t n) :=
      sub_pos.mpr (lt_gwGameMap_iter_two_of_mem_Ico χ hχ0 hpq hx_mem)
    rw [hw'0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (ht_neg n).le) hh_pos.le
  linarith [le_of_tendsto hslope (Filter.Eventually.of_forall hle_zero)]

/-- When `bondDrawProb χ p q = 0` and $\chi(\{0\}) < 1$, $w'$ is a fixed point of `gwGameMap χ p q`
itself. -/
theorem gwGameMap_bondWinTrans_of_bondDrawProb_eq_zero (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0) :
    gwGameMap χ p q (bondWinTrans χ p q) = bondWinTrans χ p q := by
  rw [(bondDrawProb_eq_zero_iff_fixedPoint_gwGameMap χ hχ0 hpq).mp hdraw]
  exact gwGameMap_gwFixedPoint χ hχ0 hpq

/-- In the zero-draw regime, the derivative of $g_{p,q}^{(2)}$ at $w'$ equals $(g'_{p,q}(w'))^2$. -/
theorem deriv_gwGameMap_iter_two_eq_sq_of_bondDrawProb_eq_zero (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0) :
    deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) =
      (deriv (gwGameMap χ p q) (bondWinTrans χ p q)) ^ 2 := by
  let w' := bondWinTrans χ p q
  have hw' : w' ∈ Ioo (0 : ℝ) 1 := bondWinTrans_mem_Ioo χ hχ0 hpq
  have hg : HasDerivAt (gwGameMap χ p q) (deriv (gwGameMap χ p q) w') w' :=
    (analyticOnNhd_gwGameMap χ p q w' ⟨by linarith [hw'.1], hw'.2⟩).differentiableAt.hasDerivAt
  have hfix : gwGameMap χ p q w' = w' :=
    gwGameMap_bondWinTrans_of_bondDrawProb_eq_zero χ hχ0 hpq hdraw
  have hg_at : HasDerivAt (gwGameMap χ p q) (deriv (gwGameMap χ p q) w') (gwGameMap χ p q w') :=
    hfix.symm ▸ hg
  have hcomp : HasDerivAt ((gwGameMap χ p q)^[2])
      (deriv (gwGameMap χ p q) w' * deriv (gwGameMap χ p q) w') w' := hg_at.comp w' hg
  rw [hcomp.deriv, sq]

/-- In the zero-draw regime, $\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} < 1$ holds if and only if
$\left|g'_{p,q}(w')\right| < 1$. -/
theorem deriv_gwGameMap_iter_two_lt_one_iff_abs_lt_one (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0) :
    deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) < 1 ↔
      |deriv (gwGameMap χ p q) (bondWinTrans χ p q)| < 1 := by
  rw [deriv_gwGameMap_iter_two_eq_sq_of_bondDrawProb_eq_zero χ hχ0 hpq hdraw,
    sq_lt_one_iff_abs_lt_one]

/-! ### 4. Exponential decay via mean-value estimates and finite expected duration -/

/-- Mean-value identity for the two-step transformed winning gap: whenever $w'_n < w'$, there
exists $\xi \in (w'_n, w')$ with $w' - w'_{n+2} = \frac{d}{dx} g_{p,q}^{(2)}(\xi)\,(w' - w'_n)$. -/
theorem exists_deriv_iter_two_bondWinByTrans_sub (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) {n : ℕ}
    (hlt : bondWinByTrans χ p q n < bondWinTrans χ p q) :
    ∃ ξ ∈ Ioo (bondWinByTrans χ p q n) (bondWinTrans χ p q),
      bondWinTrans χ p q - bondWinByTrans χ p q (n + 2) =
        deriv ((gwGameMap χ p q)^[2]) ξ * (bondWinTrans χ p q - bondWinByTrans χ p q n) := by
  have hw'_mem := bondWinTrans_mem_Ioo χ hχ0 hpq
  have hwn_mem := bondWinByTrans_mem_Icc χ hpq n
  have hsub : Icc (bondWinByTrans χ p q n) (bondWinTrans χ p q) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hwn_mem.1 hw'_mem.2.le
  have hcont : ContinuousOn ((gwGameMap χ p q)^[2])
      (Icc (bondWinByTrans χ p q n) (bondWinTrans χ p q)) :=
    (continuousOn_gwGameMap_iter_two_Icc χ hpq).mono hsub
  have hdiff : DifferentiableOn ℝ ((gwGameMap χ p q)^[2])
      (Ioo (bondWinByTrans χ p q n) (bondWinTrans χ p q)) := fun x hx ↦
    (analyticOnNhd_gwGameMap_iter_two χ hχ0 hpq x
      ⟨lt_of_le_of_lt hwn_mem.1 hx.1, hx.2.trans hw'_mem.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ((gwGameMap χ p q)^[2]) hlt hcont hdiff
  refine ⟨ξ, hξ, ?_⟩
  have hne : bondWinTrans χ p q - bondWinByTrans χ p q n ≠ 0 := sub_ne_zero.mpr hlt.ne'
  conv_lhs => rw [← gwGameMap_iter_two_bondWinTrans χ hpq, bondWinByTrans_add_two χ hpq n]
  rw [hslope, div_mul_cancel₀ _ hne]

/-- Exact relation $\ell' - \ell'_{n+1} = g_{p,q}(w'_n) - g_{p,q}(w')$ for all
$n \in \mathbb{N}$. -/
theorem bondLoseTrans_sub_bondLoseByTrans_succ (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {p q : ℝ} (hpq : MemGameParams p q) (n : ℕ) :
    bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1) =
      gwGameMap χ p q (bondWinByTrans χ p q n) - gwGameMap χ p q (bondWinTrans χ p q) := by
  rw [bondLoseTrans_eq χ hpq, bondLoseByTrans_succ χ hpq n]
  ring

/-- Mean-value identity for the transformed losing gap: whenever $w'_n < w'$, there exists
$\zeta \in (w'_n, w')$ with $\ell' - \ell'_{n+1} = |g'_{p,q}(\zeta)|\,(w' - w'_n)$. -/
theorem exists_deriv_gwGameMap_bondLoseByTrans_sub (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q) {n : ℕ}
    (hlt : bondWinByTrans χ p q n < bondWinTrans χ p q) :
    ∃ ζ ∈ Ioo (bondWinByTrans χ p q n) (bondWinTrans χ p q),
      bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1) =
        |deriv (gwGameMap χ p q) ζ| * (bondWinTrans χ p q - bondWinByTrans χ p q n) := by
  have hw'_mem := bondWinTrans_mem_Ioo χ hχ0 hpq
  have hwn_mem := bondWinByTrans_mem_Icc χ hpq n
  have hsub : Icc (bondWinByTrans χ p q n) (bondWinTrans χ p q) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hwn_mem.1 hw'_mem.2.le
  have hcont : ContinuousOn (gwGameMap χ p q)
      (Icc (bondWinByTrans χ p q n) (bondWinTrans χ p q)) :=
    (continuousOn_gwGameMap_Icc χ p q).mono hsub
  have hdiff : DifferentiableOn ℝ (gwGameMap χ p q)
      (Ioo (bondWinByTrans χ p q n) (bondWinTrans χ p q)) := fun x hx ↦
    (analyticOnNhd_gwGameMap χ p q x
      ⟨by linarith [hwn_mem.1, hx.1], hx.2.trans hw'_mem.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨ζ, hζ, hslope⟩ := exists_deriv_eq_slope (gwGameMap χ p q) hlt hcont hdiff
  have hζ_Ioo : ζ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hwn_mem.1 hζ.1, hζ.2.trans hw'_mem.2⟩
  have hneg : deriv (gwGameMap χ p q) ζ < 0 := deriv_gwGameMap_neg χ hχ0 hpq hζ_Ioo
  have hne : bondWinTrans χ p q - bondWinByTrans χ p q n ≠ 0 := sub_ne_zero.mpr hlt.ne'
  refine ⟨ζ, hζ, ?_⟩
  rw [bondLoseTrans_sub_bondLoseByTrans_succ χ hpq n, abs_of_neg hneg, hslope]
  field_simp [hne]
  ring

/-- Exponential decay and summability of the transformed tails $w' - w'_n$ and $\ell' - \ell'_n$
when $|g'_{p,q}(w')| < 1$ and $\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} < 1$. -/
theorem summable_bondWinTrans_sub_and_bondLoseTrans_sub (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hderiv₁ : |deriv (gwGameMap χ p q) (bondWinTrans χ p q)| < 1)
    (hderiv₂ : deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) < 1) :
    Summable (fun n : ℕ ↦ bondWinTrans χ p q - bondWinByTrans χ p q n) ∧
      Summable (fun n : ℕ ↦ bondLoseTrans χ p q - bondLoseByTrans χ p q n) := by
  have hw' : bondWinTrans χ p q ∈ Ioo (0 : ℝ) 1 := bondWinTrans_mem_Ioo χ hχ0 hpq
  let α := deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q)
  let β := |deriv (gwGameMap χ p q) (bondWinTrans χ p q)|
  have hα_pos : 0 < α := deriv_gwGameMap_iter_two_pos χ hχ0 hpq hw'
  let r : ℝ := (1 + max α β) / 2
  have hr_pos : 0 < r := by
    have : 0 < max α β := lt_max_of_lt_left hα_pos
    dsimp [r]; linarith
  have hr_lt : r < 1 := by
    have : max α β < 1 := max_lt hderiv₂ hderiv₁
    dsimp [r]; linarith
  have hα_lt_r : α < r := by
    have : max α β < 1 := max_lt hderiv₂ hderiv₁
    have : α ≤ max α β := le_max_left α β
    dsimp [r]; linarith
  have hβ_lt_r : β < r := by
    have : max α β < 1 := max_lt hderiv₂ hderiv₁
    have : β ≤ max α β := le_max_right α β
    dsimp [r]; linarith
  have hcont₂ : ContinuousAt (deriv ((gwGameMap χ p q)^[2])) (bondWinTrans χ p q) :=
    ((analyticOnNhd_gwGameMap_iter_two χ hχ0 hpq).deriv_of_isOpen isOpen_Ioo
      (bondWinTrans χ p q) hw').continuousAt
  have hcont₁ : ContinuousAt (fun x ↦ |deriv (gwGameMap χ p q) x|) (bondWinTrans χ p q) :=
    ((analyticOnNhd_gwGameMap χ p q).deriv_of_isOpen isOpen_Ioo (bondWinTrans χ p q)
      ⟨by linarith [hw'.1], hw'.2⟩).continuousAt.abs
  have hev₂ : ∀ᶠ x in 𝓝 (bondWinTrans χ p q), deriv ((gwGameMap χ p q)^[2]) x < r :=
    hcont₂.eventually (gt_mem_nhds hα_lt_r)
  have hev₁ : ∀ᶠ x in 𝓝 (bondWinTrans χ p q), |deriv (gwGameMap χ p q) x| < r :=
    hcont₁.eventually (gt_mem_nhds hβ_lt_r)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hev₂.and hev₁)
  have htend : Filter.Tendsto (bondWinByTrans χ p q) Filter.atTop (𝓝 (bondWinTrans χ p q)) :=
    (bondWinByProb_tendsto χ hpq).2.2.2.2.1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
  let a : ℕ → ℝ := fun n ↦ bondWinTrans χ p q - bondWinByTrans χ p q n
  let b : ℕ → ℝ := fun n ↦ bondLoseTrans χ p q - bondLoseByTrans χ p q n
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    sub_nonneg.mpr (bondWinByTrans_le_bondWinTrans χ hpq n)
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n ↦
    sub_nonneg.mpr (bondLoseByTrans_le_bondLoseTrans χ hpq n)
  have hstep_a : ∀ n ≥ N, a (n + 2) ≤ r * a n := fun n hn ↦ by
    rcases eq_or_lt_of_le (bondWinByTrans_le_bondWinTrans χ hpq n) with heq | hlt
    · have ha0 : a n = 0 := sub_eq_zero.mpr heq.symm
      have hle2 : bondWinTrans χ p q ≤ bondWinByTrans χ p q (n + 2) := by
        rw [← heq]
        have hmono := (bondWinByProb_tendsto χ hpq).1 (Nat.le_add_right n 2)
        rw [bondWinByTrans_def, bondWinByTrans_def]
        linarith [mul_le_mul_of_nonneg_left hmono hpq.safe_nonneg]
      have ha2 : a (n + 2) = 0 :=
        sub_eq_zero.mpr (le_antisymm hle2 (bondWinByTrans_le_bondWinTrans χ hpq (n + 2)))
      rw [ha2, ha0, mul_zero]
    · obtain ⟨ξ, hξ, heq⟩ := exists_deriv_iter_two_bondWinByTrans_sub χ hχ0 hpq hlt
      have hdist_wn : dist (bondWinByTrans χ p q n) (bondWinTrans χ p q) < δ := hN n hn
      have hdist_ξ : dist ξ (bondWinTrans χ p q) < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff] at hdist_wn ⊢
        exact ⟨by linarith [hdist_wn.1, hdist_wn.2, hξ.1, hξ.2],
          by linarith [hdist_wn.1, hdist_wn.2, hξ.1, hξ.2]⟩
      have hd_lt : deriv ((gwGameMap χ p q)^[2]) ξ < r := (hball hdist_ξ).1
      dsimp only [a]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hd_lt.le (sub_nonneg.mpr hlt.le)
  have hstep_b : ∀ n ≥ N, b (n + 1) ≤ r * a n := fun n hn ↦ by
    rcases eq_or_lt_of_le (bondWinByTrans_le_bondWinTrans χ hpq n) with heq | hlt
    · have ha0 : a n = 0 := sub_eq_zero.mpr heq.symm
      have hb0 : b (n + 1) = 0 := by
        dsimp only [b]
        rw [bondLoseTrans_sub_bondLoseByTrans_succ χ hpq n, heq, sub_self]
      rw [hb0, ha0, mul_zero]
    · obtain ⟨ζ, hζ, heq⟩ := exists_deriv_gwGameMap_bondLoseByTrans_sub χ hχ0 hpq hlt
      have hdist_wn : dist (bondWinByTrans χ p q n) (bondWinTrans χ p q) < δ := hN n hn
      have hdist_ζ : dist ζ (bondWinTrans χ p q) < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff] at hdist_wn ⊢
        exact ⟨by linarith [hdist_wn.1, hdist_wn.2, hζ.1, hζ.2],
          by linarith [hdist_wn.1, hdist_wn.2, hζ.1, hζ.2]⟩
      have hd_lt : |deriv (gwGameMap χ p q) ζ| < r := (hball hdist_ζ).2
      dsimp only [b, a]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hd_lt.le (sub_nonneg.mpr hlt.le)
  let s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hs_lt : s < 1 := by nlinarith [hs_sq, hs_pos, hr_lt]
  let C : ℝ := max (a N) (a (N + 1) / s)
  have hrec : ∀ m : ℕ, a (N + m) ≤ C * s ^ m ∧ a (N + m + 1) ≤ C * s ^ (m + 1) := fun m ↦ by
    induction m with
    | zero =>
      dsimp only [C]
      refine ⟨by rw [Nat.add_zero, pow_zero, mul_one]; exact le_max_left _ _, ?_⟩
      conv_lhs => rw [Nat.add_zero, ← div_mul_cancel₀ (a (N + 1)) hs_pos.ne']
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs_pos.le
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h1 : a (N + (m + 1) + 1) = a (N + m + 2) := by ring_nf
      rw [h1]
      calc a (N + m + 2)
          ≤ r * a (N + m) := hstep_a (N + m) (Nat.le_add_right N m)
        _ ≤ r * (C * s ^ m) := mul_le_mul_of_nonneg_left ih.1 hr_pos.le
        _ = C * s ^ (m + 2) := by rw [← hs_sq]; ring
  have hsa_shift : Summable (fun m : ℕ ↦ a (N + m)) :=
    Summable.of_nonneg_of_le (fun m ↦ ha_nn (N + m)) (fun m ↦ (hrec m).1)
      ((summable_geometric_of_lt_one hs_pos.le hs_lt).mul_left C)
  have hsa : Summable a := by
    rw [← summable_nat_add_iff N]
    simpa [Nat.add_comm] using hsa_shift
  have hsb_shift : Summable (fun m : ℕ ↦ b (m + (N + 1))) :=
    Summable.of_nonneg_of_le (fun m ↦ hb_nn (m + (N + 1)))
      (fun m ↦ by
        have heq : m + (N + 1) = (N + m) + 1 := by omega
        rw [heq, Nat.add_comm N m]
        exact hstep_b (m + N) (Nat.le_add_left N m))
      (((summable_nat_add_iff N).mpr hsa).mul_left r)
  have hsb : Summable b := (summable_nat_add_iff (N + 1)).mp hsb_shift
  exact ⟨hsa, hsb⟩

/-- Finite expected duration of the bond percolation game under zero draw probability and strict
contraction bounds $|g'_{p,q}(w')| < 1$ and $\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} < 1$. -/
theorem expected_bondDuration_lt_top_of_abs_deriv_lt_one (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0)
    (hderiv₁ : |deriv (gwGameMap χ p q) (bondWinTrans χ p q)| < 1)
    (hderiv₂ : deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) < 1) :
    ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) < ⊤ ∧
      Integrable (fun x ↦ (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal) (bondGameMeasure χ p q) := by
  obtain ⟨hsW, hsL⟩ :=
    summable_bondWinTrans_sub_and_bondLoseTrans_sub χ hχ0 hpq hderiv₁ hderiv₂
  obtain ⟨hlt, hint, _⟩ := integral_bondDuration_eq_of_summable χ hpq hdraw hsW hsL
  exact ⟨hlt, hint⟩

/-- Finite expected duration of the bond percolation game on $T_\chi$: whenever the probability of
draw is $0$ and both $g'_{p,q}(w') < 1$ and $\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} < 1$, the
expected duration $\mathbb{E}[\mathcal{T}]$ is finite. -/
theorem expected_bondDuration_lt_top (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0)
    (hderiv₁ : deriv (gwGameMap χ p q) (bondWinTrans χ p q) < 1)
    (hderiv₂ : deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) < 1) :
    ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) < ⊤ ∧
      Integrable (fun x ↦ (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal) (bondGameMeasure χ p q) := by
  have hsq := deriv_gwGameMap_iter_two_eq_sq_of_bondDrawProb_eq_zero χ hχ0 hpq hdraw
  have habs : |deriv (gwGameMap χ p q) (bondWinTrans χ p q)| < 1 :=
    abs_lt.mpr ⟨by nlinarith [hsq, hderiv₂], hderiv₁⟩
  exact expected_bondDuration_lt_top_of_abs_deriv_lt_one χ hχ0 hpq hdraw habs hderiv₂

/-- Streamlined criterion for finite expected duration: in the zero-draw regime, the single
condition $\frac{d}{dx} g_{p,q}^{(2)}(x)\big|_{x=w'} < 1$ suffices for $\mathbb{E}[\mathcal{T}] <
\infty$. -/
theorem expected_bondDuration_lt_top_of_iter_two_deriv_lt_one (χ : Measure ℕ)
    [IsProbabilityMeasure χ] (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0)
    (hderiv₂ : deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) < 1) :
    ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞) ∂(bondGameMeasure χ p q) < ⊤ ∧
      Integrable (fun x ↦ (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal) (bondGameMeasure χ p q) :=
  expected_bondDuration_lt_top χ hχ0 hpq hdraw
    ((deriv_gwGameMap_neg χ hχ0 hpq (bondWinTrans_mem_Ioo χ hχ0 hpq)).trans zero_lt_one) hderiv₂

/-- Exact Bochner expectation formula for the optimal duration of the bond percolation game under
zero draw probability and strict derivative bounds at $w'$. -/
theorem integral_bondDuration_eq (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hχ0 : χ.real {0} < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hdraw : bondDrawProb χ p q = 0)
    (hderiv₁ : deriv (gwGameMap χ p q) (bondWinTrans χ p q) < 1)
    (hderiv₂ : deriv ((gwGameMap χ p q)^[2]) (bondWinTrans χ p q) < 1) :
    ∫ x, (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal ∂(bondGameMeasure χ p q) =
      1 + (1 - p - q)⁻¹ *
          (∑' n : ℕ, (bondWinTrans χ p q - bondWinByTrans χ p q (n + 1))) +
        (1 - p - q)⁻¹ *
          (∑' n : ℕ, (bondLoseTrans χ p q - bondLoseByTrans χ p q (n + 1))) := by
  have hsq := deriv_gwGameMap_iter_two_eq_sq_of_bondDrawProb_eq_zero χ hχ0 hpq hdraw
  have habs : |deriv (gwGameMap χ p q) (bondWinTrans χ p q)| < 1 :=
    abs_lt.mpr ⟨by nlinarith [hsq, hderiv₂], hderiv₁⟩
  obtain ⟨hsW, hsL⟩ :=
    summable_bondWinTrans_sub_and_bondLoseTrans_sub χ hχ0 hpq habs hderiv₂
  exact (integral_bondDuration_eq_of_summable χ hpq hdraw hsW hsL).2.2

/-! ### 5. Concrete non-vacuity benchmark on the binary tree $T_2$ -/

/-- Admissibility of the concrete parameter pair $(p, q) = (1/2, 1/4)$. -/
theorem memGameParams_half_quarter : MemGameParams (1 / 2 : ℝ) (1 / 4 : ℝ) := by
  rw [memGameParams_iff]
  norm_num

private lemma measureReal_dirac_two_zero_lt_one : (Measure.dirac (2 : ℕ)).real {0} < 1 := by
  simp [Measure.real]

/-- Explicit formula $g_{1/2,1/4}(x) = \frac{3}{4} - \frac{1}{4} x^2$ on the binary tree $T_2$. -/
theorem gwGameMap_dirac_two_half_quarter (x : ℝ) :
    gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) x = 3 / 4 - (1 / 4) * x ^ 2 := by
  rw [gwGameMap_apply, TauCeti.Probability.pgf_def, integral_dirac, id_eq]
  ring

/-- Explicit derivative $g'_{1/2,1/4}(x) = -\frac{1}{2} x$ on the binary tree $T_2$. -/
theorem deriv_gwGameMap_dirac_two_half_quarter (x : ℝ) :
    deriv (gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)) x = -(1 / 2) * x := by
  have hfun : gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) =
      fun t : ℝ ↦ 3 / 4 - (1 / 4) * t ^ 2 := funext gwGameMap_dirac_two_half_quarter
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ 3 / 4 - (1 / 4) * t ^ 2) (-(1 / 2) * x) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    convert (hpow.const_mul (1 / 4 : ℝ)).const_sub (3 / 4 : ℝ) using 1
    ring
  exact hd.deriv

/-- Derivative formula and uniform upper bound $\frac{d}{dx} g_{1/2,1/4}^{(2)}(x) \le \frac{3}{16}$
across $x \in (0, 1)$ on the binary tree $T_2$. -/
theorem deriv_gwGameMap_iter_two_dirac_two_half_quarter_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv ((gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4))^[2]) x ≤ 3 / 16 := by
  let g := gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)
  have hd1 : HasDerivAt g (-(1 / 2) * x) x := by
    rw [← deriv_gwGameMap_dirac_two_half_quarter x]
    exact (analyticOnNhd_gwGameMap (Measure.dirac 2) (1 / 2) (1 / 4) x
      ⟨by linarith [hx.1], hx.2⟩).differentiableAt.hasDerivAt
  have hgx_mem : g x ∈ Ioo (0 : ℝ) 1 :=
    mapsTo_gwGameMap_Ioo (Measure.dirac 2) measureReal_dirac_two_zero_lt_one
      memGameParams_half_quarter hx
  have hd2 : HasDerivAt g (-(1 / 2) * g x) (g x) := by
    rw [← deriv_gwGameMap_dirac_two_half_quarter (g x)]
    exact (analyticOnNhd_gwGameMap (Measure.dirac 2) (1 / 2) (1 / 4) (g x)
      ⟨by linarith [hgx_mem.1], hgx_mem.2⟩).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (g^[2]) ((-(1 / 2) * g x) * (-(1 / 2) * x)) x := hd2.comp x hd1
  rw [hcomp.deriv]
  have hgx_eq : g x = 3 / 4 - (1 / 4) * x ^ 2 := gwGameMap_dirac_two_half_quarter x
  rw [hgx_eq]
  nlinarith [hx.1, hx.2, sq_nonneg x]

/-- On the binary tree $T_2$ at $(p, q) = (1/2, 1/4)$, the draw probability is $0$ and the
transformed winning probability equals $\sqrt{7} - 2$. -/
theorem bondDrawProb_and_bondWinTrans_dirac_two_half_quarter :
    bondDrawProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) = 0 ∧
      bondWinTrans (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) = Real.sqrt 7 - 2 := by
  have hχ0 := measureReal_dirac_two_zero_lt_one
  have hpq := memGameParams_half_quarter
  have hdraw : bondDrawProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) = 0 :=
    bondDrawProb_eq_zero_of_deriv_le_one (Measure.dirac 2) hχ0 hpq fun x hx ↦
      (deriv_gwGameMap_iter_two_dirac_two_half_quarter_le hx).trans (by norm_num)
  refine ⟨hdraw, ?_⟩
  have hrt_mem : Real.sqrt 7 - 2 ∈ Icc (0 : ℝ) 1 := by
    have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
    exact ⟨by nlinarith, by nlinarith⟩
  have hrt_fix : gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) (Real.sqrt 7 - 2) =
      Real.sqrt 7 - 2 := by
    rw [gwGameMap_dirac_two_half_quarter]
    have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [(bondDrawProb_eq_zero_iff_fixedPoint_gwGameMap (Measure.dirac 2) hχ0 hpq).mp hdraw]
  exact (gwFixedPoint_unique (Measure.dirac 2) hχ0 hpq hrt_mem hrt_fix).symm

/-- Concrete intended-domain verification on the binary tree $T_2$ with $(p, q) = (1/2, 1/4)$:
all hypotheses of `expected_bondDuration_lt_top` hold simultaneously, both players have strictly
positive winning probabilities, and the expected game duration is finite. -/
theorem expected_bondDuration_lt_top_dirac_two :
    MemGameParams (1 / 2 : ℝ) (1 / 4 : ℝ) ∧
      (Measure.dirac (2 : ℕ)).real {0} < 1 ∧
      bondDrawProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) = 0 ∧
      0 < bondWinProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) ∧
      0 < bondLoseProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) ∧
      deriv (gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4))
        (bondWinTrans (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)) < 1 ∧
      deriv ((gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4))^[2])
        (bondWinTrans (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)) < 1 ∧
      ∫⁻ x, (bondDuration x.1 x.2 [] : ℝ≥0∞)
        ∂(bondGameMeasure (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)) < ⊤ ∧
      Integrable (fun x ↦ (bondDuration x.1 x.2 [] : ℝ≥0∞).toReal)
        (bondGameMeasure (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)) := by
  have hpq := memGameParams_half_quarter
  have hχ0 := measureReal_dirac_two_zero_lt_one
  obtain ⟨hdraw, hw'eq⟩ := bondDrawProb_and_bondWinTrans_dirac_two_half_quarter
  have hw'_mem : bondWinTrans (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) ∈ Ioo (0 : ℝ) 1 :=
    bondWinTrans_mem_Ioo (Measure.dirac 2) hχ0 hpq
  have hd1 : deriv (gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4))
      (bondWinTrans (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)) < 1 := by
    rw [deriv_gwGameMap_dirac_two_half_quarter]
    linarith [hw'_mem.1]
  have hd2 : deriv ((gwGameMap (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4))^[2])
      (bondWinTrans (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)) < 1 :=
    (deriv_gwGameMap_iter_two_dirac_two_half_quarter_le hw'_mem).trans_lt (by norm_num)
  have hexp := expected_bondDuration_lt_top (Measure.dirac 2) hχ0 hpq hdraw hd1 hd2
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hnn7 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
  have hw_pos : 0 < bondWinProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) := by
    have hdef := bondWinTrans_def (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)
    rw [hw'eq] at hdef
    nlinarith
  have hl_pos : 0 < bondLoseProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) := by
    have hsum : bondWinProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) +
        bondLoseProb (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4) = 1 := by
      linarith [(bondWinByProb_tendsto (Measure.dirac 2) hpq).2.2.2.2.2.2.2.2.2, hdraw]
    have hdef := bondWinTrans_def (Measure.dirac (2 : ℕ)) (1 / 2) (1 / 4)
    rw [hw'eq] at hdef
    nlinarith
  exact ⟨hpq, hχ0, hdraw, hw_pos, hl_pos, hd1, hd2, hexp.1, hexp.2⟩

end Papers.arxiv_2303_11402
