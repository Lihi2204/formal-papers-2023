module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puck te Rietmole, Marc Uetz, "Sequencing
   Stochastic Jobs with a Single Sample", arXiv:2308.11461 (v1),
   https://arxiv.org/abs/2308.11461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11461.Defs

import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Joint-Measure Expectations, WSEPT Bounds, `RND`, and `SAM`

This module formalizes the general probabilistic properties from Sections 1–3 of Puck te Rietmole
and Marc Uetz, *Sequencing Stochastic Jobs with a Single Sample* (`arXiv:2308.11461v1`), inside
`namespace Papers.«arxiv-2308.11461»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.11461».cost_eq_sum_scheduleCost`,
  `Papers.«arxiv-2308.11461».cost_eq_diag_add_upperTri`: expected cost expansion via coordinate
  expectations under the joint product law $\bigotimes_j P_j$ and pairwise ordering probabilities
  $\mathbb{P}[\Pi : j \to k]$.
* `Papers.«arxiv-2308.11461».optCost_le_cost`, `Papers.«arxiv-2308.11461».cost_le_maxCost`:
  Rothkopf's WSEPT optimality bounds $L_I \le \mathrm{cost}_I(\Pi) \le H_I$ for all static list
  scheduling policies $\Pi$.
* `Papers.«arxiv-2308.11461».probOrder_RND`, `Papers.«arxiv-2308.11461».cost_RND_eq_univ_avg`:
  pairwise ordering probabilities $\mathbb{P}[\mathrm{RND} : j \to k] = 1/2$ ($j \neq k$) and
  uniform permutation average formula for $\mathrm{cost}_I(\mathrm{RND})$.
* `Papers.«arxiv-2308.11461».probOrder_SAM_eq_prod_measure_real`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_eq_prod_le_real`,
  `Papers.«arxiv-2308.11461».nullSingletonClass_of_hasDensity`: exact pairwise ordering probability
  reduction for $\mathrm{SAM}$ via two-coordinate marginal projection of `I.jointMeasure` onto
  $P_j \otimes P_k$, including tie elimination under `NullSingletonClass` and `HasDensity`.

## Source correspondence

* Sections 1–2 (`OneSample.tex`, lines 110–164): WSEPT optimality (Rothkopf 1966), offline optimum
  $\mathbb{E}[\mathrm{WSPT}(p)]$, and single-sample algorithm `SAM` (Definition 2.1).
* Section 2, Definition 2.3 & Section 3 (`OneSample.tex`, lines 195–197, 222–230): uniform random
  adversary `RND`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2308_11461

/-! ### Part 1: Joint-Measure Expectations and Rothkopf's WSEPT Theorem -/

/-- Off-diagonal double sum over $k \neq j$ grouped into upper-triangular pairs $j < k$. -/
private theorem sum_offDiag_eq_upperTri {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), F j k) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k), (F j k + F k j) := by
  have hsplit : ∀ j : Fin n, (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), F j k) =
      (∑ k ∈ Finset.univ.filter (fun k ↦ j < k), F j k) +
        ∑ k ∈ Finset.univ.filter (fun k ↦ k < j), F j k := fun j ↦ by
    have hunion : Finset.univ.filter (fun k : Fin n ↦ k ≠ j) =
        Finset.univ.filter (fun k : Fin n ↦ j < k) ∪
          Finset.univ.filter (fun k : Fin n ↦ k < j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_iff_lt_or_gt,
        or_comm]
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n ↦ j < k))
        (Finset.univ.filter (fun k : Fin n ↦ k < j)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1; simp_rw [Finset.sum_filter]; exact Finset.sum_comm

/-- Each coordinate evaluation `p ↦ p k` is integrable against `I.jointMeasure`. -/
theorem integrable_eval_jointMeasure {n : ℕ} (I : Instance n) (k : Fin n) :
    Integrable (fun p : Fin n → ℝ ↦ p k) I.jointMeasure := by
  have := I.isProb
  have mp : MeasurePreserving (Function.eval k) I.jointMeasure (I.P k) := by
    rw [Instance.jointMeasure_def]
    exact MeasureTheory.measurePreserving_eval I.P k
  exact mp.integrable_comp_of_integrable (I.mean_integrable k)

/-- The expectation of coordinate `p k` under `I.jointMeasure` equals `I.expectedProcTime k`. -/
theorem integral_eval_jointMeasure {n : ℕ} (I : Instance n) (k : Fin n) :
    ∫ p : Fin n → ℝ, p k ∂I.jointMeasure = I.expectedProcTime k := by
  have := I.isProb
  have mp : MeasurePreserving (Function.eval k) I.jointMeasure (I.P k) := by
    rw [Instance.jointMeasure_def]
    exact MeasureTheory.measurePreserving_eval I.P k
  rw [Instance.expectedProcTime_apply]
  have h := integral_map_of_stronglyMeasurable (μ := I.jointMeasure) (φ := Function.eval k)
    (measurable_pi_apply k) (stronglyMeasurable_id : StronglyMeasurable (id : ℝ → ℝ))
  rw [mp.map_eq] at h
  exact h.symm

/-- For every fixed permutation $\sigma$, `p ↦ scheduleCost I.w p σ` is integrable against
`I.jointMeasure`. -/
theorem integrable_scheduleCost_jointMeasure {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) :
    Integrable (fun p : Fin n → ℝ ↦ scheduleCost I.w p σ) I.jointMeasure := by
  simp_rw [scheduleCost_apply, completionTime_apply, Finset.mul_sum]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  refine integrable_finsetSum _ fun k _ ↦ ?_
  exact (integrable_eval_jointMeasure I k).const_mul (I.w j)

/-- For every fixed permutation $\sigma$, the expected schedule cost
$\mathbb{E}_{p \sim P}[\mathrm{scheduleCost}(w, p, \sigma)]$ equals
$\mathrm{scheduleCost}(w, \mathbb{E}[P], \sigma)$. -/
theorem integral_scheduleCost_jointMeasure {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) :
    ∫ p : Fin n → ℝ, scheduleCost I.w p σ ∂I.jointMeasure =
      scheduleCost I.w I.expectedProcTime σ := by
  simp_rw [scheduleCost_apply, completionTime_apply, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (integrable_eval_jointMeasure I k).const_mul (I.w j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (integrable_eval_jointMeasure I k).const_mul (I.w j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_eval_jointMeasure I k]

/-- The offline WSPT cost `wsptCost I.w p` is integrable against `I.jointMeasure`. -/
theorem integrable_wsptCost_jointMeasure {n : ℕ} (I : Instance n) :
    Integrable (fun p : Fin n → ℝ ↦ wsptCost I.w p) I.jointMeasure := by
  have hmeas : Measurable (fun p : Fin n → ℝ ↦ wsptCost I.w p) := by
    have heq : (fun p : Fin n → ℝ ↦ wsptCost I.w p) = fun p ↦
        ∑ σ : Equiv.Perm (Fin n),
          ({p' : Fin n → ℝ | wsptPerm I.w p' = σ}).indicator (fun q ↦ scheduleCost I.w q σ) p := by
      ext p
      rw [wsptCost_def]
      rw [← Set.indicator_of_mem (show p ∈ {p' : Fin n → ℝ | wsptPerm I.w p' = wsptPerm I.w p}
        from rfl) (fun q ↦ scheduleCost I.w q (wsptPerm I.w p))]
      exact (Finset.sum_eq_single_of_mem
        (f := fun σ : Equiv.Perm (Fin n) ↦
          ({p' : Fin n → ℝ | wsptPerm I.w p' = σ}).indicator (fun q ↦ scheduleCost I.w q σ) p)
        (wsptPerm I.w p) (Finset.mem_univ _) fun σ _ hne ↦
        Set.indicator_of_notMem (fun (hmem : wsptPerm I.w p = σ) ↦ hne hmem.symm) _).symm
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    refine Measurable.indicator ?_ (measurableSet_wsptPerm_eq I.w σ)
    simp_rw [scheduleCost_apply, completionTime_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
  have hbound : Integrable (fun p : Fin n → ℝ ↦ ∑ σ : Equiv.Perm (Fin n), ‖scheduleCost I.w p σ‖)
      I.jointMeasure :=
    integrable_finsetSum Finset.univ fun σ _ ↦ (integrable_scheduleCost_jointMeasure I σ).norm
  refine hbound.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [wsptCost_def]
  exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin n) ↦ ‖scheduleCost I.w p σ‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (wsptPerm I.w p))

/-- Expected cost $\mathrm{cost}_I(\Pi)$ as the expectation over $\sigma \sim \Pi(I)$ of the
deterministic schedule cost at the expected processing times $\mathbb{E}[P]$. -/
theorem cost_eq_sum_scheduleCost {n : ℕ} (I : Instance n) (A : Algorithm n) :
    cost I A =
      ∑ σ : Equiv.Perm (Fin n), (A.dist I σ).toReal * scheduleCost I.w I.expectedProcTime σ := by
  rw [cost_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_scheduleCost_jointMeasure I σ]

/-- Off-diagonal pairwise probability expansion of expected cost $\mathrm{cost}_I(\Pi)$. -/
theorem cost_eq_diag_add_offDiag {n : ℕ} (I : Instance n) (A : Algorithm n) :
    cost I A = (∑ j : Fin n, I.w j * I.expectedProcTime j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
        A.probOrder I k j * (I.w j * I.expectedProcTime k) := by
  rw [cost_eq_sum_scheduleCost]
  simp_rw [scheduleCost_apply, completionTime_apply, Finset.mul_sum]
  have hstep1 :
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
          (A.dist I σ).toReal * (I.w j * ∑ k ∈ Finset.univ.filter (fun k ↦ σ.symm k ≤ σ.symm j),
            I.expectedProcTime k)) =
        ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
          ((A.dist I σ).toReal * (I.w j * I.expectedProcTime j) +
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j),
              if σ.symm k < σ.symm j then
                (A.dist I σ).toReal * (I.w j * I.expectedProcTime k)
              else 0) := by
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [le_refl, ↓reduceIte, mul_add, ← Finset.filter_ne']
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : σ.symm k ≠ σ.symm j := σ.symm.injective.ne (Finset.mem_filter.mp hk).2
    simp [le_iff_lt_or_eq, hne]
  simp_rw [← Finset.mul_sum] at hstep1 ⊢
  rw [hstep1, Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [A.sum_toReal_dist_eq_one I, one_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algorithm.probOrder_def, Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring

/-- Upper-triangular decomposition of expected cost $\mathrm{cost}_I(\Pi)$ over pairs $j < k$. -/
theorem cost_eq_diag_add_upperTri {n : ℕ} (I : Instance n) (A : Algorithm n) :
    cost I A = (∑ j : Fin n, I.w j * I.expectedProcTime j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        (A.probOrder I j k * (I.w k * I.expectedProcTime j) +
          A.probOrder I k j * (I.w j * I.expectedProcTime k)) := by
  rw [cost_eq_diag_add_offDiag, sum_offDiag_eq_upperTri]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- When jobs are ordered in WSEPT order ($w_j / \mathbb{E}[P_j]$ non-increasing), $L_I$ is given by
the identity schedule cost. -/
theorem optCost_eq_of_antitone_ratio {n : ℕ} (I : Instance n)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j)) :
    optCost I = (∑ j : Fin n, I.w j * I.expectedProcTime j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k), I.w k * I.expectedProcTime j := by
  rw [optCost_def,
    wsptCost_eq_scheduleCost_one_of_antitone_ratio I.w_pos I.expectedProcTime_pos h_wspt,
    scheduleCost_one]

/-- When jobs are ordered in WSEPT order ($w_j / \mathbb{E}[P_j]$ non-increasing), $H_I$ is given by
the reverse schedule cost. -/
theorem maxCost_eq_of_antitone_ratio {n : ℕ} (I : Instance n)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j)) :
    maxCost I = (∑ j : Fin n, I.w j * I.expectedProcTime j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k), I.w j * I.expectedProcTime k := by
  rw [maxCost_def,
    maxScheduleCost_eq_scheduleCost_revPerm_of_antitone_ratio I.w_pos I.expectedProcTime_pos h_wspt,
    scheduleCost_revPerm]

/-- When jobs are ordered in WSEPT order, the excess expected cost $\mathrm{cost}_I(\Pi) - L_I$ is
$\sum_{j < k} \mathbb{P}[\Pi : k \to j] (w_j \mathbb{E}[P_k] - w_k \mathbb{E}[P_j])$. -/
theorem cost_sub_optCost_of_antitone_ratio {n : ℕ} (I : Instance n) (A : Algorithm n)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j)) :
    cost I A - optCost I = ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      A.probOrder I k j * (I.w j * I.expectedProcTime k - I.w k * I.expectedProcTime j) := by
  rw [cost_eq_diag_add_upperTri, optCost_eq_of_antitone_ratio I h_wspt, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsum := A.probOrder_add_probOrder_eq_one I (Finset.mem_filter.mp hk).2.ne
  have hj : A.probOrder I j k = 1 - A.probOrder I k j := by linarith
  rw [hj]; ring

/-- When jobs are ordered in WSEPT order, $H_I - L_I$ is the sum over pairs $j < k$ of
$(w_j \mathbb{E}[P_k] - w_k \mathbb{E}[P_j])$. -/
theorem maxCost_sub_optCost_of_antitone_ratio {n : ℕ} (I : Instance n)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j)) :
    maxCost I - optCost I = ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      (I.w j * I.expectedProcTime k - I.w k * I.expectedProcTime j) := by
  rw [maxCost_eq_of_antitone_ratio I h_wspt, optCost_eq_of_antitone_ratio I h_wspt,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_sub_distrib]

/-- Rothkopf's WSEPT optimality lower bound: $L_I \le \mathrm{cost}_I(\Pi)$ for every policy
$\Pi$. -/
theorem optCost_le_cost {n : ℕ} (I : Instance n) (A : Algorithm n) : optCost I ≤ cost I A := by
  rw [cost_eq_sum_scheduleCost, optCost_def]
  calc
    wsptCost I.w I.expectedProcTime =
        (∑ σ : Equiv.Perm (Fin n), (A.dist I σ).toReal) * wsptCost I.w I.expectedProcTime := by
      rw [A.sum_toReal_dist_eq_one I, one_mul]
    _ = ∑ σ : Equiv.Perm (Fin n), (A.dist I σ).toReal * wsptCost I.w I.expectedProcTime :=
      Finset.sum_mul ..
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        (A.dist I σ).toReal * scheduleCost I.w I.expectedProcTime σ :=
      Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
        (wsptCost_le_scheduleCost I.w_pos I.expectedProcTime σ) ENNReal.toReal_nonneg

/-- Upper bound on expected cost: $\mathrm{cost}_I(\Pi) \le H_I$ for every policy $\Pi$. -/
theorem cost_le_maxCost {n : ℕ} (I : Instance n) (A : Algorithm n) : cost I A ≤ maxCost I := by
  rw [cost_eq_sum_scheduleCost, maxCost_def]
  calc
    (∑ σ : Equiv.Perm (Fin n), (A.dist I σ).toReal * scheduleCost I.w I.expectedProcTime σ)
        ≤ ∑ σ : Equiv.Perm (Fin n),
          (A.dist I σ).toReal * maxScheduleCost I.w I.expectedProcTime :=
      Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
        (scheduleCost_le_maxScheduleCost I.w_pos I.expectedProcTime σ) ENNReal.toReal_nonneg
    _ = (∑ σ : Equiv.Perm (Fin n), (A.dist I σ).toReal) *
          maxScheduleCost I.w I.expectedProcTime := (Finset.sum_mul ..).symm
    _ = maxScheduleCost I.w I.expectedProcTime := by
      rw [A.sum_toReal_dist_eq_one I, one_mul]

/-- Pairwise ordering probability of a deterministic algorithm outputting permutation `σ I`. -/
theorem probOrder_pure {n : ℕ} (σ : Instance n → Equiv.Perm (Fin n)) (I : Instance n)
    {j k : Fin n} :
    ({ dist := fun I ↦ PMF.pure (σ I) } : Algorithm n).probOrder I j k =
      if (σ I).symm j < (σ I).symm k then 1 else 0 := by
  rw [Algorithm.probOrder_def, Finset.sum_filter]
  dsimp only
  simp only [PMF.pure_apply]
  rw [Finset.sum_eq_single (σ I)
    (fun τ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : (σ I).symm j < (σ I).symm k <;> simp [h]

/-! ### Part 2: Uniform Randomization `RND` and Single-Sample `SAM` Characterization -/

/-- For any distinct jobs $j \neq k$, left-multiplication by `Equiv.swap j k` gives a bijection
between permutations ordering $j$ before $k$ and permutations ordering $k$ before $j$. -/
theorem card_perm_lt_eq_card_perm_gt {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm k < σ.symm j)).card := by
  refine Finset.card_bij (fun σ _ ↦ Equiv.swap j k * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_def,
      Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_def, hjk.symm, ↓reduceIte]
    exact (Finset.mem_filter.mp hσ).2
  · intro σ hσ
    refine ⟨Equiv.swap j k * σ, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_def,
      Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact (Finset.mem_filter.mp hσ).2

/-- Under the uniform random schedule $\mathrm{RND}$, distinct jobs $j \neq k$ satisfy
$\mathbb{P}[\mathrm{RND} : j \to k] = 1/2$. -/
theorem probOrder_RND {n : ℕ} (I : Instance n) {j k : Fin n} (hjk : j ≠ k) :
    RND.probOrder I j k = 1 / 2 := by
  rw [Algorithm.probOrder_def]
  simp_rw [RND_dist_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const,
    nsmul_eq_mul]
  have hunion : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k) ∪
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm k < σ.symm j) = Finset.univ := by
    ext σ; simp [lt_or_gt_of_ne (σ.symm.injective.ne hjk)]
  have hdisj : Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k))
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm k < σ.symm j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hcard_total :
      2 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k)).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← card_perm_lt_eq_card_perm_gt hjk, ← two_mul] at h1
    exact h1.symm
  have hcard_real : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      2 * ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k)).card : ℝ) := by
    exact_mod_cast hcard_total.symm
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hcard_real]
  have hlt_ne :
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k)).card : ℝ) ≠ 0 :=
    fun h0 ↦ hcard_ne (by rw [h0, mul_zero] at hcard_real; exact hcard_real)
  field_simp

/-- The expected cost of $\mathrm{RND}$ is the uniform average of the deterministic schedule costs
over all $n!$ permutations. -/
theorem cost_RND_eq_univ_avg {n : ℕ} (I : Instance n) :
    cost I RND = (∑ σ : Equiv.Perm (Fin n), scheduleCost I.w I.expectedProcTime σ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  rw [cost_eq_sum_scheduleCost]
  simp_rw [RND_dist_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum,
    inv_mul_eq_div]

/-- Exact characterization of when `samPerm w p'` schedules distinct job `j` before `k`. -/
theorem samPerm_symm_lt_iff {n : ℕ} {w p' : Fin n → ℝ} {j k : Fin n} (hjk : j ≠ k) :
    (samPerm w p').symm j < (samPerm w p').symm k ↔
      p' j / w j < p' k / w k ∨ (p' j / w j = p' k / w k ∧ j < k) := by
  rw [samPerm_def, wsptPerm_def]
  let f : Fin n → ℝ := fun i ↦ p' i / w i
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hstab : ∀ ⦃a b : Fin n⦄, f a = f b → (a ≤ b ↔ σ.symm a ≤ σ.symm b) :=
    (Tuple.isStable_iff f σ).mp (Tuple.isStable_sort f)
  have hne_symm : σ.symm j ≠ σ.symm k := σ.symm.injective.ne hjk
  constructor
  · intro hlt
    have hle : f j ≤ f k := by
      have hm := hmono hlt.le
      simpa [f, σ] using hm
    rcases lt_or_eq_of_le hle with hfl | hfe
    · exact Or.inl hfl
    · right
      refine ⟨hfe, ?_⟩
      exact lt_of_le_of_ne ((hstab hfe).mpr hlt.le) hjk
  · rintro (hfl | ⟨hfe, hjl⟩)
    · by_contra hnot
      have hge : σ.symm k < σ.symm j := lt_of_le_of_ne (not_lt.mp hnot) hne_symm.symm
      have hfle : f k ≤ f j := by
        have hm := hmono hge.le
        simpa [f, σ] using hm
      linarith
    · exact lt_of_le_of_ne ((hstab hfe).mp hjl.le) hne_symm

/-- `SAM.probOrder I j k` equals the joint-measure probability that `samPerm I.w p'` places `j`
before `k`. -/
theorem probOrder_SAM_eq_measure_real {n : ℕ} (I : Instance n) (j k : Fin n) :
    SAM.probOrder I j k =
      I.jointMeasure.real {p' : Fin n → ℝ | (samPerm I.w p').symm j < (samPerm I.w p').symm k} := by
  have hprob := isProbabilityMeasure_jointMeasure I
  rw [Algorithm.probOrder_def]
  simp_rw [SAM_dist_apply]
  let s : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k)
  have hfin : ∀ σ ∈ s, I.jointMeasure {p' : Fin n → ℝ | samPerm I.w p' = σ} ≠ ⊤ :=
    fun σ _ ↦ measure_ne_top _ _
  rw [← ENNReal.toReal_sum hfin]
  have hdisj : Set.PairwiseDisjoint (s : Set (Equiv.Perm (Fin n)))
      (fun σ ↦ {p' : Fin n → ℝ | samPerm I.w p' = σ}) := by
    intro σ _ τ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p' h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ σ ∈ s, MeasurableSet {p' : Fin n → ℝ | samPerm I.w p' = σ} :=
    fun σ _ ↦ by simp_rw [samPerm_def]; exact measurableSet_wsptPerm_eq I.w σ
  rw [← measure_biUnion_finset hdisj hmeas]
  have hunion : (⋃ σ ∈ s, {p' : Fin n → ℝ | samPerm I.w p' = σ}) =
      {p' : Fin n → ℝ | (samPerm I.w p').symm j < (samPerm I.w p').symm k} := by
    ext p'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact hσ
    · intro h; exact ⟨samPerm I.w p', h, rfl⟩
  rw [hunion, measureReal_def]

/-- Two-coordinate marginal projection of `I.jointMeasure` onto `(p' j, p' k)` equals
`(I.P j).prod (I.P k)` for distinct jobs `j ≠ k`. -/
theorem jointMeasure_map_pair {n : ℕ} (I : Instance n) {j k : Fin n} (hjk : j ≠ k) :
    I.jointMeasure.map (fun p' : Fin n → ℝ ↦ (p' j, p' k)) = (I.P j).prod (I.P k) := by
  have := I.isProb
  have hmeas : Measurable (fun p' : Fin n → ℝ ↦ (p' j, p' k)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht), Instance.jointMeasure_def]
  have hpre : (fun p' : Fin n → ℝ ↦ (p' j, p' k)) ⁻¹' (s ×ˢ t) =
      Set.pi Set.univ (fun i : Fin n ↦ if i = j then s else if i = k then t else Set.univ) := by
    ext p'
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hj, hk⟩ i
      split_ifs with h1 h2
      · subst h1; exact hj
      · subst h2; exact hk
      · trivial
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h j
      · simpa [hjk.symm] using h k
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hkj : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hkj]
  simp only [↓reduceIte, hjk.symm]
  have hrest : (∏ x ∈ (Finset.univ.erase j).erase k,
      I.P x (if x = j then s else if x = k then t else Set.univ)) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by
      have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
      simp [hxj, hxk]
  rw [hrest, mul_one]

/-- Exact two-coordinate product-measure expression for `SAM.probOrder I j k` for distinct jobs
`j ≠ k`, including deterministic tie breaking by `j < k`. -/
theorem probOrder_SAM_eq_prod_measure_real {n : ℕ} (I : Instance n) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k = ((I.P j).prod (I.P k)).real
      {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k ∨ (p.1 / I.w j = p.2 / I.w k ∧ j < k)} := by
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k ∨ (p.1 / I.w j = p.2 / I.w k ∧ j < k)}
  have hS_eq : S = {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k} ∪
      ({p : ℝ × ℝ | p.1 / I.w j = p.2 / I.w k} ∩ {p : ℝ × ℝ | j < k}) := by
    ext p; simp [S]
  have hS : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.union
      (measurableSet_lt (measurable_fst.div_const (I.w j)) (measurable_snd.div_const (I.w k))) ?_
    refine (measurableSet_eq_fun (measurable_fst.div_const (I.w j))
      (measurable_snd.div_const (I.w k))).inter ?_
    by_cases h : j < k <;> simp [h]
  have hmeas : Measurable (fun p' : Fin n → ℝ ↦ (p' j, p' k)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  rw [probOrder_SAM_eq_measure_real I j k, ← jointMeasure_map_pair I hjk,
    measureReal_def, measureReal_def, Measure.map_apply hmeas hS]
  congr 2
  ext p'
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
  exact samPerm_symm_lt_iff hjk

/-- Any instance admitting Lebesgue densities has atomless marginal laws (`NullSingletonClass`). -/
theorem nullSingletonClass_of_hasDensity {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (j : Fin n) : NullSingletonClass (I.P j) := by
  refine ⟨fun a ↦ ?_⟩
  rw [hf.eq_withDensity j]
  exact withDensity_absolutelyContinuous volume _ Real.volume_singleton

/-- When job `j` has atomless processing time distribution (`NullSingletonClass (I.P j)`),
ratios collide with probability zero, so `SAM.probOrder I j k` equals the `(I.P j).prod (I.P k)`
probability of `x / w_j ≤ y / w_k`. -/
theorem probOrder_SAM_eq_prod_le_real {n : ℕ} (I : Instance n) {j k : Fin n} (hjk : j ≠ k)
    [NullSingletonClass (I.P j)] :
    SAM.probOrder I j k =
      ((I.P j).prod (I.P k)).real {p : ℝ × ℝ | p.1 / I.w j ≤ p.2 / I.w k} := by
  have := I.isProb j
  have := I.isProb k
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 / I.w j = p.2 / I.w k}
  have hD_meas : MeasurableSet D :=
    measurableSet_eq_fun (measurable_fst.div_const (I.w j)) (measurable_snd.div_const (I.w k))
  have hD_null : (I.P j).prod (I.P k) D = 0 := by
    rw [Measure.prod_apply_symm hD_meas]
    have h0 : ∀ y : ℝ, I.P j (Prod.mk y ⁻¹' (Prod.swap ⁻¹' D)) = 0 := fun y ↦ by
      have hslice : Prod.mk y ⁻¹' (Prod.swap ⁻¹' D) = {(I.w j / I.w k) * y} := by
        ext x
        simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq, D,
          Set.mem_singleton_iff]
        rw [div_eq_div_iff (I.w_pos j).ne' (I.w_pos k).ne']
        constructor
        · intro h
          have hwj : I.w j ≠ 0 := (I.w_pos j).ne'
          have hwk : I.w k ≠ 0 := (I.w_pos k).ne'
          field_simp; linarith
        · rintro rfl
          have hwk : I.w k ≠ 0 := (I.w_pos k).ne'
          field_simp
      rw [hslice, measure_singleton]
    calc
      ∫⁻ y : ℝ, I.P j (Prod.mk y ⁻¹' (Prod.swap ⁻¹' D)) ∂I.P k
          = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂I.P k := lintegral_congr h0
      _ = 0 := lintegral_zero
  have hsub₁ : {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k} ⊆
      {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k ∨ (p.1 / I.w j = p.2 / I.w k ∧ j < k)} :=
    fun _ h ↦ Or.inl h
  have hsub₂ : {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k ∨ (p.1 / I.w j = p.2 / I.w k ∧ j < k)} ⊆
      {p : ℝ × ℝ | p.1 / I.w j ≤ p.2 / I.w k} := by
    rintro p (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  have hle_eq : (I.P j).prod (I.P k) {p : ℝ × ℝ | p.1 / I.w j ≤ p.2 / I.w k} =
      (I.P j).prod (I.P k) {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k} := by
    refine le_antisymm ?_ (measure_mono fun p (h : p.1 / I.w j < p.2 / I.w k) ↦ h.le)
    have hle2 : {p : ℝ × ℝ | p.1 / I.w j ≤ p.2 / I.w k} ⊆
        {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k} ∪ D := by
      intro p hp
      rcases lt_or_eq_of_le (show p.1 / I.w j ≤ p.2 / I.w k from hp) with h | h
      · exact Or.inl h
      · exact Or.inr h
    calc
      (I.P j).prod (I.P k) {p : ℝ × ℝ | p.1 / I.w j ≤ p.2 / I.w k}
          ≤ (I.P j).prod (I.P k) ({p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k} ∪ D) :=
        measure_mono hle2
      _ ≤ (I.P j).prod (I.P k) {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k} +
          (I.P j).prod (I.P k) D := measure_union_le _ _
      _ = (I.P j).prod (I.P k) {p : ℝ × ℝ | p.1 / I.w j < p.2 / I.w k} := by
        rw [hD_null, add_zero]
  rw [probOrder_SAM_eq_prod_measure_real I hjk, measureReal_def, measureReal_def]
  congr 1
  exact le_antisymm (measure_mono hsub₂) (hle_eq ▸ measure_mono hsub₁)

end Papers.arxiv_2308_11461
