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

public import Papers.arxiv_2308_11461.WouterExample
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Optimality Gap and Better Than Random Schedules

This module formalizes Section 4 of Puck te Rietmole and Marc Uetz,
*Sequencing Stochastic Jobs with a Single Sample* (`arXiv:2308.11461v1`), inside
`namespace Papers.«arxiv-2308.11461»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.11461».approxRatio`,
  `Papers.«arxiv-2308.11461».cost_le_approxRatio_mul_optCost_of_rog_le`,
  `Papers.«arxiv-2308.11461».expectedRegret_le_of_rog_le`: correspondence between a relative
  optimality gap bound $\mathrm{rog}_I(\Pi) \le \alpha$, the instance-dependent approximation ratio
  $\beta(I) = 1 + \alpha (H_I / L_I - 1)$, and maximum expected regret $H_I - L_I$.
* `Papers.«arxiv-2308.11461».rog_wouterInstance_SAM`,
  `Papers.«arxiv-2308.11461».tendsto_rog_wouterInstance_SAM_atTop`,
  `Papers.«arxiv-2308.11461».rogSet_univ_SAM_eq_one`: exact relative optimality gap $1 - 1 / M$
  of `SAM` on the genuine adversarial two-point instance `wouterInstance`, converging to $1$ as
  $M \to \infty$.
* `Papers.«arxiv-2308.11461».cost_RND_eq_avg`, `Papers.«arxiv-2308.11461».rog_RND`,
  `Papers.«arxiv-2308.11461».algLe_RND_iff_rogSet_le_one_half`,
  `Papers.«arxiv-2308.11461».algLe_RND_iff_rogSet_le_rogSet_RND`: the uniform random schedule
  $\mathrm{RND}$ has expected cost $(L_I + H_I) / 2$ and relative optimality gap $1/2$ on every
  non-degenerate instance, and $\Pi \le_{\mathcal{I}} \mathrm{RND}$ is equivalent to
  $\mathrm{rog}_{\mathcal{I}}(\Pi) \le 1/2$ and to
  $\mathrm{rog}_{\mathcal{I}}(\Pi) \le \mathrm{rog}_{\mathcal{I}}(\mathrm{RND})$.
* `Papers.«arxiv-2308.11461».pairwiseSwapCost`,
  `Papers.«arxiv-2308.11461».rog_eq_sum_pairwiseSwapCost`: pairwise swap cost
  $\Delta_{jk} = w_j \mathbb{E}[P_k] - w_k \mathbb{E}[P_j]$ and the pairwise inversion expansion
  of $\mathrm{rog}_I(\Pi)$ under WSEPT job ordering.
* `Papers.«arxiv-2308.11461».literalLine282Delta`,
  `Papers.«arxiv-2308.11461».erratumLine282Instance`,
  `Papers.«arxiv-2308.11461».maxCost_sub_optCost_ne_sum_literalLine282Delta`,
  `Papers.«arxiv-2308.11461».rog_RND_ne_sum_literalLine282Delta`: disproof for
  the printed subscript $w_j$ on line 282 of `OneSample.tex` on a canonical uniform instance.
* `Papers.«arxiv-2308.11461».rog_le_one_sub_of_probOrder_ge`,
  `Papers.«arxiv-2308.11461».rogSet_le_one_sub_of_probOrder_ge`,
  `Papers.«arxiv-2308.11461».algLe_RND_of_probOrder_ge_one_half`,
  `Papers.«arxiv-2308.11461».algLe_RND_of_probOrder_le_probOrder`: Theorem 4.4 pairwise ordering
  probability bound $\mathrm{rog}_I(\Pi) \le 1 - \kappa$.
* `Papers.«arxiv-2308.11461».exists_rogSet_le_not_algLe`,
  `Papers.«arxiv-2308.11461».exists_rog_le_not_forall_probOrder_ge`: non-invertibility
  counterexamples using deterministic `PMF.pure` policies.

## Source correspondence

* Section 4, Definition 4.1 (`OneSample.tex`, lines 237–259): relative optimality gap,
  approximation-ratio and regret interpretations, and adversarial lower bound approaching $1$.
* Section 4, Lemma 4.2 (`OneSample.tex`, `\label{lem:one_half}`, lines 262–278):
  $\mathrm{rog}_I(\mathrm{RND}) = 1/2$ and characterization of $\Pi \le_{\mathcal{I}} \mathrm{RND}$.
* Section 4, Lemma 4.3 (`OneSample.tex`, `\label{lem:delta}`, lines 279–299): pairwise swap cost
  decomposition of $\mathrm{rog}_I(\Pi)$.
* Section 4, Theorem 4.4 (`OneSample.tex`, `\label{thm:kappa}`, lines 301–312): upper bound
  $\mathrm{rog}_I(\Pi) \le 1 - \kappa$ from pairwise ordering probabilities.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2308_11461

/-! ### Part 1: WSEPT Reindexing Helpers and Relative Optimality Gap (Definition 4.1) -/

/-- Reindexing an algorithm's permutation distribution on a fixed instance $I$ along $\tau$. -/
private noncomputable def reindexAlg {n : ℕ} (A : Algorithm n) (I : Instance n)
    (τ : Equiv.Perm (Fin n)) : Algorithm n where
  dist _ := (A.dist I).map (fun σ ↦ τ⁻¹ * σ)

private theorem reindexAlg_dist_apply {n : ℕ} (A : Algorithm n) (I J : Instance n)
    (τ σ : Equiv.Perm (Fin n)) :
    (reindexAlg A I τ).dist J σ = A.dist I (τ * σ) := by
  change ((A.dist I).map (fun ρ ↦ τ⁻¹ * ρ)) σ = _
  rw [PMF.map_apply, tsum_fintype]
  trans ∑ ρ : Equiv.Perm (Fin n), if ρ = τ * σ then A.dist I ρ else 0
  · refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hiff : σ = τ⁻¹ * ρ ↔ ρ = τ * σ := by
      rw [eq_comm (a := σ), inv_mul_eq_iff_eq_mul, eq_comm]
    simp [hiff]
  · simp

private theorem probOrder_reindexAlg {n : ℕ} (A : Algorithm n) (I J : Instance n)
    (τ : Equiv.Perm (Fin n)) (j k : Fin n) :
    (reindexAlg A I τ).probOrder J j k = A.probOrder I (τ j) (τ k) := by
  rw [Algorithm.probOrder_def, Algorithm.probOrder_def]
  refine Finset.sum_bij (fun σ _ ↦ τ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simpa [Equiv.Perm.mul_def] using hσ
  · intro ρ hρ
    refine ⟨τ⁻¹ * ρ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    simpa [Equiv.Perm.mul_def, Equiv.Perm.inv_def] using hρ
  · intro σ _
    rw [reindexAlg_dist_apply]

private theorem cost_reindexAlg {n : ℕ} (I : Instance n) (A : Algorithm n)
    (τ : Equiv.Perm (Fin n)) : cost (I.reindex τ) (reindexAlg A I τ) = cost I A := by
  rw [cost_eq_sum_scheduleCost, cost_eq_sum_scheduleCost]
  simp_rw [reindexAlg_dist_apply, Instance.reindex_w, Instance.expectedProcTime_reindex,
    scheduleCost_comp_perm]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ ↦ (A.dist I σ).toReal * scheduleCost I.w I.expectedProcTime σ)

/-- Sorting an instance by `wsptPerm` yields non-increasing ratios $w_j / \mathbb{E}[P_j]$. -/
theorem antitone_ratio_reindex_wsptPerm {n : ℕ} (I : Instance n) :
    Antitone (fun j ↦
      (I.reindex (wsptPerm I.w I.expectedProcTime)).w j /
        (I.reindex (wsptPerm I.w I.expectedProcTime)).expectedProcTime j) := by
  intro a b hab
  let τ := wsptPerm I.w I.expectedProcTime
  have hmono : I.expectedProcTime (τ a) / I.w (τ a) ≤
      I.expectedProcTime (τ b) / I.w (τ b) := by
    simpa [τ, wsptPerm_def] using Tuple.monotone_sort (fun j ↦ I.expectedProcTime j / I.w j) hab
  have ha : 0 < I.expectedProcTime (τ a) / I.w (τ a) :=
    div_pos (I.expectedProcTime_pos (τ a)) (I.w_pos (τ a))
  have hinv := one_div_le_one_div_of_le ha hmono
  simpa [one_div, inv_div, τ] using hinv

/-- Reindexing an instance by `wsptPerm` preserves the minimum expected cost $L_I$. -/
theorem optCost_reindex_wsptPerm {n : ℕ} (I : Instance n) :
    optCost (I.reindex (wsptPerm I.w I.expectedProcTime)) = optCost I := by
  let τ := wsptPerm I.w I.expectedProcTime
  have hanti := antitone_ratio_reindex_wsptPerm I
  rw [optCost_def, optCost_def,
    wsptCost_eq_scheduleCost_one_of_antitone_ratio (I.reindex τ).w_pos
      (I.reindex τ).expectedProcTime_pos hanti,
    Instance.reindex_w, Instance.expectedProcTime_reindex, scheduleCost_comp_perm, mul_one,
    wsptCost_def]

/-- Reindexing an instance by `wsptPerm` preserves the maximum expected cost $H_I$. -/
theorem maxCost_reindex_wsptPerm {n : ℕ} (I : Instance n) :
    maxCost (I.reindex (wsptPerm I.w I.expectedProcTime)) = maxCost I := by
  let τ := wsptPerm I.w I.expectedProcTime
  have hanti := antitone_ratio_reindex_wsptPerm I
  rw [maxCost_def, maxCost_def,
    maxScheduleCost_eq_scheduleCost_revPerm_of_antitone_ratio
      (I.reindex τ).w_pos (I.reindex τ).expectedProcTime_pos hanti,
    Instance.reindex_w, Instance.expectedProcTime_reindex, scheduleCost_comp_perm,
    maxScheduleCost_def]

/-- The minimum expected cost $L_I$ is at most the maximum expected cost $H_I$. -/
theorem optCost_le_maxCost {n : ℕ} (I : Instance n) : optCost I ≤ maxCost I :=
  (optCost_le_cost I RND).trans (cost_le_maxCost I RND)

/-- The maximum expected regret $H_I - L_I$ is always nonnegative. -/
theorem maxCost_sub_optCost_nonneg {n : ℕ} (I : Instance n) : 0 ≤ maxCost I - optCost I :=
  sub_nonneg.mpr (optCost_le_maxCost I)

/-- On a degenerate instance with $L_I = H_I$, every algorithm has expected cost equal to $L_I$. -/
theorem cost_eq_optCost_of_optCost_eq_maxCost {n : ℕ} (I : Instance n) (A : Algorithm n)
    (h : optCost I = maxCost I) : cost I A = optCost I :=
  le_antisymm (h ▸ cost_le_maxCost I A) (optCost_le_cost I A)

/-- On a degenerate instance with $L_I = H_I$, every algorithm has expected cost equal to $H_I$. -/
theorem cost_eq_maxCost_of_optCost_eq_maxCost {n : ℕ} (I : Instance n) (A : Algorithm n)
    (h : optCost I = maxCost I) : cost I A = maxCost I :=
  (cost_eq_optCost_of_optCost_eq_maxCost I A h).trans h

/-- On a degenerate instance with $L_I = H_I$, algorithms $\mathrm{SAM}$ and $\mathrm{RND}$ have
identical expected cost $\mathrm{cost}_I(\mathrm{SAM}) = \mathrm{cost}_I(\mathrm{RND}) = L_I$. -/
theorem cost_SAM_eq_cost_RND_of_optCost_eq_maxCost {n : ℕ} (I : Instance n)
    (h : optCost I = maxCost I) : cost I SAM = cost I RND := by
  rw [cost_eq_optCost_of_optCost_eq_maxCost I SAM h,
    cost_eq_optCost_of_optCost_eq_maxCost I RND h]

/-- On a degenerate instance with $L_I = H_I$, the relative optimality gap is $0$. -/
theorem rog_eq_zero_of_optCost_eq_maxCost {n : ℕ} (I : Instance n) (A : Algorithm n)
    (h : optCost I = maxCost I) : rog I A = 0 := by
  simp [h]

/-- The relative optimality gap $\mathrm{rog}_I(\Pi)$ is always nonnegative. -/
theorem rog_nonneg {n : ℕ} (I : Instance n) (A : Algorithm n) : 0 ≤ rog I A := by
  rw [rog_def]
  exact div_nonneg (sub_nonneg.mpr (optCost_le_cost I A)) (maxCost_sub_optCost_nonneg I)

/-- The relative optimality gap $\mathrm{rog}_I(\Pi)$ is at most $1$. -/
theorem rog_le_one {n : ℕ} (I : Instance n) (A : Algorithm n) : rog I A ≤ 1 := by
  rw [rog_def]
  exact div_le_one_of_le₀ (sub_le_sub_right (cost_le_maxCost I A) _) (maxCost_sub_optCost_nonneg I)

/-- The image of any instance set $\mathcal{I}$ under `rog · A` is bounded above (by $1$). -/
theorem bddAbove_image_rog {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) :
    BddAbove ((fun I ↦ rog I A) '' ℐ) :=
  ⟨1, by rintro _ ⟨I, _, rfl⟩; exact rog_le_one I A⟩

/-- For every instance $I \in \mathcal{I}$, $\mathrm{rog}_I(\Pi) \le
\mathrm{rog}_{\mathcal{I}}(\Pi)$. -/
theorem rog_le_rogSet {n : ℕ} {ℐ : Set (Instance n)} (A : Algorithm n) {I : Instance n}
    (hI : I ∈ ℐ) : rog I A ≤ rogSet ℐ A := by
  rw [rogSet_def]
  exact le_csSup (bddAbove_image_rog ℐ A) (Set.mem_image_of_mem _ hI)

/-- The worst-case relative optimality gap $\mathrm{rog}_{\mathcal{I}}(\Pi)$ is nonnegative. -/
theorem rogSet_nonneg {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) : 0 ≤ rogSet ℐ A := by
  rw [rogSet_def]
  exact Real.sSup_nonneg (by rintro _ ⟨I, _, rfl⟩; exact rog_nonneg I A)

/-- For any $\alpha \ge 0$, $\mathrm{rog}_{\mathcal{I}}(\Pi) \le \alpha$ if and only if
$\mathrm{rog}_I(\Pi) \le \alpha$ for all $I \in \mathcal{I}$. -/
theorem rogSet_le_iff {n : ℕ} {ℐ : Set (Instance n)} (A : Algorithm n) {α : ℝ} (hα : 0 ≤ α) :
    rogSet ℐ A ≤ α ↔ ∀ I ∈ ℐ, rog I A ≤ α := by
  rw [rogSet_def]
  rcases ℐ.eq_empty_or_nonempty with rfl | hne
  · simp [hα]
  · rw [csSup_le_iff (bddAbove_image_rog ℐ A) (hne.image _), Set.forall_mem_image]

/-- The worst-case relative optimality gap $\mathrm{rog}_{\mathcal{I}}(\Pi)$ is at most $1$. -/
theorem rogSet_le_one {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) : rogSet ℐ A ≤ 1 :=
  (rogSet_le_iff A zero_le_one).mpr fun I _ ↦ rog_le_one I A

/-- If $\mathrm{rog}_I(\Pi) \le \alpha$, then $\mathrm{cost}_I(\Pi)$ exceeds the optimal cost $L_I$
by at most $\alpha (H_I - L_I)$. -/
theorem cost_le_optCost_add_of_rog_le {n : ℕ} {I : Instance n} {A : Algorithm n} {α : ℝ}
    (h : rog I A ≤ α) : cost I A ≤ optCost I + α * (maxCost I - optCost I) := by
  rcases eq_or_lt_of_le (optCost_le_maxCost I) with heq | hlt
  · rw [cost_eq_optCost_of_optCost_eq_maxCost I A heq, heq]; linarith
  · rw [rog_def] at h
    have hle := (div_le_iff₀ (sub_pos.mpr hlt)).mp h
    linarith

/-- On a non-degenerate instance ($L_I < H_I$), $\mathrm{rog}_I(\Pi) \le \alpha$ is equivalent to
$\mathrm{cost}_I(\Pi) \le L_I + \alpha (H_I - L_I)$. -/
theorem rog_le_iff_cost_le_optCost_add {n : ℕ} {I : Instance n} (hI : optCost I < maxCost I)
    (A : Algorithm n) (α : ℝ) :
    rog I A ≤ α ↔ cost I A ≤ optCost I + α * (maxCost I - optCost I) := by
  rw [rog_def, div_le_iff₀ (sub_pos.mpr hI)]
  constructor <;> intro h <;> linarith

/-- If $\mathrm{rog}_I(\Pi) \le \alpha$, then the expected regret $\mathrm{cost}_I(\Pi) - L_I$ is
at most an $\alpha$-fraction of the maximum expected regret $H_I - L_I$. -/
theorem expectedRegret_le_of_rog_le {n : ℕ} {I : Instance n} {A : Algorithm n} {α : ℝ}
    (h : rog I A ≤ α) : expectedRegret I A ≤ α * (maxCost I - optCost I) := by
  rw [expectedRegret_def]
  linarith [cost_le_optCost_add_of_rog_le h]

/-- Instance-dependent approximation ratio $\beta(I, \alpha) = 1 + \alpha (H_I / L_I - 1)$
associated with a relative optimality gap bound $\mathrm{rog}_I(\Pi) \le \alpha$. -/
noncomputable def approxRatio {n : ℕ} (I : Instance n) (α : ℝ) : ℝ :=
  1 + α * (maxCost I / optCost I - 1)

theorem approxRatio_def {n : ℕ} (I : Instance n) (α : ℝ) :
    approxRatio I α = 1 + α * (maxCost I / optCost I - 1) := by
  rfl

@[simp, grind =]
theorem approxRatio_apply {n : ℕ} (I : Instance n) (α : ℝ) :
    approxRatio I α = 1 + α * (maxCost I / optCost I - 1) := by
  rfl

/-- If $L_I > 0$ and $\mathrm{rog}_I(\Pi) \le \alpha$, then $\Pi$ achieves the instance-dependent
approximation ratio $\beta(I, \alpha) = 1 + \alpha (H_I / L_I - 1)$, i.e.
$\mathrm{cost}_I(\Pi) \le \beta(I, \alpha) L_I$. -/
theorem cost_le_approxRatio_mul_optCost_of_rog_le {n : ℕ} {I : Instance n} {A : Algorithm n}
    {α : ℝ} (hopt : 0 < optCost I) (h : rog I A ≤ α) :
    cost I A ≤ approxRatio I α * optCost I := by
  have h1 : approxRatio I α * optCost I = optCost I + α * (maxCost I - optCost I) := by
    rw [approxRatio_def]
    calc
      (1 + α * (maxCost I / optCost I - 1)) * optCost I
          = optCost I + α * (maxCost I / optCost I * optCost I - optCost I) := by ring
      _ = optCost I + α * (maxCost I - optCost I) := by
          rw [div_mul_cancel₀ _ hopt.ne']
  rw [h1]
  exact cost_le_optCost_add_of_rog_le h

/-- Exact relative optimality gap $\mathrm{rog}_I(\mathrm{SAM}) = 1 - 1 / M$ of algorithm
$\mathrm{SAM}$ on Example 2.2 (`wouterInstance`) for any $n \ge 2$, $M > 1$, and
$0 < \varepsilon < M$. -/
theorem rog_wouterInstance_SAM {n : ℕ} (hn : 2 ≤ n) {M ε : ℝ} (hM : 1 < M)
    (hε : 0 < ε) (hεM : ε < M) :
    rog (wouterInstance n hn M ε hM hε) SAM = 1 - 1 / M := by
  have hεM2 : ε < M ^ 2 := lt_trans hεM (by nlinarith)
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : M - ε ≠ 0 := by linarith
  have hM0 : M ≠ 0 := by linarith
  have hnum : cost (wouterInstance n hn M ε hM hε) SAM -
        optCost (wouterInstance n hn M ε hM hε) =
      ((n : ℝ) - 1) * (1 - 1 / M) * (M - ε) := by
    rw [cost_wouterInstance_SAM hn hM hε hεM2, optCost_wouterInstance hn hM hε hεM]
    field_simp
    ring
  have hden : maxCost (wouterInstance n hn M ε hM hε) -
        optCost (wouterInstance n hn M ε hM hε) =
      ((n : ℝ) - 1) * (M - ε) := by
    rw [maxCost_wouterInstance hn hM hε hεM, optCost_wouterInstance hn hM hε hεM]
    ring
  rw [rog_def, hnum, hden, mul_assoc, mul_comm (1 - 1 / M) (M - ε), ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero hden1 hden2)]

/-- For any $n \ge 2$ and fixed $\varepsilon > 0$, the relative optimality gap
$\mathrm{rog}_I(\mathrm{SAM})$ on `wouterInstance` converges to $1$ as $M \to \infty$. -/
theorem tendsto_rog_wouterInstance_SAM_atTop {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M : ℝ ↦
        if h : 1 < M then rog (wouterInstance n hn M ε h hε) SAM else 0)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun M : ℝ ↦ 1 - 1 / M) atTop (𝓝 1) := by
    simpa [one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 ε)] with M hM
  have h1 : 1 < M := lt_of_le_of_lt (le_max_left 1 ε) hM
  have hεM : ε < M := lt_of_le_of_lt (le_max_right 1 ε) hM
  rw [dite_eq_left h1, rog_wouterInstance_SAM hn h1 hε hεM]

/-- Over all $n$-job instances ($n \ge 2$), the worst-case relative optimality gap of `SAM` is
$\mathrm{rog}_{\mathcal{I}}(\mathrm{SAM}) = 1$. -/
theorem rogSet_univ_SAM_eq_one {n : ℕ} (hn : 2 ≤ n) :
    rogSet (Set.univ : Set (Instance n)) SAM = 1 := by
  refine le_antisymm (rogSet_le_one Set.univ SAM) ?_
  refine le_of_tendsto (tendsto_rog_wouterInstance_SAM_atTop hn zero_lt_one) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
  rw [dite_eq_left hM]
  exact rog_le_rogSet SAM (Set.mem_univ _)

/-! ### Part 2: Benchmark Properties of Uniform Randomization `RND` (Lemma 4.2) -/

/-- The expected regret of the uniform random algorithm $\mathrm{RND}$ is half the maximum
expected regret: $\mathrm{cost}_I(\mathrm{RND}) - L_I = (H_I - L_I) / 2$. -/
theorem cost_RND_sub_optCost {n : ℕ} (I : Instance n) :
    cost I RND - optCost I = (maxCost I - optCost I) / 2 := by
  let τ := wsptPerm I.w I.expectedProcTime
  let I' := I.reindex τ
  have hanti := antitone_ratio_reindex_wsptPerm I
  have hRND : reindexAlg RND I τ = RND := by
    ext J σ
    rw [reindexAlg_dist_apply, RND_dist_apply, RND_dist_apply]
  have hcost : cost I RND = cost I' RND := by
    rw [← cost_reindexAlg I RND τ, hRND]
  rw [hcost, ← optCost_reindex_wsptPerm I, ← maxCost_reindex_wsptPerm I,
    cost_sub_optCost_of_antitone_ratio I' RND hanti, maxCost_sub_optCost_of_antitone_ratio I' hanti,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hjk : j < k := (Finset.mem_filter.mp hk).2
  rw [probOrder_RND I' hjk.ne.symm]
  ring

/-- The expected cost of the uniform random algorithm $\mathrm{RND}$ is the average of the minimum
and maximum expected schedule costs: $\mathrm{cost}_I(\mathrm{RND}) = (L_I + H_I) / 2$. -/
theorem cost_RND_eq_avg {n : ℕ} (I : Instance n) :
    cost I RND = (optCost I + maxCost I) / 2 := by
  linarith [cost_RND_sub_optCost I]

/-- On every non-degenerate instance ($L_I < H_I$), the uniform random algorithm $\mathrm{RND}$
has relative optimality gap $\mathrm{rog}_I(\mathrm{RND}) = 1/2$. -/
theorem rog_RND {n : ℕ} (I : Instance n) (hI : optCost I < maxCost I) :
    rog I RND = 1 / 2 := by
  have hne : maxCost I - optCost I ≠ 0 := sub_ne_zero.mpr hI.ne'
  rw [rog_def, cost_RND_sub_optCost, div_div, mul_comm, div_mul_eq_div_div, div_self hne]

/-- For every instance $I$ and algorithm $\Pi$, $\mathrm{cost}_I(\Pi) \le
\mathrm{cost}_I(\mathrm{RND})$ if and only if $\mathrm{rog}_I(\Pi) \le 1/2$. -/
theorem cost_le_cost_RND_iff_rog_le_one_half {n : ℕ} (I : Instance n) (A : Algorithm n) :
    cost I A ≤ cost I RND ↔ rog I A ≤ 1 / 2 := by
  rcases eq_or_lt_of_le (optCost_le_maxCost I) with heq | hlt
  · rw [cost_eq_optCost_of_optCost_eq_maxCost I A heq,
      cost_eq_optCost_of_optCost_eq_maxCost I RND heq,
      rog_eq_zero_of_optCost_eq_maxCost I A heq]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩
  · rw [rog_le_iff_cost_le_optCost_add hlt A (1 / 2), cost_RND_eq_avg I]
    constructor <;> intro h <;> linarith

/-- An algorithm $\Pi$ dominates $\mathrm{RND}$ on an instance family $\mathcal{I}$
($\Pi \le_{\mathcal{I}} \mathrm{RND}$) if and only if
$\mathrm{rog}_{\mathcal{I}}(\Pi) \le 1/2$. -/
theorem algLe_RND_iff_rogSet_le_one_half {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) :
    AlgLe ℐ A RND ↔ rogSet ℐ A ≤ 1 / 2 := by
  rw [algLe_iff, rogSet_le_iff A (by norm_num)]
  exact forall₂_congr fun I _ ↦ cost_le_cost_RND_iff_rog_le_one_half I A

/-- On any instance family $\mathcal{I}$ containing at least one non-degenerate instance
($L_I < H_I$), $\mathrm{rog}_{\mathcal{I}}(\mathrm{RND}) = 1/2$. -/
theorem rogSet_RND_eq_one_half {n : ℕ} {ℐ : Set (Instance n)}
    (hℐ : ∃ I ∈ ℐ, optCost I < maxCost I) : rogSet ℐ RND = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [← algLe_RND_iff_rogSet_le_one_half]
  · rcases hℐ with ⟨I, hI, hlt⟩
    rw [← rog_RND I hlt]
    exact rog_le_rogSet RND hI

/-- For any algorithm $\Pi$ and any set of instances $\mathcal{I}$,
$\Pi \le_{\mathcal{I}} \mathrm{RND}$ if and only if
$\mathrm{rog}_{\mathcal{I}}(\Pi) \le \mathrm{rog}_{\mathcal{I}}(\mathrm{RND})$. -/
theorem algLe_RND_iff_rogSet_le_rogSet_RND {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) :
    AlgLe ℐ A RND ↔ rogSet ℐ A ≤ rogSet ℐ RND := by
  by_cases hℐ : ∃ I ∈ ℐ, optCost I < maxCost I
  · rw [rogSet_RND_eq_one_half hℐ, algLe_RND_iff_rogSet_le_one_half]
  · push Not at hℐ
    have hdeg : ∀ I ∈ ℐ, optCost I = maxCost I := fun I hI ↦
      le_antisymm (optCost_le_maxCost I) (hℐ I hI)
    have hA : AlgLe ℐ A RND := by
      rw [algLe_iff]
      intro I hI
      rw [cost_eq_optCost_of_optCost_eq_maxCost I A (hdeg I hI),
        cost_eq_optCost_of_optCost_eq_maxCost I RND (hdeg I hI)]
    have hrog : rogSet ℐ A ≤ 0 := (rogSet_le_iff A le_rfl).mpr fun I hI ↦ by
      rw [rog_eq_zero_of_optCost_eq_maxCost I A (hdeg I hI)]
    exact ⟨fun _ ↦ hrog.trans (rogSet_nonneg ℐ RND), fun _ ↦ hA⟩

/-! ### Part 3: Pairwise Swap Cost $\Delta_{jk}$, Lemma 4.3, and Line-282 Erratum -/

/-- Pairwise swap cost $\Delta_{jk} = w_j \mathbb{E}[P_k] - w_k \mathbb{E}[P_j]$ representing the
extra expected cost incurred by scheduling job $k$ before job $j$ instead of $j$ before $k$. -/
noncomputable def pairwiseSwapCost {n : ℕ} (I : Instance n) (j k : Fin n) : ℝ :=
  I.w j * I.expectedProcTime k - I.w k * I.expectedProcTime j

theorem pairwiseSwapCost_def {n : ℕ} (I : Instance n) (j k : Fin n) :
    pairwiseSwapCost I j k = I.w j * I.expectedProcTime k - I.w k * I.expectedProcTime j := by
  rfl

@[simp, grind =]
theorem pairwiseSwapCost_apply {n : ℕ} (I : Instance n) (j k : Fin n) :
    pairwiseSwapCost I j k = I.w j * I.expectedProcTime k - I.w k * I.expectedProcTime j := by
  rfl

/-- If $w_k / \mathbb{E}[P_k] \le w_j / \mathbb{E}[P_j]$, then $\Delta_{jk} \ge 0$. -/
theorem pairwiseSwapCost_nonneg_of_ratio_ge {n : ℕ} (I : Instance n) {j k : Fin n}
    (h : I.w k / I.expectedProcTime k ≤ I.w j / I.expectedProcTime j) :
    0 ≤ pairwiseSwapCost I j k := by
  have hmul := (div_le_div_iff₀ (I.expectedProcTime_pos k) (I.expectedProcTime_pos j)).mp h
  simp only [pairwiseSwapCost_apply]
  linarith

/-- If $w_k / \mathbb{E}[P_k] < w_j / \mathbb{E}[P_j]$, then $\Delta_{jk} > 0$. -/
theorem pairwiseSwapCost_pos_of_ratio_gt {n : ℕ} (I : Instance n) {j k : Fin n}
    (h : I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j) :
    0 < pairwiseSwapCost I j k := by
  have hmul := (div_lt_div_iff₀ (I.expectedProcTime_pos k) (I.expectedProcTime_pos j)).mp h
  simp only [pairwiseSwapCost_apply]
  linarith

/-- If $w_j / \mathbb{E}[P_j] = w_k / \mathbb{E}[P_k]$, then $\Delta_{jk} = 0$. -/
theorem pairwiseSwapCost_eq_zero_of_ratio_eq {n : ℕ} (I : Instance n) {j k : Fin n}
    (h : I.w j / I.expectedProcTime j = I.w k / I.expectedProcTime k) :
    pairwiseSwapCost I j k = 0 := by
  have hmul :=
    (div_eq_div_iff (I.expectedProcTime_pos j).ne' (I.expectedProcTime_pos k).ne').mp h
  simp only [pairwiseSwapCost_apply]
  linarith

/-- When jobs are indexed in WSEPT order ($w_j / \mathbb{E}[P_j]$ non-increasing),
$H_I - L_I = \sum_{j < k} \Delta_{jk}$. -/
theorem maxCost_sub_optCost_eq_sum_pairwiseSwapCost {n : ℕ} (I : Instance n)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j)) :
    maxCost I - optCost I =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k), pairwiseSwapCost I j k :=
  maxCost_sub_optCost_of_antitone_ratio I h_wspt

/-- When jobs are indexed in WSEPT order ($w_j / \mathbb{E}[P_j]$ non-increasing),
$\mathrm{cost}_I(\Pi) - L_I = \sum_{j < k} \mathbb{P}[\Pi : k \to j] \Delta_{jk}$. -/
theorem cost_sub_optCost_eq_sum_pairwiseSwapCost {n : ℕ} (I : Instance n) (A : Algorithm n)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j)) :
    cost I A - optCost I =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        A.probOrder I k j * pairwiseSwapCost I j k :=
  cost_sub_optCost_of_antitone_ratio I A h_wspt

/-- Pairwise swap cost decomposition of the relative optimality gap under WSEPT ordering:
$\mathrm{rog}_I(\Pi) = \sum_{j < k} \mathbb{P}[\Pi : k \to j] \frac{\Delta_{jk}}{\sum_{h < l}
\Delta_{hl}}$. -/
theorem rog_eq_sum_pairwiseSwapCost {n : ℕ} (I : Instance n) (A : Algorithm n)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j)) :
    rog I A =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        A.probOrder I k j *
          (pairwiseSwapCost I j k /
            (∑ h : Fin n, ∑ l ∈ Finset.univ.filter (fun l ↦ h < l), pairwiseSwapCost I h l)) := by
  rw [rog_def, cost_sub_optCost_eq_sum_pairwiseSwapCost I A h_wspt,
    maxCost_sub_optCost_eq_sum_pairwiseSwapCost I h_wspt, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ mul_div_assoc _ _ _

/-- Literal displayed expression $w_j \mathbb{E}[P_k] - w_j \mathbb{E}[P_j]$ with $w_j$ repeated
in the second term instead of $w_k$. -/
noncomputable def literalLine282Delta {n : ℕ} (I : Instance n) (j k : Fin n) : ℝ :=
  I.w j * I.expectedProcTime k - I.w j * I.expectedProcTime j

theorem literalLine282Delta_def {n : ℕ} (I : Instance n) (j k : Fin n) :
    literalLine282Delta I j k =
      I.w j * I.expectedProcTime k - I.w j * I.expectedProcTime j := by
  rfl

@[simp, grind =]
theorem literalLine282Delta_apply {n : ℕ} (I : Instance n) (j k : Fin n) :
    literalLine282Delta I j k =
      I.w j * I.expectedProcTime k - I.w j * I.expectedProcTime j := by
  rfl

/-- Construct an $n$-job instance with given positive weights $w$ and independent uniform
processing times `TauCeti.Probability.uniformMeasure 0 2` so that $\mathbb{E}[P_j] = 1$ for every
job $j$. -/
noncomputable def mkUnitMeanInstance {n : ℕ} (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) : Instance n where
  w := w
  P _ := TauCeti.Probability.uniformMeasure 0 2
  w_pos := hw
  isProb _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 2)
  P_nonneg _ := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 2 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      linarith
    rw [hdisj, measure_empty, mul_zero]
  mean_integrable _ :=
    TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  mean_pos _ := by
    rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 2)]
    norm_num

@[simp]
theorem mkUnitMeanInstance_w {n : ℕ} (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
    (mkUnitMeanInstance w hw).w = w := by
  rfl

theorem mkUnitMeanInstance_P {n : ℕ} (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (j : Fin n) :
    (mkUnitMeanInstance w hw).P j = TauCeti.Probability.uniformMeasure 0 2 := by
  rfl

theorem expectedProcTime_mkUnitMeanInstance {n : ℕ} (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (j : Fin n) : (mkUnitMeanInstance w hw).expectedProcTime j = 1 := by
  rw [Instance.expectedProcTime_apply, mkUnitMeanInstance_P,
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Concrete two-job instance $I$ with $w_0 = 2, w_1 = 1$ and $\mathbb{E}[P_0] = \mathbb{E}[P_1]
= 1$, ordered in WSEPT order ($w_0 / \mathbb{E}[P_0] = 2 > 1 = w_1 / \mathbb{E}[P_1]$). -/
noncomputable def erratumLine282Instance : Instance 2 :=
  mkUnitMeanInstance ![2, 1] (fun j ↦ by fin_cases j <;> norm_num)

private theorem expectedProcTime_erratumLine282Instance (j : Fin 2) :
    erratumLine282Instance.expectedProcTime j = 1 :=
  expectedProcTime_mkUnitMeanInstance _ _ j

theorem antitone_erratumLine282Instance :
    Antitone (fun j ↦
      erratumLine282Instance.w j / erratumLine282Instance.expectedProcTime j) := by
  intro i j hij
  dsimp only
  simp_rw [expectedProcTime_erratumLine282Instance]
  fin_cases i <;> fin_cases j <;> simp_all [erratumLine282Instance]

theorem optCost_lt_maxCost_erratumLine282Instance :
    optCost erratumLine282Instance < maxCost erratumLine282Instance := by
  rw [← sub_pos, maxCost_sub_optCost_of_antitone_ratio _ antitone_erratumLine282Instance]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two, expectedProcTime_erratumLine282Instance]
  simp [erratumLine282Instance]

/-- Counterexample showing that the literal expression
$\Delta_{jk} = w_j \mathbb{E}[P_k] - w_j \mathbb{E}[P_j]$ does not satisfy the identity
$H_I - L_I = \sum_{j < k} \Delta_{jk}$. -/
theorem maxCost_sub_optCost_ne_sum_literalLine282Delta :
    maxCost erratumLine282Instance - optCost erratumLine282Instance ≠
      ∑ j : Fin 2, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        literalLine282Delta erratumLine282Instance j k := by
  rw [maxCost_sub_optCost_of_antitone_ratio _ antitone_erratumLine282Instance]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two, literalLine282Delta_apply,
    expectedProcTime_erratumLine282Instance]
  simp [erratumLine282Instance]
  norm_num

/-- Counterexample showing that the literal expression
$\Delta_{jk} = w_j \mathbb{E}[P_k] - w_j \mathbb{E}[P_j]$ falsifies the pairwise swap cost
expansion of $\mathrm{rog}_I(\Pi)$ for $\Pi = \mathrm{RND}$. -/
theorem rog_RND_ne_sum_literalLine282Delta :
    rog erratumLine282Instance RND ≠
      ∑ j : Fin 2, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        RND.probOrder erratumLine282Instance k j *
          (literalLine282Delta erratumLine282Instance j k /
            (∑ h : Fin 2, ∑ l ∈ Finset.univ.filter (fun l ↦ h < l),
              literalLine282Delta erratumLine282Instance h l)) := by
  rw [rog_RND erratumLine282Instance optCost_lt_maxCost_erratumLine282Instance]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two, literalLine282Delta_apply,
    expectedProcTime_erratumLine282Instance]
  simp [erratumLine282Instance]

/-! ### Part 4: Pairwise Ordering Probability Bound (Theorem 4.4) and Non-Invertibility -/

private theorem rog_le_one_sub_of_probOrder_ge_of_antitone {n : ℕ} (I : Instance n)
    (A : Algorithm n) {κ : ℝ} (hκ : κ ≤ 1)
    (h_wspt : Antitone (fun j ↦ I.w j / I.expectedProcTime j))
    (hprob : ∀ j k : Fin n,
      I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j → κ ≤ A.probOrder I j k) :
    rog I A ≤ 1 - κ := by
  rcases eq_or_lt_of_le (optCost_le_maxCost I) with heq | hlt
  · rw [rog_eq_zero_of_optCost_eq_maxCost I A heq]
    linarith
  · rw [rog_def, div_le_iff₀ (sub_pos.mpr hlt),
      cost_sub_optCost_eq_sum_pairwiseSwapCost I A h_wspt,
      maxCost_sub_optCost_eq_sum_pairwiseSwapCost I h_wspt, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    rcases eq_or_lt_of_le (h_wspt hjk.le) with hratio_eq | hratio_lt
    · rw [pairwiseSwapCost_eq_zero_of_ratio_eq I hratio_eq.symm, mul_zero, mul_zero]
    · have hswap : 0 ≤ pairwiseSwapCost I j k :=
        pairwiseSwapCost_nonneg_of_ratio_ge I hratio_lt.le
      have hsum := A.probOrder_add_probOrder_eq_one I hjk.ne
      have hkj : A.probOrder I k j ≤ 1 - κ := by
        linarith [hprob j k hratio_lt]
      exact mul_le_mul_of_nonneg_right hkj hswap

/-- If there exists $\kappa \le 1$ such that $\mathbb{P}[\Pi : j \to k] \ge \kappa$ for all pairs
of jobs $j, k$ with $w_j / \mathbb{E}[P_j] > w_k / \mathbb{E}[P_k]$, then
$\mathrm{rog}_I(\Pi) \le 1 - \kappa$. -/
theorem rog_le_one_sub_of_probOrder_ge {n : ℕ} (I : Instance n) (A : Algorithm n) {κ : ℝ}
    (hκ : κ ≤ 1)
    (hprob : ∀ j k : Fin n,
      I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j → κ ≤ A.probOrder I j k) :
    rog I A ≤ 1 - κ := by
  let τ := wsptPerm I.w I.expectedProcTime
  let I' := I.reindex τ
  let A' := reindexAlg A I τ
  have hrog : rog I A = rog I' A' := by
    rw [rog_def, rog_def, cost_reindexAlg, optCost_reindex_wsptPerm, maxCost_reindex_wsptPerm]
  rw [hrog]
  refine rog_le_one_sub_of_probOrder_ge_of_antitone I' A' hκ
    (antitone_ratio_reindex_wsptPerm I) fun j k hlt ↦ ?_
  rw [probOrder_reindexAlg]
  simp only [I', Instance.reindex_w, Instance.expectedProcTime_reindex_apply, Function.comp_apply]
    at hlt
  exact hprob (τ j) (τ k) hlt

/-- If $\mathbb{P}[\Pi : j \to k] \ge \kappa$ whenever
$w_j / \mathbb{E}[P_j] > w_k / \mathbb{E}[P_k]$ for every instance $I \in \mathcal{I}$, then
$\mathrm{rog}_{\mathcal{I}}(\Pi) \le 1 - \kappa$. -/
theorem rogSet_le_one_sub_of_probOrder_ge {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n)
    {κ : ℝ} (hκ : κ ≤ 1)
    (hprob : ∀ I ∈ ℐ, ∀ j k : Fin n,
      I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j → κ ≤ A.probOrder I j k) :
    rogSet ℐ A ≤ 1 - κ :=
  (rogSet_le_iff A (sub_nonneg.mpr hκ)).mpr fun I hI ↦
    rog_le_one_sub_of_probOrder_ge I A hκ (hprob I hI)

/-- If $\mathbb{P}[\Pi : j \to k] \ge 1/2$ whenever $w_j / \mathbb{E}[P_j] > w_k / \mathbb{E}[P_k]$,
then $\mathrm{rog}_I(\Pi) \le 1/2$. -/
theorem rog_le_one_half_of_probOrder_ge_one_half {n : ℕ} (I : Instance n) (A : Algorithm n)
    (hprob : ∀ j k : Fin n,
      I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j → 1 / 2 ≤ A.probOrder I j k) :
    rog I A ≤ 1 / 2 := by
  have h := rog_le_one_sub_of_probOrder_ge I A (by norm_num : (1 / 2 : ℝ) ≤ 1) hprob
  linarith

/-- If $\mathbb{P}[\Pi : k \to j] \le \mathbb{P}[\Pi : j \to k]$ whenever
$w_j / \mathbb{E}[P_j] > w_k / \mathbb{E}[P_k]$, then $\mathrm{rog}_I(\Pi) \le 1/2$. -/
theorem rog_le_one_half_of_probOrder_le_probOrder {n : ℕ} (I : Instance n) (A : Algorithm n)
    (hprob : ∀ j k : Fin n,
      I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j →
        A.probOrder I k j ≤ A.probOrder I j k) :
    rog I A ≤ 1 / 2 := by
  refine rog_le_one_half_of_probOrder_ge_one_half I A fun j k hlt ↦ ?_
  have hne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hsum := A.probOrder_add_probOrder_eq_one I hne
  linarith [hprob j k hlt]

/-- If $\mathbb{P}[\Pi : j \to k] \ge 1/2$ whenever $w_j / \mathbb{E}[P_j] > w_k / \mathbb{E}[P_k]$
for all $I \in \mathcal{I}$, then $\Pi \le_{\mathcal{I}} \mathrm{RND}$. -/
theorem algLe_RND_of_probOrder_ge_one_half {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n)
    (hprob : ∀ I ∈ ℐ, ∀ j k : Fin n,
      I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j → 1 / 2 ≤ A.probOrder I j k) :
    AlgLe ℐ A RND := by
  rw [algLe_RND_iff_rogSet_le_one_half, rogSet_le_iff A (by norm_num)]
  exact fun I hI ↦ rog_le_one_half_of_probOrder_ge_one_half I A (hprob I hI)

/-- If $\mathbb{P}[\Pi : k \to j] \le \mathbb{P}[\Pi : j \to k]$ whenever
$w_j / \mathbb{E}[P_j] > w_k / \mathbb{E}[P_k]$ for all $I \in \mathcal{I}$, then
$\Pi \le_{\mathcal{I}} \mathrm{RND}$. -/
theorem algLe_RND_of_probOrder_le_probOrder {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n)
    (hprob : ∀ I ∈ ℐ, ∀ j k : Fin n,
      I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j →
        A.probOrder I k j ≤ A.probOrder I j k) :
    AlgLe ℐ A RND := by
  rw [algLe_RND_iff_rogSet_le_one_half, rogSet_le_iff A (by norm_num)]
  exact fun I hI ↦ rog_le_one_half_of_probOrder_le_probOrder I A (hprob I hI)

/-- Two-job deterministic algorithm scheduling $0 \to 1$ when $w_0 \le 2$ and $1 \to 0$ when
$w_0 > 2$. -/
private noncomputable def switchOrderAlg : Algorithm 2 where
  dist I := PMF.pure (if I.w 0 ≤ 2 then 1 else Fin.revPerm)

/-- For general scheduling algorithms $\Pi, \Pi'$, the inequality
$\mathrm{rog}_{\mathcal{I}}(\Pi) \le \mathrm{rog}_{\mathcal{I}}(\Pi')$ does not imply
$\Pi \le_{\mathcal{I}} \Pi'$. -/
theorem exists_rogSet_le_not_algLe :
    ∃ (ℐ : Set (Instance 2)) (A A' : Algorithm 2),
      rogSet ℐ A ≤ rogSet ℐ A' ∧ ¬AlgLe ℐ A A' := by
  let I₁ : Instance 2 := erratumLine282Instance
  let I₂ : Instance 2 := mkUnitMeanInstance ![3, 1] (fun j ↦ by fin_cases j <;> norm_num)
  let ℐ : Set (Instance 2) := {I₁, I₂}
  have hE₁ : ∀ j : Fin 2, I₁.expectedProcTime j = 1 := expectedProcTime_erratumLine282Instance
  have hE₂ : ∀ j : Fin 2, I₂.expectedProcTime j = 1 := expectedProcTime_mkUnitMeanInstance _ _
  have hanti₂ : Antitone (fun j ↦ I₂.w j / I₂.expectedProcTime j) := by
    intro i j hij
    dsimp only
    simp_rw [hE₂]
    fin_cases i <;> fin_cases j <;> simp_all [I₂]
  have hprob_switch : ∀ (I : Instance 2) (j k : Fin 2),
      switchOrderAlg.probOrder I j k =
        if (if I.w 0 ≤ 2 then (1 : Equiv.Perm (Fin 2)) else Fin.revPerm).symm j <
            (if I.w 0 ≤ 2 then (1 : Equiv.Perm (Fin 2)) else Fin.revPerm).symm k
        then 1 else 0 := fun I j k ↦
    probOrder_pure (fun J ↦ if J.w 0 ≤ 2 then 1 else Fin.revPerm) I
  have hrog₂_A' : rog I₂ switchOrderAlg = 1 := by
    rw [rog_def, cost_sub_optCost_of_antitone_ratio I₂ switchOrderAlg hanti₂,
      maxCost_sub_optCost_of_antitone_ratio I₂ hanti₂]
    simp_rw [Finset.sum_filter, Fin.sum_univ_two, hprob_switch, hE₂]
    have h10 : ((if I₂.w 0 ≤ 2 then (1 : Equiv.Perm (Fin 2)) else Fin.revPerm).symm 1 <
        (if I₂.w 0 ≤ 2 then (1 : Equiv.Perm (Fin 2)) else Fin.revPerm).symm 0) := by
      have hw : ¬ I₂.w 0 ≤ 2 := by simp [I₂]; norm_num
      rw [ite_eq_right hw]
      decide
    rw [ite_eq_left h10]
    simp [I₂]
    norm_num
  refine ⟨ℐ, RND, switchOrderAlg, ?_, ?_⟩
  · have hRND : rogSet ℐ RND ≤ 1 / 2 := by
      rw [← algLe_RND_iff_rogSet_le_one_half]
    have hI₂_mem : I₂ ∈ ℐ := Set.mem_insert_of_mem I₁ rfl
    have hA' : 1 ≤ rogSet ℐ switchOrderAlg := by
      rw [← hrog₂_A']
      exact rog_le_rogSet switchOrderAlg hI₂_mem
    linarith
  · intro hle
    rw [algLe_iff] at hle
    have hI₁_mem : I₁ ∈ ℐ := Set.mem_insert I₁ {I₂}
    have hcost : cost I₁ RND ≤ cost I₁ switchOrderAlg := hle I₁ hI₁_mem
    have hsub₁ : cost I₁ switchOrderAlg - optCost I₁ = 0 := by
      rw [cost_sub_optCost_of_antitone_ratio I₁ switchOrderAlg antitone_erratumLine282Instance]
      simp_rw [Finset.sum_filter, Fin.sum_univ_two, hprob_switch, hE₁]
      have h10 : ¬ ((if I₁.w 0 ≤ 2 then (1 : Equiv.Perm (Fin 2)) else Fin.revPerm).symm 1 <
          (if I₁.w 0 ≤ 2 then (1 : Equiv.Perm (Fin 2)) else Fin.revPerm).symm 0) := by
        have hw : I₁.w 0 ≤ 2 := by simp [I₁, erratumLine282Instance]
        rw [ite_eq_left hw]
        decide
      rw [ite_eq_right h10]
      simp [I₁, erratumLine282Instance]
    have hsub_RND : cost I₁ RND - optCost I₁ = 1 / 2 := by
      rw [cost_RND_sub_optCost,
        maxCost_sub_optCost_of_antitone_ratio I₁ antitone_erratumLine282Instance]
      simp_rw [Finset.sum_filter, Fin.sum_univ_two, hE₁]
      simp [I₁, erratumLine282Instance]
      norm_num
    linarith

/-- Three-job deterministic algorithm that schedules jobs in order $0 \to 2 \to 1$ (swapping jobs
$1$ and $2$). -/
private noncomputable def swapLastPairAlg : Algorithm 3 where
  dist _ := PMF.pure (Equiv.swap (1 : Fin 3) 2)

/-- A bound $\mathrm{rog}_I(\Pi) \le \alpha$ does not imply that every pair of jobs with
$w_j / \mathbb{E}[P_j] > w_k / \mathbb{E}[P_k]$ is scheduled in order $j \to k$ with probability at
least $1 - \alpha$. -/
theorem exists_rog_le_not_forall_probOrder_ge :
    ∃ (I : Instance 3) (A : Algorithm 3) (α : ℝ),
      optCost I < maxCost I ∧ 0 < α ∧ α < 1 ∧ rog I A ≤ α ∧
        ∃ j k : Fin 3,
          I.w k / I.expectedProcTime k < I.w j / I.expectedProcTime j ∧
            A.probOrder I j k < 1 - α := by
  let I : Instance 3 := mkUnitMeanInstance ![4, 2, 1] (fun j ↦ by fin_cases j <;> norm_num)
  have hE : ∀ j : Fin 3, I.expectedProcTime j = 1 := expectedProcTime_mkUnitMeanInstance _ _
  have hanti : Antitone (fun j ↦ I.w j / I.expectedProcTime j) := by
    intro i j hij
    dsimp only
    simp_rw [hE]
    fin_cases i <;> fin_cases j <;> simp_all [I]; norm_num
  have hprob_swap : ∀ (J : Instance 3) (j k : Fin 3),
      swapLastPairAlg.probOrder J j k =
        if (Equiv.swap (1 : Fin 3) 2).symm j < (Equiv.swap (1 : Fin 3) 2).symm k
        then 1 else 0 := fun J j k ↦
    probOrder_pure (fun _ ↦ Equiv.swap (1 : Fin 3) 2) J
  have hmax_sub : maxCost I - optCost I = 6 := by
    rw [maxCost_sub_optCost_of_antitone_ratio I hanti]
    simp_rw [Finset.sum_filter, Fin.sum_univ_three, hE]
    simp [I]
    norm_num
  have hcost_sub : cost I swapLastPairAlg - optCost I = 1 := by
    rw [cost_sub_optCost_of_antitone_ratio I swapLastPairAlg hanti]
    simp_rw [Finset.sum_filter, Fin.sum_univ_three, hprob_swap, hE]
    have hsw1 : ¬ ((Equiv.swap (1 : Fin 3) 2).symm 1 < (Equiv.swap (1 : Fin 3) 2).symm 0) := by
      decide
    have hsw2 : ¬ ((Equiv.swap (1 : Fin 3) 2).symm 2 < (Equiv.swap (1 : Fin 3) 2).symm 0) := by
      decide
    have hsw3 : (Equiv.swap (1 : Fin 3) 2).symm 2 < (Equiv.swap (1 : Fin 3) 2).symm 1 := by
      decide
    rw [ite_eq_right hsw1, ite_eq_right hsw2, ite_eq_left hsw3]
    simp [I]
    norm_num
  refine ⟨I, swapLastPairAlg, 1 / 2, ?_, by norm_num, by norm_num, ?_, 1, 2, ?_, ?_⟩
  · linarith
  · rw [rog_def, hcost_sub, hmax_sub]
    norm_num
  · simp_rw [hE]; simp [I]
  · rw [hprob_swap]
    have h12 : ¬ ((Equiv.swap (1 : Fin 3) 2).symm 1 < (Equiv.swap (1 : Fin 3) 2).symm 2) := by
      decide
    rw [ite_eq_right h12]
    norm_num

end Papers.arxiv_2308_11461
