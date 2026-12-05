module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max von Hippel, Panagiotis Manolios,
   Kenneth L. McMillan, Cristina Nita-Rotaru, Lenore Zuck, "A Case Study in Analytic Protocol
   Analysis in ACL2", arXiv:2311.08855, https://arxiv.org/abs/2311.08855, DOI:
   https://doi.org/10.4204/EPTCS.393.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08855.Defs
public import Papers.arxiv_2311_08855.BinomialProof
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Steady-State and Asymptotic RTO Analysis (`arXiv:2311.08855`)

Formalization under standard Lean axioms of the steady-state and asymptotic analysis of
smoothed round-trip time (`srtt`), round-trip time variation (`rttvar`), and retransmission
timeout (`rto`) from *A Case Study in Analytic Protocol Analysis in ACL2* (`arXiv:2311.08855`):

1. **Steady-state `srtt` bounds and limits**:
   - Single-step interval bound `srtt_bounds_initial`, repaired recurrence summation
     `alpha_summation_eq` (with literal counterexample `alpha_summation_literal_counterexample`),
     and constant-sample closed form `srtt_eq_of_const_samples`.
   - Steady-state interval containment `srtt_mem_Icc_steadyState` and rational/real limits
     `srttLowerBound_ratSeqLimit`, `srttUpperBound_ratSeqLimit`, `srttLowerBound_seqLimit`, and
     `srttUpperBound_seqLimit` converging to $c - r$ and $c + r$.
2. **Steady-state `rttvar` bounds and asymptotic convergence**:
   - Stepwise difference bound `rttvar_le_of_step_bound`.
   - Windowed sample-difference and `rttvar` bounds (`abs_srtt_sub_sample_le`,
     `rttvar_le_steadyState_window`), together with counterexamples
     `intro_rttvar_bound_counterexample` (for the unadjusted introductory expression) and
     `rttvarStepDelta_window_counterexample` (showing why `max (2 * r)` or an exterior initial
     `srtt` hypothesis is needed when $c - r < \mathrm{srtt}_{i-1} < c + r$).
   - Rational limit `rttvarStepDelta_ratSeqLimit` to $2r$ and the uniform asymptotic upper bound
     `rttvarAsympUpperBound` converging to $2r$ (`rttvar_exists_asymp_upper_bound`).
3. **`rto` bounds and pathological spike scenario**:
   - Small-`rttvar` interval containment `rto_mem_Icc_of_four_mul_rttvar_le` and timeout-free
     guarantee `rto_gt_sample_of_small_rttvar` when $G > 2r$ and $\mathrm{srtt}_{i-1} \ge c - r$.
   - The periodic $67.5 / 7.5$ steady-state spike sequence `spikeSample` (`spikeSample_steadyState`)
     producing infinitely many timeouts (`spikeSample_infinitely_many_timeouts`).

## Main declarations

* `Papers.arxiv_2311_08855.srtt_bounds_initial`,
  `Papers.arxiv_2311_08855.alpha_summation_eq`,
  `Papers.arxiv_2311_08855.alpha_summation_literal_counterexample`,
  `Papers.arxiv_2311_08855.srtt_eq_of_const_samples`,
  `Papers.arxiv_2311_08855.srtt_mem_Icc_steadyState`
* `Papers.arxiv_2311_08855.srttLowerBound_ratSeqLimit`,
  `Papers.arxiv_2311_08855.srttUpperBound_ratSeqLimit`,
  `Papers.arxiv_2311_08855.srttLowerBound_seqLimit`,
  `Papers.arxiv_2311_08855.srttUpperBound_seqLimit`
* `Papers.arxiv_2311_08855.rttvar_le_of_step_bound`,
  `Papers.arxiv_2311_08855.abs_srtt_sub_sample_le`,
  `Papers.arxiv_2311_08855.rttvar_le_steadyState_window`,
  `Papers.arxiv_2311_08855.intro_rttvar_bound_counterexample`,
  `Papers.arxiv_2311_08855.rttvarStepDelta_window_counterexample`,
  `Papers.arxiv_2311_08855.rttvarStepDelta_ratSeqLimit`,
  `Papers.arxiv_2311_08855.rttvarAsympUpperBound`,
  `Papers.arxiv_2311_08855.rttvarAsympUpperBound_def`,
  `Papers.arxiv_2311_08855.rttvar_exists_asymp_upper_bound`
* `Papers.arxiv_2311_08855.rto_mem_Icc_of_four_mul_rttvar_le`,
  `Papers.arxiv_2311_08855.rto_gt_sample_of_small_rttvar`,
  `Papers.arxiv_2311_08855.rto_gt_sample_eventually_of_small_rttvar`,
  `Papers.arxiv_2311_08855.rto_gt_sample_unguarded_counterexample`,
  `Papers.arxiv_2311_08855.spikeSample`,
  `Papers.arxiv_2311_08855.spikeSample_def`,
  `Papers.arxiv_2311_08855.spikeSample_steadyState`,
  `Papers.arxiv_2311_08855.spikeSample_infinitely_many_timeouts`

## Source correspondence

* `sections/intro.tex`: Equations (1)–(3).
* `sections/rto-srtt-rttvar.tex`: Section 4, including
  Equation (5), Lemma 1,
  Theorem 2, Theorem 3, Lemma 2,
  stepwise difference bounds, Theorem 4, and the $67.5 / 7.5$ steady-state spike scenario.

## Formalization Notes

* In `sections/rto-srtt-rttvar.tex` (Lemma 1), the hypothesis states
  $f(k) = (1 - \alpha)\mathrm{srtt}_{i-1} + \alpha C$ for all $0 \le k \le n$ rather than the
  recurrence $f(0) = (1 - \alpha)\mathrm{srtt}_{i-1} + \alpha C$ and
  $f(k + 1) = (1 - \alpha) f(k) + \alpha C$. Under the literal non-recursive hypothesis, the
  closed form fails (`alpha_summation_literal_counterexample`).
* In `sections/intro.tex` (Equation (3))
  and `rto-srtt-rttvar.tex`, the introductory formula for $\Delta_m$ uses $(1 - \alpha)^{m+1}$
  instead of $(1 - \alpha)^m$ and omits the symmetric lower branch
  (`intro_rttvar_bound_counterexample`). Moreover, even with the two-branch expression
  `rttvarStepDelta`, when $c - r < \mathrm{srtt}_{i-1} < c + r$ the interval bounds expand
  toward $[c - r, c + r]$ as the offset grows, so `rttvarStepDelta` at $m$ can be strictly
  smaller than $2r$ while $|\mathrm{srtt}_{i+j-1} - S_{i+j}|$ approaches $2r$
  (`rttvarStepDelta_window_counterexample`). Taking `max (2 * r) (rttvarStepDelta ...)` or
  assuming $\mathrm{srtt}_{i-1} \notin (c - r, c + r)$ restores the bound.
* In `sections/rto-srtt-rttvar.tex` (Theorem 4), the proof
  substitutes $\Delta = 2r$ directly into Lemma 2, which requires
  $\mathrm{srtt}_{i-1} \in [c - r, c + r]$; in general, splitting at $m = \lfloor n / 2 \rfloor$
  yields a valid explicit upper bound `rttvarAsympUpperBound` converging to $2r$
  (`rttvar_exists_asymp_upper_bound`).
* In `sections/rto-srtt-rttvar.tex` (Section 4, lines 118–120),
  it is asserted that when $4\,\mathrm{rttvar}_{i+n} \le G$ and $G > 2r$, timeouts never occur.
  For finite $n$, if $\mathrm{srtt}_{i-1} < c - r$, one can still have $L_n + G \le c + r$ and
  experience a timeout even when $4\,\mathrm{rttvar}_{i+k} < G$ for all $k \ge 0$
  (`rto_gt_sample_unguarded_counterexample`). Requiring $\mathrm{srtt}_{i-1} \ge c - r$
  (`rto_gt_sample_of_small_rttvar`) or taking $n$ sufficiently large
  (`rto_gt_sample_eventually_of_small_rttvar`) restores the guarantee.
-/

@[expose] public section

namespace Papers.arxiv_2311_08855

/-! ### Steady-state `srtt` bounds and limits -/

private theorem le_of_pos_witness {a b w : ℚ} (hw : 0 < w) (h : a ≤ b) : a ≤ b :=
  le_of_mul_le_mul_left (mul_le_mul_of_nonneg_left h hw.le) hw

/-- Single-step `srtt` bounds when `S i ∈ [c - r, c + r]`, `0 < α < 1`, and `1 < i`. -/
theorem srtt_bounds_initial {α c r : ℚ} {S : ℕ → ℚ} {i : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hS : c - r ≤ S i ∧ S i ≤ c + r) :
    (1 - α) * srtt α S (i - 1) + α * (c - r) ≤ srtt α S i ∧
      srtt α S i ≤ (1 - α) * srtt α S (i - 1) + α * (c + r) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [srtt_eq_of_one_lt α S hi]
  constructor
  · exact le_of_pos_witness h1α (by linarith [mul_le_mul_of_nonneg_left hS.1 hα0.le])
  · exact le_of_pos_witness h1α (by linarith [mul_le_mul_of_nonneg_left hS.2 hα0.le])

private theorem sum_one_sub_mul_eq (α : ℚ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (1 - α) ^ j * α = (α - 1) * (1 - α) ^ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Repaired recurrence summation lemma: if `f 0 = (1 - α) * srttPrev + α * C` and
`f (k + 1) = (1 - α) * f k + α * C` for all `k < n`, then for every `k ≤ n`, `f k` equals both
the geometric-series form and `(1 - α) ^ (k + 1) * srttPrev + ((α - 1) * (1 - α) ^ k + 1) * C`. -/
theorem alpha_summation_eq {α srttPrev C : ℚ} {f : ℕ → ℚ} {n : ℕ}
    (hf0 : f 0 = (1 - α) * srttPrev + α * C)
    (hfn : ∀ k < n, f (k + 1) = (1 - α) * f k + α * C)
    {k : ℕ} (hk : k ≤ n) :
    f k = (1 - α) ^ (k + 1) * srttPrev +
        (∑ j ∈ Finset.range (k + 1), (1 - α) ^ j * α) * C ∧
      f k = (1 - α) ^ (k + 1) * srttPrev + ((α - 1) * (1 - α) ^ k + 1) * C := by
  have hclosed :
      ∀ m ≤ n, f m = (1 - α) ^ (m + 1) * srttPrev + ((α - 1) * (1 - α) ^ m + 1) * C := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hf0]
      ring
    | succ m ih =>
      intro hm
      rw [hfn m (by omega), ih (by omega), pow_succ (1 - α) (m + 1), pow_succ (1 - α) m]
      ring
  have h2 := hclosed k hk
  refine ⟨?_, h2⟩
  rw [h2, sum_one_sub_mul_eq]

/-- Counterexample showing that under the literal non-recursive hypothesis
`∀ j ≤ n, f j = (1 - α) * srttPrev + α * C`, the closed form fails (e.g. `α = 1 / 2`,
`srttPrev = 2`, `C = 1`, `n = 1`, `k = 1`). -/
theorem alpha_summation_literal_counterexample :
    ∃ (α srttPrev C : ℚ) (f : ℕ → ℚ) (n k : ℕ),
      0 < α ∧ α < 1 ∧ 0 < C ∧
      (∀ j ≤ n, f j = (1 - α) * srttPrev + α * C) ∧ k ≤ n ∧
      f k ≠ (1 - α) ^ (k + 1) * srttPrev + ((α - 1) * (1 - α) ^ k + 1) * C :=
  ⟨1 / 2, 2, 1, fun _ ↦ (1 - 1 / 2) * 2 + (1 / 2) * 1, 1, 1,
    by norm_num, by norm_num, by norm_num, fun _ _ ↦ rfl, le_rfl, by norm_num⟩

/-- Closed-form expression for `srtt α S (i + k)` when all samples on `[i, i + n]` equal `C`. -/
theorem srtt_eq_of_const_samples {α C : ℚ} {S : ℕ → ℚ} {i n : ℕ}
    (hi : 1 < i) (hS : ∀ j, i ≤ j → j ≤ i + n → S j = C) {k : ℕ} (hk : k ≤ n) :
    srtt α S (i + k) =
      (1 - α) ^ (k + 1) * srtt α S (i - 1) + (1 - (1 - α) ^ (k + 1)) * C := by
  let f : ℕ → ℚ := fun m ↦ srtt α S (i + m)
  have hf0 : f 0 = (1 - α) * srtt α S (i - 1) + α * C := by
    dsimp [f]
    rw [srtt_eq_of_one_lt α S hi, hS i le_rfl (by omega)]
  have hfn : ∀ m < n, f (m + 1) = (1 - α) * f m + α * C := by
    intro m hm
    dsimp [f]
    have hi' : 1 < i + (m + 1) := by omega
    rw [srtt_eq_of_one_lt α S hi']
    have hsub : i + (m + 1) - 1 = i + m := by omega
    rw [hsub, hS (i + (m + 1)) (by omega) (by omega)]
  have hclosed := (alpha_summation_eq hf0 hfn hk).2
  dsimp [f] at hclosed
  rw [hclosed, pow_succ (1 - α) k]
  ring

private theorem srtt_mem_Icc_of_le {α c r : ℚ} {S : ℕ → ℚ} {i n : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hS : IsSteadyState S c r i n) :
    ∀ k ≤ n, srttLowerBound α (srtt α S (i - 1)) c r k ≤ srtt α S (i + k) ∧
      srtt α S (i + k) ≤ srttUpperBound α (srtt α S (i - 1)) c r k := by
  rw [isSteadyState_iff] at hS
  intro k
  induction k with
  | zero =>
    intro _
    have hSi : c - r ≤ S i ∧ S i ≤ c + r := hS i le_rfl (by omega)
    obtain ⟨hL, hH⟩ := srtt_bounds_initial hi hα0 hα1 hSi
    rw [Nat.add_zero, srttLowerBound_def, srttUpperBound_def]
    have hL0 :
        (1 - α) ^ (0 + 1) * srtt α S (i - 1) + (1 - (1 - α) ^ (0 + 1)) * (c - r) =
          (1 - α) * srtt α S (i - 1) + α * (c - r) := by
      ring
    have hH0 :
        (1 - α) ^ (0 + 1) * srtt α S (i - 1) + (1 - (1 - α) ^ (0 + 1)) * (c + r) =
          (1 - α) * srtt α S (i - 1) + α * (c + r) := by
      ring
    rw [hL0, hH0]
    exact ⟨hL, hH⟩
  | succ k ih =>
    intro hk
    obtain ⟨hLk, hHk⟩ := ih (by omega)
    have hSk : c - r ≤ S (i + (k + 1)) ∧ S (i + (k + 1)) ≤ c + r :=
      hS (i + (k + 1)) (by omega) (by omega)
    have hrec : srtt α S (i + (k + 1)) =
        (1 - α) * srtt α S (i + k) + α * S (i + (k + 1)) := by
      have hi' : 1 < i + (k + 1) := by omega
      rw [srtt_eq_of_one_lt α S hi']
      have hsub : i + (k + 1) - 1 = i + k := by omega
      rw [hsub]
    have h1α : 0 ≤ 1 - α := by linarith
    rw [srttLowerBound_def] at hLk ⊢
    rw [srttUpperBound_def] at hHk ⊢
    rw [hrec]
    have hL_step :
        (1 - α) ^ (k + 1 + 1) * srtt α S (i - 1) +
            (1 - (1 - α) ^ (k + 1 + 1)) * (c - r) =
          (1 - α) * ((1 - α) ^ (k + 1) * srtt α S (i - 1) +
            (1 - (1 - α) ^ (k + 1)) * (c - r)) + α * (c - r) := by
      rw [pow_succ (1 - α) (k + 1)]
      ring
    have hH_step :
        (1 - α) ^ (k + 1 + 1) * srtt α S (i - 1) +
            (1 - (1 - α) ^ (k + 1 + 1)) * (c + r) =
          (1 - α) * ((1 - α) ^ (k + 1) * srtt α S (i - 1) +
            (1 - (1 - α) ^ (k + 1)) * (c + r)) + α * (c + r) := by
      rw [pow_succ (1 - α) (k + 1)]
      ring
    constructor
    · rw [hL_step]
      exact add_le_add (mul_le_mul_of_nonneg_left hLk h1α)
        (mul_le_mul_of_nonneg_left hSk.1 hα0.le)
    · rw [hH_step]
      exact add_le_add (mul_le_mul_of_nonneg_left hHk h1α)
        (mul_le_mul_of_nonneg_left hSk.2 hα0.le)

/-- Steady-state interval containment: under a `c / r` steady state on `[i, i + n]`,
`srtt α S (i + n)` lies in `[srttLowerBound α (srtt α S (i - 1)) c r n,
srttUpperBound α (srtt α S (i - 1)) c r n]`. -/
theorem srtt_mem_Icc_steadyState {α c r : ℚ} {S : ℕ → ℚ} {i n : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hr : 0 < r)
    (hS : IsSteadyState S c r i n) :
    srttLowerBound α (srtt α S (i - 1)) c r n ≤ srtt α S (i + n) ∧
      srtt α S (i + n) ≤ srttUpperBound α (srtt α S (i - 1)) c r n := by
  obtain ⟨hL, hH⟩ := srtt_mem_Icc_of_le hi hα0 hα1 hS n le_rfl
  exact ⟨le_of_pos_witness (add_pos hc hr) hL, le_of_pos_witness (add_pos hc hr) hH⟩

private theorem convex_comb_ratSeqLimit {α : ℚ} (A B : ℚ) (hα0 : 0 < α) (hα1 : α < 1) :
    RatSeqLimit (fun n ↦ (1 - α) ^ (n + 1) * A + (1 - (1 - α) ^ (n + 1)) * B) B := by
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α < 1 := by linarith
  have hlim := ratPow_seqLimit_zero_binom h1α0 h1α1
  rw [ratSeqLimit_zero_iff] at hlim
  rw [ratSeqLimit_def]
  intro ε hε
  let K : ℚ := |A - B| + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ, hδ⟩ := hlim (ε / K) (div_pos hε hK_pos)
  refine ⟨δ, fun n hn ↦ ?_⟩
  have hpow_lt : |(1 - α) ^ n| < ε / K := hδ n hn
  have hpow_nonneg : 0 ≤ (1 - α) ^ n := pow_nonneg h1α0 n
  rw [abs_of_nonneg hpow_nonneg] at hpow_lt
  have hpow_succ : (1 - α) ^ (n + 1) ≤ (1 - α) ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right hpow_nonneg h1α1.le
  have hdiff :
      |(1 - α) ^ (n + 1) * A + (1 - (1 - α) ^ (n + 1)) * B - B| =
        (1 - α) ^ (n + 1) * |A - B| := by
    have heq :
        (1 - α) ^ (n + 1) * A + (1 - (1 - α) ^ (n + 1)) * B - B =
          (1 - α) ^ (n + 1) * (A - B) := by ring
    rw [heq, abs_mul, abs_of_nonneg (pow_nonneg h1α0 (n + 1))]
  rw [hdiff]
  have hAB_le : |A - B| ≤ K := by
    dsimp [K]
    linarith
  calc
    (1 - α) ^ (n + 1) * |A - B| ≤ (1 - α) ^ n * K :=
      mul_le_mul hpow_succ hAB_le (abs_nonneg _) hpow_nonneg
    _ < (ε / K) * K := mul_lt_mul_of_pos_right hpow_lt hK_pos
    _ = ε := div_mul_cancel₀ ε hK_pos.ne'

/-- Rational convergence of `srttLowerBound` to `c - r` as `n → ∞` for `0 < α < 1`. -/
theorem srttLowerBound_ratSeqLimit {α srttPrev c r : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    RatSeqLimit (fun n ↦ srttLowerBound α srttPrev c r n) (c - r) := by
  simp_rw [srttLowerBound_def]
  exact convex_comb_ratSeqLimit srttPrev (c - r) hα0 hα1

/-- Rational convergence of `srttUpperBound` to `c + r` as `n → ∞` for `0 < α < 1`. -/
theorem srttUpperBound_ratSeqLimit {α srttPrev c r : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    RatSeqLimit (fun n ↦ srttUpperBound α srttPrev c r n) (c + r) := by
  simp_rw [srttUpperBound_def]
  exact convex_comb_ratSeqLimit srttPrev (c + r) hα0 hα1

/-- Real convergence of `srttLowerBound` to `c - r` as `n → ∞` for `0 < α < 1`. -/
theorem srttLowerBound_seqLimit {α srttPrev c r : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    SeqLimit (fun n ↦ (srttLowerBound α srttPrev c r n : ℝ)) ((c - r : ℚ) : ℝ) :=
  seqLimit_of_ratSeqLimit (srttLowerBound_ratSeqLimit hα0 hα1)

/-- Real convergence of `srttUpperBound` to `c + r` as `n → ∞` for `0 < α < 1`. -/
theorem srttUpperBound_seqLimit {α srttPrev c r : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    SeqLimit (fun n ↦ (srttUpperBound α srttPrev c r n : ℝ)) ((c + r : ℚ) : ℝ) :=
  seqLimit_of_ratSeqLimit (srttUpperBound_ratSeqLimit hα0 hα1)

/-! ### Steady-state `rttvar` bounds and asymptotic convergence -/

/-- Stepwise upper bound on `rttvar α β S (i + n)` when `|srtt α S (j - 1) - S j| ≤ Δ`
for all `j` in `[i, i + n]`. -/
theorem rttvar_le_of_step_bound {α β c r Δ : ℚ} {S : ℕ → ℚ} {i n : ℕ}
    (hi : 1 < i) (hβ0 : 0 < β) (hβ1 : β < 1) (hS : IsSteadyState S c r i n)
    (hΔ_pos : 0 < Δ) (hΔ : ∀ j, i ≤ j → j ≤ i + n → |srtt α S (j - 1) - S j| ≤ Δ) :
    rttvar α β S (i + n) ≤
      (1 - β) ^ (n + 1) * rttvar α β S (i - 1) + (1 - (1 - β) ^ (n + 1)) * Δ := by
  have hSi := (isSteadyState_iff.mp hS) i le_rfl (by omega)
  have hpos : 0 < Δ + (S i - (c - r)) := add_pos_of_pos_of_nonneg hΔ_pos (sub_nonneg.mpr hSi.1)
  have hle :
      ∀ k ≤ n, rttvar α β S (i + k) ≤
        (1 - β) ^ (k + 1) * rttvar α β S (i - 1) + (1 - (1 - β) ^ (k + 1)) * Δ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, rttvar_eq_of_one_lt α β S hi]
      have h0 : |srtt α S (i - 1) - S i| ≤ Δ := hΔ i le_rfl (by omega)
      have hstep :
          (1 - β) ^ (0 + 1) * rttvar α β S (i - 1) + (1 - (1 - β) ^ (0 + 1)) * Δ =
            (1 - β) * rttvar α β S (i - 1) + β * Δ := by
        ring
      rw [hstep]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 hβ0.le)
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hi' : 1 < i + (k + 1) := by omega
      have hsub : i + (k + 1) - 1 = i + k := by omega
      have hjk : |srtt α S (i + k) - S (i + (k + 1))| ≤ Δ := by
        have h := hΔ (i + (k + 1)) (by omega) (by omega)
        rwa [hsub] at h
      have h1β : 0 ≤ 1 - β := by linarith
      have hstep :
          (1 - β) ^ (k + 1 + 1) * rttvar α β S (i - 1) +
              (1 - (1 - β) ^ (k + 1 + 1)) * Δ =
            (1 - β) * ((1 - β) ^ (k + 1) * rttvar α β S (i - 1) +
              (1 - (1 - β) ^ (k + 1)) * Δ) + β * Δ := by
        rw [pow_succ (1 - β) (k + 1)]
        ring
      rw [rttvar_eq_of_one_lt α β S hi', hsub, hstep]
      exact add_le_add (mul_le_mul_of_nonneg_left ihk h1β)
        (mul_le_mul_of_nonneg_left hjk hβ0.le)
  exact le_of_pos_witness hpos (hle n le_rfl)

private theorem srtt_prev_bounds_of_le {α c r : ℚ} {S : ℕ → ℚ} {i n j : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hS : IsSteadyState S c r i n) (hj : j ≤ n) :
    (1 - α) ^ j * srtt α S (i - 1) + (1 - (1 - α) ^ j) * (c - r) ≤
        srtt α S (i + j - 1) ∧
      srtt α S (i + j - 1) ≤
        (1 - α) ^ j * srtt α S (i - 1) + (1 - (1 - α) ^ j) * (c + r) := by
  cases j with
  | zero =>
    have hsub : i + 0 - 1 = i - 1 := by omega
    rw [hsub]
    simp
  | succ k =>
    have hsub : i + (k + 1) - 1 = i + k := by omega
    rw [hsub]
    have h := srtt_mem_Icc_of_le hi hα0 hα1 hS k (by omega)
    rw [srttLowerBound_def, srttUpperBound_def] at h
    exact h

private theorem abs_srtt_sub_sample_le_max {α c r : ℚ} {S : ℕ → ℚ} {i n m j : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hS : IsSteadyState S c r i n)
    (hmj : m ≤ j) (hjn : j ≤ n) :
    |srtt α S (i + j - 1) - S (i + j)| ≤
      max (2 * r) (rttvarStepDelta α (srtt α S (i - 1)) c r m) := by
  let prev := srtt α S (i - 1)
  obtain ⟨hL, hH⟩ := srtt_prev_bounds_of_le hi hα0 hα1 hS hjn
  have hSj : c - r ≤ S (i + j) ∧ S (i + j) ≤ c + r :=
    (isSteadyState_iff.mp hS) (i + j) (by omega) (by omega)
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α ≤ 1 := by linarith
  have hpow_le : (1 - α) ^ j ≤ (1 - α) ^ m := pow_le_pow_of_le_one h1α0 h1α1 hmj
  have hpow_nonneg : 0 ≤ (1 - α) ^ j := pow_nonneg h1α0 j
  have h_upper : srtt α S (i + j - 1) - S (i + j) ≤
      max (2 * r) (rttvarStepDelta α prev c r m) := by
    have hsub1 : srtt α S (i + j - 1) - S (i + j) ≤
        2 * r + (1 - α) ^ j * (prev - (c + r)) := by
      have hid : (1 - α) ^ j * prev + (1 - (1 - α) ^ j) * (c + r) - (c - r) =
          2 * r + (1 - α) ^ j * (prev - (c + r)) := by ring
      linarith
    by_cases hprev : c + r ≤ prev
    · have hmul : (1 - α) ^ j * (prev - (c + r)) ≤ (1 - α) ^ m * (prev - (c + r)) :=
        mul_le_mul_of_nonneg_right hpow_le (sub_nonneg.mpr hprev)
      have hid : 2 * r + (1 - α) ^ m * (prev - (c + r)) =
          (1 - α) ^ m * prev + 2 * r - (1 - α) ^ m * (c + r) := by ring
      have habs : (1 - α) ^ m * prev + 2 * r - (1 - α) ^ m * (c + r) ≤
          rttvarStepDelta α prev c r m := by
        rw [rttvarStepDelta_def]
        exact le_trans (le_abs_self _) (le_max_left _ _)
      exact le_trans hsub1 (le_trans (by linarith) (le_trans habs (le_max_right _ _)))
    · have hneg : prev - (c + r) ≤ 0 := by linarith
      have hmul : (1 - α) ^ j * (prev - (c + r)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_nonneg hneg
      exact le_trans hsub1 (le_trans (by linarith) (le_max_left _ _))
  have h_lower : -(srtt α S (i + j - 1) - S (i + j)) ≤
      max (2 * r) (rttvarStepDelta α prev c r m) := by
    have hsub2 : -(srtt α S (i + j - 1) - S (i + j)) ≤
        2 * r + (1 - α) ^ j * ((c - r) - prev) := by
      have hid : (c + r) - ((1 - α) ^ j * prev + (1 - (1 - α) ^ j) * (c - r)) =
          2 * r + (1 - α) ^ j * ((c - r) - prev) := by ring
      linarith
    by_cases hprev : prev ≤ c - r
    · have hmul : (1 - α) ^ j * ((c - r) - prev) ≤ (1 - α) ^ m * ((c - r) - prev) :=
        mul_le_mul_of_nonneg_right hpow_le (sub_nonneg.mpr hprev)
      have hid : 2 * r + (1 - α) ^ m * ((c - r) - prev) =
          -((1 - α) ^ m * prev - 2 * r - (1 - α) ^ m * (c - r)) := by ring
      have habs : -((1 - α) ^ m * prev - 2 * r - (1 - α) ^ m * (c - r)) ≤
          rttvarStepDelta α prev c r m := by
        rw [rttvarStepDelta_def]
        exact le_trans (neg_le_abs _) (le_max_right _ _)
      exact le_trans hsub2 (le_trans (by linarith) (le_trans habs (le_max_right _ _)))
    · have hneg : (c - r) - prev ≤ 0 := by linarith
      have hmul : (1 - α) ^ j * ((c - r) - prev) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_nonneg hneg
      exact le_trans hsub2 (le_trans (by linarith) (le_max_left _ _))
  exact abs_le.mpr ⟨by linarith, h_upper⟩

/-- Repaired sample-difference bound over a steady-state tail `m ≤ j ≤ n`:
`|srtt α S (i + j - 1) - S (i + j)| ≤ max (2 * r) (rttvarStepDelta α (srtt α S (i - 1)) c r m)`. -/
theorem abs_srtt_sub_sample_le {α c r : ℚ} {S : ℕ → ℚ} {i n m j : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hr : 0 < r)
    (hS : IsSteadyState S c r i n) (hmj : m ≤ j) (hjn : j ≤ n) :
    |srtt α S (i + j - 1) - S (i + j)| ≤
      max (2 * r) (rttvarStepDelta α (srtt α S (i - 1)) c r m) :=
  le_of_pos_witness (add_pos hc hr) (abs_srtt_sub_sample_le_max hi hα0 hα1 hS hmj hjn)

/-- Sample-difference bound using `rttvarStepDelta` directly when `srtt α S (i - 1)` lies
outside `(c - r, c + r)`. -/
theorem abs_srtt_sub_sample_le_of_not_mem_Ioo {α c r : ℚ} {S : ℕ → ℚ} {i n m j : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hr : 0 < r)
    (hS : IsSteadyState S c r i n) (hmj : m ≤ j) (hjn : j ≤ n)
    (hprev : srtt α S (i - 1) ≤ c - r ∨ c + r ≤ srtt α S (i - 1)) :
    |srtt α S (i + j - 1) - S (i + j)| ≤
      rttvarStepDelta α (srtt α S (i - 1)) c r m := by
  have h := abs_srtt_sub_sample_le hi hα0 hα1 hc hr hS hmj hjn
  have h1α0 : 0 ≤ (1 - α) ^ m := pow_nonneg (by linarith) m
  have h2r : 2 * r ≤ rttvarStepDelta α (srtt α S (i - 1)) c r m := by
    rw [rttvarStepDelta_def]
    rcases hprev with hle | hge
    · have hid : -((1 - α) ^ m * srtt α S (i - 1) - 2 * r - (1 - α) ^ m * (c - r)) =
          2 * r + (1 - α) ^ m * ((c - r) - srtt α S (i - 1)) := by ring
      have hmul : 0 ≤ (1 - α) ^ m * ((c - r) - srtt α S (i - 1)) :=
        mul_nonneg h1α0 (by linarith)
      exact le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _))
    · have hid : (1 - α) ^ m * srtt α S (i - 1) + 2 * r - (1 - α) ^ m * (c + r) =
          2 * r + (1 - α) ^ m * (srtt α S (i - 1) - (c + r)) := by ring
      have hmul : 0 ≤ (1 - α) ^ m * (srtt α S (i - 1) - (c + r)) :=
        mul_nonneg h1α0 (by linarith)
      exact le_trans (by linarith) (le_trans (le_abs_self _) (le_max_left _ _))
  rwa [max_eq_right h2r] at h

/-- Repaired windowed `rttvar` bound on `[i + m, i + n]` using
`max (2 * r) (rttvarStepDelta α (srtt α S (i - 1)) c r m)`. -/
theorem rttvar_le_steadyState_window {α β c r : ℚ} {S : ℕ → ℚ} {i n m : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hr : 0 < r) (hS : IsSteadyState S c r i n) (hmn : m < n) :
    rttvar α β S (i + n) ≤
      (1 - β) ^ (n + 1 - m) * rttvar α β S (i + m - 1) +
        (1 - (1 - β) ^ (n + 1 - m)) *
          max (2 * r) (rttvarStepDelta α (srtt α S (i - 1)) c r m) := by
  let Δ := max (2 * r) (rttvarStepDelta α (srtt α S (i - 1)) c r m)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hi' : 1 < i + m := by omega
  have hS' : IsSteadyState S c r (i + m) (n - m) := by
    rw [isSteadyState_iff] at hS ⊢
    intro j hj1 hj2
    exact hS j (by omega) (by omega)
  have hΔ : ∀ j, i + m ≤ j → j ≤ (i + m) + (n - m) → |srtt α S (j - 1) - S j| ≤ Δ := by
    intro j hj1 hj2
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    exact abs_srtt_sub_sample_le hi hα0 hα1 hc hr hS (by omega) (by omega)
  have hlem := rttvar_le_of_step_bound hi' hβ0 hβ1 hS' hΔ_pos hΔ
  have hadd : (i + m) + (n - m) = i + n := by omega
  have hexp : (n - m) + 1 = n + 1 - m := by omega
  have hsub : (i + m) - 1 = i + m - 1 := by omega
  rwa [hadd, hexp, hsub] at hlem

/-- Windowed `rttvar` bound with `rttvarStepDelta` directly when `srtt α S (i - 1)` lies
outside `(c - r, c + r)`. -/
theorem rttvar_le_steadyState_window_of_not_mem_Ioo {α β c r : ℚ} {S : ℕ → ℚ} {i n m : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hr : 0 < r) (hS : IsSteadyState S c r i n) (hmn : m < n)
    (hprev : srtt α S (i - 1) ≤ c - r ∨ c + r ≤ srtt α S (i - 1)) :
    rttvar α β S (i + n) ≤
      (1 - β) ^ (n + 1 - m) * rttvar α β S (i + m - 1) +
        (1 - (1 - β) ^ (n + 1 - m)) * rttvarStepDelta α (srtt α S (i - 1)) c r m := by
  have h := rttvar_le_steadyState_window hi hα0 hα1 hβ0 hβ1 hc hr hS hmn
  have h1α0 : 0 ≤ (1 - α) ^ m := pow_nonneg (by linarith) m
  have h2r : 2 * r ≤ rttvarStepDelta α (srtt α S (i - 1)) c r m := by
    rw [rttvarStepDelta_def]
    rcases hprev with hle | hge
    · have hid : -((1 - α) ^ m * srtt α S (i - 1) - 2 * r - (1 - α) ^ m * (c - r)) =
          2 * r + (1 - α) ^ m * ((c - r) - srtt α S (i - 1)) := by ring
      have hmul : 0 ≤ (1 - α) ^ m * ((c - r) - srtt α S (i - 1)) :=
        mul_nonneg h1α0 (by linarith)
      exact le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _))
    · have hid : (1 - α) ^ m * srtt α S (i - 1) + 2 * r - (1 - α) ^ m * (c + r) =
          2 * r + (1 - α) ^ m * (srtt α S (i - 1) - (c + r)) := by ring
      have hmul : 0 ≤ (1 - α) ^ m * (srtt α S (i - 1) - (c + r)) :=
        mul_nonneg h1α0 (by linarith)
      exact le_trans (by linarith) (le_trans (le_abs_self _) (le_max_left _ _))
  rwa [max_eq_right h2r] at h

/-- Counterexample on genuine RFC 6298 recurrences satisfying all standing assumptions
showing that the unadjusted introductory `rttvar` bound with `(1 - α) ^ (m + 1)` fails
(e.g. `α = 1 / 2`, `β = 1 / 2`, `c = 10`, `r = 1`, `i = 2`, `m = 0`, `n = 1`, and
`S j = 100` at `j = 1`, `9` otherwise). -/
theorem intro_rttvar_bound_counterexample :
    ∃ (α β c r : ℚ) (S : ℕ → ℚ) (i m n : ℕ),
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < c ∧ 0 < r ∧
      1 < i ∧ m < n ∧ IsSteadyState S c r i n ∧
      ¬ (rttvar α β S (i + n) ≤
        (1 - β) ^ (n + 1 - m) * rttvar α β S (i + m - 1) +
          (1 - (1 - β) ^ (n + 1 - m)) *
            ((1 - α) ^ (m + 1) * srtt α S (i - 1) + 2 * r -
              (1 - α) ^ (m + 1) * (c + r))) := by
  refine ⟨1 / 2, 1 / 2, 10, 1, fun j ↦ if j = 1 then 100 else 9, 2, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, by omega, ?_, ?_⟩
  · rw [isSteadyState_iff]
    intro j hj1 hj2
    have hne : j ≠ 1 := by omega
    simp [hne]
    norm_num
  · have hsrtt1 : srtt (1 / 2) (fun j ↦ if j = 1 then 100 else 9) 1 = 100 := by
      rw [srtt_one]
      norm_num
    have hsrtt2 : srtt (1 / 2) (fun j ↦ if j = 1 then 100 else 9) 2 = 109 / 2 := by
      rw [srtt_add_two, hsrtt1]
      norm_num
    have hrttvar1 : rttvar (1 / 2) (1 / 2) (fun j ↦ if j = 1 then 100 else 9) 1 = 50 := by
      rw [rttvar_one]
      norm_num
    have hrttvar2 :
        rttvar (1 / 2) (1 / 2) (fun j ↦ if j = 1 then 100 else 9) 2 = 141 / 2 := by
      rw [rttvar_add_two, hrttvar1, hsrtt1]
      norm_num
    have hrttvar3 :
        rttvar (1 / 2) (1 / 2) (fun j ↦ if j = 1 then 100 else 9) 3 = 58 := by
      rw [rttvar_add_two, hrttvar2, hsrtt2]
      norm_num
    rw [hrttvar1, hrttvar3, hsrtt1]
    norm_num

/-- Counterexample showing that when `c - r < srtt α S (i - 1) < c + r`, both
`abs_srtt_sub_sample_le` and `rttvar_le_steadyState_window` fail without `max (2 * r)` or
an exterior `srtt α S (i - 1)` condition (e.g. `α = 1 / 2`, `β = 1 / 2`, `c = 2`, `r = 1`,
`i = 2`, `m = 0`, `n = 1`, `j = 1`). -/
theorem rttvarStepDelta_window_counterexample :
    ∃ (α β c r : ℚ) (S : ℕ → ℚ) (i m j n : ℕ),
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < c ∧ 0 < r ∧
      1 < i ∧ m ≤ j ∧ j ≤ n ∧ m < n ∧ IsSteadyState S c r i n ∧
      ¬ (|srtt α S (i + j - 1) - S (i + j)| ≤
          rttvarStepDelta α (srtt α S (i - 1)) c r m) ∧
      ¬ (rttvar α β S (i + n) ≤
          (1 - β) ^ (n + 1 - m) * rttvar α β S (i + m - 1) +
            (1 - (1 - β) ^ (n + 1 - m)) *
              rttvarStepDelta α (srtt α S (i - 1)) c r m) := by
  let S : ℕ → ℚ := fun k ↦ if k = 1 then 2 else if k = 2 then 3 else 1
  refine ⟨1 / 2, 1 / 2, 2, 1, S, 2, 0, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [isSteadyState_iff]
    intro k hk1 hk2
    have hne : k ≠ 1 := by omega
    dsimp [S]
    split_ifs <;> norm_num
  · have hsrtt1 : srtt (1 / 2) S 1 = 2 := by
      rw [srtt_one]
      norm_num [S]
    have hsrtt2 : srtt (1 / 2) S 2 = 5 / 2 := by
      rw [srtt_add_two, hsrtt1]
      norm_num [S]
    rw [rttvarStepDelta_def, hsrtt1, hsrtt2]
    norm_num [S]
  · have hsrtt1 : srtt (1 / 2) S 1 = 2 := by
      rw [srtt_one]
      norm_num [S]
    have hsrtt2 : srtt (1 / 2) S 2 = 5 / 2 := by
      rw [srtt_add_two, hsrtt1]
      norm_num [S]
    have hrttvar1 : rttvar (1 / 2) (1 / 2) S 1 = 1 := by
      rw [rttvar_one]
      norm_num [S]
    have hrttvar2 : rttvar (1 / 2) (1 / 2) S 2 = 1 := by
      rw [rttvar_add_two, hrttvar1, hsrtt1]
      norm_num [S]
    have hrttvar3 : rttvar (1 / 2) (1 / 2) S 3 = 5 / 4 := by
      rw [rttvar_add_two, hrttvar2, hsrtt2]
      norm_num [S]
    rw [rttvarStepDelta_def, hrttvar1, hrttvar3, hsrtt1]
    norm_num

/-- Rational convergence of `rttvarStepDelta α srttPrev c r m` to `2 * r` as `m → ∞`. -/
theorem rttvarStepDelta_ratSeqLimit {α srttPrev c r : ℚ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) :
    RatSeqLimit (fun m ↦ rttvarStepDelta α srttPrev c r m) (2 * r) := by
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α < 1 := by linarith
  have hlim := ratPow_seqLimit_zero_binom h1α0 h1α1
  rw [ratSeqLimit_zero_iff] at hlim
  rw [ratSeqLimit_def]
  intro ε hε
  let K : ℚ := |srttPrev - (c + r)| + |srttPrev - (c - r)| + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ, hδ⟩ := hlim (ε / K) (div_pos hε hK_pos)
  refine ⟨δ, fun m hm ↦ ?_⟩
  have hpow_lt : |(1 - α) ^ m| < ε / K := hδ m hm
  have hpow_nonneg : 0 ≤ (1 - α) ^ m := pow_nonneg h1α0 m
  rw [abs_of_nonneg hpow_nonneg] at hpow_lt
  let x : ℚ := (1 - α) ^ m * (srttPrev - (c + r))
  let y : ℚ := (1 - α) ^ m * (srttPrev - (c - r))
  let A : ℚ := |(1 - α) ^ m * srttPrev + 2 * r - (1 - α) ^ m * (c + r)|
  let B : ℚ := |(1 - α) ^ m * srttPrev - 2 * r - (1 - α) ^ m * (c - r)|
  have hA_eq : A = |2 * r + x| := by
    dsimp [A, x]
    ring_nf
  have hB_eq : B = |-(2 * r) + y| := by
    dsimp [B, y]
    ring_nf
  have hA_diff : |A - 2 * r| < ε := by
    have h2r : |2 * r| = 2 * r := abs_of_nonneg (by linarith)
    have h1 : |2 * r + x| ≤ 2 * r + |x| := by
      linarith [abs_add_le (2 * r) x]
    have h2 : 2 * r ≤ |2 * r + x| + |x| := by
      have hid : (2 * r + x) - x = 2 * r := by ring
      have htri := abs_sub_le (2 * r + x) 0 x
      rw [sub_zero, zero_sub, abs_neg, hid, h2r] at htri
      exact htri
    have hrev : |A - 2 * r| ≤ |x| := by
      rw [hA_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_eq : |x| = (1 - α) ^ m * |srttPrev - (c + r)| := by
      dsimp [x]
      rw [abs_mul, abs_of_nonneg hpow_nonneg]
    have hK1 : |srttPrev - (c + r)| ≤ K := by
      dsimp [K]
      linarith [abs_nonneg (srttPrev - (c - r))]
    calc
      |A - 2 * r| ≤ (1 - α) ^ m * |srttPrev - (c + r)| := by rwa [hx_eq] at hrev
      _ ≤ (1 - α) ^ m * K := mul_le_mul_of_nonneg_left hK1 hpow_nonneg
      _ < (ε / K) * K := mul_lt_mul_of_pos_right hpow_lt hK_pos
      _ = ε := div_mul_cancel₀ ε hK_pos.ne'
  have hB_diff : |B - 2 * r| < ε := by
    have h2r : |-(2 * r)| = 2 * r := by
      rw [abs_neg, abs_of_nonneg (by linarith)]
    have h1 : |-(2 * r) + y| ≤ 2 * r + |y| := by
      linarith [abs_add_le (-(2 * r)) y]
    have h2 : 2 * r ≤ |-(2 * r) + y| + |y| := by
      have hid : (-(2 * r) + y) - y = -(2 * r) := by ring
      have htri := abs_sub_le (-(2 * r) + y) 0 y
      rw [sub_zero, zero_sub, abs_neg, hid, h2r] at htri
      exact htri
    have hrev : |B - 2 * r| ≤ |y| := by
      rw [hB_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hy_eq : |y| = (1 - α) ^ m * |srttPrev - (c - r)| := by
      dsimp [y]
      rw [abs_mul, abs_of_nonneg hpow_nonneg]
    have hK2 : |srttPrev - (c - r)| ≤ K := by
      dsimp [K]
      linarith [abs_nonneg (srttPrev - (c + r))]
    calc
      |B - 2 * r| ≤ (1 - α) ^ m * |srttPrev - (c - r)| := by rwa [hy_eq] at hrev
      _ ≤ (1 - α) ^ m * K := mul_le_mul_of_nonneg_left hK2 hpow_nonneg
      _ < (ε / K) * K := mul_lt_mul_of_pos_right hpow_lt hK_pos
      _ = ε := div_mul_cancel₀ ε hK_pos.ne'
  rw [rttvarStepDelta_def]
  change |max A B - 2 * r| < ε
  rcases le_total A B with hAB | hBA
  · rwa [max_eq_right hAB]
  · rwa [max_eq_left hBA]

/-- Explicit asymptotic upper bound `U(n)` on `rttvar α β S (i + n)` obtained by splitting at
`m = n / 2` and bounding the tail step differences by `max (2 * r) (rttvarStepDelta ... m)`. -/
def rttvarAsympUpperBound (α β srttPrev rttvarPrev c r : ℚ) (n : ℕ) : ℚ :=
  let m := n / 2
  let stepMax := max (2 * r) (rttvarStepDelta α srttPrev c r 0)
  let rttvarMax := max rttvarPrev stepMax
  let deltaM := max (2 * r) (rttvarStepDelta α srttPrev c r m)
  (1 - β) ^ (n - m + 1) * rttvarMax + (1 - (1 - β) ^ (n - m + 1)) * deltaM

/-- Definitional unfolding lemma for `rttvarAsympUpperBound`. -/
theorem rttvarAsympUpperBound_def (α β srttPrev rttvarPrev c r : ℚ) (n : ℕ) :
    rttvarAsympUpperBound α β srttPrev rttvarPrev c r n =
      (1 - β) ^ (n - n / 2 + 1) *
          max rttvarPrev (max (2 * r) (rttvarStepDelta α srttPrev c r 0)) +
        (1 - (1 - β) ^ (n - n / 2 + 1)) *
          max (2 * r) (rttvarStepDelta α srttPrev c r (n / 2)) :=
  rfl

private theorem rttvar_le_rttvarAsympUpperBound {α β c r : ℚ} {S : ℕ → ℚ} {i : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hr : 0 < r) (hS : ∀ n : ℕ, IsSteadyState S c r i n) (n : ℕ) :
    rttvar α β S (i + n) ≤
      rttvarAsympUpperBound α β (srtt α S (i - 1)) (rttvar α β S (i - 1)) c r n := by
  let prev := srtt α S (i - 1)
  let rprev := rttvar α β S (i - 1)
  let stepMax := max (2 * r) (rttvarStepDelta α prev c r 0)
  let rttvarMax := max rprev stepMax
  have h1β0 : 0 ≤ 1 - β := by linarith
  have h1β1 : 1 - β ≤ 1 := by linarith
  have hstepMax_pos : 0 < stepMax := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrttvar_unif : ∀ k : ℕ, rttvar α β S (i + k) ≤ rttvarMax := by
    intro k
    have hΔ : ∀ j, i ≤ j → j ≤ i + k → |srtt α S (j - 1) - S j| ≤ stepMax := by
      intro j hj1 hj2
      obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
      exact abs_srtt_sub_sample_le hi hα0 hα1 hc hr (hS k) (Nat.zero_le t) (by omega)
    have hlem := rttvar_le_of_step_bound hi hβ0 hβ1 (hS k) hstepMax_pos hΔ
    have hpow0 : 0 ≤ (1 - β) ^ (k + 1) := pow_nonneg h1β0 (k + 1)
    have hpow1 : (1 - β) ^ (k + 1) ≤ 1 := pow_le_one₀ h1β0 h1β1
    have h1 : (1 - β) ^ (k + 1) * rprev ≤ (1 - β) ^ (k + 1) * rttvarMax :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hpow0
    have h2 : (1 - (1 - β) ^ (k + 1)) * stepMax ≤ (1 - (1 - β) ^ (k + 1)) * rttvarMax :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    calc
      rttvar α β S (i + k)
        ≤ (1 - β) ^ (k + 1) * rprev + (1 - (1 - β) ^ (k + 1)) * stepMax := hlem
      _ ≤ (1 - β) ^ (k + 1) * rttvarMax + (1 - (1 - β) ^ (k + 1)) * rttvarMax :=
        add_le_add h1 h2
      _ = rttvarMax := by ring
  let m := n / 2
  have hm_le : m ≤ n := Nat.div_le_self n 2
  have hrttvar_m : rttvar α β S (i + m - 1) ≤ rttvarMax := by
    cases m with
    | zero =>
      have hsub : i + 0 - 1 = i - 1 := by omega
      rw [hsub]
      exact le_max_left _ _
    | succ m' =>
      have hsub : i + (m' + 1) - 1 = i + m' := by omega
      rw [hsub]
      exact hrttvar_unif m'
  let deltaM := max (2 * r) (rttvarStepDelta α prev c r m)
  have hdeltaM_pos : 0 < deltaM := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hi' : 1 < i + m := by omega
  have hS' : IsSteadyState S c r (i + m) (n - m) := by
    rw [isSteadyState_iff]
    intro j hj1 hj2
    exact (isSteadyState_iff.mp (hS n)) j (by omega) (by omega)
  have hΔ' : ∀ j, i + m ≤ j → j ≤ (i + m) + (n - m) → |srtt α S (j - 1) - S j| ≤ deltaM := by
    intro j hj1 hj2
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
    exact abs_srtt_sub_sample_le hi hα0 hα1 hc hr (hS n) (by omega) (by omega)
  have hlem := rttvar_le_of_step_bound hi' hβ0 hβ1 hS' hdeltaM_pos hΔ'
  have hadd : (i + m) + (n - m) = i + n := by omega
  have hsub : (i + m) - 1 = i + m - 1 := by omega
  rw [hadd, hsub] at hlem
  rw [rttvarAsympUpperBound_def]
  have hpow0 : 0 ≤ (1 - β) ^ (n - m + 1) := pow_nonneg h1β0 (n - m + 1)
  have hmul :
      (1 - β) ^ (n - m + 1) * rttvar α β S (i + m - 1) ≤
        (1 - β) ^ (n - m + 1) * rttvarMax :=
    mul_le_mul_of_nonneg_left hrttvar_m hpow0
  exact le_trans hlem (add_le_add hmul le_rfl)

private theorem rttvarAsympUpperBound_ratSeqLimit {α β srttPrev rttvarPrev c r : ℚ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 ≤ r) :
    RatSeqLimit (fun n ↦ rttvarAsympUpperBound α β srttPrev rttvarPrev c r n) (2 * r) := by
  have h1β0 : 0 ≤ 1 - β := by linarith
  have h1β1 : 1 - β < 1 := by linarith
  have hlim_pow := ratPow_seqLimit_zero_binom h1β0 h1β1
  rw [ratSeqLimit_zero_iff] at hlim_pow
  have hlim_delta := rttvarStepDelta_ratSeqLimit (srttPrev := srttPrev) (c := c) hα0 hα1 hr
  rw [ratSeqLimit_def] at hlim_delta ⊢
  intro ε hε
  let rttvarMax := max rttvarPrev (max (2 * r) (rttvarStepDelta α srttPrev c r 0))
  let K : ℚ := |rttvarMax - 2 * r| + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁⟩ := hlim_pow ((ε / 2) / K) (div_pos (half_pos hε) hK_pos)
  obtain ⟨δ₂, hδ₂⟩ := hlim_delta (ε / 2) (half_pos hε)
  refine ⟨2 * max δ₁ δ₂ + 1, fun n hn ↦ ?_⟩
  have hm_gt : δ₂ < n / 2 := by omega
  have hexp_gt : δ₁ < n - n / 2 + 1 := by omega
  have hpow_lt : (1 - β) ^ (n - n / 2 + 1) < (ε / 2) / K := by
    have h := hδ₁ (n - n / 2 + 1) hexp_gt
    rwa [abs_of_nonneg (pow_nonneg h1β0 _)] at h
  have hdelta_lt : |rttvarStepDelta α srttPrev c r (n / 2) - 2 * r| < ε / 2 :=
    hδ₂ (n / 2) hm_gt
  let deltaM := max (2 * r) (rttvarStepDelta α srttPrev c r (n / 2))
  have hdeltaM_diff : |deltaM - 2 * r| < ε / 2 := by
    dsimp [deltaM]
    rcases le_total (2 * r) (rttvarStepDelta α srttPrev c r (n / 2)) with hle | hge
    · rwa [max_eq_right hle]
    · rw [max_eq_left hge, sub_self, abs_zero]
      exact half_pos hε
  have hpow0 : 0 ≤ (1 - β) ^ (n - n / 2 + 1) := pow_nonneg h1β0 _
  have hpow1 : (1 - β) ^ (n - n / 2 + 1) ≤ 1 := pow_le_one₀ h1β0 h1β1.le
  have h1m0 : 0 ≤ 1 - (1 - β) ^ (n - n / 2 + 1) := by linarith
  have h1m1 : 1 - (1 - β) ^ (n - n / 2 + 1) ≤ 1 := by linarith
  rw [rttvarAsympUpperBound_def]
  have hid :
      (1 - β) ^ (n - n / 2 + 1) * rttvarMax +
          (1 - (1 - β) ^ (n - n / 2 + 1)) * deltaM - 2 * r =
        (1 - β) ^ (n - n / 2 + 1) * (rttvarMax - 2 * r) +
          (1 - (1 - β) ^ (n - n / 2 + 1)) * (deltaM - 2 * r) := by
    ring
  rw [hid]
  have htri :
      |(1 - β) ^ (n - n / 2 + 1) * (rttvarMax - 2 * r) +
          (1 - (1 - β) ^ (n - n / 2 + 1)) * (deltaM - 2 * r)| ≤
        (1 - β) ^ (n - n / 2 + 1) * |rttvarMax - 2 * r| +
          (1 - (1 - β) ^ (n - n / 2 + 1)) * |deltaM - 2 * r| := by
    calc
      |(1 - β) ^ (n - n / 2 + 1) * (rttvarMax - 2 * r) +
          (1 - (1 - β) ^ (n - n / 2 + 1)) * (deltaM - 2 * r)|
        ≤ |(1 - β) ^ (n - n / 2 + 1) * (rttvarMax - 2 * r)| +
            |(1 - (1 - β) ^ (n - n / 2 + 1)) * (deltaM - 2 * r)| := abs_add_le _ _
      _ = (1 - β) ^ (n - n / 2 + 1) * |rttvarMax - 2 * r| +
            (1 - (1 - β) ^ (n - n / 2 + 1)) * |deltaM - 2 * r| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpow0, abs_of_nonneg h1m0]
  have hterm1 : (1 - β) ^ (n - n / 2 + 1) * |rttvarMax - 2 * r| < ε / 2 := by
    have hK1 : |rttvarMax - 2 * r| ≤ K := by
      dsimp [K]
      linarith
    calc
      (1 - β) ^ (n - n / 2 + 1) * |rttvarMax - 2 * r|
        ≤ (1 - β) ^ (n - n / 2 + 1) * K := mul_le_mul_of_nonneg_left hK1 hpow0
      _ < ((ε / 2) / K) * K := mul_lt_mul_of_pos_right hpow_lt hK_pos
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hK_pos.ne'
  have hterm2 : (1 - (1 - β) ^ (n - n / 2 + 1)) * |deltaM - 2 * r| < ε / 2 := by
    calc
      (1 - (1 - β) ^ (n - n / 2 + 1)) * |deltaM - 2 * r|
        ≤ 1 * |deltaM - 2 * r| := mul_le_mul_of_nonneg_right h1m1 (abs_nonneg _)
      _ = |deltaM - 2 * r| := one_mul _
      _ < ε / 2 := hdeltaM_diff
  linarith

/-- Existence of an explicit upper bound on `rttvar α β S (i + n)` converging to `2 * r`
in both `RatSeqLimit` and `SeqLimit` under a persistent `c / r` steady state. -/
theorem rttvar_exists_asymp_upper_bound {α β c r : ℚ} {S : ℕ → ℚ} {i : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hr : 0 < r) (hS : ∀ n : ℕ, IsSteadyState S c r i n) :
    ∃ U : ℕ → ℚ,
      (∀ n : ℕ, rttvar α β S (i + n) ≤ U n) ∧
      RatSeqLimit U (2 * r) ∧
      SeqLimit (fun n ↦ (U n : ℝ)) ((2 * r : ℚ) : ℝ) := by
  refine ⟨fun n ↦ rttvarAsympUpperBound α β (srtt α S (i - 1)) (rttvar α β S (i - 1)) c r n,
    fun n ↦ rttvar_le_rttvarAsympUpperBound hi hα0 hα1 hβ0 hβ1 hc hr hS n, ?_, ?_⟩
  · exact rttvarAsympUpperBound_ratSeqLimit hα0 hα1 hβ0 hβ1 hr.le
  · exact seqLimit_of_ratSeqLimit (rttvarAsympUpperBound_ratSeqLimit hα0 hα1 hβ0 hβ1 hr.le)

/-! ### `rto` bounds and pathological spike scenario -/

/-- Steady-state interval containment for `rto` when `4 * rttvar α β S (i + n) ≤ G`. -/
theorem rto_mem_Icc_of_four_mul_rttvar_le {α β G c r : ℚ} {S : ℕ → ℚ} {i n : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hr : 0 < r)
    (hS : IsSteadyState S c r i n) (hG : 4 * rttvar α β S (i + n) ≤ G) :
    srttLowerBound α (srtt α S (i - 1)) c r n + G ≤ rto α β G S (i + n) ∧
      rto α β G S (i + n) ≤ srttUpperBound α (srtt α S (i - 1)) c r n + G := by
  obtain ⟨hL, hH⟩ := srtt_mem_Icc_steadyState hi hα0 hα1 hc hr hS
  rw [rto_def, max_eq_left hG]
  exact ⟨add_le_add hL le_rfl, add_le_add hH le_rfl⟩

/-- Timeout avoidance guarantee: if `4 * rttvar α β S (i + n) ≤ G`, `2 * r < G`, and
`c - r ≤ srtt α S (i - 1)`, then `rto α β G S (i + n)` strictly exceeds every sample `s` in
`[c - r, c + r]`. -/
theorem rto_gt_sample_of_small_rttvar {α β G c r : ℚ} {S : ℕ → ℚ} {i n : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hr : 0 < r)
    (hS : IsSteadyState S c r i n) (hG : 4 * rttvar α β S (i + n) ≤ G)
    (hG2r : 2 * r < G) (hprev : c - r ≤ srtt α S (i - 1))
    {s : ℚ} (hs : c - r ≤ s ∧ s ≤ c + r) :
    s < rto α β G S (i + n) := by
  obtain ⟨hL, _⟩ := rto_mem_Icc_of_four_mul_rttvar_le hi hα0 hα1 hc hr hS hG
  have h1α0 : 0 ≤ (1 - α) ^ (n + 1) := pow_nonneg (by linarith) (n + 1)
  have hcr_le : c - r ≤ srttLowerBound α (srtt α S (i - 1)) c r n := by
    rw [srttLowerBound_def]
    have hmul : (1 - α) ^ (n + 1) * (c - r) ≤ (1 - α) ^ (n + 1) * srtt α S (i - 1) :=
      mul_le_mul_of_nonneg_left hprev h1α0
    linarith
  linarith [hs.2]

/-- Asymptotic timeout avoidance guarantee without constraining `srtt α S (i - 1)`: under a
persistent `c / r` steady state and `2 * r < G`, for all sufficiently large `n`, whenever
`4 * rttvar α β S (i + n) ≤ G`, `rto α β G S (i + n)` strictly exceeds every sample `s` in
`[c - r, c + r]`. -/
theorem rto_gt_sample_eventually_of_small_rttvar {α β G c r : ℚ} {S : ℕ → ℚ} {i : ℕ}
    (hi : 1 < i) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hr : 0 < r)
    (hS : ∀ n : ℕ, IsSteadyState S c r i n) (hG2r : 2 * r < G) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → 4 * rttvar α β S (i + n) ≤ G →
      ∀ s : ℚ, c - r ≤ s → s ≤ c + r → s < rto α β G S (i + n) := by
  have hlim := srttLowerBound_ratSeqLimit (srttPrev := srtt α S (i - 1)) (c := c) (r := r)
    hα0 hα1
  rw [ratSeqLimit_def] at hlim
  obtain ⟨N, hN⟩ := hlim (G - 2 * r) (sub_pos.mpr hG2r)
  refine ⟨N, fun n hn hG s _ hs2 ↦ ?_⟩
  obtain ⟨hL, _⟩ := rto_mem_Icc_of_four_mul_rttvar_le hi hα0 hα1 hc hr (hS n) hG
  have hdiff : |srttLowerBound α (srtt α S (i - 1)) c r n - (c - r)| < G - 2 * r :=
    hN n hn
  have hneg : -(G - 2 * r) < srttLowerBound α (srtt α S (i - 1)) c r n - (c - r) :=
    (abs_lt.mp hdiff).1
  linarith

/-- Counterexample on genuine RFC 6298 recurrences with strictly positive samples showing that
without `c - r ≤ srtt α S (i - 1)` (or a large-`n` threshold), finite-`n` timeouts can still
occur even when `4 * rttvar α β S (i + k) < G` holds for every `k : ℕ` (e.g. `α = 1 / 2`,
`β = 1 / 128`, `G = 3`, `c = 10`, `r = 1`, `i = 2`, `n = 0`, `S j = if j = 1 then 1 else 10`). -/
theorem rto_gt_sample_unguarded_counterexample :
    ∃ (α β G c r : ℚ) (S : ℕ → ℚ) (i n : ℕ),
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < c ∧ 0 < r ∧ 1 < i ∧
      (∀ j, 0 < S j) ∧ (∀ k, IsSteadyState S c r i k) ∧
      (∀ k, 4 * rttvar α β S (i + k) < G) ∧ 2 * r < G ∧
      (c - r ≤ S (i + n) ∧ S (i + n) ≤ c + r) ∧
      ¬ (S (i + n) < rto α β G S (i + n)) := by
  let S : ℕ → ℚ := fun j ↦ if j = 1 then 1 else 10
  have hS_succ : ∀ m : ℕ, S (m + 2) = 10 := fun m ↦ ite_eq_right (by omega)
  have hsrtt : ∀ m : ℕ, srtt (1 / 2) S (m + 1) = 10 - 9 * ((1 : ℚ) / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [srtt_one]
      norm_num [S]
    | succ m ih =>
      rw [srtt_add_two, ih, hS_succ m, pow_succ']
      ring
  have hrttvar : ∀ m : ℕ,
      rttvar (1 / 2) (1 / 128) S (m + 1) ≤ 23 / 32 - (7 / 32) * ((1 : ℚ) / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [rttvar_one]
      norm_num [S]
    | succ m ih =>
      have habs : |srtt (1 / 2) S (m + 1) - S (m + 2)| = 9 * ((1 : ℚ) / 2) ^ m := by
        rw [hsrtt m, hS_succ m]
        have hneg : 10 - 9 * ((1 : ℚ) / 2) ^ m - 10 = -(9 * ((1 : ℚ) / 2) ^ m) := by ring
        rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
      rw [rttvar_add_two, habs]
      have hmul : (1 - (1 : ℚ) / 128) * rttvar (1 / 2) (1 / 128) S (m + 1) ≤
          (1 - (1 : ℚ) / 128) * (23 / 32 - (7 / 32) * ((1 : ℚ) / 2) ^ m) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      have hpow0 : (0 : ℚ) ≤ ((1 : ℚ) / 2) ^ m := by positivity
      rw [pow_succ' ((1 : ℚ) / 2) m]
      linarith
  refine ⟨1 / 2, 1 / 128, 3, 10, 1, S, 2, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by omega,
    ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro j
    dsimp [S]
    split_ifs <;> norm_num
  · intro k
    rw [isSteadyState_iff]
    intro j hj1 _
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    rw [hS_succ m]
    norm_num
  · intro k
    have hk := hrttvar (k + 1)
    have hpow_pos : (0 : ℚ) < ((1 : ℚ) / 2) ^ (k + 1) := by positivity
    have heq : 2 + k = k + 1 + 1 := by omega
    rw [heq]
    linarith
  · rw [Nat.add_zero, hS_succ 0]
    norm_num
  · rw [Nat.add_zero, rto_def, hS_succ 0]
    have hs2 : srtt (1 / 2) S 2 = 11 / 2 := by
      have h := hsrtt 1
      rw [show (1 : ℕ) + 1 = 2 from rfl] at h
      linarith
    have hr2 : rttvar (1 / 2) (1 / 128) S 2 = 145 / 256 := by
      rw [rttvar_add_two, rttvar_one, srtt_one]
      norm_num [S]
    rw [hs2, hr2]
    norm_num

/-- Periodic spike sample sequence `spikeSample`: equals `75` at every multiple of `100`
and `60` at all other indices. -/
def spikeSample (j : ℕ) : ℚ :=
  if j % 100 = 0 then 75 else 60

/-- Definitional unfolding lemma for `spikeSample`. -/
theorem spikeSample_def (j : ℕ) :
    spikeSample j = if j % 100 = 0 then 75 else 60 :=
  rfl

/-- `spikeSample` is in a `67.5 / 7.5` (`135 / 2` and `15 / 2`) steady state on every window
`[i, i + n]`. -/
theorem spikeSample_steadyState :
    ∀ i n : ℕ, IsSteadyState spikeSample (135 / 2) (15 / 2) i n := by
  intro i n
  rw [isSteadyState_iff]
  intro j _ _
  rw [spikeSample_def]
  split_ifs <;> norm_num

private theorem spikeSample_Icc (j : ℕ) : 60 ≤ spikeSample j ∧ spikeSample j ≤ 75 := by
  rw [spikeSample_def]
  split_ifs <;> norm_num

private theorem srtt_spikeSample_Icc :
    ∀ j : ℕ, 1 ≤ j → 60 ≤ srtt (1 / 8) spikeSample j ∧ srtt (1 / 8) spikeSample j ≤ 75
  | 0, hj => by omega
  | 1, _ => by
    rw [srtt_one]
    exact spikeSample_Icc 1
  | n + 2, _ => by
    obtain ⟨ih1, ih2⟩ := srtt_spikeSample_Icc (n + 1) (by omega)
    obtain ⟨hs1, hs2⟩ := spikeSample_Icc (n + 2)
    rw [srtt_add_two]
    constructor <;> linarith

private theorem rttvar_spikeSample_le_forty :
    ∀ j : ℕ, 1 ≤ j → rttvar (1 / 8) (1 / 4) spikeSample j ≤ 40
  | 0, hj => by omega
  | 1, _ => by
    rw [rttvar_one]
    linarith [(spikeSample_Icc 1).2]
  | n + 2, _ => by
    have ih := rttvar_spikeSample_le_forty (n + 1) (by omega)
    obtain ⟨h1, h2⟩ := srtt_spikeSample_Icc (n + 1) (by omega)
    obtain ⟨hs1, hs2⟩ := spikeSample_Icc (n + 2)
    have habs : |srtt (1 / 8) spikeSample (n + 1) - spikeSample (n + 2)| ≤ 15 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [rttvar_add_two]
    linarith

private theorem srtt_spikeSample_decay (j₀ : ℕ) (hj₀ : 1 ≤ j₀) :
    ∀ t : ℕ, (∀ s, 1 ≤ s → s ≤ t → spikeSample (j₀ + s) = 60) →
      0 ≤ srtt (1 / 8) spikeSample (j₀ + t) - 60 ∧
        srtt (1 / 8) spikeSample (j₀ + t) - 60 ≤ ((7 : ℚ) / 8) ^ t * 15
  | 0, _ => by
    obtain ⟨h1, h2⟩ := srtt_spikeSample_Icc j₀ hj₀
    rw [Nat.add_zero, pow_zero, one_mul]
    exact ⟨by linarith, by linarith⟩
  | t + 1, ht => by
    obtain ⟨ih1, ih2⟩ := srtt_spikeSample_decay j₀ hj₀ t fun s hs1 hs2 ↦ ht s hs1 (by omega)
    have hsample : spikeSample (j₀ + (t + 1)) = 60 := ht (t + 1) (by omega) le_rfl
    have hrec : srtt (1 / 8) spikeSample (j₀ + (t + 1)) =
        (7 / 8) * srtt (1 / 8) spikeSample (j₀ + t) + (1 / 8) * 60 := by
      have hgt : 1 < j₀ + (t + 1) := by omega
      have hsub : j₀ + (t + 1) - 1 = j₀ + t := by omega
      rw [srtt_eq_of_one_lt (1 / 8) spikeSample hgt, hsub, hsample]
      ring
    have heq : srtt (1 / 8) spikeSample (j₀ + (t + 1)) - 60 =
        (7 / 8) * (srtt (1 / 8) spikeSample (j₀ + t) - 60) := by
      rw [hrec]
      ring
    rw [heq, pow_succ']
    constructor
    · linarith
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih2 (by norm_num)

private theorem rttvar_spikeSample_decay (j₁ : ℕ) (hj₁ : 1 ≤ j₁) (δ : ℚ) (hδ : 0 ≤ δ)
    (hstep : ∀ s, 1 ≤ s → s ≤ 30 →
      |srtt (1 / 8) spikeSample (j₁ + s - 1) - spikeSample (j₁ + s)| ≤ δ) :
    ∀ s ≤ 30,
      rttvar (1 / 8) (1 / 4) spikeSample (j₁ + s) ≤ ((3 : ℚ) / 4) ^ s * 40 + δ
  | 0, _ => by
    rw [Nat.add_zero, pow_zero, one_mul]
    linarith [rttvar_spikeSample_le_forty j₁ hj₁]
  | s + 1, hs => by
    have ih := rttvar_spikeSample_decay j₁ hj₁ δ hδ hstep s (by omega)
    have hgt : 1 < j₁ + (s + 1) := by omega
    have hsub : j₁ + (s + 1) - 1 = j₁ + s := by omega
    have hdiff : |srtt (1 / 8) spikeSample (j₁ + s) - spikeSample (j₁ + (s + 1))| ≤ δ := by
      have h := hstep (s + 1) (by omega) hs
      rwa [hsub] at h
    rw [rttvar_eq_of_one_lt (1 / 8) (1 / 4) spikeSample hgt, hsub]
    have hmul : (3 / 4 : ℚ) * rttvar (1 / 8) (1 / 4) spikeSample (j₁ + s) ≤
        (3 / 4) * (((3 : ℚ) / 4) ^ s * 40 + δ) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    have hpow : (3 / 4 : ℚ) * (((3 : ℚ) / 4) ^ s * 40 + δ) + (1 / 4) * δ =
        ((3 : ℚ) / 4) ^ (s + 1) * 40 + δ := by
      rw [pow_succ']
      ring
    linarith

/-- Infinitely many timeouts in the periodic `67.5 / 7.5` spike scenario: for every positive
integer `m`, `spikeSample (100 * m) = 75` while `rto (1 / 8) (1 / 4) 1 spikeSample (100 * m - 1)`
is strictly less than `spikeSample (100 * m)`. -/
theorem spikeSample_infinitely_many_timeouts :
    ∀ m : ℕ, 0 < m →
      spikeSample (100 * m) = 75 ∧
        rto (1 / 8) (1 / 4) 1 spikeSample (100 * m - 1) < spikeSample (100 * m) := by
  intro m hm
  have hspike : spikeSample (100 * m) = 75 := by
    rw [spikeSample_def, Nat.mul_mod_right]
    simp
  refine ⟨hspike, ?_⟩
  have hsample_eq : ∀ k, 1 ≤ k → k ≤ 99 → spikeSample (100 * m - k) = 60 := by
    intro k hk1 hk2
    rw [spikeSample_def]
    have hdecomp : 100 * m - k = 100 * (m - 1) + (100 - k) := by omega
    have hmod : (100 * m - k) % 100 = 100 - k := by
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, ite_eq_right_iff]
    omega
  have h78_6 : ((7 : ℚ) / 8) ^ 6 < 1 / 2 := by norm_num
  have h78_42 : ((7 : ℚ) / 8) ^ 42 < 1 / 128 := by
    have hpow : (((7 : ℚ) / 8) ^ 6) ^ 7 < (1 / 2 : ℚ) ^ 7 :=
      pow_lt_pow_left₀ h78_6 (by positivity) (by omega)
    have h1 : ((7 : ℚ) / 8) ^ 42 = (((7 : ℚ) / 8) ^ 6) ^ 7 := by ring
    have h2 : (1 / 2 : ℚ) ^ 7 = 1 / 128 := by norm_num
    linarith
  have h34_3 : ((3 : ℚ) / 4) ^ 3 < 1 / 2 := by norm_num
  have h34_30 : ((3 : ℚ) / 4) ^ 30 < 1 / 1024 := by
    have hpow : (((3 : ℚ) / 4) ^ 3) ^ 10 < (1 / 2 : ℚ) ^ 10 :=
      pow_lt_pow_left₀ h34_3 (by positivity) (by omega)
    have h1 : ((3 : ℚ) / 4) ^ 30 = (((3 : ℚ) / 4) ^ 3) ^ 10 := by ring
    have h2 : (1 / 2 : ℚ) ^ 10 = 1 / 1024 := by norm_num
    linarith
  let j₀ : ℕ := 100 * m - 99
  have hj₀ : 1 ≤ j₀ := by omega
  have hsrtt_window : ∀ t, 42 ≤ t → t ≤ 98 →
      0 ≤ srtt (1 / 8) spikeSample (j₀ + t) - 60 ∧
        srtt (1 / 8) spikeSample (j₀ + t) - 60 < 1 / 8 := by
    intro t ht1 ht2
    obtain ⟨h0, hle⟩ := srtt_spikeSample_decay j₀ hj₀ t fun s hs1 hs2 ↦ by
      have heq : j₀ + s = 100 * m - (99 - s) := by omega
      rw [heq]
      exact hsample_eq (99 - s) (by omega) (by omega)
    have hpow_le : ((7 : ℚ) / 8) ^ t ≤ ((7 : ℚ) / 8) ^ 42 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1
    refine ⟨h0, ?_⟩
    calc
      srtt (1 / 8) spikeSample (j₀ + t) - 60 ≤ ((7 : ℚ) / 8) ^ t * 15 := hle
      _ ≤ ((7 : ℚ) / 8) ^ 42 * 15 := mul_le_mul_of_nonneg_right hpow_le (by norm_num)
      _ < (1 / 128) * 15 := mul_lt_mul_of_pos_right h78_42 (by norm_num)
      _ < 1 / 8 := by norm_num
  have hsrtt_end : srtt (1 / 8) spikeSample (100 * m - 1) < 60 + 1 / 8 := by
    have heq : 100 * m - 1 = j₀ + 98 := by omega
    rw [heq]
    linarith [(hsrtt_window 98 (by omega) le_rfl).2]
  let j₁ : ℕ := 100 * m - 31
  have hj₁ : 1 ≤ j₁ := by omega
  have hrttvar_end : rttvar (1 / 8) (1 / 4) spikeSample (100 * m - 1) < 1 / 4 := by
    have hstep : ∀ s, 1 ≤ s → s ≤ 30 →
        |srtt (1 / 8) spikeSample (j₁ + s - 1) - spikeSample (j₁ + s)| ≤ 1 / 8 := by
      intro s hs1 hs2
      have hp : j₁ + s - 1 = j₀ + (67 + s) := by omega
      have hq : j₁ + s = 100 * m - (31 - s) := by omega
      obtain ⟨hw1, hw2⟩ := hsrtt_window (67 + s) (by omega) (by omega)
      rw [hp, hq, hsample_eq (31 - s) (by omega) (by omega)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdec := rttvar_spikeSample_decay j₁ hj₁ (1 / 8) (by norm_num) hstep 30 le_rfl
    have heq : j₁ + 30 = 100 * m - 1 := by omega
    rw [heq] at hdec
    calc
      rttvar (1 / 8) (1 / 4) spikeSample (100 * m - 1)
        ≤ ((3 : ℚ) / 4) ^ 30 * 40 + 1 / 8 := hdec
      _ < (1 / 1024) * 40 + 1 / 8 := by linarith
      _ < 1 / 4 := by norm_num
  rw [rto_def, hspike]
  have hmax : max (1 : ℚ) (4 * rttvar (1 / 8) (1 / 4) spikeSample (100 * m - 1)) = 1 :=
    max_eq_left (by linarith)
  linarith

end Papers.arxiv_2311_08855
