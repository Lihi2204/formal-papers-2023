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
public import Papers.arxiv_2311_08855.RealProof
public import Papers.arxiv_2311_08855.CeilingProof
public import Papers.arxiv_2311_08855.BinomialProof
public import Papers.arxiv_2311_08855.RtoAnalysis

/-!
# Analytic Protocol Analysis in ACL2 (`arXiv:2311.08855`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

Max von Hippel, Panagiotis Manolios, Kenneth L. McMillan, Cristina Nita-Rotaru, and Lenore Zuck,
*A Case Study in Analytic Protocol Analysis in ACL2*, `arXiv:2311.08855` (EPTCS 393, 2023,
pp. 50–66, DOI `10.4204/EPTCS.393.6`).

## Mathematical Scope

This umbrella exports all formal definitions, lemmas, and theorems in the compiled source paper:

1. **Limit definitions and exponential decay (`Defs`, `RealProof`, `CeilingProof`,
   `BinomialProof`)**:
   - Standard $\varepsilon/\delta$ sequence limits over `ℝ` (`SeqLimit`) and their equivalence with
     `Filter.Tendsto` (`seqLimit_iff_tendsto`), together with rational limits (`RatSeqLimit`) and
     their coercion into `ℝ` (`seqLimit_of_ratSeqLimit`).
   - All four proof strategies for $\lim_{n \to \infty} \alpha^n = 0$ ($\alpha \in [0, 1)$):
     - Real logarithmic witness $d_\alpha(\varepsilon) = \ln(\varepsilon) / \ln(\alpha)$ and
       translational identity $e^{n \ln(\alpha)} = \alpha^n$ (`pow_seqLimit_zero_real`).
     - Rational ceiling proof with cutoff $\lceil \alpha / (1 - \alpha) \rceil$, hyperbolic bound
       $f_\alpha(n)$, and recursion depth `ikn` (`ratPow_seqLimit_zero_ceil`).
     - Manual rational binomial half-step (`ratPow_seqLimit_zero_half_manual`) and semi-automatic
       power-of-two search `mu` (`ratPow_seqLimit_zero_half_semiAuto`), combined with the binomial
       squeeze `2 * n ^ n ≤ (1 + n) ^ n` (`ratPow_seqLimit_zero_binom`) and rational-to-real
       density extension (`pow_seqLimit_zero_of_rat_density`).
2. **RFC 6298 RTO / SRTT / RTTVAR analysis (`RtoAnalysis`)**:
   - Steady-state bounds `srtt_mem_Icc_steadyState` and limits `srttLowerBound_ratSeqLimit`,
     `srttUpperBound_ratSeqLimit`, `srttLowerBound_seqLimit`, `srttUpperBound_seqLimit` to
     $c \mp r$.
   - Stepwise and windowed `rttvar` bounds (`rttvar_le_of_step_bound`,
     `rttvar_le_steadyState_window`) and explicit asymptotic upper bound
     `rttvar_exists_asymp_upper_bound` converging to $2r$.
   - Small-`rttvar` `rto` containment (`rto_mem_Icc_of_four_mul_rttvar_le`), timeout avoidance for
     $G > 2r$ (`rto_gt_sample_of_small_rttvar`, `rto_gt_sample_eventually_of_small_rttvar`), and
     infinitely many timeouts in the periodic $67.5 / 7.5$ steady-state spike scenario
     (`spikeSample_infinitely_many_timeouts`).
3. **Intended-domain joint witness and compiled-source discrepancies**:
   - `intended_domain_joint_witness` verifies simultaneous satisfiability of all exponential-decay,
     steady-state `srtt`, `rttvar`, and `rto` hypotheses on concrete RFC 6298 parameters.
   - `README.md#formalization-notes` documents six statement and proof discrepancies in
     `arXiv:2311.08855`, backed by compiling counterexamples and repaired theorems.

Informal background narrative summarizing prior Ivy verification of Karn's algorithm in
Section 1.1 is outside the formal theorem inventory.

## Main declarations

* `Papers.arxiv_2311_08855.SeqLimit`, `Papers.arxiv_2311_08855.RatSeqLimit`
* `Papers.arxiv_2311_08855.pow_seqLimit_zero_real`,
  `Papers.arxiv_2311_08855.ratPow_seqLimit_zero_ceil`,
  `Papers.arxiv_2311_08855.ratPow_seqLimit_zero_binom`,
  `Papers.arxiv_2311_08855.pow_seqLimit_zero_of_rat_density`
* `Papers.arxiv_2311_08855.srtt_mem_Icc_steadyState`,
  `Papers.arxiv_2311_08855.srttLowerBound_ratSeqLimit`,
  `Papers.arxiv_2311_08855.srttUpperBound_ratSeqLimit`,
  `Papers.arxiv_2311_08855.rttvar_le_steadyState_window`,
  `Papers.arxiv_2311_08855.rttvar_exists_asymp_upper_bound`,
  `Papers.arxiv_2311_08855.rto_mem_Icc_of_four_mul_rttvar_le`,
  `Papers.arxiv_2311_08855.rto_gt_sample_of_small_rttvar`,
  `Papers.arxiv_2311_08855.rto_gt_sample_eventually_of_small_rttvar`,
  `Papers.arxiv_2311_08855.spikeSample_infinitely_many_timeouts`
* `Papers.arxiv_2311_08855.intended_domain_joint_witness`

## Source correspondence

* `sections/intro.tex`: Section 1.
* `sections/real.tex`: Section 2.
* `sections/rational.tex`: Section 3.
* `sections/rto-srtt-rttvar.tex`: Section 4.

## Formalization Notes

See `README.md#formalization-notes` for full details on the six verified discrepancies
(`intro_rttvar_bound_counterexample`, `rttvarStepDelta_window_counterexample`,
`alpha_summation_literal_counterexample`, `pow_succ_le_div_succ_of_le_counterexample`,
`div_le_self_div_one_add_counterexample`, and `rto_gt_sample_unguarded_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2311_08855

/-- Intended-domain joint witness verifying that the RFC 6298 parameters `α = 1 / 8`, `β = 1 / 4`,
steady-state center `c = 135 / 2` and radius `r = 15 / 2`, and periodic sequence `spikeSample`
simultaneously satisfy exponential decay, persistent steady-state containment, the steady-state
`srtt` and `rttvar` bounds, and infinitely many spike timeouts. -/
theorem intended_domain_joint_witness :
    let α : ℚ := 1 / 8
    let β : ℚ := 1 / 4
    let G : ℚ := 1
    let c : ℚ := 135 / 2
    let r : ℚ := 15 / 2
    (0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < c ∧ 0 < r) ∧
      RatSeqLimit (fun n ↦ (1 - α) ^ n) 0 ∧
      (∀ n : ℕ, IsSteadyState spikeSample c r 2 n) ∧
      (∀ n : ℕ,
        srttLowerBound α (srtt α spikeSample 1) c r n ≤ srtt α spikeSample (2 + n) ∧
          srtt α spikeSample (2 + n) ≤ srttUpperBound α (srtt α spikeSample 1) c r n) ∧
      (∃ U : ℕ → ℚ,
        (∀ n : ℕ, rttvar α β spikeSample (2 + n) ≤ U n) ∧ RatSeqLimit U (2 * r)) ∧
      (∀ m : ℕ, 0 < m →
        spikeSample (100 * m) = 75 ∧ rto α β G spikeSample (100 * m - 1) < spikeSample (100 * m)) :=
  by
  refine ⟨by norm_num, ratPow_seqLimit_zero_binom (by norm_num) (by norm_num),
    fun n ↦ spikeSample_steadyState 2 n, ?_, ?_, spikeSample_infinitely_many_timeouts⟩
  · intro n
    exact srtt_mem_Icc_steadyState (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (spikeSample_steadyState 2 n)
  · obtain ⟨U, hU1, hU2, _⟩ := rttvar_exists_asymp_upper_bound
      (α := 1 / 8) (β := 1 / 4) (c := 135 / 2) (r := 15 / 2)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun n ↦ spikeSample_steadyState 2 n)
    exact ⟨U, hU1, hU2⟩

end Papers.arxiv_2311_08855
