module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v1), https://arxiv.org/abs/2303.17898v1. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_17898.Model
public import Papers.arxiv_2303_17898.LambertAndConvexity
public import Papers.arxiv_2303_17898.CharRate
public import Papers.arxiv_2303_17898.UnconstrainedOpt
public import Papers.arxiv_2303_17898.SingleUserAsymptotics
public import Papers.arxiv_2303_17898.ConstrainedOpt
public import Papers.arxiv_2303_17898.SuccessiveSleep
public import Papers.arxiv_2303_17898.TDMA

/-!
# Information-Theoretic Study of Time-Domain Energy-Saving Techniques in Radio Access

Root entry module for the Lean 4 formalization of François Rottenberg, *Information-Theoretic Study
of Time-Domain Energy-Saving Techniques in Radio Access* (`arXiv:2303.17898v1`, CC BY 4.0), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

- `Papers.arxiv_2303_17898.Model`: AWGN channel capacity, Jensen benchmark under ideal
  consumption, power-amplifier models `(As1)`, and sleep energy models `(As2)`–`(As4)` including
  `prop:concavity_E_sleep` and 3GPP Tables 1–2.
- `Papers.arxiv_2303_17898.LambertAndConvexity`: Appendix A two-slot uniformity
  (`lemma:uniform_should_be`), bounded two-slot box optimality (`twoSlotObj_box_min`), and Appendix
  B strict convexity of `rateCostFn` (`lemma:convexity`).
- `Papers.arxiv_2303_17898.CharRate`: Existence, uniqueness, unimodality, Lambert $W$ formula
  (`eq:R_a_delta_0`), parameter monotonicity, and peak-clamped thresholds `tildeRate`/`tildePower`.
- `Papers.arxiv_2303_17898.UnconstrainedOpt`: `ceilfloor` discrete minimizer and unconstrained
  optimal slot/power allocations (`lemma:PA_var_problem`, `lemma:no_max_problem`).
- `Papers.arxiv_2303_17898.SingleUserAsymptotics`: Peak-constrained single-user scaling regimes
  (`theor:main_SU_result`) and energy–spectral efficiency trade-offs (`corol:EE_SE_trade_off`,
  `corol:max_EE`).
- `Papers.arxiv_2303_17898.ConstrainedOpt`: Iterative peak clipping (`alg:max_constraint`),
  compiling counterexample to `prop:optimal`, and repaired finite-frame two-level optimality
  (`exists_two_level_optimal`).
- `Papers.arxiv_2303_17898.SuccessiveSleep`: Counterexample to `{0, ..., S - 1}` mode truncation
  and repaired `O(1 / N)` optimality across all `S + 1` successive sleep modes
  (`theor:successive_sleep_mode`).
- `Papers.arxiv_2303_17898.TDMA`: Multi-user TDMA problem `(As6)` and linear-regime asymptotic
  decoupling (`theor:TDMA_not_binding`).

See `Papers/arxiv_2303_17898/README.md` and `README.md#formalization-notes` for full scope
and statement-discrepancy details.
-/

public section

namespace Papers.arxiv_2303_17898

end Papers.arxiv_2303_17898
