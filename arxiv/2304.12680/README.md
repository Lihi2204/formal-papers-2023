# Communication-Constrained Bandits under Additive Gaussian Noise

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of:

> **Prathamesh Mayekar, Jonathan Scarlett, Vincent Y. F. Tan**, *Communication-Constrained Bandits
> under Additive Gaussian Noise*, `arXiv:2304.12680v2` (`cs.LG`, `cs.IT`, `math.IT`, `stat.ML`),
> April 2023.

## Formalization Notes

The following two repairable issues were found in the compiled source
`main.tex` (`arXiv:2304.12680v2`). In both cases we commit an
explicit counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
prove the adjusted formulation, and prove every downstream theorem (Theorem 3.1 and Corollary 3.2) in full
generality.

### 1. Fact 2 (Appendix B, `main.tex:1163-1166`, proof `main.tex:1284-1294`)

- **Statement in source**: If $\frac{\mathrm{d}P}{\mathrm{d}Q}(x) \le c$ for all $x \in \mathbb{R}$,
  then $d_{\chi^2}(P, Q) \le c\, D(P \mid\mid Q)$.
- **Issue**: This inequality fails for every $c \in (1, c_0)$ ($c_0 \approx 3.162$), including
  $c = 2$, which is the value applied in Appendix B (`main.tex:1158`). In the proof at
  `main.tex:1290`, replacing $\frac{p(x)}{q(x)}$ by the upper bound $c$ reverses the inequality on
  the region $\{p(x) < q(x)\}$ where $\ln \frac{p(x)}{q(x)} < 0$. (In addition, the algebraic
  rewriting immediately preceding Fact 2 at `main.tex:1157` drops a factor of $4$, since
  $(f_1 - M)^2 = (f_2 - M)^2 = \frac{1}{4}(f_1 - f_2)^2$ for $M = \frac{1}{2}(f_1 + f_2)$.)
- **Formalized counterexample**: `Papers.arxiv_2304_12680.fact2_counterexample`
  (`Papers/arxiv-2304.12680/ErrataCounterexamples.lean`) constructs Lebesgue-absolutely-continuous
  probability measures $P, Q$ on $\mathbb{R}$ (with $Q = \mathrm{Uniform}[0, 1]$ and
  $\frac{\mathrm{d}P}{\mathrm{d}Q} = 2 \cdot \mathbf{1}_{[0, 1/8)} + \frac{6}{7} \cdot
  \mathbf{1}_{[1/8, 1]} \le 2$ everywhere) satisfying
  $2\, D(P \mid\mid Q) = \frac{1}{2}\ln\frac{432}{343} \le \frac{89}{686} < \frac{1}{7} =
  d_{\chi^2}(P, Q)$.
- **Repair & downstream impact**: For all finite measures $\mu \ll \nu$ with
  $\frac{\mathrm{d}\mu}{\mathrm{d}\nu} \le c$ $\nu$-a.e. and $c \ge 1$, the amended inequality
  $d_{\chi^2}(\mu, \nu) \le 2c\, D(\mu \mid\mid \nu)$ holds
  (`Papers.arxiv_2304_12680.chiSqDiv_le_mul_klDiv_of_rnDeriv_le`, specializing to
  $4\, D(\mu \mid\mid \nu)$ at $c = 2$ in `chiSqDiv_le_four_mul_klDiv_of_rnDeriv_le_two`). Together
  with the factor of $4$ at `main.tex:1157`, the mixture divergence bound holds with constant $32$
  (`klDiv_symm_mix_le`, `klDiv_rademacher_awgn_le`), and Theorem 3.1 (`minimax_regret_lower_bound`)
  and Corollary 3.2 (`minimax_regret_lower_bound_snr`) hold with adjusted universal constant
  $c_1 \in (0, 1)$.

### 2. Lemma B.1 (Appendix B, `main.tex:1130-1132`, proof `main.tex:1229-1268`)

- **Statement in source**: For two bandit instances $\nu, \nu'$ differing only on arm $j$,
  $D(P^T \mid\mid Q^T) \le \mathbb{E}_{P^T}[N_j(T)] \cdot \sup_{C \in \mathcal{C}}
  D(p_j \circ C \mid\mid q_j \circ C)$, where $\mathcal{C}$ is the class of encoding strategies
  satisfying the unconditional power constraint ($\mathbb{E}[C_t(X_{t, A_t}, S_t)^2] \le P$).
- **Issue**: In `main.tex:1264`, the proof bounds each history-dependent conditional encoder
  $C_{H_{t-1}}$ by $\sup_{C \in \mathcal{C}} D(p_j \circ C \mid\mid q_j \circ C)$, implicitly
  assuming that $C_{H_{t-1}}$ itself satisfies a conditional second-moment bound $\le P$. Under the
  paper's unconditional power constraint (which is essential because
  `UEUCB` and `UEUCBPlus` use Gaussian-corrupted, unbounded side information $\hat{\mu}_{A_t}$ and
  therefore satisfy only the unconditional power constraint), a scheme can concentrate power
  $P / \varepsilon$ on an arm-selection event $\{A_t = j\}$ of probability $\varepsilon$, making
  $D(P^T \mid\mid Q^T)$ strictly exceed
  $\mathbb{E}_{P^T}[N_j(T)] \cdot \sup_{\mathbb{E}[C(X)^2] \le P} D(p_j \circ C \mid\mid q_j \circ C)$.
- **Formalized counterexample**: `Papers.arxiv_2304_12680.lemma2_kl_ineq_counterexample`
  (`Papers/arxiv-2304.12680/ErrataCounterexamples.lean`) exhibits a 1-round, 2-arm scheme
  satisfying `SatisfiesPowerConstraint` at $P = 10^{-3}$, $\sigma^2 = 1$, $B = 1$ (selecting arm
  $1$ with probability $\varepsilon = 1/16000$ and encoding $C_1(x, \text{true}) = 4x$,
  $C_1(x, \text{false}) = 0$) on the paper's Rademacher pair ($\Delta = 1/4$) whose transcript KL
  divergence is at least $\frac{2}{25}\varepsilon$, whereas every single-round encoder with
  $\mathbb{E}_{p_1}[C(X)^2] \le P$ has divergence at most $\frac{1}{1000}$.
- **Repair & downstream impact**:
  1. Under a uniform per-state conditional divergence bound `Dmax` (in particular under
     `SatisfiesCondPowerConstraint`), the single-arm bound holds verbatim
     (`Papers.arxiv_2304_12680.klDiv_transcriptLaw_le`).
  2. Under the paper's true unconditional power constraint `SatisfiesPowerConstraint`, the exact
     per-round chain rule (`Papers.arxiv_2304_12680.klDiv_transcriptLaw_le_sum_lintegral`) summed
     over all non-zero arms $j \in \{2, \dots, K\}$, combined with the elementary concavity bound
     $\ln(1 + x) \le \ln(1 + c)(1 + x / c)$ (`log_one_add_le_log_one_add_mul_one_add_div`), bounds
     the sum $\sum_{j \ne 1} D(P^T \mid\mid Q_j^T)$ and yields a KL-minimizing arm $j \ne 1$ with
     $D(P^T \mid\mid Q_j^T) \le \frac{1}{2}$. This recovers Theorem 3.1
     (`minimax_regret_lower_bound`) and Corollary 3.2 (`minimax_regret_lower_bound_snr`) in full
     generality over all schemes satisfying the unconditional power constraint (`SatisfiesPowerConstraint`)
     and all measurable side-information spaces `S`.

## Source & Attribution

- **Title**: *Communication-Constrained Bandits under Additive Gaussian Noise*
- **Author(s)**: Prathamesh Mayekar, Jonathan Scarlett, Vincent Y. F. Tan
- **Copyright**: Copyright © 2023 Prathamesh Mayekar, Jonathan Scarlett, Vincent Y. F. Tan
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12680 (`arXiv:2304.12680v2`); staged from
  `main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every compiled definition, algorithm, lemma, theorem, corollary, and supporting information-theoretic
fact in `main.tex` (`arXiv:2304.12680v2`, Sections 2–4 and
Appendices A–B) is formalized in `namespace Papers.arxiv_2304_12680`.

- **Unconditional power constraint and minimax regret**: The unconditional power constraint
  (`SatisfiesPowerConstraint`) enforces square-integrability and
  $\mathbb{E}_\nu[C_t(X_{t, A_t}, S_t)^2] \le P$ across all instances $\nu \in \mathcal{E}$ and
  rounds $t$, and `minimaxRegret` infimizes over all measurable
  randomized schemes and measurable side-information spaces `S` satisfying
  `SatisfiesPowerConstraint`. Both the minimax lower bounds (Theorem 3.1 and Corollary 3.2) and the
  minimax upper bounds from `UCB0`, `UEUCB`, and `UEUCBPlus` (`ucb0_minimax_upper`,
  `ueucb_minimax_upper`, `ueucbPlus_minimax_upper`) apply to this exact `minimaxRegret`.
- **General $\alpha^2$-sub-Gaussian UCB (Lemma 2.2)**: `ucb_regret_bound` is proved for arbitrary
  $c$-sub-Gaussian bandit instances (`SubgaussianBanditInstance K c B`, $c > 0$, second moment
  $\le B^2$) without restricting to $1$-sub-Gaussian rewards, with concrete non-vacuity witness
  `ucb_regret_bound_nonvacuous` at $c = 4$.
- **Discretization conventions (Section 4, Footnote 8)**: In Sections 4.3–4.4, the paper treats
  $B^2/\mathrm{SNR} + 1$, $2/(\mathrm{SNR} \wedge 1)$, and $2\log_2 B$ as integers for notational
  simplicity. We formalize `UEUCB` and `UEUCBPlus` for arbitrary real parameters $B \ge 1$, $P > 0$,
  $\sigma^2 > 0$ via natural-number ceilings (`ueucbTau`, `ueucbPlusL`, `ueucbPlusTau`) and also
  prove exact specializations (`ueucb_regret_bound_exact`, `ueucbPlus_regret_bound_exact`) when
  those quantities are natural numbers.

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv-2304.12680/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2 (power constraint, AWGN channel, minimax regret) | `Defs.lean` | `IsSubgaussianArmDist`, `IsArmRewardDist`, `SubgaussianBanditInstance`, `BanditInstance`, `ChannelScheme`, `protocolMeasure`, `SatisfiesPowerConstraint`, `expectedRegret`, `minimaxRegret`, `minimaxRegret_le_of_powerConstraint` |
| Section 2 (Lemma 2.2) | `UCB.lean`, `UCBMartingale.lean`, `UCBRegret.lean` | `ucbAlgorithm`, `ucbScheme`, `prob_optimal_lower_tail_le`, `prob_suboptimal_upper_tail_le`, `ucb_phase_regret_bound`, `ucb_regret_bound`, `ucb_regret_bound_nonvacuous` |
| Sections 4.1–4.2 (Algorithm 1, Theorem 4.1) | `EncodersAndUCB0.lean` | `casEncode`, `casDecode`, `casEncode_second_moment_le`, `casDecode_subgaussian`, `ucb0Scheme`, `ucb0_power_and_regret`, `ucb0_minimax_upper`, `ucb0_nonvacuous` |
| Sections 4.3–4.4 shared two-phase machinery | `TwoPhaseHelpers.lean` | `prefixHistory`, `indepFun_pastState_futureState`, `subphase_mean_est_mse_le`, `phase2_ucb_mse_and_regret` |
| Section 4.3 (Algorithm 2, Theorem 4.2) | `UEUCB.lean` | `ueucbTau`, `ueucbAlgorithm`, `ueucbScheme`, `ueucb_power_and_regret`, `ueucb_regret_bound_exact`, `ueucb_minimax_upper`, `ueucb_nonvacuous` |
| Section 4.4 & Appendix A (Algorithm 3, MSE recursion, Theorem 4.3) | `UEUCBPlus.lean` | `ueucbPlusL`, `ueucbPlusTau`, `ueucbPlusBSq`, `ueucbPlusBSq_L_le_four`, `ueucbPlusAlgorithm`, `ueucbPlusScheme`, `ueucbPlus_power_and_regret`, `ueucbPlus_regret_bound_exact`, `ueucbPlus_minimax_upper`, `ueucbPlus_nonvacuous` |
| Appendix B (Fact 1, Fact 2, Lemma B.1, AWGN capacity bound) | `InformationBounds.lean` | `klDiv_le_chiSqDiv`, `chiSqDiv_le_mul_klDiv_of_rnDeriv_le`, `klDiv_symm_mix_le`, `channelMutualInfo_rademacher_awgn_le`, `klDiv_rademacher_awgn_le`, `log_one_add_le_log_one_add_mul_one_add_div`, `klDiv_transcriptLaw_le_sum_lintegral`, `klDiv_transcriptLaw_le` |
| Appendix B formalization notes counterexamples (Fact 2, Lemma B.1) | `ErrataCounterexamples.lean` | `fact2_counterexample`, `lemma2_kl_ineq_counterexample` |
| Section 3 & Appendix B (Theorem 3.1) | `LowerBound.lean` | `rademacherArmDist`, `exists_regret_ge_mul_arms_bound`, `exists_regret_ge_info_bound`, `minimax_regret_lower_bound`, `minimax_regret_lower_bound_nonvacuous` |
| Section 3 (Corollary 3.2) | `LowerBound.lean` | `minimax_regret_lower_bound_snr` |
