# Understanding Probe Behaviors through Variational Bounds of Mutual Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theorems in Kwanghee Choi, Jee-weon Jung,
and Shinji Watanabe, *Understanding Probe Behaviors through Variational Bounds of Mutual
Information* (`arXiv:2312.10019v1`).

## Formalization Notes

The following three compiled-statement discrepancies were identified while formalizing Kwanghee
Choi, Jee-weon Jung, and Shinji Watanabe, *Understanding Probe Behaviors through Variational Bounds
of Mutual Information*, `arXiv:2312.10019v1`. Each item is accompanied by a compiling Lean 4
counterexample on genuine carriers satisfying all standing assumptions of the paper, together with
the repaired Lean 4 theorem(s).

### 1. Layer Composition Order in the Neural-Network Information Path

- **Source location**: `sections/2_theory.tex`, line 36 (`\label{eq:layerwise_nn}`, Eq. (4) in
  `arXiv:2312.10019v1`), used with `\label{eq:dpi_nn}` (Eq. (5)).
- **Note**: Eq. (4) writes the $L$-layer network composition as
  $$f^{1 \ldots L} = f^1 \circ f^2 \circ \cdots \circ f^L = f^{1 \ldots i} \circ f^{i+1 \ldots L},$$
  with $f^1, \ldots, f^L$ denoting the $1\text{st}, \ldots, L\text{th}$ layers. Under standard
  right-to-left function composition $(g \circ h)(x) = g(h(x))$, this applies $f^L$ first and $f^1$
  last, reversing both the forward evaluation order used in Section 3.2 (Eq. (12),
  `FC(f^{i+1 ... L}(h_i))` where $h_i = f^{1 \ldots i}(X)$) and the Markov direction needed for
  the data processing inequality in Eq. (5) ($I(X; f^1(X)) \ge I(X; (f^1 \circ f^2)(X))$).
- **Counterexample**: `Papers.arxiv_2312_10019.erratum_layerwise_nn_comp_counterexample`
  (`Papers/arxiv_2312_10019/VariationalProbing.lean`) constructs a 2-layer ReLU feedforward network
  `Φ` with layers $f^1(x) = \mathrm{ReLU}(x - 1)$ and $f^2(x) = x + 3$ on uniform
  $X \in \{-1, 1\}$: $(f^1 \circ f^2) \neq \Phi.\mathrm{realize}\;\mathrm{relu}$, and
  $I(X; f^1(X)) = 0 < \log 2 = I(X; (f^1 \circ f^2)(X))$.
- **Formalization**: Forward composition $f^{1 \ldots L} = f^{i+1 \ldots L} \circ f^{1 \ldots i}$ is
  formalized in `annHiddenAt_succ`, `annHiddenAt_tail_comp`, `ann_information_path_antitone`, and
  `general_layer_seq_dpi` (`Papers/arxiv_2312_10019/Background.lean`), under which the data
  processing inequality holds unconditionally.

### 2. Jensen Direction in Theorem 1 (Margin Bound for Linear Probes)

- **Source location**: `sections/3_method.tex`, lines 83–121 (`\label{thm:mi_vs_margin}`,
  Theorem 1, Eqs. (13)–(16) in `arXiv:2312.10019v1`).
- **Note**: In the proof of Theorem 1, Eq. (16) passes from
  $$\Delta = \log\left(\frac{\mathbb{E}_{\mathbb{Q}}[e^{T_\theta}] + \mathbb{E}_{\tilde{\mathbb{Q}}}[e^{T_\theta}]}{e^{\mathbb{E}_{\mathbb{Q}}[T_\theta]}}\right)$$
  to $\log\bigl(1 + \mathbb{E}_{\tilde{\mathbb{Q}}}[e^{T_\theta}] / e^{\mathbb{E}_{\mathbb{Q}}[T_\theta]}\bigr)$
  by citing convexity of the exponential function. However, convexity of $\exp$ implies the reverse
  inequality $\gamma := \mathbb{E}_{\mathbb{Q}}[e^{T_\theta}] / e^{\mathbb{E}_{\mathbb{Q}}[T_\theta]} \ge 1$
  (with equality if and only if $T_\theta$ is a.e. constant on $\mathbb{Q}$). Consequently, the
  claimed error bound $|I(X; Y) - \hat{I}_\theta(X; Y)| < e^{-d}$ fails for **every** linear probe
  when on-class scores have large spread.
- **Counterexample**: `Papers.arxiv_2312_10019.erratum_mi_vs_margin_counterexample`
  (`Papers/arxiv_2312_10019/MarginProbing.lean`) constructs a 3-point balanced binary dataset on
  $\mathbb{R}^1$ ($x = 10, 1000$ in class $0$ with weights $1/4, 1/4$; $x = -10$ in class $1$ with
  weight $1/2$), linearly separable by $f(x) = x$ (unit weight $w = 1$, bias $b = 0$) with margin
  $d = 9 \ge 0$ and $I(Y; X) = \log 2$, such that **every** affine linear probe
  `fc : AffineLayer 1 2` satisfies
  $|I(Y; X) - \hat{I}_{\mathrm{fc}}(Y; X)| \ge 0.01 > e^{-9}$.
- **Repairs**:
  1. `mi_vs_margin_exact_identity` and `mi_vs_margin_jensen_bound`
     (`Papers/arxiv_2312_10019/MarginProbing.lean`) retain the exact Jensen factor $\gamma \ge 1$
     and prove $|I_P(Y; X) - \hat{I}_T(Y; X)| < \log(\gamma + e^{-d})$ for the paper's linear probe
     `marginProbeLayer w b d`; `mi_vs_margin_lt_exp_neg_of_ae_const` recovers the bound $< e^{-d}$
     whenever the on-class score $T(Y, X)$ is $P$-a.e. constant ($\gamma = 1$).
  2. `reluMLP_mi_vs_margin_lt_exp_neg` (`Papers/arxiv_2312_10019/MarginProbing.lean`) proves that
     the 2-unit 1-hidden-layer ReLU MLP probe `reluMarginProbeCritic w b d` clamps $T(Y, X) = 0$
     on $\mathbb{Q}$ (making $\gamma = 1$ identically) and satisfies
     $|I_P(Y; X) - \hat{I}_T(Y; X)| < e^{-d}$ unconditionally for every balanced linearly separable
     binary task.

### 3. Strict Inequalities at Boundary Configurations in Theorem 2 (Accuracy vs. MI)

- **Source location**: `sections/3_method.tex`, lines 130–167 (`\label{thm:mi_vs_acc}`,
  Theorem 2, Eqs. (17) and (19) in `arXiv:2312.10019v1`).
- **Note**: Theorem 2 assumes $0 < \epsilon \le \hat{P}_\theta(y \mid x) \le 1$ and states
  strict inequalities in Eq. (17),
  $$H(Y) - \hat{a}_\theta \log C + (1 - \hat{a}_\theta) \log \epsilon < \hat{I}_\theta(X, Y) < H(Y) - (1 - \hat{a}_\theta) \log 2,$$
  derived via Eq. (19) ($1/C < \hat{P}_\theta(y \mid x) \le 1$ when $\hat{y} = y$ and
  $\epsilon \le \hat{P}_\theta(y \mid x) < 1/2$ when $\hat{y} \neq y$). Equality is attained in
  both bounds without violating the theorem's hypotheses:
  - on the lower bound, when $\hat{a}_\theta = 0$ and $\hat{P}_\theta(y \mid x) = \epsilon$
    identically (even with a strictly unique softmax argmax and $\hat{P}_\theta < 1$);
  - on the upper bound, either when $\hat{a}_\theta = 1$ with $\hat{P}_\theta(y \mid x) = 1$
    (strict unique argmax) or when a uniform tied softmax assigns $\hat{P}_\theta(y \mid x) = 1/2$
    with $\hat{a}_\theta = 0$.
- **Counterexamples**: `erratum_mi_vs_acc_strict_lower_counterexample` and
  `erratum_mi_vs_acc_strict_upper_counterexample` (`Papers/arxiv_2312_10019/AccuracyProbing.lean`)
  construct explicit `Fin 2` probability spaces and classifiers attaining exact equality on the
  lower and upper bounds respectively.
- **Repairs**:
  1. `argmax_prob_bounds`, `crossEntropyMI_acc_bounds`, and `softmax_crossEntropyMI_acc_bounds`
     (`Papers/arxiv_2312_10019/AccuracyProbing.lean`) establish the sharp non-strict inequalities
     ($\le$) unconditionally for all $C \ge 1$, all $\hat{a} \in [0, 1]$, and arbitrary argmax
     tie-breaking.
  2. `crossEntropyMI_acc_strict_bounds` (`Papers/arxiv_2312_10019/AccuracyProbing.lean`) recovers
     both strict inequalities (`<`) under the sharp non-degeneracy hypotheses $C \ge 2$, strictly
     unique argmax, and $0 < \hat{a} < 1$.

## Source & Attribution

- **Title**: *Understanding Probe Behaviors through Variational Bounds of Mutual Information*
- **Author(s)**: Kwanghee Choi, Jee-weon Jung, Shinji Watanabe
- **Copyright**: Copyright © 2023 Kwanghee Choi, Jee-weon Jung, Shinji Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10019 (`arXiv:2312.10019v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All theoretical definitions, identities, bounds, and theorems in
  Sections 2 and 3 of `arXiv:2312.10019v1`, together with the mathematical quantities discussed in
  Section 4 (ReLU MLP vs. linear probe capacity hierarchy and normalized mutual information
  $\hat{I} / H(Y)$). Where three compiled statements in `arXiv:2312.10019v1` require correction
  (composition order in Eq. (4), the Jensen step in Theorem 1 / Eq. (16), and strict `<` at
  equality boundaries in Theorem 2 / Eqs. (17) and (19)), both compiling counterexamples and
  amended theorems are proved; see `## Formalization Notes`.
- **Empirical boundary**: Section 4's speech-model experiments (CommonPhone dataset, 24-layer
  XLS-R Transformer training and plots) are empirical evaluations rather than mathematical proofs
  and are not formalized.

## Module Structure and Paper Correspondence

| Paper section / equation | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 2, Eq. (1) (`eq:mi_def`) | `Background` | `mutualInfoRV_eq_klDiv` |
| Sec. 2, Eq. (2) (`eq:entropy_upper_bounds_mi`) | `Background` | `toReal_mutualInfoRV_le_min_shannonEntropyRVReal`, `toReal_mutualInfoRV_le_max_shannonEntropyRVReal`, `mutualInfoRV_le_max_shannonEntropyRV` |
| Sec. 2, Eq. (3) (`eq:three_MI`) | `Background` | `mutualInfoRV_le_of_condIndepFun`, `mutualInfoRV_le_self`, `markov_chain_dpi` |
| Sec. 2, Eqs. (4)–(5) (`eq:layerwise_nn`, `eq:dpi_nn`) | `Background`, `VariationalProbing` | `annHiddenAt`, `annStep`, `annTail`, `annHiddenAt_tail_comp`, `ann_information_path_step`, `ann_information_path_antitone`, `layerSeqComp`, `general_layer_seq_dpi`, `erratum_layerwise_nn_comp_counterexample` |
| Sec. 2, Eqs. (6)–(7) (`eq:dv_repr`, `eq:mine`) | `Background` | `dvObjective`, `ofReal_dvObjective_le_klDiv`, `klDiv_eq_iSup_dvObjective_boundedMeasurable`, `klDiv_eq_iSup_dvObjective_boundedContinuous`, `mineObjective`, `mineObjectiveRV`, `ofReal_mineObjectiveRV_le_mutualInfoRV`, `mutualInfoRV_eq_iSup_mineObjectiveRV_boundedMeasurable`, `mutualInfoRV_eq_iSup_mineObjectiveRV_integrable`, `mutualInfoRV_eq_iSup_mineObjectiveRV_boundedContinuous` |
| Sec. 2, Eq. (8) (`eq:infonce`) & softmax identity | `Background`, `ProbingPrimitives` | `infonceLoss`, `infonceLoss_eq_log_add_avg_log_softmax`, `infonceLoss_le_log`, `empiricalMineObjective`, `empiricalMineObjective_eq_mineObjective`, `empiricalMineObjective_le_infonceLoss`, `infonceLoss_population_le_mutualInfoRV`, `softmaxProb`, `infonceLoss_classifier_eq_log_add_avg_log_softmax`, `linearProbeCritic_infonceLoss_eq` |
| Sec. 3.1, Eqs. (9)–(11) (`eq:binary_mine`, `eq:probe_linear_design`, `eq:log_loss_is_mi`) | `Background`, `ProbingPrimitives`, `VariationalProbing` | `mutualInfoRV_comp_eq_shannonEntropyRVReal`, `ann_label_information_path_det`, `oneHot`, `linearProbeCritic`, `linearProbeCritic_mine_le_mutualInfoRV`, `mineObjectiveRV_llr_eq_toReal_mutualInfoRV`, `crossEntropyMI`, `barberAgakov_le_mutualInfoRV`, `crossEntropyMI_le_toReal_mutualInfoRV`, `avg_neg_log_condProb_eq_condEntropy`, `crossEntropyMI_condDistrib_eq_toReal_mutualInfoRV` |
| Sec. 3.2, Eq. (12) (`eq:probe_finetune_design`) & Sec. 4.3 (`ssec:network_capacity`) | `ProbingPrimitives`, `VariationalProbing` | `finetuneProbeCritic`, `finetuneProbeCritic_mine_le_mutualInfoRV`, `mineVariationalSup`, `mineVariationalSup_mono`, `mineVariationalSup_univ_eq_mutualInfoRV`, `linearProbeFamily`, `reluMLPFamily`, `finetuneProbeFamily`, `linearProbe_subset_reluMLP_of_le`, `mineVariationalSup_linearProbe_le_reluMLP`, `finetune_variational_sup_antitone`, `penultimate_finetune_variational_sup_eq_linear`, `unconstrained_variational_eq_mutualInfoRV` |
| Sec. 3.3 (`ssec:curved_perf`, Fig. 1) | `VariationalProbing` | `ann_label_information_path_antitone`, `curved_linear_probe_mi_witness`, `curved_linear_probe_strict_decay_witness` |
| Sec. 3.4, Thm. 1 (`thm:mi_vs_margin`, Eqs. (13)–(16)) | `MarginProbing` | `marginProbeLayer`, `mi_vs_margin_exact_identity`, `mi_vs_margin_jensen_bound`, `mi_vs_margin_lt_exp_neg_of_ae_const`, `reluMarginProbeCritic`, `reluMLP_mi_vs_margin_lt_exp_neg`, `erratum_mi_vs_margin_counterexample` |
| Sec. 3.5, Thm. 2 (`thm:mi_vs_acc`, Eqs. (17)–(21)) | `AccuracyProbing` | `classifierAccuracy`, `IsArgmaxPred`, `argmax_prob_bounds`, `crossEntropyMI_acc_bounds`, `crossEntropyMI_acc_strict_bounds`, `softmax_crossEntropyMI_acc_bounds`, `erratum_mi_vs_acc_strict_lower_counterexample`, `erratum_mi_vs_acc_strict_upper_counterexample`, `same_accuracy_different_mi_witness` |
| Sec. 4.4 (`ssec:task_difficulty`) | `VariationalProbing` | `normalizedMI`, `normalizedMI_nonneg_of_nonneg`, `normalizedMI_le_one_of_le_mutualInfo`, `normalizedMI_det_eq_one` |

## Entry Point

Import `Papers.arxiv_2312_10019` to access all declarations (every declaration resides inside
`namespace Papers.arxiv_2312_10019`).
