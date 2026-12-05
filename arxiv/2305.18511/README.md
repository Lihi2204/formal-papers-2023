# Contextual Bandits with Budgeted Information Reveal (`arXiv:2305.18511v3`)

Lean 4 formalization of Kyra Gan, Esmaeil Keyvanshokooh, Xueqing Liu, and Susan Murphy, *Contextual Bandits with Budgeted Information Reveal* (`arXiv:2305.18511v3`, categories `cs.LG`, `math.OC`).

## Source & Attribution

- **Title**: *Contextual Bandits with Budgeted Information Reveal*
- **Author(s)**: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing Liu, Susan Murphy
- **Copyright**: Copyright © 2023 Kyra Gan, Esmaeil Keyvanshokooh, Xueqing Liu, Susan Murphy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.18511 (`arXiv:2305.18511v3`, updated 2024-03-13); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom verification**: Every declaration in `Papers.arxiv_2305_18511` and its supporting `PaperLib.Probability.SelfNormalized` leaf is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`, and zero external megatheorems.
- **Compiled source coverage and formalization notes**: This formalization covers all definitions, algorithms, lemmas, propositions, theorems, corollaries, and remarks in the compiled LaTeX source (`AISTATS_main.tex` through `\end{document}` in `arXiv:2305.18511v3`, excluding the uncompiled orphan file `thompson_sampling.tex` and the empirical benchmark experiments in Section 5 and Appendices F–G). Four compiled statement discrepancies in `arXiv:2305.18511v3`—concerning the literal formula for $\pi_{\min}$ (denoted $\eta_{\min}$ in v1 and in Lean identifiers `etaMin` / `etaMinPos`), the inverted factor $\alpha$ and Algorithm 1 vs. Algorithm 2 auxiliary bridging in Theorem 1, the omitted covariate-mismatch and dropped $\sqrt{2}$ terms in Proposition 2 (where v3 introduces $\max(c_{\max}, 1)$ and $2 B \pi_{\max}$), and the uniform-ellipsoid reward and collapsed context-bias bounds in the unknown-context Proposition 3 (relocated from commented-out `UCB.tex` to Appendix E in v3, with $1 - 4\delta$ and $\max(c_{\max}, 1)$, $2 B \pi_{\max}$ terms)—are disproved by explicit counterexamples under standard Lean axioms and formalized in sharp repaired form; see [Formalization Notes](#formalization-notes).
- **Reusable probability foundations**: Regularized ridge confidence ellipsoids and bounded-noise self-normalized concentration (Abbasi-Yadkori–Pál–Szepesvári 2011; Lattimore–Szepesvári Theorem 20.5) are proved from first principles under standard Lean axioms in `PaperLib/Probability/SelfNormalized/RidgeEllipsoid.lean`, built on the existing `PaperLib/Probability/SelfNormalized/{PredictableDesign,EllipticalPotential}.lean` and paired with `PaperLib/Probability/Concentration/EmpiricalBernstein.lean` for empirical Bernstein context concentration.

## Formalization Map

### `PaperLib/Probability/SelfNormalized/`
- [`RidgeEllipsoid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/SelfNormalized/RidgeEllipsoid.lean): regularized ridge confidence ellipsoids and bounded-noise self-normalized concentration bounds built on `PredictableDesign.lean` and `EllipticalPotential.lean`, paired with `PaperLib/Probability/Concentration/EmpiricalBernstein.lean` for context-distribution concentration.

### `Papers/arxiv_2305_18511/`
- [`../arxiv_2305_18511.lean`](Papers/arxiv_2305_18511/): umbrella module re-exporting all 11 paper modules inside `namespace Papers.arxiv_2305_18511`.
- [`ProblemSetup.lean`](Papers/arxiv_2305_18511/ProblemSetup.lean): `LinearContextualBandit`, context-averaged features `barPhi`, optimal rewards `uStar` / `vStar`, positive minimum gap `etaMinPos` (formalizing $\pi_{\min}$ in v3 / $\eta_{\min}$ in v1, vs. literal `etaMin`), feature discrepancy `learnDiff`, offline Clairvoyant and Modified Clairvoyant LPs (`IsClairvoyantFeasible`, `IsModifiedClairvoyantFeasible`, `clairvoyantGapObj`, `clairvoyantRewardObj`, compactness attainment, and `literalGlobalMaxObj_le_clairvoyantRewardObj`), plus non-degenerate witness `nondegenerateBandit`.
- [`PrimalDual.lean`](Papers/arxiv_2305_18511/PrimalDual.lean): Algorithm C.1 (`vanilla_primal_dual.tex`, `primalDualVanilla`) and Proposition C.1 (Appendix C in v3; Algorithm B.1 / Proposition B.1 in v1), Algorithm 1 (`primalDualWithLearn`) and Proposition 1, Corollary 1 (`primalDualWithLearn_info_reveal_loss_le`), $1 - 1/e$ asymptotics as $B \to \infty$ (`tendsto_competitiveRatio_atTop`), and witness `nondegenerateBandit_primalDual_witness`.
- [`KnownContextBandit.lean`](Papers/arxiv_2305_18511/KnownContextBandit.lean): UCB ellipsoid optimizer (`ellipsoid`, `ucbIndex`, `ucbBestAction`, `ucbBestPair`), Algorithm 2 (Lean prefix `alg3*`) trajectory (`alg3Prefix`, `alg3RevealProb`, `alg3BetaFinal`, `alg3Action`), filtration adaptedness (`alg3_measurable`), primal-dual invariants (`alg3Prefix_pd_invariants`, `sum_alg3RevealProb_le`), self-normalized ridge concentration (Appendix E, `proofs.tex`; Proposition D.2 in v1; `alg3_ridge_concentration`, `alg3_ridge_concentration_bounded`), and Remark 1 (`UCB.tex`; Remark D.1 in v1) threshold sums (`sum_inv_sqrt_le`, `sum_beta_sqrt_le`).
- [`KnownContextRegret.lean`](Papers/arxiv_2305_18511/KnownContextRegret.lean): exact decomposition `alg3BanditLoss_eq_opt_add_learn`, `alg3CovariateMismatch`, `alg3GoodEvent`, repaired Proposition 2 (`UCB.tex`, `alg3_bandit_learning_loss_le`), Remark 1 sublinear rate corollary (`alg3_bandit_learning_loss_sqrt_le`), value bridging `alg3_aux_value_sub_alg3_value`, and repaired Theorem 1 (`UCB.tex`, `alg3_regret_le`, `alg3_regret_sqrt_le`).
- [`ContextConcentration.lean`](Papers/arxiv_2305_18511/ContextConcentration.lean): Empirical Bernstein inequality bridge (Appendix E, `proof_with_learing_context.tex`, Lemma E.1, `empirical_bernstein_upper_le` / `empirical_bernstein_lower_le`), empirical context counts and distribution (`contextCount`, `empContextDist`, `contextConfRadius`), simultaneous $1 - 2\delta$ confidence bound for all $t \in [T], k \in [K]$ (Lemma E.2, `context_dist_concentration_all`), and measurable vertex-enumeration optimizer over `contextConfSet` × `ellipsoid` (`ucbContextBestTuple`, `measurable_ucbContextBestTuple`).
- [`UnknownContextBandit.lean`](Papers/arxiv_2305_18511/UnknownContextBandit.lean): empirical-distribution feature discrepancy `empLearnDiff`, unknown-context Algorithm E.2 (Appendix E, `proof_with_learing_context.tex`, Lean prefix `alg4*`) trajectory (`alg4Prefix`, `alg4PHat`, `alg4Zeta`, `alg4RevealProb`, `alg4BetaFinal`), filtration adaptedness (`alg4_measurable`), primal-dual invariants (`alg4Prefix_pd_invariants`, `sum_alg4RevealProb_le`), ridge concentration (`alg4_ridge_concentration`), and joint $1 - 3\delta$ event (`alg4GoodEvent`, `alg4_good_event_compl_le`; v3 states the unknown-context proposition with $1 - 4\delta$).
- [`UnknownContextRegret.lean`](Papers/arxiv_2305_18511/UnknownContextRegret.lean): three-way decomposition (`alg4BanditLoss_eq_decomp`), principal learning bound (`alg4_learn_principal_integral_le`), pathwise bound on `alg4GoodEvent` (`alg4_pathwise_on_good_event`), and repaired unknown-context Proposition 3 (Appendix E, `proofs.tex` / `proof_with_learing_context.tex`; moved from commented-out `UCB.tex` in v3; `alg4_bandit_context_learning_loss_le`).
- [`PartialContext.lean`](Papers/arxiv_2305_18511/PartialContext.lean): Appendix B (`AISTATS_main.tex`; Appendix A in v1) partially observed context model `PartialContextBandit`, equivalence between `toReducedBandit` and `toFullBandit`, unit-reward/norm preservation, competitive-ratio and concentration corollaries (`partialContext_*`), and non-product conditional-law witness `nondegeneratePartialContextBandit`.
- [`JointWitness.lean`](Papers/arxiv_2305_18511/JointWitness.lean): infinite-product filtered probability space (`WitnessOmega K`, `witnessMeasure p`, `witnessPre`, `witnessCtx`, `witnessFiltration`), coupled Bernoulli reveals `coupledReveal` / `witnessAlg3Reveal` / `witnessAlg4Reveal`, and end-to-end joint stochastic witness `exists_joint_stochastic_witness` on `nondegenerateBandit`.
- [`ErrataAlphaBridge.lean`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean) & [`ErrataCounterexamples.lean`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean): compiling counterexamples on genuine `[0, 1]`-reward bandits refuting the four discrepancies documented below.

## Building & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2305_18511
```

## Formalization Notes

This section records four mathematical discrepancies identified in the compiled LaTeX source of Kyra Gan, Esmaeil Keyvanshokooh, Xueqing Liu, and Susan Murphy, *Contextual Bandits with Budgeted Information Reveal* (`arXiv:2305.18511v3`), together with compiling Lean 4 counterexamples under standard Lean axioms in `Papers.arxiv_2305_18511` and the repaired statements proved in the formalization. Several Lean declaration names (`etaMin` / `etaMinPos`, `alg3*`, `alg4*`, `prop3*`, `prop4*`) retain v1-era naming conventions for identifier stability while corresponding to the v3 statements noted below. All downstream results in the paper are formalized and proved in full in repaired form.

---

### 1. Literal Definition of $\pi_{\min}$ ($\eta_{\min}$ in v1) vs. Smallest Positive Gap

- **Source location**: `auxiliary.tex:351`, `vanilla_primal_dual.tex:62` (standing definition used across Proposition C.1, Proposition 1, Corollary 1, and Theorem 1; denoted $\pi_{\min}$ in `arXiv:2305.18511v3` and $\eta_{\min}$ in v1).
- **Counterexample theorem**: [`Papers.arxiv_2305_18511.erratum_formula_etaMin_eq_zero_lt_etaMinPos`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean#L85-L91) on [`etaMinCounterBandit`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean#L56-L61).
- **Repaired definitions and theorems**: [`LinearContextualBandit.etaMinPos`](Papers/arxiv_2305_18511/ProblemSetup.lean#L177-L181) and all competitive-ratio guarantees in [PrimalDual.lean](Papers/arxiv_2305_18511/PrimalDual.lean) (`primalDualVanilla_competitive_gap`, `primalDualWithLearn_competitive_gap`, `primalDualWithLearn_competitive_clairvoyant_gap`, `primalDualWithLearn_info_reveal_loss_le`, and their reward counterparts).

### Discrepancy

The prose defines $\pi_{\min}$ (written $\eta_{\min}$ in v1) as "the smallest positive difference between $u_{s_t}^*$ and $v^*$", and the primal-dual proofs (`vanilla_primal_dual.tex:158,163`, `proof_primal_dual_with_learning.tex:58`) rely on the lower bound $u_{s_t}^* - v^* \ge \pi_{\min} > 0$ whenever a round has positive reveal probability $o_t > 0$. However, the displayed formula

$$\pi_{\min} = \min_{s \in \mathcal{S}} \max(u_s^* - v^*, 0)$$

evaluates to $0$ whenever there exists at least one context $s \in \mathcal{S}$ with $u_s^* \le v^*$, even when $0 \le u_s^* - v^* \le 1$ for all $s$ and other contexts have strictly positive gap. Since context $s$ with $u_s^* - v^* = 0$ is skipped by both online primal-dual algorithms ($o_t = 0$), collapsing $\pi_{\min}$ to $0$ trivializes the competitive ratio to $0$.

### Witness & Resolution

On [`etaMinCounterBandit`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean#L56-L61) ($K = A = d = 2$, $\theta_* = (1, 0)$, uniform context distribution $p^* = (1/2, 1/2)$, unit-interval rewards in $[0, 1]$ with $u_0^* - v^* = 0$ and $u_1^* - v^* = 1/2$), `erratum_formula_etaMin_eq_zero_lt_etaMinPos` proves `etaMin = 0 < 1 / 2 = etaMinPos`. Defining [`LinearContextualBandit.etaMinPos`](Papers/arxiv_2305_18511/ProblemSetup.lean#L177-L181) as the minimum of the nonempty positive gaps $\{u_s^* - v^* : u_s^* - v^* > 0\}$ (and $0$ if none exist) faithfully matches the prose definition and makes all competitive-ratio bounds nontrivial.

---

### 2. Inverted Factor $\alpha$ in Theorem 1 and Algorithm 1 vs. Algorithm 2 Auxiliary Bridging

- **Source locations**:
  - `UCB.tex` (Theorem 1) and `proofs.tex` (Appendix E, proof of Theorem 1).
  - `proofs.tex` (bridging identity decomposing $\mathrm{Regret}_T$ via $V^{\text{AUX}}$).
- **Counterexample theorems**:
  - [`Papers.arxiv_2305_18511.erratum_inverted_alpha_theorem1`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean#L171-L197) on [`invAlphaBandit`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean#L143-L148).
  - [`Papers.arxiv_2305_18511.erratum_bridging_alg2_vs_alg3`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean#L371-L394) on [`bridgeBandit`](Papers/arxiv_2305_18511/ErrataAlphaBridge.lean#L341-L346).
- **Repaired theorems**: [`alg3_regret_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L1078-L1098) and [`alg3_regret_sqrt_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L1240-L1263) in [KnownContextRegret.lean](Papers/arxiv_2305_18511/KnownContextRegret.lean).

### Discrepancies

1. **Inverted factor $\alpha$ (`UCB.tex`, `proofs.tex`)**: In `proof_primal_dual_with_learning.tex:56`, $(1 + \frac{1}{c - 1}) \frac{1}{\pi_{\min}}$ upper-bounds the ratio $\Delta \mathrm{Dual} / \Delta \mathrm{Primal}$, so its *reciprocal* $\pi_{\min}^+ (1 - 1/c) \in (0, 1]$ is the competitive ratio of Corollary 1. In `UCB.tex` and `proofs.tex`, the un-inverted expression $\alpha_{\text{lit}} = (1 + \frac{1}{c-1}) / \pi_{\min} > 1$ is instead substituted as $\alpha$, making $(1 - \alpha_{\text{lit}}) \mathbb{E}[V^{\text{CLV}}] < 0$. While `arXiv:2305.18511v3` updates Theorem 1 to hold with probability $1 - 2\delta$ and adds $\max(c_{\max}, 1)$ and $2 B \pi_{\max}$ to the bandit-learning-loss portion of the right-hand side, the inverted factor $\alpha_{\text{lit}} > 1$ remains in `UCB.tex`. On `invAlphaBandit` ($T = 1$, $B = 5$, $\delta = 1/2$, $\pi_{\min} = \pi_{\min}^+ = 1/1000$), `erratum_inverted_alpha_theorem1` shows that the literal Theorem 1 upper bound is strictly negative while $\mathbb{E}[\mathrm{Regret}_T] \ge 0$.
2. **Algorithm 1 vs. Algorithm 2 auxiliary value bridging (`proofs.tex`)**: The regret proof uses the same symbol $V^{\text{AUX}}$ both for the realized-reveal benchmark $\sum_{t=1}^T (u_{S_t}^* O_t + v^* (1 - O_t))$ under Algorithm 2's (Lean prefix `alg3*`) UCB-driven probabilities (`alg3AuxValue`, matching $\mathrm{BLL}_T = \mathbb{E}[V^{\text{AUX}} - V^{\text{ALG}}]$) and for the value achieved by Algorithm 1 (Lean prefix `alg2*`) using true $(u^*, v^*)$ on the same action sequence (`alg2AuxValue`, to which Corollary 1 applies). Because UCB optimism in Algorithm 2 can select an unrevealed-UCB arm differently from the true-parameter revealer or adjust reveal probabilities differently, $\mathbb{E}[\mathrm{alg3AuxValue}]$ can be strictly smaller than both $\mathbb{E}[\mathrm{alg2AuxValue}]$ and $\alpha_{\text{corr}} \mathbb{E}[V^{\text{CLV}}]$, as witnessed by `erratum_bridging_alg2_vs_alg3` on `bridgeBandit`.

### Resolution

In [`alg3_regret_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L1078-L1098) and [`alg3_regret_sqrt_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L1240-L1263), the competitive-ratio factor is corrected to $\alpha_{\text{corr}} = \pi_{\min}^+ (1 - 1 / (1 + 1/B)^B)$ (`etaMinPos * (1 - 1 / (1 + 1/B)^B)`) and the bridging difference $\mathbb{E}[\mathrm{alg2AuxValue} - \mathrm{alg3AuxValue}]$ is kept explicitly alongside the repaired Algorithm 2 bandit learning loss bound.

---

### 3. Omitted Covariate-Mismatch Penalty and Dropped $\sqrt{2}$ Factor in Proposition 2

- **Source locations**: `UCB.tex` (Proposition 2) and `proofs.tex` (Appendix E in v3; Appendix D.2 in v1).
- **Counterexample theorem**: [`Papers.arxiv_2305_18511.erratum_prop3_covariate_mismatch`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean#L867-L890) on [`prop3Bandit`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean#L63-L68) with feature bound [`prop3L`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean#L53) (Lean identifiers use `prop3*` for Proposition 2).
- **Repaired theorems**: [`alg3_bandit_learning_loss_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L814-L833) and [`alg3_bandit_learning_loss_sqrt_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L976-L998) in [KnownContextRegret.lean](Papers/arxiv_2305_18511/KnownContextRegret.lean).

### Discrepancies

1. **Covariate mismatch on unrevealed rounds (`proofs.tex`)**: When $O_t = 0$, the ridge design matrix $\tilde V_t$ updates with the realized context-dependent feature $\phi(S_t, \hat A_t)$ (`alg3FullCovariates`), whereas the optimistic unrevealed regret term involves $\|\bar\phi(\tilde A_t)\|_{\tilde V_t^{-1}}$. Even when $\tilde A_t = \hat A_t$ (so $\beta_t = 0$), $\bar\phi(a)$ and $\phi(S_t, a)$ need not coincide whenever $\mathbf{p}^*_k \phi(k, a)$ varies across contexts $k$, and $\bar\phi(\tilde A_t)$ can have large norm in directions rarely explored by $\tilde V_t$. Applying the triangle inequality introduces the additive mismatch term $2 \gamma \mathbb{E}[\mathrm{alg3CovariateMismatch}]$, where

$$\mathrm{alg3CovariateMismatch} = \sum_{t=1}^T (1 - O_t) \min\bigl(1, \|\bar\phi(\tilde A_t) - \phi(S_t, A_t)\|_{\tilde V_t^{-1}}\bigr).$$

In `arXiv:2305.18511v3`, `UCB.tex` states Proposition 2 with probability $1 - 2\delta$ and adds a multiplicative factor $\max(c_{\max}, 1)$ (via an additional assumption) and an additive term $2 B \pi_{\max}$ to the right-hand side. However, without assuming a horizon-independent bound on $c_{\max}$ (which grows as $\Omega(\sqrt{T})$ on `prop3Bandit`), the unconditional $\mathcal{O}(d\sqrt{T}\log T)$ claim fails, and `erratum_prop3_covariate_mismatch` refutes the un-repaired bound without the covariate-mismatch penalty.

2. **Dropped $\sqrt{2}$ factor and failure-event tail (`proofs.tex`)**: Summing two separate elliptical potential upper bounds for the $O_t$ and $1 - O_t$ sums yields $4 \gamma \sqrt{2 T d \log(\dots)}$ (an extra $\sqrt{2}$), whereas merging the binary indicators $O_t$ and $1 - O_t$ into a single elliptical potential over the common covariate sequence $\phi(S_t, A_t)$ preserves the leading constant $\sqrt{8 T d \gamma^2 \log(\dots)}$. In addition, passing from the $1 - \delta$ high-probability concentration event to the expectation $\mathrm{BLL}_T$ adds the bounded tail term $T \delta$.

### Witness & Resolution

On [`prop3Bandit`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean#L63-L68) ($K = 2, A = 2, d = 3$, $\theta_* = (0, 1, 0)$, unit-interval rewards, $B = 5$, $W = 5$, $L = 2 \cdot 10^{10}$, $\delta = 1/2$, $\beta_0 = 0$), `erratum_prop3_covariate_mismatch` constructs a coupled stochastic trajectory with $O_t = 0$ on an event of probability $\ge 1 - 10^{-10} T$, proving both that $\mathbb{E}[\mathrm{alg3CovariateMismatch}] > 2 d \log((d + T W^2 L^2)/d)$ at $T = 1000$ and that $\mathbb{E}[\mathrm{BLL}_T]$ strictly exceeds the un-repaired Proposition 2 right-hand side at $T = 10^7$. Rather than assuming an unverified constant $c_{\max}$, the repaired bounds [`alg3_bandit_learning_loss_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L814-L833) and [`alg3_bandit_learning_loss_sqrt_le`](Papers/arxiv_2305_18511/KnownContextRegret.lean#L976-L998) retain $2 \gamma \mathbb{E}[\mathrm{alg3CovariateMismatch}] + T \delta$ while avoiding any extra $\sqrt{2}$.

---

### 4. Uniform-Ellipsoid Reward Bound and Collapsed Context-Bias Sums in Unknown-Context Proposition 3

- **Source locations**: Appendix E (`proofs.tex` and `proof_with_learing_context.tex:166-168,251,259,273`, unknown-context Proposition 3; in `arXiv:2305.18511v3`, the main-text statement in `UCB.tex` is commented out and relocated to Appendix E).
- **Counterexample theorem**: [`Papers.arxiv_2305_18511.erratum_prop4_ellipsoid_reward_and_bias_bound`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean#L947-L966) on [`prop4Bandit`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean#L931-L936) (Lean identifiers use `prop4*` for Proposition 3).
- **Repaired theorems**: [`alg4_pathwise_on_good_event`](Papers/arxiv_2305_18511/UnknownContextRegret.lean#L449-L460) and [`alg4_bandit_context_learning_loss_le`](Papers/arxiv_2305_18511/UnknownContextRegret.lean#L846-L868) in [UnknownContextRegret.lean](Papers/arxiv_2305_18511/UnknownContextRegret.lean).

### Discrepancies

1. **Unwarranted uniform-ellipsoid reward bound (`proof_with_learing_context.tex:251-259`)**: The proof assumes that $\langle \phi(s, a), \theta_* \rangle \le 1$ implies $\langle \phi(s, a), \theta \rangle \le 1$ for all $\theta \in \tilde C_t$. For $\theta \in \tilde C_t$ (`alg4TildeV` with $\lambda = 1/W^2$), the general bound is $\|\theta\|_2 \le (1 + 2\gamma) W$, so $|\langle \phi(s, a), \theta \rangle|$ can exceed $1$ even when rewards under $\theta_*$ lie in $[0, 1]$, and consequently $\sum_k (\tilde{\mathbf{p}}_k^t - \mathbf{p}_k^*) \langle \phi(k, \tilde A_t), \tilde\theta_t \rangle$ does not reduce to $\sum_k (\tilde{\mathbf{p}}_k^t - \mathbf{p}_k^*) = 0$.
2. **Collapsed context-mismatch vector norms (`proof_with_learing_context.tex:166-168,273`)**: The estimate

$$\Bigl\| \sum_{k=1}^K \bigl(\phi(k, \tilde a_t) - \phi(k, \hat a_t)\bigr) (\mathbf{p}_k^* - \tilde{\mathbf{p}}_k^t) \Bigr\|_2 \|\theta_*\|_2 \le W L \Bigl| \sum_{k=1}^K (\mathbf{p}_k^* - \tilde{\mathbf{p}}_k^t) \Bigr|$$

collapses the absolute values inside the sum over $k$ into a single outer $|\sum_k (\mathbf{p}_k^* - \tilde{\mathbf{p}}_k^t)|$, which vanishes identically because both $\mathbf{p}^*$ and $\tilde{\mathbf{p}}^t$ lie on the probability simplex. The same step also loses the factor $2$ from $\|\phi(k, \tilde a_t) - \phi(k, \hat a_t)\|_2 \le 2L$ and the factor $2$ from $|\mathbf{p}_k^* - \tilde{\mathbf{p}}_k^t| \le |\mathbf{p}_k^* - \hat{\mathbf{p}}_k^t| + |\hat{\mathbf{p}}_k^t - \tilde{\mathbf{p}}_k^t| \le 2\zeta_{t,k}$.

In `arXiv:2305.18511v3`, the Appendix E statement of this proposition is updated to hold with probability $1 - 4\delta$ (rather than $1 - 3\delta$) and adds the same $\max(c_{\max}, 1)$ and $2 B \pi_{\max}$ terms as Proposition 2, while the underlying proof steps in `proof_with_learing_context.tex` still rely on the three inequalities refuted below.

### Witness & Resolution

On [`prop4Bandit`](Papers/arxiv_2305_18511/ErrataCounterexamples.lean#L931-L936) ($K = A = 2, d = 1$, $W = L = 1$, $T = 1$, $\delta = 1/2$), `erratum_prop4_ellipsoid_reward_and_bias_bound` exhibits $\theta = 2 \in \tilde C_0$ and $\tilde{\mathbf{p}} = (3/4, 1/4) \in \tilde P_0$ violating all three literal inequalities simultaneously: $\langle \phi(0, 0), \theta \rangle = 2 > 1$, $\sum_k (\tilde{\mathbf{p}}_k - \mathbf{p}_k^*) \langle \phi(k, 0), \theta \rangle = 1/2 > 0 = \sum_k (\tilde{\mathbf{p}}_k - \mathbf{p}_k^*)$, and $\|\sum_k (\mathbf{p}_k^* - \tilde{\mathbf{p}}_k)(\phi(k, 0) - \phi(k, 1))\|_2 \|\theta_*\|_2 = 1/2 > 0 = WL |\sum_k (\mathbf{p}_k^* - \tilde{\mathbf{p}}_k)|$. In addition, Algorithm E.2 (Lean prefix `alg4*`) incurs the same unrevealed covariate-mismatch term `alg4CovariateMismatch` as in Note 3 and a $3(1 + 2WL)T\delta$ tail from the $1 - 3\delta$ event `(alg4GoodEvent)ᶜ`. The repaired bound [`alg4_bandit_context_learning_loss_le`](Papers/arxiv_2305_18511/UnknownContextRegret.lean#L846-L868) establishes:

$$\mathbb{E}[\mathrm{BLL}_T] \le \sqrt{8 T d \gamma^2 \log\!\left(\frac{d + T W^2 L^2}{d}\right)} + W \sum_{t=1}^T \mathbb{E}[\beta_t] + 2 \gamma \mathbb{E}[\mathrm{alg4CovariateMismatch}] + (6 + 4\gamma) W L \sum_{t=1}^T \sum_{k=1}^K \mathbb{E}[\zeta_{t,k}] + 3 (1 + 2 W L) T \delta.$$
