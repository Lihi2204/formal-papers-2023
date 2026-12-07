# Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy Traffic and Large Deviations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, and Siva Theja Maguluri**, *"Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy Traffic and Large Deviations"*, `arXiv:2306.10187v1` (`math.PR`, 2023).

## Formalization Notes

The notes below record four minor statement discrepancies and three implicit domain/hypothesis clarifications identified while formalizing `arXiv:2306.10187v1` (*"Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy Traffic and Large Deviations"* by Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, and Siva Theja Maguluri). None of these items affect the paper's main qualitative conclusions, exponential decay rates, or heavy-traffic limiting distributions; each discrepancy is accompanied by a compiling counterexample on the paper's intended queueing models and a proof of the amended statement in `namespace Papers.arxiv_2306_10187` under standard Lean axioms.

---

### 1. Lower-Tail Prefactor in Theorem 2 (`JSQ_cont.tex`, Theorem 2)

- **Source location (`arXiv:2306.10187v1`)**: `JSQ_cont.tex`, Theorem 2 (lower-tail inequality, lines 58–61) and its proof (`JSQ_cont.tex`, lines 299–302); also summarized in `Intro.tex` (line 28).
- **Note**: The lower-tail inequality in Theorem 2 states that for any $n \ge 1$ and $\epsilon_n \in (0, 1)$,
  $$\mathbb{P}\Big(\epsilon_n \sum_{i=1}^n q_i > x\Big) \ge \frac{1}{1 - \epsilon_n} e^{-\theta_n x}, \qquad \theta_n = \frac{1}{\epsilon_n} \log \frac{1}{1 - \epsilon_n}.$$
  In line 300 of `JSQ_cont.tex`, the pooled-$M/M/1$ derivation writes $(1 - \epsilon_n)^{\lceil x / \epsilon_n \rceil} \ge (1 - \epsilon_n)^{x / \epsilon_n - 1}$. Because the base satisfies $0 < 1 - \epsilon_n < 1$, the map $t \mapsto (1 - \epsilon_n)^t$ is strictly decreasing rather than increasing, and for strict exceedance $\epsilon_n q_{\mathrm{ssq}} > x$ ($x \ge 0$) on $\mathbb{N}$ the exact survival exponent is $\lfloor x / \epsilon_n \rfloor + 1 \le x / \epsilon_n + 1$, giving $(1 - \epsilon_n)^{\lfloor x / \epsilon_n \rfloor + 1} \ge (1 - \epsilon_n)^{x / \epsilon_n + 1} = (1 - \epsilon_n) e^{-\theta_n x}$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2306_10187.exists_jsq_counterexample_tail_lowerbound` (`Papers/arxiv_2306_10187/JSQTailBounds.lean`): on a stable continuous-time JSQ system ($n = 1$, $\mu = 1$, $\epsilon_1 = 10^{-4}$, $x = 1 > 1 - \epsilon_1$) satisfying both the lower-bound assumptions and all upper-bound assumptions ($\epsilon_1 \in (0, 1/2]$ and $n \epsilon_1 \log(1/\epsilon_1) < \theta_\perp / 4$), both $\mathbb{P}(\epsilon_1 \overline{q} > x)$ and $\mathbb{P}(\epsilon_1 \overline{q} \ge x)$ are strictly less than $(1 - \epsilon_1)^{-1} e^{-\theta_1 x}$.
  - `Papers.arxiv_2306_10187.exists_jsq_multiserver_counterexample_tail_lowerbound` (`Papers/arxiv_2306_10187/JSQTailBounds.lean`): on a two-server JSQ system ($n = 2$, $\mu = 1$, $\epsilon_2 = 10^{-5}$, $x = \epsilon_2 / 2 > 0$), $(1 - \epsilon_2)^{-1} e^{-\theta_2 x} > 1$, exceeding total probability mass $1$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2306_10187.jsq_total_lower_tail_bound`: proves $(1 - \epsilon_n) e^{-\theta_n x} \le (1 - \epsilon_n)^{\lfloor x / \epsilon_n \rfloor + 1} \le \mathbb{P}_{\pi_n}\big(\epsilon_n \sum_{i=1}^n q_i > x\big)$ for all $n \ge 1$, $\epsilon_n \in (0, 1)$, and $x \ge 0$.
  - `Papers.arxiv_2306_10187.jsq_total_large_deviation`: confirms that the logarithmic large-deviation limit in Theorem 2, $\lim_{x \to \infty} -\frac{1}{x} \log \mathbb{P}\big(\epsilon_n \sum_{i=1}^n q_i > x\big) = \theta_n \in (1, (1 - \epsilon_n)^{-1})$, holds unchanged.

---

### 2. Reciprocal Threshold Condition on $x$ in Theorem 5 (`SSQ.tex`, Theorem 5)

- **Source location (`arXiv:2306.10187v1`)**: `SSQ.tex`, Theorem 5 (line 29, preceding the tail-bound display).
- **Note**: Theorem 5 states the exponential tail bound $\mathbb{P}(\epsilon q > x) \le e \theta_\epsilon x e^{-\theta_\epsilon(1 - \kappa_1 \epsilon) x}$ for all $x > \frac{\theta_\epsilon}{1 + \kappa_1 \epsilon}$. In the proof (`SSQ.tex`, lines 179–182), Lemma 7 (which requires $x > 1 / \lambda$ so that the optimal Chernoff parameter $\theta^* = \lambda(1 - (\lambda x)^{-1})$ is positive) is applied to $\mathbb{E}[e^{\theta (\epsilon q)}] \le (1 - \theta / \tilde{\theta}_\epsilon)^{-1}$ with $\lambda = \tilde{\theta}_\epsilon := \frac{\theta_\epsilon}{1 + \kappa_1 \epsilon}$. The corresponding positivity condition on $x$ is therefore the reciprocal threshold
  $$x > \frac{1}{\tilde{\theta}_\epsilon} = \frac{1 + \kappa_1 \epsilon}{\theta_\epsilon}$$
  rather than $x > \frac{\theta_\epsilon}{1 + \kappa_1 \epsilon}$. Whenever $\theta_\epsilon < 1$, $\frac{\theta_\epsilon}{1 + \kappa_1 \epsilon} < \frac{1 + \kappa_1 \epsilon}{\theta_\epsilon}$, and for $x$ just above $\frac{\theta_\epsilon}{1 + \kappa_1 \epsilon}$ the linear prefactor $e \theta_\epsilon x$ can be arbitrarily small while $\mathbb{P}(\epsilon q > x)$ remains close to $1$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2306_10187.exists_ssq_counterexample_uninverted_threshold` (`Papers/arxiv_2306_10187/SSQTailBounds.lean`): exhibits a positive-recurrent discrete-time SSQ with bounded independent Bernoulli arrivals and services ($A = 100$, $p_s = 1/2$, $\epsilon = 1/100$, $\mu_\epsilon = 50$, $\lambda_\epsilon = \mu_\epsilon(1 - \epsilon)$, $q(0) = 0$, $1 - \kappa_1 \epsilon > 0$) and threshold $x = 1 > \frac{\theta_\epsilon}{1 + \kappa_1 \epsilon} \approx 0.02$, for which $\mathbb{P}_{\pi_\epsilon}(\epsilon q > 1) = \frac{9801}{10201} > 0.96$ while $e \theta_\epsilon x e^{-\theta_\epsilon(1 - \kappa_1 \epsilon) x} < 0.061$.
- **Amended statement in Lean**:
  - `Papers.arxiv_2306_10187.ssq_tail_bound` (`Papers/arxiv_2306_10187/SSQTailBounds.lean`): proves both the sharper Chernoff bound $\frac{e \theta_\epsilon x}{1 + \kappa_1 \epsilon} \exp\big(-\frac{\theta_\epsilon x}{1 + \kappa_1 \epsilon}\big)$ and the theorem's stated bound $e \theta_\epsilon x e^{-\theta_\epsilon(1 - \kappa_1 \epsilon) x}$ for all $x > \frac{1 + \kappa_1 \epsilon}{\theta_\epsilon}$. The asymptotic large-deviation bound in Theorem 5 as $x \to \infty$ is unaffected (`ssq_large_deviation_ereal`, `ssq_large_deviation_limsup_le`, `ssq_large_deviation_of_tendsto`).

---

### 3. Conditional Waiting-Customer Lower-Tail Prefactor in Corollary 9 (`MMn.tex`, Corollary 9)

- **Source location (`arXiv:2306.10187v1`)**: `MMn.tex`, Corollary 9 (lines 125–127).
- **Note**: Corollary 9 states that for $x > \epsilon_n$,
  $$\frac{1}{(1 - \epsilon_n)^2} e^{-\theta_n x} \le \mathbb{P}(\epsilon_n w_n \ge x \mid w_n > 0) \le \frac{1}{1 - \epsilon_n} e^{-\theta_n x}.$$
  For every $\epsilon_n \in (0, 1)$, $(1 - \epsilon_n)^{-2} > (1 - \epsilon_n)^{-1}$, so the stated lower bound strictly exceeds the upper bound. Because $[w_n \mid w_n > 0]$ is geometric on $\{1, 2, \dots\}$ with survival probability $\mathbb{P}(w_n \ge m \mid w_n > 0) = (1 - \epsilon_n)^{m - 1}$ (`mmn_cond_waiting_ge_nat`), for $x > 0$ setting $m = \lceil x / \epsilon_n \rceil \ge 1$ satisfies $\frac{x}{\epsilon_n} - 1 \le m - 1 < \frac{x}{\epsilon_n}$, which yields the sharp lower prefactor $1$:
  $$e^{-\theta_n x} \le \mathbb{P}(\epsilon_n w_n \ge x \mid w_n > 0) \le \frac{1}{1 - \epsilon_n} e^{-\theta_n x}.$$
- **Counterexamples in Lean**:
  - `Papers.arxiv_2306_10187.mmn_waiting_cond_tail_lt_paper_lowerbound` and `Papers.arxiv_2306_10187.exists_mmn_counterexample_waiting_lowerbound` (`Papers/arxiv_2306_10187/MMnSteadyState.lean`, instantiated at $n = 2$, $\mu = 1$, $\epsilon_2 = 1/5$, $\lambda_2 = 8/5$, $x = 3/10 > \epsilon_2$).
- **Amended statement in Lean**:
  - `Papers.arxiv_2306_10187.mmn_waiting_cond_tail_bounds` (`Papers/arxiv_2306_10187/MMnSteadyState.lean`).

---

### 4. Omitted $-\log$ in Waiting-Customer Large-Deviation Display (`MMn.tex`, Corollary 9)

- **Source location (`arXiv:2306.10187v1`)**: `MMn.tex`, Corollary 9 (waiting-customer large-deviation display, lines 129–131).
- **Note**: The large-deviation display in Corollary 9 is typeset as
  $$\lim_{x \to \infty} \frac{1}{x} \mathbb{P}(\epsilon_n w_n \ge x) = \lim_{x \to \infty} \frac{1}{x} \mathbb{P}(\epsilon_n w_n \ge x \mid w_n > 0) = \theta_n,$$
  omitting $-\log$ before $\mathbb{P}(\cdot)$ (compare the large-deviation display in Theorem 2 of `JSQ_cont.tex`, line 65). Without $-\log$, boundedness of probabilities in $[0, 1]$ forces $\frac{1}{x} \mathbb{P}(\cdot) \to 0 \ne \theta_n > 0$ as $x \to \infty$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2306_10187.mmn_waiting_unlogged_ld_tendsto_zero` and `Papers.arxiv_2306_10187.exists_mmn_counterexample_waiting_unlogged_ld` (`Papers/arxiv_2306_10187/MMnSteadyState.lean`, instantiated at $n = 2$, $\mu = 1$, $\epsilon_2 = 1/5$, $\lambda_2 = 8/5$).
- **Amended statements in Lean**:
  - `Papers.arxiv_2306_10187.mmn_waiting_large_deviation_uncond` and `Papers.arxiv_2306_10187.mmn_waiting_large_deviation_cond` (`Papers/arxiv_2306_10187/MMnSteadyState.lean`), proving $\lim_{x \to \infty} -\frac{1}{x} \log \mathbb{P}(\epsilon_n w_n \ge x) = \lim_{x \to \infty} -\frac{1}{x} \log \mathbb{P}(\epsilon_n w_n \ge x \mid w_n > 0) = \theta_n$.

---

### 5. Domain and Hypothesis Clarifications (Lemmas 4 and 6, Theorem 8)

- **Lemma 6 (`Papers.arxiv_2306_10187.ssq_mgf_steady_state`, `SSQSteadyState.lean`)**: At $\theta = 0$, the closed-form steady-state MGF ratio in Lemma 6 evaluates to $0/0$ because $1 - \mathbb{E}[e^{\epsilon\theta(a-s)}] = 0$ and $1 - \mathbb{E}_{\pi_\epsilon}[e^{-\theta\epsilon u}] = 0$. In Lean, `ssq_mgf_steady_state_mul` proves the cleared-denominator identity on $\Theta_\epsilon \cup (-\infty, 0]$, while `ssq_mgf_steady_state` proves the ratio identity on $\Theta_\epsilon \cup (-\infty, 0)$, excluding the $0/0$ point $\theta = 0$ (where $\mathbb{E}_{\pi_\epsilon}[e^{0 \cdot \epsilon q}] = 1$).
- **Lemma 4 (`Papers.arxiv_2306_10187.jsq_mgf_steady_state`, `JSQLimitingDist.lean`)**: When $\theta > 0$, the steady-state MGF identity in Lemma 4 invokes Proposition 3's State-Space Collapse bound, which requires $\epsilon \le 1/2$. The Lean theorem makes this implicit assumption explicit via `0 < θ → ε ≤ 1 / 2` (while `jsq_mgf_steady_state_of_neg` covers $\theta \le 0$ for all $\epsilon \in (0, 1)$, and the stray $\alpha > 1$ text in the paper's Lemma 4 statement is omitted).
- **Theorem 8 (`Papers.arxiv_2306_10187.mmn_idleservers_superHW`, `mmn_idleservers_HW`, `mmn_idleservers_subHW`, `MMnRegimes.lean`)**: The sub-Gaussian tail bounds on $\eta_n \tilde{r}_n$ across the Super-HW, HW, and Sub-HW regimes require the tail threshold to satisfy $0 \le x$ (in addition to the stability condition $\epsilon_n < 1$). These implicit assumptions are stated explicitly in the Lean theorems.

## Source & Attribution

- **Title**: *Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy Traffic and Large Deviations*
- **Author(s)**: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri
- **Copyright**: Copyright © 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.10187 (`arXiv:2306.10187v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every mathematical model, lemma, proposition, claim, theorem, remark, and corollary in `arXiv:2306.10187v1` across the three queueing systems studied in the paper — the continuous-time $n$-server Join-the-Shortest-Queue (JSQ) load-balancing system, the discrete-time single-server queue (SSQ) under general bounded arrival and service distributions, and the continuous-time $M/M/n$ (Erlang-C) queue — together with the shared Markov-chain Lyapunov and Chernoff lemmas in the appendices, is formalized in `namespace Papers.arxiv_2306_10187` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or open-conjecture assumptions.

Continuous-time Markov chains (JSQ on `Fin n → ℕ` and $M/M/n$ on `ℕ`) are represented via both their infinitesimal drift generators (`jsqDriftOp`, `mmnGen`, `mmnDriftOp`) and their uniformized discrete-time `ProbabilityTheory.Kernel` counterparts (`jsqKernel`, `mmnKernel`), whose irreducibility, positive recurrence, and unique stationary probability distributions (`jsqStationaryMeasure`, `mmnStationaryMeasure`) are proved unconditionally. Discrete-time single-server queues are represented both pathwise via the Lindley recursion (`ssqQueue`, `ssqNext`, `ssqUnused`) and measure-theoretically via the canonical Markov kernel `ssqLindleyKernel : Kernel ℝ ℝ`; Appendix A's general steady-state Lyapunov lemma (Lemma 11 in `EssentialLemmas.lean`) is formulated on countable-state irreducible discrete-time Markov chains (`Kernel.IsPositiveRecurrent`), while SSQ's Pollaczek–Khinchine steady-state MGF identity (Lemma 6 in `SSQSteadyState.lean`) is proved directly on general (not necessarily countable) bounded arrival and service laws on `ℝ`.

Four minor pre-limit prefactor, reciprocal-threshold, and missing-logarithm typographical discrepancies in `arXiv:2306.10187v1`, along with three implicit domain/hypothesis clarifications, are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2306.10187v1`) | Lean 4 Module | Principal Results Formalized |
|:--- |:--- |:--- |
| Appendix A (`essential_appendix.tex`) & Section 3 (`SSQ.tex`, Lemma 7, Lemma 11) | `Papers/arxiv_2306_10187/EssentialLemmas.lean` | Chernoff tail optimization `measureReal_gt_le_exp_one_mul_of_mgf_le` (Lemma 7), pre-limit heavy-traffic decay rate `heavyTrafficRate`, large-deviation sandwich limits `tendsto_neg_inv_mul_log_of_exp_sandwich`, and countable-state discrete-time Markov-chain steady-state Lyapunov expectation identity `integrable_and_integral_eq_of_steadyState_lyapunov` & `integrable_and_integral_eq_of_steadyState_lyapunov_finPi` (Lemma 11). |
| Section 2.1 (`JSQ_cont.tex`) | `Papers/arxiv_2306_10187/JSQModel.lean` | JSQ observables (`jsqTotal`, `jsqAvg`, `jsqPerp`, `jsqMin`, `jsqArgmin`), generator `jsqDriftOp`, uniformized kernel `jsqKernel`, irreducibility `isIrreducible_jsqKernel`, quadratic Foster positive recurrence `jsqKernel_isPositiveRecurrent`, unique stationary distribution `jsqStationaryMeasure`, and server-permutation invariance `jsqStationaryMeasure_map_perm`. |
| Section 2.3 & Appendix B (`JSQ_cont.tex`, Proposition 3; `JSQ_cont_appendix.tex`) | `Papers/arxiv_2306_10187/JSQStateSpaceCollapse.lean` | Three-case zero-sum exponential inequality `jsq_zero_sum_exp_bound`, $\ell_\infty$-approximating hyperbolic-cosine Lyapunov drift `jsqDriftOp_jsqWPerp_le`, and Proposition 3 (`jsq_ssc_sum_exp_perp_le`, `jsq_ssc_abs_perp_mgf_le`, `jsq_state_space_collapse`) with $\kappa_\perp = 128$ and $\theta_\perp = 1/96$. |
| Sections 2.2, 2.4 & Appendix B (`JSQ_cont.tex`, Theorem 1, Lemma 4, Claim 1) | `Papers/arxiv_2306_10187/JSQLimitingDist.lean` | Steady-state total-queue MGF identity `jsq_mgf_steady_state` (Lemma 4), exact server idle probability `jsq_prob_idle_coord_eq` and Hölder–SSC error bound `jsq_sum_idle_abs_exp_sub_one_le` (Claim 1), and super-slowdown ($\alpha > 1$) MGF limit `jsq_total_mgf_tendsto`, `Exp(1)` weak convergence `jsq_total_tendstoInDistribution`, $L^1$ sup-norm SSC `jsq_sup_perp_l1_tendsto_zero`, and joint vector weak convergence `jsq_vec_fin_tendstoInDistribution` & `jsq_vec_seq_tendstoInDistribution` (Theorem 1). |
| Sections 2.2, 2.4 (`JSQ_cont.tex`, Theorem 2) | `Papers/arxiv_2306_10187/JSQTailBounds.lean` | Pre-limit exponential upper tail bound `jsq_total_upper_tail_bound`, pooled-$M/M/1$ stochastic-dominance lower tail bound `jsq_total_lower_tail_bound`, exact logarithmic large-deviation decay rate `jsq_total_large_deviation` (Theorem 2), and multi-server super-slowdown witness `exists_jsq_super_slowdown_witness`. |
| Sections 3.1, 3.3 & Appendix C (`SSQ.tex`, Lemma 6, Claim 2; `SSQ_appendix.tex`) | `Papers/arxiv_2306_10187/SSQSteadyState.lean` | Lindley recursion `ssqNext`, `ssqUnused`, `ssqQueue`, Markov kernel `ssqLindleyKernel : Kernel ℝ ℝ`, finite-time geometric MGF recursion `ssq_mgf_recursive_queue` & `ssq_mgf_recursive_kernel`, Pollaczek–Khinchine steady-state MGF `ssq_mgf_steady_state` (Lemma 6), and unused-service linear MGF bound `ssq_unused_mgf_term_le` (Claim 2). |
| Sections 3.2, 3.3 & Appendix C (`SSQ.tex`, Theorem 5, Claim 3; `SSQ_appendix.tex`) | `Papers/arxiv_2306_10187/SSQTailBounds.lean` | Popoviciu variance bound `variance_add_le_sq_div_two`, quartic Taylor bound, increment MGF drift lower bound `ssq_arrival_sub_service_mgf_bound` (Claim 3), pre-limit exponential tail bound `ssq_tail_bound` and large-deviation bounds `ssq_large_deviation_ereal`, `ssq_large_deviation_limsup_le`, `ssq_large_deviation_of_tendsto` (Theorem 5), and intended-domain witness `exists_ssq_tail_bound_witness`. |
| Section 4 & Appendix D (`MMn.tex`, Corollary 9, Lemma 10; `MMn_appendix.tex`) | `Papers/arxiv_2306_10187/MMnSteadyState.lean` | $M/M/n$ generator and uniformized kernel `mmnKernel`, Erlang-C stationary law `mmnStationaryMeasure`, conditional MGFs `mmn_cond_mgf_idle` & `mmn_cond_mgf_waiting` and regime probabilities (Lemma 10), pre-limit idle-server cutoff `mmn_prob_scaled_centeredIdle_gt_eq_zero` (Remark 2), and waiting-customer heavy-traffic convergence, geometric tail bounds, and large-deviation rates (Corollary 9). |
| Section 4 & Appendix D (`MMn.tex`, Theorem 8, Remark 3; `MMn_appendix.tex`) | `Papers/arxiv_2306_10187/MMnRegimes.lean` | Non-asymptotic two-sided sub-Gaussian tail bounds and idle-server probabilities across Super-Halfin–Whitt (`mmn_idleservers_superHW`), Halfin–Whitt (`mmn_idleservers_HW`), Sub-Halfin–Whitt (`mmn_idleservers_subHW`, `mmn_waiting_prob_le_subHW`), and conventional fixed-$n$ heavy-traffic (`mmn_idle_prob_isBigO_conventionalHT`, `mmn_waiting_cond_mgf_tendsto_conventionalHT`, `mmn_waiting_cond_tendstoInDistribution_conventionalHT`) regimes (Theorem 8, Remark 3, and Remark 4), plus joint regime witness `exists_mmn_regimes_witness`. |
