# Cell-Free Massive MIMO for ISAC: Access Point Operation Mode Selection and Power Control

This directory contains a Lean 4 formalization of the preprint *Cell-Free Massive MIMO for ISAC:
Access Point Operation Mode Selection and Power Control* (`arXiv:2310.09032v1`) in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor algebraic discrepancies in the slack-variable optimization
reformulations of Section III-B in *Cell-Free Massive MIMO for ISAC: Access Point Operation Mode
Selection and Power Control* by Mohamed Elfiatoure, Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou (`arXiv:2310.09032v1`, `GLOBCOM_Arxiv.tex`), together with their formal
counterexamples and repaired equivalence theorems in `Papers/arxiv_2310_09032/Optimization.lean`.

---

### 1. Problem (P2-2) Slack Constraint Weighting by $\gamma_{mk'}$ (Section III-B, Equation (17d))

- **Source location**: `arXiv:2310.09032v1`, `GLOBCOM_Arxiv.tex`, Section III-B,
  lines 578–602 (Problem **(P2-2)**, Equations (17a)–(17f), specifically Equation (17d)) and
  Algorithm 2, line 637 (Equation (21)).
- **Discrepancy description**:
  In Problem **(P2-1)** (Equations (16a)–(16b)), the communication power coefficients $\eta_{mk}$
  enter the SINR interference denominator (Equation (13)), the MASR denominator (Equations (11) and
  (14b)), and the per-AP transmit power constraint (Equation (14c)) through the MMSE-weighted sum
  $$\sum_{k' \in \mathcal{K}_d} a_m \eta_{mk'} \gamma_{mk'}.$$
  In Problem **(P2-2)** (Equations (17a)–(17f)), the slack variable $\upsilon_m^2$ replaces
  $\sum_{k' \in \mathcal{K}_d} a_m \eta_{mk'} \gamma_{mk'}$ in Equations (17b), (17c), and (17e).
  However, Equation (17d) and the inline definition on line 602 write the unweighted sum
  $$\sum_{k' \in \mathcal{K}_d} a_m \theta_{mk'}^2 \le \upsilon_m^2, \qquad \upsilon_m^2 \triangleq \sum_{k \in \mathcal{K}_d} a_m \eta_{mk},$$
  omitting the MMSE variance factor $\gamma_{mk'}$. Because
  $\gamma_{mk'} = \frac{\tau_t \rho_t \beta_{mk'}^2}{\tau_t \rho_t \beta_{mk'} + 1}$ generally
  differs from $1$, the unweighted constraint (17d) is not equivalent to Problem **(P2-1)** unless
  $\theta_{mk'}^2$ is weighted by $\gamma_{mk'}$:
  $$\sum_{k' \in \mathcal{K}_d} a_m \theta_{mk'}^2 \gamma_{mk'} \le \upsilon_m^2.$$
- **Formal counterexample to the printed statement**:
  `Papers.arxiv_2310_09032.p22Verbatim_not_equiv_p21_counterexample` in
  `Papers/arxiv_2310_09032/Optimization.lean` constructs a concrete two-AP single-user system
  ($M = 2$, $K_d = 1$, $N = 3$, $\tau = 200$, $\tau_t = 1$, $\rho = 1$, $\rho_t = 1$,
  $\beta_{mk} = 1$, $\gamma_{mk} = \mathrm{mmseVar}(1, 1, 1) = 1/2$, $a_0 = 1$, $a_1 = 0$,
  $\eta_{\mathrm{Sen},1} = 1$, $\kappa = 3$) satisfying all standing assumptions of the paper. The
  allocation $\eta_{0,0} = 2/3$ is feasible for Problem **(P2-1)** (`IsFeasibleP21`), since
  $a_0 \eta_{0,0} \gamma_{0,0} = 1/3 \le 1/N$ and $\mathrm{MASR} = 1 / (1/3) = 3 \ge \kappa$,
  whereas no $\upsilon$ satisfies the verbatim printed constraints (`IsFeasibleP22Verbatim`) for
  $\theta_{0,0} = \sqrt{2/3}$ because unweighted Equation (17d) forces
  $\upsilon_0^2 \ge \theta_{0,0}^2 = 2/3 > 1/3 = 1/N$, contradicting Equation (17e)
  ($a_0 \upsilon_0^2 \le 1/N$).
- **Formalized statement**:
  `Papers.arxiv_2310_09032.IsFeasibleP22` weights the slack constraint by $\gamma_{mk'}$, and
  `Papers.arxiv_2310_09032.isFeasibleP21_iff_exists_isFeasibleP22` proves the exact equivalence
  between Problem **(P2-1)** and Problem **(P2-2)**.

---

### 2. Problem (P2-5) Reciprocal SINR Constraint Scaling by $N^2$ (Section III-B, Equation (23b))

- **Source location**: `arXiv:2310.09032v1`, `GLOBCOM_Arxiv.tex`, Section III-B,
  lines 669–684 (Problem **(P2-5)**, Equations (23a)–(23d), specifically Equation (23b) and the
  inline definition of $\phi_k$ on line 684).
- **Discrepancy description**:
  In Problem **(P2-5)**, Equation (23b) reformulates the SINR lower bound
  $\mathrm{SINR}_k(\boldsymbol{\eta}^{\mathrm{Sen}}) \ge \varrho$ as the linear reciprocal
  inequality
  $$\frac{\sum_{m \in \mathcal{M}} (1 - a_m) \eta_m \beta_{mk} + \phi_k}{\left(N \sum_{m \in \mathcal{M}} a_m \theta_{mk} \gamma_{mk}\right)^2} \le \frac{1}{\varrho},$$
  where line 684 defines
  $$\phi_k \triangleq \frac{1}{N} \sum_{m \in \mathcal{M}} a_m \beta_{mk} \upsilon_m^2 + \frac{1}{\rho N^2}.$$
  In this definition, $\phi_k$ has already been divided by $N^2$, while the denominator
  $\left(N \sum_{m \in \mathcal{M}} a_m \theta_{mk} \gamma_{mk}\right)^2$ retains the factor $N^2$.
  Consequently, when $N > 1$, Equation (23b) divides $\phi_k$ by $N^2$ a second time. To match
  $1 / \mathrm{SINR}_k$ from Equation (13), either $\phi_k$ in the numerator of Equation (23b) is
  multiplied by $N^2$ (yielding $N \sum_{m \in \mathcal{M}} a_m \beta_{mk} \upsilon_m^2 + 1/\rho$),
  or the factor $\frac{1}{N^2}$ is moved onto $\sum_{m \in \mathcal{M}} (1 - a_m) \eta_m \beta_{mk}$
  with denominator $\left(\sum_{m \in \mathcal{M}} a_m \theta_{mk} \gamma_{mk}\right)^2$.
- **Formal counterexample to the printed statement**:
  `Papers.arxiv_2310_09032.p25Verbatim_not_equiv_p24_counterexample` in
  `Papers/arxiv_2310_09032/Optimization.lean` demonstrates on a concrete multi-antenna system with
  $N = 3 > 1$ ($M = 2$, $K_d = 1$, $N = 3$, $\tau = 200$, $\tau_t = 1$, $\rho = 1$, $\rho_t = 1$,
  $\beta_{mk} = 1$, $\gamma_{mk} = 1/2$, $a_0 = 1$, $a_1 = 0$, $\eta_{0,0} = 2/3$,
  $\eta_{\mathrm{Sen},1} = 1$, $\kappa = 3$) that $\varrho = 1$ satisfies the verbatim printed
  inequality (`IsFeasibleP25Verbatim`) whereas the true downlink SINR is $1/2 < 1$, so $\varrho = 1$
  is not feasible for Problem **(P2-4)** (`IsFeasibleP24`).
- **Formalized statement**:
  `Papers.arxiv_2310_09032.IsFeasibleP25` restores consistent $N^2$ scaling,
  `Papers.arxiv_2310_09032.isFeasibleP24_iff_isFeasibleP25` proves the exact equivalence between
  Problem **(P2-4)** and Problem **(P2-5)** for all $N > 0$, and
  `Papers.arxiv_2310_09032.isFeasibleP25Verbatim_iff_isFeasibleP25_of_N_eq_one` confirms that the
  verbatim formula coincides with the amended formulation when $N = 1$.

## Source & Attribution

- **Title**: *Cell-Free Massive MIMO for ISAC: Access Point Operation Mode Selection and Power Control*
- **Author(s)**: Mohamed Elfiatoure, Mohammadali Mohammadi, Hien Quoc Ngo, Michail Matthaiou
- **Copyright**: Copyright © 2023 Mohamed Elfiatoure, Mohammadali Mohammadi, Hien Quoc Ngo, Michail Matthaiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.09032 (`arXiv:2310.09032v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, proofs, optimization problems, algorithm properties, and analytical
benchmark results of `arXiv:2310.09032v1` are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2310_09032`:

- **Section II (System Model, Sensing Spatial Power Pattern, and MASR)**:
  - Uniform linear array line-of-sight (LOS) response vector $\mathbf{a}_N(\phi_{m,t}^a,
    \phi_{m,t}^e) \in \mathbb{C}^N$, its unit Euclidean norm, and the AP-to-target LOS sensing
    channel $\mathbf{g}_m$.
  - Communication channel $\mathbf{g}_{mk} = \sqrt{\beta_{mk}} \mathbf{h}_{mk}$ and uplink training
    MMSE estimation variance
    $\gamma_{mk} = \frac{\tau_t \rho_t \beta_{mk}^2}{\tau_t \rho_t \beta_{mk} + 1}$.
  - Binary AP operation mode indicator $a_m \in \{0, 1\}$, partition of $\mathcal{M}$ into C-APs
    ($\mathcal{A}_{\mathrm{Com}}$) and S-APs ($\mathcal{A}_{\mathrm{Sen}}$), conjugate sensing
    beamforming $\mathbf{t}_m^{\mathrm{Sen}} = \mathbf{a}_N(\phi_{m,t}^a, \phi_{m,t}^e)$, conjugate
    communication precoding $\mathbf{t}_{mk}^{\mathrm{Com}} = \hat{\mathbf{g}}_{mk}^*$, and
    transmitted signal vectors.
  - **Proposition 1**: Measure-theoretic and closed-form derivation of the average spatial power
    pattern $P^{\mathrm{ave}}(\phi_{m,t}^a, \phi_{m,t}^e) = P^{\mathrm{ave}}_{\mathrm{Com}} +
    P^{\mathrm{ave}}_{\mathrm{Sen}}$ and the Mainlobe-to-Average-Sidelobe Ratio (MASR).
- **Section II-D and Appendix A (Downlink Spectral Efficiency and Use-and-Then-Forget Proof)**:
  - Downlink received signal expansion at user $k$ and its exact Use-and-Then-Forget (UatF)
    decomposition into desired signal ($\mathrm{DS}_k$), beamforming gain uncertainty
    ($\mathrm{BU}_k$), inter-user interference ($\mathrm{IUI}_{kk'}$), and sensing AP interference
    ($\mathrm{IR}_k$).
  - Appendix A moment evaluations for $\mathrm{DS}_k$, $\mathbb{E}\{|\mathrm{BU}_k|^2\}$,
    $\mathbb{E}\{|\mathrm{IUI}_{kk'}|^2\}$, and $\mathbb{E}\{|\mathrm{IR}_k|^2\}$, including the
    fourth-moment complex Gaussian identity $\mathbb{E}\{\|\hat{\mathbf{g}}_{mk}\|^4\} =
    N(N+1)\gamma_{mk}^2$.
  - **Proposition 2**: Derivation of the closed-form effective downlink $\mathrm{SINR}_k$ and
    achievable spectral efficiency $\mathrm{SE}_k = (1 - \tau_t/\tau)\log_2(1 + \mathrm{SINR}_k)$,
    together with unconditional probability-space instances.
- **Section III (Proposed Design Problem and Solution)**:
  - Max-min fairness optimization problem **(P1)**, equivalence between maximizing minimum SE and
    maximizing minimum SINR, and monotonicity of the feasible set with respect to the MASR
    threshold $\kappa$.
  - **Algorithm 1**: Greedy AP operation mode selection, partition invariants, strict decrease of
    $|\mathcal{A}_{\mathrm{Sen}}|$ ensuring finite termination in at most $M$ steps, and guaranteed
    objective improvement under the MASR constraint.
  - C-AP power control sub-problems **(P2)**, **(P2-1)**, slack-variable reformulation **(P2-2)**,
    second-order cone program (SOCP) equivalence **(P2-3)**, and **Algorithm 2** bisection
    convergence and iteration complexity bound $\log_2((t_{\max} - t_{\min})/\epsilon)$.
  - S-AP power control sub-problem **(P2-4)**, linear feasibility reformulation **(P2-5)**,
    convexity of the linear feasible set, and **Algorithm 3** alternating optimization feasibility
    preservation and monotonic objective improvement.
- **Section IV (Numerical Results and Benchmarks)**:
  - Three-slope path-loss model $\mathrm{PL}_{mk}$, continuity at breakpoint distances $d_0$ and
    $d_1$, and monotonicity in distance.
  - Closed-form No Power Control (NPC) benchmark $\eta_{mk} = (N \sum_{k'} \gamma_{mk'})^{-1}$ and
    $\eta_m = 1$, exact reduction of NPC MASR to $\frac{N |\mathcal{A}_{\mathrm{Sen}}|}{|\mathcal{A}_{\mathrm{Com}}|}$,
    the resulting C-AP capacity threshold $(N + \kappa)|\mathcal{A}_{\mathrm{Com}}| \le N M$
    governing Figures 2 and 3, dominance of Optimal Power Control (OPC) over NPC, and concrete
    joint non-vacuity for the paper's $M = 80, N = 3, K_d = 5$ benchmark configuration.

Two minor algebraic scaling discrepancies in the slack-variable reformulations of Section III-B
(Equations (17d) and (23b)) are documented in `## Formalization Notes` with compiling
counterexamples and repaired equivalence theorems.

## Module Structure

| Module | Sections Covered | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_09032/SystemModel.lean` | Section II-A, II-B, II-C, Figure 1 | Array response vector, LOS sensing channel, MMSE estimation variance, AP mode indicators, Proposition 1 spatial power pattern, MASR, and closed-form SINR/SE definitions |
| `Papers/arxiv_2310_09032/DownlinkSE.lean` | Section II-D, Appendix A | Received signal expansion, Use-and-Then-Forget decomposition, Appendix A moment derivations, Proposition 2 proof, and unconditional probability-space instances |
| `Papers/arxiv_2310_09032/Optimization.lean` | Section III, Section IV, Figures 2–3 | Problems (P1), (P2), (P2-1)–(P2-5), Algorithms 1–3, complexity counts, three-slope path loss, NPC/OPC benchmarks, formalization notes counterexamples, and $M = 80, N = 3, K_d = 5$ joint non-vacuity |
| `Papers/arxiv_2310_09032.lean` | Full paper | Top-level umbrella module re-exporting all submodules |
