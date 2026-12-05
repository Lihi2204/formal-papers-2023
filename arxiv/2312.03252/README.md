# Privacy-Preserving Task-Oriented Semantic Communications Against Model Inversion Attacks

Lean 4 formalization of the mathematical model, variational information bottleneck bounds,
multiple-gradient descent algorithm (MGDA) optimality results, and stochastic Adam convergence
analysis from `arXiv:2312.03252v1`.

## Formalization Notes

The following discrepancies were identified when formalizing the compiled LaTeX source (`Main.tex`) of Wang, Guo, Deng, Zhang, and Fang, *Privacy-Preserving Task-Oriented Semantic Communications Against Model Inversion Attacks* (`arXiv:2312.03252v1`).

### 1. Proposition 1 states equality `=` instead of upper bound `≤`

- **Source location**: `Main.tex`, line 738 (Section III.D, Proposition 1, Eq. (26), `\label{slmb}`):
  $$\min_{1 \le t \le T} \mathbb{E}\!\left[\|\nabla F(\mathbf{w}^{(t)})\|^2\right] = \frac{1}{\sqrt{T}}(G_1 + G_2 \log T).$$
- **Note**: In Appendix C (`Main.tex`, line 1444, Eq. (44), `\label{eq45}`), the proof concludes with the inequality $\min_{1 \le t \le T} \mathbb{E}[\|\nabla F(\mathbf{w}^{(t)})\|^2] \le \frac{1}{\sqrt{T}}(G_1 + G_2 \log T)$ rather than equality. Whenever the iterates start at a stationary point where $\nabla F(\mathbf{w}^{(t)}) = 0$ for all $t \ge 1$ (or whenever $G_1 + G_2 \log T > 0$ at $T = 1$ with $\nabla F(\mathbf{w}^{(1)}) = 0$), the left-hand side is $0$ while the right-hand side is strictly positive.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2312_03252.erratum_prop1_equality_counterexample` in [AdamConvergence.lean](Papers/arxiv_2312_03252/AdamConvergence.lean) constructs a constant objective $F \equiv 0$ on $\mathbb{R}^1$ ($\nabla F \equiv 0$) with a deterministic trajectory satisfying Assumptions 1–4 where $\min_{1 \le t \le T} \mathbb{E}[\|\nabla F(\mathbf{w}^{(t)})\|^2] = 0 < \frac{1}{\sqrt{T}}(G_1 + G_2 \log T)$ for every $T \ge 1$ and every choice of $G_1, G_2 \ge 0$ with $G_1 > 0$.
  - Amended statement: `Papers.arxiv_2312_03252.AmsgradAdamTrajectory.proposition1_convergence` in [AdamConvergence.lean](Papers/arxiv_2312_03252/AdamConvergence.lean) proves the upper bound $\min_{1 \le t \le T} \mathbb{E}[\|\nabla F(\mathbf{w}^{(t)})\|^2] \le \frac{1}{\sqrt{T}}(G_1 + G_2 \log T)$.

### 2. Assumption 4 states a Euclidean norm lower bound $\|\mathbf{g}_1\|_2 \ge c$ instead of a coordinatewise lower bound

- **Source location**: `Main.tex`, line 721 (Section III.D, Assumption 4, Eq. (25), `\label{1B}`) and line 1363 (Appendix C, proof of Proposition 1).
- **Note**: Assumption 4 (Eq. (25)) requires only $\|\mathbf{g}_1\|_2 \ge c > 0$ on the initial stochastic gradient vector, whereas Appendix C (`Main.tex`, line 1363) deduces $\min_{i \in [d]} \sqrt{\hat{v}_i^{(1)}} \ge c$ and divides by $\sqrt{\hat{v}_i^{(t)}}$ coordinatewise in Eqs. (38)–(40). In dimension $d \ge 2$, a vector $\mathbf{g}_1$ with $\|\mathbf{g}_1\|_2 \ge c$ can have a zero coordinate $g_{1,i} = 0$, leaving $\hat{v}_i^{(1)} = 0$ (when $\hat{v}_i^{(0)} = 0$) and causing division by zero in the Adam update step and Term A/B/C bounds.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2312_03252.erratum_assumption4_norm_vs_coord_counterexample` in [AdamConvergence.lean](Papers/arxiv_2312_03252/AdamConvergence.lean) exhibits $\mathbf{g}_1 = (1, 0) \in \mathbb{R}^2$ with $\hat{\mathbf{v}}^{(0)} = (0, 0)$ and $\beta_2 = 0$, where $\|\mathbf{g}_1\|_2 = 1 \ge \frac{1}{2}$ holds while $\sqrt{\hat{v}_2^{(1)}} = 0 < \frac{1}{2}$.
  - Amended statement: `Papers.arxiv_2312_03252.HasCoordLowerBound` in [AdamMoments.lean](Papers/arxiv_2312_03252/AdamMoments.lean) requires the uniform coordinatewise lower bound $0 < c \le \sqrt{\hat{v}_i^{(0)}} \le G$ for all $i \in \{1, \dots, d\}$, which propagates to $c \le \sqrt{\hat{v}_i^{(t)}} \le G$ for all $t \ge 0$ by monotonicity of $\hat{v}_i^{(t)}$.

### 3. Additional regularity hypotheses in Assumption 1 and Proposition 1

- **Source location**: `Main.tex`, Section III.D, Assumption 1 (Eq. (23), `\label{LS}`) and Proposition 1 (Eq. (26), `\label{slmb}`).
- **Note**: `Main.tex` Assumption 1 states only the $L$-smoothness descent inequality for $F$ without explicitly requiring $F$ to be bounded below. Lower boundedness (`fInf ≤ F w` in `Papers.arxiv_2312_03252.HasLipschitzGrad`) is mathematically necessary to rule out unbounded-below objectives such as $F(\mathbf{w}) = -w_1$, which satisfies Eq. (23) for every $L > 0$ while $\|\nabla F(\mathbf{w})\|^2 = 1$ fails to converge to $0$. In addition, `expected_descent_bound` and `proposition1_convergence` explicitly assume Lipschitz continuity of the gradient (`hLipGrad : ∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖`) to control the virtual-iterate gradient drift, and integrability of the initial suboptimality gap (`hint_F1 : Integrable (fun ω ↦ F (traj.w ω 1) - fInf) μ`) so that $\mathbb{E}[F(\mathbf{w}^{(1)}) - F_{\inf}]$ is finite.

### 4. Finite-alphabet and positivity conditions for the Appendix A VIB upper bound

- **Source location**: `Main.tex`, Appendix A (Eqs. (28)–(34), `\label{IZS}`–`\label{ibvub}`).
- **Note**: Appendix A derives $\mathcal{L}_{\mathrm{IB}} \le \overline{\mathcal{L}}_{\mathrm{VIB}}$ (Eq. (34)) in integral notation and drops the label entropy $H(Y)$ in Eq. (32) (`\label{izylb}`) as a nonnegative constant. In continuous spaces, differential entropy $h(Y)$ can be negative, so dropping $H(Y)$ does not in general yield a valid lower bound on $I(\hat{Z}; Y)$. Accordingly, `VariationalIB.lean` proves the $I(\hat{Z}; S)$ variational upper bound `measureMutualInfo_le_variationalKL` in full measure-theoretic generality, while `DiscreteVIBModel.ibLoss_le_vibLoss` formalizes the full inequality $\mathcal{L}_{\mathrm{IB}} \le \overline{\mathcal{L}}_{\mathrm{VIB}}$ on finite discrete alphabets (where Shannon entropy $H(Y) \ge 0$ holds) with `0 ≤ β` and strictly positive variational densities (`qZ > 0` and `qYGivenZ > 0`).

### 5. Literal transcription of SSIM in Eq. (10)

- **Source location**: `Main.tex`, Section II.C (Eq. (10), `\label{ssim}`).
- **Note**: `Papers.arxiv_2312_03252.ssim` in [SystemModel.lean](Papers/arxiv_2312_03252/SystemModel.lean) reproduces the literal `+` between the luminance, contrast, and structure terms as written in `Main.tex` Eq. (10) (where standard SSIM uses multiplication).

## Source & Attribution

- **Title**: *Privacy-Preserving Task-Oriented Semantic Communications Against Model Inversion Attacks*
- **Author(s)**: Yanhu Wang, Shuaishuai Guo, Yiqin Deng, Haixia Zhang, Yuguang Fang
- **Copyright**: Copyright © 2023 Yanhu Wang, Shuaishuai Guo, Yiqin Deng, Haixia Zhang, Yuguang Fang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03252 (`arXiv:2312.03252v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical definitions, variational derivations, multi-objective KKT / MGDA optimality results, and non-convex stochastic Adam convergence bounds in Sections II–III and Appendices A–C of `arXiv:2312.03252v1`. Numerical simulation benchmarks in Section IV are outside the formal mathematical scope.
- **Resolved source discrepancies**: Source discrepancies and implicit formalization hypotheses in `arXiv:2312.03252v1` (Section III.D Proposition 1 Eq. (26) stating `=` instead of `≤`, Assumption 4 Eq. (25) stating the Euclidean norm bound $\|\mathbf{g}_1\|_2 \ge c$ rather than the coordinatewise second-moment lower bound used in Appendix C, lower boundedness/integrability/gradient-Lipschitz regularity in Assumption 1 / Proposition 1, and finite-alphabet/positivity conditions for Appendix A) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Appendix | Equations | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Sec. II & Sec. III.A/C (System Model, IBAL & IBALD) | Eqs. (1)–(11), (19)–(20) | [SystemModel.lean](Papers/arxiv_2312_03252/SystemModel.lean) | `SemanticCommSystem`, `SatisfiesAvgPowerConstraint`, `mseLoss`, `classificationAccuracy`, `psnr`, `ssim`, `ibLoss`, `ibalObjective`, `channelNoiseWeight`, `ibaldObjective` |
| Sec. III.B & App. A (Variational Information Bottleneck) | Eqs. (15)–(17), (28)–(34) | [VariationalIB.lean](Papers/arxiv_2312_03252/VariationalIB.lean) | `measureMutualInfo_le_variationalKL`, `measureVariationalKL_eq_mutualInfo_add_klDiv`, `DiscreteVIBModel.vibLoss_eq_sub_add`, `DiscreteVIBModel.ibLoss_le_vibLoss`, `empiricalVIBLoss` |
| Sec. III.C & App. B (Dynamic MGDA & Frank–Wolfe) | Eqs. (21)–(22), (35) | [DynamicMGDA.lean](Papers/arxiv_2312_03252/DynamicMGDA.lean) | `IsIBALDKktStationary`, `isParetoCritical_of_isIBALDKktStationary`, `mgdaWeight`, `mgdaWeight_isMinOn`, `mgda_kkt_or_common_descent`, `frankWolfeTwoVertexStep_mem_Icc_and_optimal` |
| Sec. III.D & App. C (Assumptions 1–4 & Term A/B/C Bounds) | Eqs. (23)–(25), (36), (38)–(40), (42) | [AdamMoments.lean](Papers/arxiv_2312_03252/AdamMoments.lean) | `HasLipschitzGrad`, `HasBoundedGradients`, `IsUnbiasedIndependentNoise`, `HasCoordLowerBound`, `AmsgradAdamTrajectory`, `termA_bound`, `termB_bound`, `termC_bound`, `pointwise_lhs_lower_bound` |
| Sec. III.D & App. C (Descent Bound, Proposition 1 & Formalization notes) | Eqs. (26), (37), (41)–(44) | [AdamConvergence.lean](Papers/arxiv_2312_03252/AdamConvergence.lean) | `AmsgradAdamTrajectory.expected_descent_bound`, `AmsgradAdamTrajectory.proposition1_convergence`, `erratum_prop1_equality_counterexample`, `erratum_assumption4_norm_vs_coord_counterexample` |
