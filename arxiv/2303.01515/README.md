# Lean 4 Formalization of `arXiv:2303.01515v1`

Lean 4 formalization of the mathematical theory in Wanyu Bian's doctoral dissertation, *Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis* (`arXiv:2303.01515v1`, `math.OC` / `cs.CV`, submitted `2023-03-02`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems, and zero conjecture axioms.

## Scope

- **Source coverage**:
  - **Chapter 3**: Discrete-time optimal control rollout, Method of Lagrangian Multipliers (`ocLagrangian`, `ocAdjoint`), first-order optimality relations (`eq:ut0`–`eq:dL`), full gradient equivalence theorem (`thm`), multi-coil parallel MRI data-fidelity gradient (`eq:m_chp3`, `eq:newbi`, `eq:schemeb`), and a concrete nonlinear two-phase witness (`chapter3_mlm_nonvacuous_witness`).
  - **Chapter 4**: Smoothed ReLU activation and bias-free vanilla CNN regularity (`vanillaCnn_regularity`), exact Clarke generalized gradient of the group $\ell_{2,1}$ regularizer and LOA objective (`lem:r_subdiff`), Lipschitz gradient of the smoothed regularizer (`r_lips`), Algorithm 1 (`alg:lda`), Part 1 and repaired Part 2 of the inner-loop convergence lemma (`lem:inner`), repaired smoothed-objective decay (`lem:phi_decay`), main Clarke stationarity subsequence convergence theorem (`theorem a6`), and a concrete coercive CNN witness (`chapter4_convergence_nonvacuous_witness`). (The LaTeX-commented `\begin{comment}` draft around `thm:eta_shrinking` at `tex/chapter4.tex:1319–1380` is not part of the compiled document.)
  - **Chapter 5**: Joint multimodal MRI reconstruction and synthesis objective, explicit smoothed gradients, repaired local Lipschitz smoothness on closed balls (`r_lips_chp5`), Algorithm 2 (`alg:lda_chp5`), fixed-$\varepsilon$ inner convergence (`lem:inner_chp5`), repaired $+ 3 m \varepsilon$ smoothed decay (`lem:phi_decay_chp5`), Clarke stationarity subsequence convergence (`theorem`), and a concrete coercive multimodal CNN witness (`chapter5_multimodal_nonvacuous_witness`).
- **Errata and repairs**: Several literal intermediate inequalities and one global Lipschitz claim in Chapters 4 and 5 are false under all standing hypotheses; concrete counterexamples are proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean), and sharp repaired formulations (restoring $\kappa m \varepsilon$ in Chapter 4, $3 m \varepsilon$ in Chapter 5, step-size guards, and closed-ball local Lipschitz bounds) are proved and used to establish all main convergence theorems unconditionally. See [Formalization Notes](#formalization-notes).

## Canonical Upstream Carriers

All statements use canonical `Mathlib` and `PaperLib` carriers rather than custom surrogates:

- `Optimization.smoothedNorm` (`PaperLib.Optimization.FirstOrder.SmoothedNorm`)
- `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`)
- `TauCeti.IsLipschitzGradOn` (`PaperLib.Optimization.Nonsmooth.WeaklyConvex`)
- `VariationalAnalysis.IsCoercive` (`PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity`)
- `VariationalAnalysis.clarkeDirDeriv`, `clarkeSubdiff`, `IsLocallyLipschitzAt` (`PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus`)
- `VariationalAnalysis.IsClarkeRegularAt`, `HasRightDirDerivAt` (`PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity`)
- `VariationalAnalysis.clarkeGradSubdiff` (`PaperLib.Optimization.VariationalAnalysis.HilbertClarke`)
- `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`)
- `PiLp 2`, `EuclideanSpace ℝ (Fin d)`, `WithLp.toLp 2` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `ContinuousLinearMap.adjoint` (`Mathlib.Analysis.InnerProductSpace.Adjoint`)
- `Submodule.starProjection` (`Mathlib.Analysis.InnerProductSpace.Projection.Basic`)

## Module Map

- [`../arxiv-2303.01515.lean`](Papers/arxiv_2303_01515/) — root export importing all eight paper modules.
- [`Defs.lean`](Papers/arxiv_2303_01515/Defs.lean) — Chapter 3 control/Lagrangian/adjoint definitions, `smoothRelu`/`vanillaCnn`, Chapter 4 group $\ell_{2,1}$ and LOA objectives, Chapter 5 `MultimodalState`/`multimodalObjective`, and sharp smoothing envelope bounds.
- [`DescentAndCoercivity.lean`](Papers/arxiv_2303_01515/DescentAndCoercivity.lean) — sublevel boundedness, minimum attainment on finite-dimensional normed spaces, closed-ball cluster points, domain-restricted Armijo backtracking, and telescoping exceedance cardinality / hitting-time bounds.
- [`Chapter3MLM.lean`](Papers/arxiv_2303_01515/Chapter3MLM.lean) — Chapter 3 MLM adjoint backward induction, coordinate and full-control gradient equivalence (`gradient_ocLagrangian_eq_gradient_loss_ocRollout`), parallel MRI data-fidelity gradient (`hasGradientAt_pmriDataFidelity`), and `chapter3_mlm_nonvacuous_witness`.
- [`ClarkeAndSmoothness.lean`](Papers/arxiv_2303_01515/ClarkeAndSmoothness.lean) — smooth ReLU / `vanillaCnn` $C^{1,1}$ bounds, Chapter 4 Lemma 1 (`clarkeGradSubdiff_groupL21Reg`), Chapter 4 Lemma 2 (`hasLipschitzGrad_smoothedGroupL21Reg`), and the smoothing-to-Clarke limit (`zero_mem_clarkeGradSubdiff_of_tendsto_loaSmoothedGrad`).
- [`Chapter4Convergence.lean`](Papers/arxiv_2303_01515/Chapter4Convergence.lean) — Algorithm 1 (`loaFixedSeq`, `loaIter`), Lemma 3 (`loaFixedSeq_grad_tendsto_zero`, `loaFixedSeq_exceedance_le`, `loaFixedSeq_exceedance_le_of_delta`), repaired Lemma 4 (`loaIter_phi_add_eps_le`), Chapter 4 Main Theorem (`loaIter_subseq_clarke_stationary`, `loaIter_subseq_clarke_stationary_vanillaCnn`), and `chapter4_convergence_nonvacuous_witness`.
- [`Chapter5Smoothness.lean`](Papers/arxiv_2303_01515/Chapter5Smoothness.lean) — Chapter 5 coordinate projections, explicit smooth and smoothed gradients, explicit local bounds, and repaired closed-ball local Lipschitz gradient lemma (`isLipschitzGradOn_multimodalSmoothedObjective_closedBall`).
- [`Chapter5Multimodal.lean`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean) — Algorithm 2 (`multimodalStep`, `multimodalIter`), Lemma `lem:inner_chp5` (`multimodalFixedSeq_grad_tendsto_zero`, `multimodalFixedSeq_exceedance_le`), repaired Lemma `lem:phi_decay_chp5` (`multimodalIter_psi_add_eps_le`), Chapter 5 Main Theorem (`multimodalIter_subseq_clarke_stationary`), and `chapter5_multimodal_nonvacuous_witness`.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) — standard-Lean-axioms counterexamples for every compiled erratum in Chapters 4 and 5 (`chapter4_envelope_and_phi_decay_counterexample`, `chapter4_lem_inner_part2_missing_kappa_m_counterexample`, `chapter4_lem_inner_part2_unguarded_alpha_counterexample`, `chapter5_r_lips_counterexample`, `chapter5_envelope_and_phi_decay_counterexample`).

## Source & Attribution

- **Original title**: Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis
- **Author / creator**: Wanyu Bian
- **Copyright**: Copyright © 2023 Wanyu Bian
- **Source**: [https://arxiv.org/abs/2303.01515](https://arxiv.org/abs/2303.01515) (`arXiv:2303.01515v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: As stated in Section 5 of CC BY 4.0, the original work and this adapted formalization are provided as-is without warranties or representations of any kind.
- **Adaptation notice**: This directory is an AI-generated Lean 4 formalization and mathematical documentation adapted from the original preprint above. Modifications consist of translating definitions, theorem statements, and proofs into Lean 4, isolating verified errata with counterexamples, and formulating sharp mathematical repairs.
- **Non-endorsement**: No endorsement by the original author is implied.

## Formalization Notes

This note documents discrepancies discovered during Lean 4 formalization of Wanyu Bian, *Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis* (`arXiv:2303.01515v1`). Every item below is false as literally stated in the compiled LaTeX source under all standing assumptions, admits a concrete counterexample proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean), and is paired with its sharp mathematical repair proved in the main convergence development. None of the three main theorems (`thm` in Chapter 3, `theorem a6` in Chapter 4, or `theorem` in Chapter 5) is invalidated once these sharp repairs are substituted.

---

### 1. Chapter 4 Upper Smoothing Envelope Missing $\kappa m$ Factor (`tex/chapter4.tex:362`, `tex/chapter4.tex:1277`, `arXiv:2303.01515v1`)

- **Compiled statement**: Line 362 states $R_\varepsilon(x) \le R(x) \le R_\varepsilon(x) + \varepsilon$ for $R = \kappa r$ and all $\varepsilon > 0$; line 1277 in the proof of Lemma 3 likewise uses $\varphi_\varepsilon(x) \ge \varphi(x) - \varepsilon$.
- **Why it fails**: Because $r(x) = \sum_{j=1}^m \|g_j(x)\|$ sums $m$ norms and $R = \kappa r$ scales by $\kappa > 0$, each term satisfies $\|v\| \le \sqrt{\|v\|^2 + \varepsilon^2} = (\sqrt{\|v\|^2 + \varepsilon^2} - \varepsilon) + \varepsilon$, giving an offset of $\kappa m \varepsilon$ rather than $\varepsilon$. Whenever $\kappa m > 1$ (e.g. $\kappa = \sigma(0) = 1/2$ and $m = 4$, giving $\kappa m = 2$), the bound with $+\varepsilon$ fails.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter4_envelope_and_phi_decay_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) establishes $\kappa r_\varepsilon(x_0) + \varepsilon_0 < \kappa r(x_0)$ and $\varphi_{\varepsilon_0}(x_0) < \varphi(x_0) - \varepsilon_0$ for a coercive quadratic $f$, $\kappa = \sigma(0) = 1/2$, $m = 4$ bias-free `vanillaCnn` channels, $x_0 = 10$, and $\varepsilon_0 = 1$.
- **Sharp repair**: Proved in [`groupL21Reg_le_smoothedGroupL21Reg_add`](Papers/arxiv_2303_01515/Defs.lean) and [`loaObjective_le_loaSmoothedObjective_add`](Papers/arxiv_2303_01515/Defs.lean):
  $$\varphi(x) \le \varphi_\varepsilon(x) + \kappa m \varepsilon \qquad (\kappa \ge 0,\ \varepsilon \in \mathbb{R}).$$

---

### 2. Chapter 4 Lemma 3 Part 2 (`lem:inner`, `tex/chapter4.tex:1197–1204`, `arXiv:2303.01515v1`)

- **Compiled statement**: Given $\varepsilon, \eta, \tau_t, a > 0$, $0 < \rho < 1$, and $0 < \delta < L_\varepsilon / (2/a + L_\varepsilon) < 1$ with $L_\varepsilon = L_f + m (L_g + 2 M^2 / \varepsilon)$, Lemma `lem:inner` Part 2 asserts
  $$\max\{t \in \mathbb{N} \mid \|\nabla \varphi_\varepsilon(x_{t+1})\| \ge \eta\} \le \max\!\left\{\frac{a L_\varepsilon^2}{\delta^2 \eta^2},\ \frac{a^3}{\eta^2}\right\} \left(\varphi_\varepsilon(x_0) - \varphi^* + \varepsilon\right).$$
- **Why it fails**: There are two independent mathematical errors (in addition to writing $\max$ over a set that may be empty):
  1. **Omitted $\kappa m$ in $+\varepsilon$**: Replacing $\varphi_\varepsilon(x_{T+1})$ by $\varphi^* - \varepsilon$ inherits Erratum 1 above. When $\kappa m > 1$ and $x_0$ is chosen near a point where $\varphi(x) - \varphi_\varepsilon(x) \approx \kappa m \varepsilon > \varepsilon$, one can have $\varphi_\varepsilon(x_0) - \varphi^* + \varepsilon < 0$ while $0$ belongs to the exceedance set $S = \{t \in \mathbb{N} \mid \eta \le \|\nabla \varphi_\varepsilon(x_{t+1})\|\}$.
  2. **Omitted lower bound on initial backtracking step size $\alpha_t$**: The proof step `tex/chapter4.tex:1262` assumes $\delta / L_\varepsilon \le \alpha_t$, which cannot hold if the unguarded initial step sizes $\alpha_t^{\mathrm{init}}$ (or $\rho / (2/a + L_\varepsilon)$) are smaller than $\delta / L_\varepsilon$. Even after replacing $+\varepsilon$ by $+\kappa m \varepsilon$, small $\alpha_t^{\mathrm{init}} < \delta / L_\varepsilon$ slows descent arbitrarily while $\delta / L_\varepsilon$ remains valid under the literal hypotheses.
- **Disproof theorems**:
  - [`Papers.arxiv_2303_01515.chapter4_lem_inner_part2_missing_kappa_m_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) constructs an instance satisfying `(a1)`–`(a4)`, $0 < \delta < L_\varepsilon / (2/a + L_\varepsilon)$, and $\delta / L_\varepsilon \le \min(\alpha_{\min}, \rho / (2/a + L_\varepsilon))$, yet $0 \in S$ ($1 \le S.\mathrm{ncard}$) while the literal right-hand side is strictly negative for all $\delta > 0$.
  - [`Papers.arxiv_2303_01515.chapter4_lem_inner_part2_unguarded_alpha_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) constructs an instance satisfying `(a1)`–`(a4)` and $0 < \delta = 1/2 < 7/11 = L_\varepsilon / (2/a + L_\varepsilon)$ with $\alpha_t^{\mathrm{init}} = 10^{-4}$ where $3999 \in S$ ($3999 \le \sup S$ and $4000 \le S.\mathrm{ncard}$) while even the repaired $+\kappa m \varepsilon$ right-hand side is strictly less than $2965 < 3999$.
- **Sharp repair**: Proved in [`loaFixedSeq_exceedance_le`](Papers/arxiv_2303_01515/Chapter4Convergence.lean), [`loaFixedSeq_exceedance_le_of_delta`](Papers/arxiv_2303_01515/Chapter4Convergence.lean), and [`loaFixedSeq_nat_le_of_forall_ge`](Papers/arxiv_2303_01515/Chapter4Convergence.lean) using the repaired gap $\varphi_\varepsilon(x_0) - \varphi^* + \kappa m \varepsilon$, the uniform lower bound $\alpha_{\min} \le \alpha_t^{\mathrm{init}}$, the explicit step-size bound $\delta / L_\varepsilon \le \min(\alpha_{\min}, \rho / (2/a + L_\varepsilon))$ when parameterized by $\delta$, and finite exceedance cardinality `S.ncard` / first-hitting-time bounds.

---

### 3. Chapter 4 Lemma 4 (`lem:phi_decay`, `tex/chapter4.tex:1291–1294`, `arXiv:2303.01515v1`)

- **Compiled statement**: $\varphi_{\varepsilon_{t+1}}(x_{t+1}) + \varepsilon_{t+1} \le \varphi_{\varepsilon_t}(x_t) + \varepsilon_t$ for all $t \ge 0$.
- **Why it fails**: At `tex/chapter4.tex:1309–1316`, the monotonicity step $r_{\varepsilon',j}(x) + \varepsilon' \le r_{\varepsilon,j}(x) + \varepsilon$ is summed over $j = 1, \dots, m$ and multiplied by $\kappa$, yielding monotonicity of $\varphi_\varepsilon(x) + \kappa m \varepsilon$ rather than $\varphi_\varepsilon(x) + \varepsilon$. At a strict global minimizer $x_0$ of $\varphi_{\varepsilon_0}$ where $\nabla \varphi_{\varepsilon_0}(x_0) = 0$ and $\kappa m > 1$, Algorithm 1 keeps $x_1 = x_0$ and reduces $\varepsilon_1 = \gamma \varepsilon_0$, strictly increasing $\varphi_{\varepsilon_t}(x_t) + \varepsilon_t$.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter4_envelope_and_phi_decay_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) proves $\varphi_{\varepsilon_0}(x_0) + \varepsilon_0 < \varphi_{\varepsilon_1}(x_1) + \varepsilon_1$ for **every** valid choice of Algorithm 1 parameters ($0 < \rho < 1$, $a, \sigma > 0$, $\alpha_t^{\mathrm{init}}, \tau_t > 0$).
- **Sharp repair**: Proved in [`loaIter_phi_add_eps_antitone_step`](Papers/arxiv_2303_01515/Chapter4Convergence.lean) and [`loaIter_phi_add_eps_le`](Papers/arxiv_2303_01515/Chapter4Convergence.lean):
  $$\varphi_{\varepsilon_{t+1}}(x_{t+1}) + \kappa m \varepsilon_{t+1} \le \varphi_{\varepsilon_t}(x_t) + \kappa m \varepsilon_t.$$

---

### 4. Chapter 5 Lemma `r_lips_chp5` (`tex/chapter5.tex:114–120`, `arXiv:2303.01515v1`)

- **Compiled statement**: Lemma `r_lips_chp5` asserts globally that "The gradient of $\Psi_{\Theta, \gamma}^\varepsilon(X)$ is Lipschitz continuous."
- **Why it fails**: The synthesis coupling term $(\gamma/2) \|g_\theta([h_{w_1}(x_1), h_{w_2}(x_2)]) - x_3\|^2$ has gradient $\gamma (D r(X))^* r(X)$, where $r(X) = g_\theta([h_{w_1}(x_1), h_{w_2}(x_2)]) - x_3$. Because $r(X)$ grows unboundedly in $x_3$ while $D r(X)$ is nonconstant in $x_1$ (whenever $g_\theta$ and $h_{w_1}$ are smooth-ReLU CNNs), subtracting the gradients at points $(x_1, x_2, R)$ and $(x_1', x_2, R)$ introduces a term linear in $R$ while the distance $\|(x_1', x_2, R) - (x_1, x_2, R)\|$ is independent of $R$. Thus no global Lipschitz constant exists even when $\Psi$ is coercive.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter5_r_lips_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) proves on a coercive `vanillaCnn` Chapter 5 system that $\neg \exists L,\, \mathrm{HasLipschitzGrad}\ L\ \Psi^1\ (\nabla \Psi^1)$.
- **Sharp repair**: Proved in [`isLipschitzGradOn_multimodalSmoothedObjective_closedBall`](Papers/arxiv_2303_01515/Chapter5Smoothness.lean): $\nabla \Psi_{\Theta,\gamma}^\varepsilon$ is Lipschitz continuous on every closed ball `Metric.closedBall 0 R` (`TauCeti.IsLipschitzGradOn`) with explicit constant `multimodalSmoothedLipConst`. Since coercivity confines the iterates to a fixed closed ball, local Lipschitz smoothness on closed balls suffices for backtracking (`multimodalStep_descent_of_mem`) and for all convergence conclusions in Chapter 5.

---

### 5. Chapter 5 Smoothing Envelope and Lemma `lem:phi_decay_chp5` (`tex/chapter5.tex:141–150, 161–163`, `arXiv:2303.01515v1`)

- **Compiled statement**: Line 161 asserts $\Psi_{\Theta, \gamma}(X) \le \Psi_{\Theta, \gamma}^\varepsilon(X) + m\varepsilon$, and Lemma `lem:phi_decay_chp5` (lines 141–143) asserts $\Psi_{\Theta, \gamma}^{\varepsilon_{t+1}}(X^{(t+1)}) + m\varepsilon_{t+1} \le \Psi_{\Theta, \gamma}^{\varepsilon_t}(X^{(t)}) + m\varepsilon_t$.
- **Why it fails**: The regularization term sums $\|h_{w_i}(x_i)\|_{2,1}$ over all three modalities $i \in \{1, 2, 3\}$, each having $m$ channels (`3m` feature vectors in total). Hence the sharp envelope offset is $+ 3 m \varepsilon$, not $+ m \varepsilon$. At a stationary point $X^{(0)}$ of $\Psi^{\varepsilon_0}$ whose feature norms are positive, Algorithm 2 leaves $X^{(1)} = X^{(0)}$ unchanged and reduces $\varepsilon_1 = \eta \varepsilon_0$, strictly violating the $+ m \varepsilon$ monotonicity claim.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter5_envelope_and_phi_decay_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) establishes $\Psi^1(X^{(0)}) + m \cdot 1 < \Psi(X^{(0)})$ and $\Psi^{\varepsilon_0}(X^{(0)}) + m \varepsilon_0 < \Psi^{\varepsilon_1}(X^{(1)}) + m \varepsilon_1$ on a coercive `vanillaCnn` Chapter 5 instance for **every** valid choice of Algorithm 2 parameters ($0 < \rho < 1$, $a, \sigma > 0$, $\alpha_t^{\mathrm{init}} > 0$).
- **Sharp repair**: Proved in [`multimodalObjective_le_multimodalSmoothedObjective_add`](Papers/arxiv_2303_01515/Defs.lean), [`multimodalSmoothedObjective_add_mono`](Papers/arxiv_2303_01515/Defs.lean), [`multimodalIter_psi_add_eps_antitone_step`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean), and [`multimodalIter_psi_add_eps_le`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean) with the exact $+ 3 m \varepsilon$ offset.
