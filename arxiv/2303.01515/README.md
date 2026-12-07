# Lean 4 Formalization of `arXiv:2303.01515v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Wanyu Bian's doctoral dissertation, *Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis* (`arXiv:2303.01515v1`, `math.OC` / `cs.CV`, submitted `2023-03-02`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems, and zero conjecture axioms.

## Scope

- **Source coverage**:
  - **Chapter 3**: Discrete-time optimal control rollout, Method of Lagrangian Multipliers (`ocLagrangian`, `ocAdjoint`), first-order optimality relations (Eqs. (32)–(36b)), full gradient equivalence theorem (Theorem 1), multi-coil parallel MRI data-fidelity gradient (Eqs. (23), (28a), (29a)), and a concrete nonlinear two-phase witness (`chapter3_mlm_nonvacuous_witness`).
  - **Chapter 4**: Smoothed ReLU activation and bias-free vanilla CNN regularity (`vanillaCnn_regularity` over arbitrary per-layer hidden widths `CnnHidden`), exact Clarke generalized gradient of the group $\ell_{2,1}$ regularizer and LOA objective (Lemma 1), Lipschitz gradient of the smoothed regularizer (Lemma 2), Chapter 4 Algorithm 1, Part 1 and repaired Part 2 of the inner-loop convergence lemma (Lemma 3), repaired smoothed-objective decay (Lemma 4), main Clarke stationarity subsequence convergence theorem (Theorem 2), and a concrete coercive CNN witness with non-uniform hidden widths (`chapter4_convergence_nonvacuous_witness`). (The LaTeX-commented `\begin{comment}` complexity draft at `tex/chapter4.tex:1319–1380` is not part of the compiled document.)
  - **Chapter 5**: Joint multimodal MRI reconstruction and synthesis objective, explicit smoothed gradients, repaired local Lipschitz smoothness on closed balls (Lemma 5), the Chapter 5 unrolling algorithm (`Chapter 5 Algorithm 1`), fixed-$\varepsilon$ inner convergence (Lemma 6), repaired $+ 3 m \varepsilon$ smoothed decay (Lemma 7), Clarke stationarity subsequence convergence (Theorem 3), and a concrete coercive multimodal CNN witness (`chapter5_multimodal_nonvacuous_witness`).
- **Discrepancies and repairs**: Several literal intermediate inequalities and one global Lipschitz claim in Chapters 4 and 5 are false under all standing hypotheses; concrete counterexamples are proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean), and sharp repaired formulations (restoring $\kappa m \varepsilon$ in Chapter 4, $3 m \varepsilon$ in Chapter 5, uniform positive initial step-size lower guards, and closed-ball local Lipschitz bounds) are proved and used to establish all main convergence theorems unconditionally. See [Formalization Notes](#formalization-notes).

## Canonical Upstream Carriers

All statements use canonical `Mathlib` and `PaperLib` carriers rather than custom surrogates:

- `Optimization.smoothedNorm` (`PaperLib.Optimization.FirstOrder.SmoothedNorm`)
- `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`)
- `PaperLib.Optimization.IsLipschitzGradOn` (`PaperLib.Optimization.Nonconvex.WeaklyConvex`)
- `VariationalAnalysis.IsCoercive` (`PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity`)
- `VariationalAnalysis.clarkeDirDeriv`, `clarkeSubdiff`, `IsLocallyLipschitzAt` (`PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus`)
- `VariationalAnalysis.IsClarkeRegularAt`, `HasRightDirDerivAt` (`PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity`)
- `VariationalAnalysis.clarkeGradSubdiff` (`PaperLib.Optimization.VariationalAnalysis.HilbertClarke`)
- `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`)
- `PiLp 2`, `EuclideanSpace ℝ (Fin d)`, `WithLp.toLp 2` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `ContinuousLinearMap.adjoint` (`Mathlib.Analysis.InnerProductSpace.Adjoint`)
- `Submodule.starProjection` (`Mathlib.Analysis.InnerProductSpace.Projection.Basic`)

## Module Map

- [`Defs.lean`](Papers/arxiv_2303_01515/Defs.lean) — Chapter 3 control/Lagrangian/adjoint definitions, `smoothRelu`/`CnnHidden`/`vanillaCnn`, Chapter 4 group $\ell_{2,1}$ and LOA objectives, Chapter 5 `MultimodalState`/`multimodalObjective`, and sharp smoothing envelope bounds.
- [`DescentAndCoercivity.lean`](Papers/arxiv_2303_01515/DescentAndCoercivity.lean) — sublevel boundedness, minimum attainment on finite-dimensional normed spaces, closed-ball cluster points, domain-restricted Armijo backtracking, and telescoping exceedance cardinality / hitting-time bounds.
- [`Chapter3MLM.lean`](Papers/arxiv_2303_01515/Chapter3MLM.lean) — Chapter 3 MLM adjoint backward induction, coordinate and full-control gradient equivalence (`gradient_ocLagrangian_eq_gradient_loss_ocRollout`), parallel MRI data-fidelity gradient (`hasGradientAt_pmriDataFidelity`), and `chapter3_mlm_nonvacuous_witness`.
- [`ClarkeAndSmoothness.lean`](Papers/arxiv_2303_01515/ClarkeAndSmoothness.lean) — smooth ReLU / `vanillaCnn` $C^{1,1}$ bounds, Chapter 4 Lemma 1 (`clarkeGradSubdiff_groupL21Reg`), Chapter 4 Lemma 2 (`hasLipschitzGrad_smoothedGroupL21Reg`), and the smoothing-to-Clarke limit (`zero_mem_clarkeGradSubdiff_of_tendsto_loaSmoothedGrad`).
- [`Chapter4Convergence.lean`](Papers/arxiv_2303_01515/Chapter4Convergence.lean) — Chapter 4 Algorithm 1 (`loaFixedSeq`, `loaIter`), Lemma 3 (`loaFixedSeq_grad_tendsto_zero`, `loaFixedSeq_exceedance_le`, `loaFixedSeq_exceedance_le_of_delta`), repaired Lemma 4 (`loaIter_phi_add_eps_le`), Chapter 4 Theorem 2 (`loaIter_subseq_clarke_stationary`, `loaIter_subseq_clarke_stationary_vanillaCnn`), and `chapter4_convergence_nonvacuous_witness`.
- [`Chapter5Smoothness.lean`](Papers/arxiv_2303_01515/Chapter5Smoothness.lean) — Chapter 5 coordinate projections, explicit smooth and smoothed gradients, explicit local bounds, and repaired closed-ball local Lipschitz gradient Lemma 5 (`isLipschitzGradOn_multimodalSmoothedObjective_closedBall`).
- [`Chapter5Multimodal.lean`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean) — Chapter 5 Algorithm 1 (`multimodalStep`, `multimodalIter`), Lemma 6 (`multimodalFixedSeq_grad_tendsto_zero`, `multimodalFixedSeq_exceedance_le`), repaired Lemma 7 (`multimodalIter_psi_add_eps_le`), Chapter 5 Theorem 3 (`multimodalIter_subseq_clarke_stationary`), and `chapter5_multimodal_nonvacuous_witness`.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) — standard-Lean-axioms counterexamples for the false literal intermediate claims in Chapters 4 and 5 (`chapter4_envelope_and_phi_decay_counterexample`, `chapter4_lem_inner_part2_missing_kappa_m_counterexample`, `chapter4_lem_inner_part2_unguarded_alpha_counterexample`, `chapter5_r_lips_counterexample`, `chapter5_envelope_and_phi_decay_counterexample`).

## Source & Attribution

- **Original title**: Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis
- **Author / creator**: Wanyu Bian
- **Copyright**: Copyright © 2023 Wanyu Bian
- **Source**: [https://arxiv.org/abs/2303.01515](https://arxiv.org/abs/2303.01515) (`arXiv:2303.01515v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: As stated in Section 5 of CC BY 4.0, the original work and this adapted formalization are provided as-is without warranties or representations of any kind.
- **Adaptation notice**: This directory is an AI-generated Lean 4 formalization and mathematical documentation adapted from the original preprint above. Modifications consist of translating definitions, theorem statements, and proofs into Lean 4, isolating false literal intermediate claims with counterexamples, and formulating sharp mathematical repairs.
- **Non-endorsement**: No endorsement by the original author is implied.

## Formalization Notes

This note documents discrepancies discovered during Lean 4 formalization of Wanyu Bian, *Optimization-Based Deep learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis* (`arXiv:2303.01515v1`). Items 1–5 below are false as literally stated in the compiled LaTeX source under all standing assumptions, admit concrete counterexamples proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean), and are paired with sharp mathematical repairs proved in the main convergence development. None of the three main theorems (Theorem 1 in Chapter 3, Theorem 2 in Chapter 4, or Theorem 3 in Chapter 5) is invalidated once these sharp repairs are substituted.

---

### 1. Chapter 4 Upper Smoothing Envelope Missing $\kappa m$ Factor (`tex/chapter4.tex:362`, `tex/chapter4.tex:1277`, `arXiv:2303.01515v1`)

- **Compiled statement**: Line 362 states $R_\varepsilon(x) \le R(x) \le R_\varepsilon(x) + \varepsilon$ for $R = \kappa r$ and all $\varepsilon > 0$; line 1277 in the proof of Lemma 3 likewise uses $\varphi_\varepsilon(x) \ge \varphi(x) - \varepsilon$.
- **Why it fails**: Because $r(x) = \sum_{j=1}^m \|g_j(x)\|$ sums $m$ norms and $R = \kappa r$ scales by $\kappa > 0$, each term satisfies $\|v\| \le \sqrt{\|v\|^2 + \varepsilon^2} = (\sqrt{\|v\|^2 + \varepsilon^2} - \varepsilon) + \varepsilon$, giving an offset of $\kappa m \varepsilon$ rather than $\varepsilon$. Whenever $\kappa m > 1$ (e.g. $\kappa = \sigma(0) = 1/2$ and $m = 4$, giving $\kappa m = 2$), the bound with $+\varepsilon$ fails.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter4_envelope_and_phi_decay_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) establishes $\kappa r_\varepsilon(x_0) + \varepsilon_0 < \kappa r(x_0)$ and $\varphi_{\varepsilon_0}(x_0) < \varphi(x_0) - \varepsilon_0$ for a coercive quadratic $f$, $\kappa = \sigma(0) = 1/2$, $m = 4$ bias-free `vanillaCnn` channels, $x_0 = 10$, and $\varepsilon_0 = 1$.
- **Sharp repair**: Proved in [`groupL21Reg_le_smoothedGroupL21Reg_add`](Papers/arxiv_2303_01515/Defs.lean) and [`loaObjective_le_loaSmoothedObjective_add`](Papers/arxiv_2303_01515/Defs.lean):
  $$\varphi(x) \le \varphi_\varepsilon(x) + \kappa m \varepsilon \qquad (\kappa \ge 0,\ \varepsilon \in \mathbb{R}).$$

---

### 2. Chapter 4 Lemma 3 and Uniform Step-Size Lower Bound (`tex/chapter4.tex:1197–1204`, `tex/chapter4.tex:1381`, `arXiv:2303.01515v1`)

- **Compiled statement**: Given $\varepsilon, \eta, \tau_t, a > 0$, $0 < \rho < 1$, and $0 < \delta < L_\varepsilon / (2/a + L_\varepsilon) < 1$ with $L_\varepsilon = L_f + m (L_g + 2 M^2 / \varepsilon)$, Lemma 3 Part 2 asserts
  $$\max\{t \in \mathbb{N} \mid \|\nabla \varphi_\varepsilon(x_{t+1})\| \ge \eta\} \le \max\!\left\{\frac{a L_\varepsilon^2}{\delta^2 \eta^2},\ \frac{a^3}{\eta^2}\right\} \left(\varphi_\varepsilon(x_0) - \varphi^* + \varepsilon\right).$$
- **Why it fails**: There are two independent mathematical gaps (in addition to writing $\max$ over a set that may be empty):
  1. **Omitted $\kappa m$ in $+\varepsilon$**: Replacing $\varphi_\varepsilon(x_{T+1})$ by $\varphi^* - \varepsilon$ inherits Discrepancy 1 above. When $\kappa m > 1$ and $x_0$ is chosen near a point where $\varphi(x) - \varphi_\varepsilon(x) \approx \kappa m \varepsilon > \varepsilon$, one can have $\varphi_\varepsilon(x_0) - \varphi^* + \varepsilon < 0$ while $0$ belongs to the exceedance set $S = \{t \in \mathbb{N} \mid \eta \le \|\nabla \varphi_\varepsilon(x_{t+1})\|\}$.
  2. **Omitted lower bound on initial backtracking step size $\alpha_t$**: Both the convergence step (`tex/chapter4.tex:1258–1281`) and the complexity bound (`tex/chapter4.tex:1262`) require initial backtracking step sizes to stay bounded away from zero (since if $\alpha_t^{\mathrm{init}} \to 0$, e.g. $\alpha_t^{\mathrm{init}} = 2^{-(t+2)}$, backtracking can stall short of any stationary point, and $\delta / L_\varepsilon \le \alpha_t$ fails whenever $\alpha_t^{\mathrm{init}} < \delta / L_\varepsilon$). Even after replacing $+\varepsilon$ by $+\kappa m \varepsilon$, small $\alpha_t^{\mathrm{init}} < \delta / L_\varepsilon$ slows descent arbitrarily while $\delta / L_\varepsilon$ remains valid under the literal hypotheses.
- **Disproof theorems**:
  - [`Papers.arxiv_2303_01515.chapter4_lem_inner_part2_missing_kappa_m_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) constructs an instance satisfying `(a1)`–`(a4)`, $0 < \delta < L_\varepsilon / (2/a + L_\varepsilon)$, and $\delta / L_\varepsilon \le \min(\alpha_{\min}, \rho / (2/a + L_\varepsilon))$, yet $0 \in S$ ($1 \le S.\mathrm{ncard}$) while the literal right-hand side is strictly negative for all $\delta > 0$.
  - [`Papers.arxiv_2303_01515.chapter4_lem_inner_part2_unguarded_alpha_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) constructs an instance satisfying `(a1)`–`(a4)` and $0 < \delta = 1/2 < 7/11 = L_\varepsilon / (2/a + L_\varepsilon)$ with $\alpha_t^{\mathrm{init}} = 10^{-4}$ where $3999 \in S$ ($3999 \le \sup S$ and $4000 \le S.\mathrm{ncard}$) while even the repaired $+\kappa m \varepsilon$ right-hand side is strictly less than $2965 < 3999$.
- **Sharp repair**: Proved in [`loaFixedSeq_grad_tendsto_zero`](Papers/arxiv_2303_01515/Chapter4Convergence.lean), [`loaFixedSeq_exceedance_le`](Papers/arxiv_2303_01515/Chapter4Convergence.lean), [`loaFixedSeq_exceedance_le_of_delta`](Papers/arxiv_2303_01515/Chapter4Convergence.lean), [`loaFixedSeq_nat_le_of_forall_ge`](Papers/arxiv_2303_01515/Chapter4Convergence.lean), and Theorem 2 ([`loaIter_subseq_clarke_stationary`](Papers/arxiv_2303_01515/Chapter4Convergence.lean), [`loaIter_subseq_clarke_stationary_vanillaCnn`](Papers/arxiv_2303_01515/Chapter4Convergence.lean)) using the repaired gap $\varphi_\varepsilon(x_0) - \varphi^* + \kappa m \varepsilon$, the uniform positive lower bound $0 < \alpha_{\min} \le \alpha_t^{\mathrm{init}}$, the explicit step-size bound $\delta / L_\varepsilon \le \min(\alpha_{\min}, \rho / (2/a + L_\varepsilon))$ when parameterized by $\delta$, and finite exceedance cardinality `S.ncard` / first-hitting-time bounds. (Lemma 4 `loaIter_phi_add_eps_le` requires only $0 < \alpha_t^{\mathrm{init}}$.)

---

### 3. Chapter 4 Lemma 4 (`tex/chapter4.tex:1291–1294`, `arXiv:2303.01515v1`)

- **Compiled statement**: $\varphi_{\varepsilon_{t+1}}(x_{t+1}) + \varepsilon_{t+1} \le \varphi_{\varepsilon_t}(x_t) + \varepsilon_t$ for all $t \ge 0$.
- **Why it fails**: At `tex/chapter4.tex:1309–1316`, the monotonicity step $r_{\varepsilon',j}(x) + \varepsilon' \le r_{\varepsilon,j}(x) + \varepsilon$ is summed over $j = 1, \dots, m$ and multiplied by $\kappa$, yielding monotonicity of $\varphi_\varepsilon(x) + \kappa m \varepsilon$ rather than $\varphi_\varepsilon(x) + \varepsilon$. At a strict global minimizer $x_0$ of $\varphi_{\varepsilon_0}$ where $\nabla \varphi_{\varepsilon_0}(x_0) = 0$ and $\kappa m > 1$, Chapter 4 Algorithm 1 keeps $x_1 = x_0$ and reduces $\varepsilon_1 = \gamma \varepsilon_0$, strictly increasing $\varphi_{\varepsilon_t}(x_t) + \varepsilon_t$.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter4_envelope_and_phi_decay_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) proves $\varphi_{\varepsilon_0}(x_0) + \varepsilon_0 < \varphi_{\varepsilon_1}(x_1) + \varepsilon_1$ for **every** valid choice of Chapter 4 Algorithm 1 parameters ($0 < \rho < 1$, $a, \sigma > 0$, $\alpha_t^{\mathrm{init}}, \tau_t > 0$).
- **Sharp repair**: Proved in [`loaIter_phi_add_eps_antitone_step`](Papers/arxiv_2303_01515/Chapter4Convergence.lean) and [`loaIter_phi_add_eps_le`](Papers/arxiv_2303_01515/Chapter4Convergence.lean):
  $$\varphi_{\varepsilon_{t+1}}(x_{t+1}) + \kappa m \varepsilon_{t+1} \le \varphi_{\varepsilon_t}(x_t) + \kappa m \varepsilon_t.$$

---

### 4. Chapter 5 Lemma 5 and Uniform Step-Size Lower Bound (`tex/chapter5.tex:107–139`, `arXiv:2303.01515v1`)

- **Compiled statement**: Lemma 5 (`tex/chapter5.tex:114–120`) asserts globally that "The gradient of $\Psi_{\Theta, \gamma}^\varepsilon(X)$ is Lipschitz continuous," and Lemma 6 / Theorem 3 omit a uniform positive lower bound on initial backtracking step sizes $\alpha_t^{\mathrm{init}}$.
- **Why it fails**: The synthesis coupling term $(\gamma/2) \|g_\theta([h_{w_1}(x_1), h_{w_2}(x_2)]) - x_3\|^2$ has gradient $\gamma (D r(X))^* r(X)$, where $r(X) = g_\theta([h_{w_1}(x_1), h_{w_2}(x_2)]) - x_3$. Because $r(X)$ grows unboundedly in $x_3$ while $D r(X)$ is nonconstant in $x_1$ (whenever $g_\theta$ and $h_{w_1}$ are smooth-ReLU CNNs), subtracting the gradients at points $(x_1, x_2, R)$ and $(x_1', x_2, R)$ introduces a term linear in $R$ while the distance $\|(x_1', x_2, R) - (x_1, x_2, R)\|$ is independent of $R$. Thus no global Lipschitz constant exists even when $\Psi$ is coercive. Moreover, as in Chapter 4, preventing line-search stalling in Lemma 6 and Theorem 3 requires $0 < \alpha_{\min} \le \alpha_t^{\mathrm{init}}$.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter5_r_lips_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) proves on a coercive `vanillaCnn` Chapter 5 system that $\neg \exists L,\, \mathrm{HasLipschitzGrad}\ L\ \Psi^1\ (\nabla \Psi^1)$.
- **Sharp repair**: Proved in [`isLipschitzGradOn_multimodalSmoothedObjective_closedBall`](Papers/arxiv_2303_01515/Chapter5Smoothness.lean): $\nabla \Psi_{\Theta,\gamma}^\varepsilon$ is Lipschitz continuous on every closed ball `Metric.closedBall 0 R` (`PaperLib.Optimization.IsLipschitzGradOn`) with explicit constant `multimodalSmoothedLipConst`. Since coercivity confines the iterates to a fixed closed ball, local Lipschitz smoothness on closed balls (with uniform closed-ball gradient bound keeping trial backtracking steps inside `closedBall 0 (R₀ + 1)`, so no upper bound on $\alpha_t^{\mathrm{init}}$ is needed) together with $0 < \alpha_{\min} \le \alpha_t^{\mathrm{init}}$ yields backtracking (`multimodalStep_descent_of_mem`), Lemma 6 ([`multimodalFixedSeq_grad_tendsto_zero`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean), [`multimodalFixedSeq_exceedance_le`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean)), and Theorem 3 ([`multimodalIter_subseq_clarke_stationary`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean)).

---

### 5. Chapter 5 Smoothing Envelope and Lemma 7 (`tex/chapter5.tex:141–150, 161–163`, `arXiv:2303.01515v1`)

- **Compiled statement**: Line 161 asserts $\Psi_{\Theta, \gamma}(X) \le \Psi_{\Theta, \gamma}^\varepsilon(X) + m\varepsilon$, and Lemma 7 (lines 141–143) asserts $\Psi_{\Theta, \gamma}^{\varepsilon_{t+1}}(X^{(t+1)}) + m\varepsilon_{t+1} \le \Psi_{\Theta, \gamma}^{\varepsilon_t}(X^{(t)}) + m\varepsilon_t$.
- **Why it fails**: The regularization term sums $\|h_{w_i}(x_i)\|_{2,1}$ over all three modalities $i \in \{1, 2, 3\}$, each having $m$ channels (`3m` feature vectors in total). Hence the sharp envelope offset is $+ 3 m \varepsilon$, not $+ m \varepsilon$. At a stationary point $X^{(0)}$ of $\Psi^{\varepsilon_0}$ whose feature norms are positive, Chapter 5 Algorithm 1 leaves $X^{(1)} = X^{(0)}$ unchanged and reduces $\varepsilon_1 = \eta \varepsilon_0$, strictly violating the $+ m \varepsilon$ monotonicity claim.
- **Disproof theorem**: [`Papers.arxiv_2303_01515.chapter5_envelope_and_phi_decay_counterexample`](Papers/arxiv_2303_01515/ErrataCounterexamples.lean) establishes $\Psi^1(X^{(0)}) + m \cdot 1 < \Psi(X^{(0)})$ and $\Psi^{\varepsilon_0}(X^{(0)}) + m \varepsilon_0 < \Psi^{\varepsilon_1}(X^{(1)}) + m \varepsilon_1$ on a coercive `vanillaCnn` Chapter 5 instance for **every** valid choice of Chapter 5 Algorithm 1 parameters ($0 < \rho < 1$, $a, \sigma > 0$, $\alpha_t^{\mathrm{init}} > 0$).
- **Sharp repair**: Proved in [`multimodalObjective_le_multimodalSmoothedObjective_add`](Papers/arxiv_2303_01515/Defs.lean), [`multimodalSmoothedObjective_add_mono`](Papers/arxiv_2303_01515/Defs.lean), [`multimodalIter_psi_add_eps_antitone_step`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean), and [`multimodalIter_psi_add_eps_le`](Papers/arxiv_2303_01515/Chapter5Multimodal.lean) with the exact $+ 3 m \varepsilon$ offset (requiring only $0 < \alpha_t^{\mathrm{init}}$).

---

### 6. Bias-Free `vanillaCnn` Arbitrary Per-Layer Hidden Widths (`Defs.lean`, `ClarkeAndSmoothness.lean`, `Chapter4Convergence.lean`)

- While the general Chapter 4 and Chapter 5 convergence theorems apply directly to arbitrary $C^{1,1}$ feature maps with bounded derivatives, the concrete bias-free CNN instantiation [`vanillaCnn`](Papers/arxiv_2303_01515/Defs.lean) accepts arbitrary per-layer hidden widths `d_in → ⋯ → d_out` via the inductive layer chain [`CnnHidden`](Papers/arxiv_2303_01515/Defs.lean), generalizing [`loaIter_subseq_clarke_stationary_vanillaCnn`](Papers/arxiv_2303_01515/Chapter4Convergence.lean) to per-channel, per-layer dimensions (`chapter4_convergence_nonvacuous_witness` exercises a non-uniform `1 → 2` hidden chain).
