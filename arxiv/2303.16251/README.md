# `arXiv:2303.16251v1` — Function Approximation with Randomly Initialized Neural Networks for Approximate Model Reference Adaptive Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies identified while formalizing Tyler Lekang and Andrew Lamperski, *Function Approximation with Randomly Initialized Neural Networks for Approximate Model Reference Adaptive Control* (`arXiv:2303.16251v1`, 2023-03-28), together with Lean-verified counterexamples on genuine Euclidean carriers and the sharp amended theorem hypotheses.

---

### 1. Theorem 1: Activation Growth Required on $\mathcal{I}_\lambda$

- **Source location**: `mollified.tex:166–178` (Theorem 1) and `appendix.tex:488–510` (Appendix B) in `arXiv:2303.16251v1`.
- **Note**: Theorem 1 cites Assumption 1 (`background.tex:125–136`), which only constrains $\sigma$ on the unexpanded feasible input set $\mathcal{I} = \{\gamma^\top X \mid \gamma \in \Upsilon,\, x \in \mathcal{B}\}$ (`feasibleInputSet Υ B`). However, the mollified integral representation evaluates $\sigma(\phi^\top X)$ across the $\lambda$-expanded parameter set $\Upsilon_\lambda$ (`appendix.tex:472, 488–510`), so bounding $|\sigma(\gamma_i^\top X) - \sigma(\phi^\top X)|$ requires bounded oscillation or Lipschitz growth on the $\lambda$-expanded feasible input set `feasibleInputSet Υlam B`.
- **Lean counterexample**: `Papers.arxiv_2303_16251.exists_counterexample_mollifiedApprox_unexpanded_feasibleInputSet` ([MollifiedApprox.lean](Papers/arxiv_2303_16251/MollifiedApprox.lean)) constructs $n = 1$, $\mathcal{B} = \overline{B}_0(1)$, $\Upsilon = \{(1, 0)\}$, $\lambda = 1$, and $\sigma(u) = M \operatorname{ReLU}(u - 1)$ (continuous and nonlinear), which vanishes identically on $\mathcal{I} = [-1, 1]$ (hence satisfies Assumption 1 on `feasibleInputSet Υ B` with $D_\sigma = L_\sigma = 1$) while violating both conclusion bounds (i) and (ii) of Theorem 1 strictly.
- **Formalization**: Replacing `feasibleInputSet Υ B` with `feasibleInputSet Υlam B` makes both bounds (i) and (ii) valid (`l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn`, `l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn`, and `l2UnifNorm_baseApprox_sub_mollifiedApprox_le`).

---

### 2. Theorem 2: Activation Growth Required on $\{0\} \cup \mathcal{I}_\lambda$

- **Source location**: `random.tex:109–156` (Theorem 2) and `appendix.tex:770–794, 854–871` (Appendix D) in `arXiv:2303.16251v1`.
- **Discrepancies**:
  1. As in Theorem 1, random parameters $\boldsymbol{\gamma}_j$ are drawn from the expanded set $\Upsilon_\lambda$, so bounded oscillation or Lipschitz growth only on `feasibleInputSet Υ B` does not control random realizations on $\Upsilon_\lambda \setminus \Upsilon$.
  2. In `appendix.tex:771–774, 783–785`, bounding $|\check\sigma(u)| = |\check\sigma(u) - \check\sigma(0)|$ by $D_\sigma$ or $L_\sigma |u|$ invokes the activation assumption between $u \in \mathcal{I}_\lambda$ and $0$. Unless $0 \in \mathcal{I}_\lambda$, this inequality need not hold when growth is assumed only on `feasibleInputSet Υlam B`.
  3. (Minor notation typo) `random.tex:117` writes $\check f(x) = f - \mathscr{a}^\top x - \mathscr{b} f(0)$, whereas `background.tex:26` and `application.tex:50` define $\check f(x) = f(x) - \mathscr{a}^\top x - \mathscr{b}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2303_16251.exists_counterexample_randomApprox_unexpanded_feasibleInputSet` ([RandomApprox.lean](Papers/arxiv_2303_16251/RandomApprox.lean)) constructs a continuous nonlinear activation satisfying Assumption 1 on `feasibleInputSet Υ B` for which, under *every* coefficient map $\vartheta(\omega)$, both branches (i) and (ii) fail with probability strictly exceeding $\nu$ (in fact $1 - \nu = 99/100$ fails at least on a $1/16$ event, yielding probability $\le 15/16 < 99/100$).
  - `Papers.arxiv_2303_16251.exists_counterexample_hB_concentration_without_zero_mem` ([RandomApprox.lean](Papers/arxiv_2303_16251/RandomApprox.lean)) constructs a continuous nonlinear activation $\sigma(u) = M \min(1, |u|)$ satisfying both bounded oscillation and Lipschitz continuity (with constant $1$) on `feasibleInputSet Υlam B ⊆ [1, ∞)` while $\sigma(0) = 0$, for which both intermediate $h_{\mathcal{B}}$ concentration bounds fail on an event of measure $1/2 > \nu = 1/16$.
- **Formalization**: Requiring bounded oscillation or Lipschitz growth on `insert 0 (feasibleInputSet Υlam B)` validates Theorem 2 unconditionally (`exists_randomApprox_highProb_l2UnifNorm_le_of_isBoundedOscOn`, `exists_randomApprox_highProb_l2UnifNorm_le_of_isLipschitzActOn`, and `exists_randomApprox_highProb_l2UnifNorm_le_of_zero_mem` when $0 \in \mathcal{I}_\lambda$).

---

### 3. Lemma 2 & Eq. (26): Two-Branch Conic Regime and Additive Placement of $\widehat{D}_\sigma$

- **Source location**: `application.tex:42–47, 67–103` (Eq. (24), Lemma 2, Eq. (26)) and `appendix.tex:1035–1297` (Appendix E) in `arXiv:2303.16251v1`.
- **Discrepancies**:
  1. **Large-$\varepsilon_N$ branch in the Lipschitz bound**: The single-branch conic bound `supNormGeomFactor n r D * (M^n * ε_N^2)^(1/(n+2))` relies on $h / (d M) \le D$ at $d = (n + 2)/n$ and on $B_{c_{\mathcal{K}}}(r) \subseteq \mathcal{K}$ having radius small enough for the conic lower bound on $S_d$ (`appendix.tex:1155–1296`). When $\varepsilon_N > (2/n) M r (r/D)^{n/2}$, the ball $B_{\hat x}(h/(d M))$ can exceed $r$ (or contain $\mathcal{K}$), and the sharp $L^\infty(\mathcal{K})$ bound switches to the global branch $\frac{n+2}{2} (D/r)^{n/2} \varepsilon_N$.
  2. **Geometric prefactor on $\widehat{D}_\sigma$ in Eq. (26)**: In Lemma 2 case (i) (`application.tex:88–95`), $\widehat{D}_\sigma$ is added *inside* the geometric prefactor `2 * (r / (D * (r + sqrt(r^2 + D^2))))^(-n/(n+2)) * ((...)^(1/(n+2)) + D̂)`. Because this prefactor can be strictly less than $1$ on small-diameter convex sets (for instance, $< 2/5$ on $\mathcal{K} = \overline{B}_0(1/1000) \subset \mathbb{R}$), multiplying $\widehat{D}_\sigma$ by the prefactor violates the bound even in the small-$\varepsilon_N$ regime.
  3. **Supporting note on Eq. (24) and `appendix.tex:1275`**: When $\sigma(0) \neq 0$, bounded oscillation $|\sigma(u) - \sigma(v)| \le D_\sigma$ bounds $|\hat f(x) - \hat f(y)| \le \widehat{D}_\sigma = D_\sigma \sum_i |\theta_i|$, rather than $|\hat f(x)| \le \widehat{D}_\sigma$ (`exists_counterexample_baseApprox_abs_gt_oscConst`); when $\sigma(0) = 0$, `abs_baseApprox_le_of_isBoundedOscOn_zero` recovers $|\hat f(x)| \le \widehat{D}_\sigma$, and an assumption $|\hat f(x)| \le \widehat{D}_\sigma$ gives oscillation $\le 2\widehat{D}_\sigma$. Additionally, `appendix.tex:1275` writes `(2/n)^(1/(n+2))` in the denominator instead of `(2/n)^(2/(n+2))` when substituting $d = (n+2)/n$, though the subsequent upper bound $\le 2$ remains valid for all $n \ge 1$ (`opt_d_factor_le_two`).
- **Lean counterexamples**:
  - `Papers.arxiv_2303_16251.exists_counterexample_extLinf_lipschitz_unconditional` ([SupNormBound.lean](Papers/arxiv_2303_16251/SupNormBound.lean)) exhibits $n = 1$, $\mathcal{K} = \overline{B}_0(1/2)$, $f = 0$, $\hat f$ a single-neuron ReLU network, and $\varepsilon_N = 2$ satisfying all hypotheses of Lemma 2 while strictly exceeding the single-branch conic Lipschitz bound (`< 4/5` vs supremum error $\ge 1$).
  - `Papers.arxiv_2303_16251.exists_counterexample_extLinf_bounded_unamended` ([SupNormBound.lean](Papers/arxiv_2303_16251/SupNormBound.lean)) exhibits $n = 1$, $\mathcal{K} = \overline{B}_0(1/1000)$, $f = 0$, a 3-neuron `scaledStep 1` network $\hat f$ with $|\hat f(x)| \le 1$, $\sup_{\mathcal{K}} |\check f - \hat f| = 1$, and $\varepsilon_N = 1/1000$ satisfying the small-$\varepsilon_N$ threshold yet strictly exceeding `supNormGeomFactor * ((...)^(1/3) + 1) < 2/5 * 101/100 < 1`.
- **Formalization**: Take the maximum of the conic branch and the global branch $\frac{n+2}{2} (D/r)^{n/2} \varepsilon_N$ (`sSup_abs_affineShift_sub_le_of_lipschitz`, or the single conic branch under the threshold `heps` in `sSup_abs_affineShift_sub_le_of_lipschitz_of_eps_le`), and add $\widehat{D}_\sigma$ outside the geometric factor (`sSup_abs_affineShift_sub_le_of_boundedOsc` and `sSup_abs_affineShift_sub_le_of_boundedOsc_of_eps_le`, or $+ 2\widehat{D}_\sigma$ under pointwise boundedness $|\hat f| \le \widehat{D}_\sigma$ in `sSup_abs_affineShift_sub_le_of_abs_le`).

---

### 4. Regularity Conventions

- **Measurability of $\sigma$**: In place of the paper's almost-everywhere continuity assumption on $\sigma$ (Assumption 1), the Lean formalization uses Borel measurability (`Measurable σ`), which covers standard piecewise-continuous activations such as `Real.relu` and `scaledStep` and integrates cleanly with Mathlib's product-measure Bochner integration.
- **Domain compactness and positive density infimum in Theorem 2**: Theorem 2 assumes `IsCompact B` (ensuring boundedness and $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ integrability of continuous target functions) and `0 < densityMin Υlam Plam` (making explicit the positivity of $P_{\lambda\min} = \inf_{\phi \in \Upsilon_\lambda} P_\lambda(\phi)$ used in the division bounds of Appendix D).

## Source & Attribution

- **Title**: *Function Approximation with Randomly Initialized Neural Networks for Approximate Model Reference Adaptive Control*
- **Author(s)**: Tyler Lekang, Andrew Lamperski
- **Copyright**: Copyright © 2023 Tyler Lekang, Andrew Lamperski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.16251 (`arXiv:2303.16251v1`, 2023-03-28); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2303.16251v1` (the source archive).
- **Namespace**: All declarations across [Papers/arxiv_2303_16251/](Papers/arxiv_2303_16251/) reside strictly inside `namespace Papers.arxiv_2303_16251`.
- **Coverage & boundaries**:
  - Covers all active compiled mathematical definitions, assumptions, lemmas, theorems, remarks, and proof appendices from Sections I–VI and Appendices A–E of `arXiv:2303.16251v1`, including Assumption 1 (Sec. III), Theorem 1 (Sec. IV.C) with its large-$\lambda$ limit (Remark 1), Lemma 1 (Sec. V.A), Theorem 2 (Sec. V.B), Maurey's convex-hull lemma (Lemma 3, App. A.1) and Remark 2, the $L^2(\mathcal{K}, \bar\mu_{\mathcal{K}})$-to-$L^\infty(\mathcal{K})$ extension Lemma 2 (Sec. VI.A), and the Section VI.B multi-output neural approximation and active-region linear MRAC Lyapunov dissipation analysis with concrete second-order double-integrator joint witnesses for both ReLU and scaled-step activations.
  - Excludes `%`-commented draft material in the source TeX (`appendix.tex` Barron/Breiman drafts and $\lambda$-optimization notes), the Section VII prose discussion (`conclusion.tex:1–21`, including informal remarks on 1D regulated vs continuous functions and future directions), and the illustrative numerical curve plots in Figures 2–3 (`mollFactor.pdf`, `moll.pdf`). For the outside-region switching control $\tilde u(x)$ ($\mu(x) \neq 0$ outside $B_0(r)$), `application.tex:165–170` defers to Chapter 12 of Lavretsky & Wise (2013); the formalization models $\mu$ and $\tilde u$ in the control law (`mracControlLaw`) and proves closed-loop Lyapunov dissipation throughout the active tracking region $\mu(x_t) = 0$ inside $B_0(r) \subseteq \mathcal{K}$.
  - Compiled statement discrepancies resolved during formalization (expanded feasible-input domains in Theorems 1–2 and geometric branch/additive-$D$ refinements in Lemma 2), together with Lean-verified counterexamples on genuine Euclidean carriers and mild regularity conventions (`Measurable σ`, `IsCompact B`, `0 < densityMin Υlam Plam`), are documented in `## Formalization Notes`.

## Module Map

| Module | Source sections / items | Main mathematical content |
|:--- |:--- |:--- |
| [Background.lean](Papers/arxiv_2303_16251/Background.lean) | Sec. II–III (Notation, Background, Assumption 1, integral representation) | Augmented vectors $X = [x^\top, 1]^\top$, admissible parameter sets $\Upsilon$, uniform $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ space, affine shifts $\check f$, `baseApprox`, activation growth predicates (`IsBoundedOscOn`, `IsLipschitzActOn`), `scaledStep`, `Real.relu`, `integralRep`. |
| [UsefulRelations.lean](Papers/arxiv_2303_16251/UsefulRelations.lean) | App. A.1 (Useful Relations, McDiarmid's Inequality, Lemma 3), Rem. 2 | Differently scaled norm-difference bound, sample-average variance bounds, McDiarmid's concentration inequality, Maurey's convex-hull lemma (Lemma 3) and Remark 2 coefficient bound. |
| [MollifierKernel.lean](Papers/arxiv_2303_16251/MollifierKernel.lean) | Sec. IV.B (mollified Dirac delta, Fig. 2), App. B | Smooth 1D bump normalization $\eta$ (`bumpNormConst`), $(n+1)$-dimensional tensor bump $\hat\delta_\lambda^{n+1}$ (`mollifiedDelta`), support-cube bounds, unit-mass integrals, and $\lambda$-expanded parameter sets $\Upsilon_\lambda$ (`IsLambdaExpansion`, `lambdaExpandedSet`, `boxSet`). |
| [MollifiedApprox.lean](Papers/arxiv_2303_16251/MollifiedApprox.lean) | Sec. IV.B–C (Theorem 1), Rem. 1, App. B | Mollified integral representations `mollifiedApprox`, coefficient sup bound `mollifiedCoeffMax`, augmented-input $L^2$ norm `augInputL2Norm`, Theorem 1 $L^2$ error bounds, $\lambda \to \infty$ convergence, and unexpanded-domain counterexample. |
| [RandomSampling.lean](Papers/arxiv_2303_16251/RandomSampling.lean) | Sec. V.A (Lemma 1), App. C, App. D | Importance sampling densities `paramDensityMeasure` on $\Upsilon_\lambda$, random coefficients `optRandomCoeff`, unbiasedness $\mathbb{E}[\hat f_R] = \hat f_{\lambda,N}$, and McDiarmid concentration for `randomMollifiedDev`. |
| [RandomApprox.lean](Papers/arxiv_2303_16251/RandomApprox.lean) | Sec. V.B (Theorem 2), App. D | Concentration constants `mracKD`, `mracKL`, constructive and existential high-probability Theorem 2 $L^2$ random-approximation bounds, plus counterexamples for unexpanded domains and omitted $0$. |
| [SupNormBound.lean](Papers/arxiv_2303_16251/SupNormBound.lean) | Sec. VI.A (Eq. (23), Eq. (24), Lemma 2), App. E | Network Lipschitz/oscillation constants, centroid inradius geometry (`centroidInradius`), conic-ball balancing (`opt_d_factor_le_two`), $L^2$-to-$L^\infty$ extension bounds (`sSup_abs_affineShift_sub_le_of_lipschitz`, `sSup_abs_affineShift_sub_le_of_boundedOsc`), and counterexamples. |
| [MultiOutputApprox.lean](Papers/arxiv_2303_16251/MultiOutputApprox.lean) | Sec. VI.B (feature map, residual bound) | Hidden-layer feature map `neuralFeatureVec`, matrix weight parameterization `optRandomWeightMatrix`, Euclidean residual `mracResidual`, and multi-output high-probability $L^\infty$ residual bounds on $B_0(r_{\mathrm{ctrl}}) \subseteq \mathcal{K}$. |
| [ApproximateMRAC.lean](Papers/arxiv_2303_16251/ApproximateMRAC.lean) | Sec. VI.B (Approximate Linear MRAC) | Matching conditions (`IsMRACMatched`), plant/reference/update ODEs, composite Lyapunov function `mracLyapunov`, cross-term derivative cancellation (`hasDerivAt_mracLyapunov`), Lyapunov stability (`isHurwitzStable_of_lyap_posDef`), and active-region dissipation. |
| [MRACSynthesis.lean](Papers/arxiv_2303_16251/MRACSynthesis.lean) | Sec. VI.B (Approximate Linear MRAC) | End-to-end stochastic MRAC Lyapunov dissipation theorems (`one_sub_lt_prob_mrac_lyapunov_of_isLipschitzActOn`, `one_sub_lt_prob_mrac_lyapunov_of_isBoundedOscOn`) and joint controllable/Hurwitz double-integrator benchmark witnesses (`exists_joint_approximate_mrac_witness`, `exists_joint_approximate_mrac_step_witness`). |
