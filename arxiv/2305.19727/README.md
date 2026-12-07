# Unbalanced Low-rank Optimal Transport Solvers (`arXiv:2305.19727v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Below we record six minor Case-1 typographical, sign, or formula discrepancies in displayed
equations and pseudocode of the compiled preprint `arXiv:2305.19727v1`, together with their
mathematically consistent forms derived elsewhere in the same preprint and their formalized
counterexample and repair declarations in `Papers/arxiv_2305_19727/`.

---

### 1. Marginal Vector and Coupling Transpose in `\label{eq-lot}` (`background.tex`)

- **Location in `arXiv:2305.19727v1`**:
  Section 2 (`sections/background.tex`, line 27, display
  `\label{eq-lot}`).
- **Note**:
  In `\eqref{eq-lot}`, the right-hand side prints
  $$\min_{Q \in \Pi_{a, g},\; R \in \Pi_{a, g},\; g \in \Delta_r^+} \langle C, Q \operatorname{Diag}(g) R \rangle,$$
  repeating $a$ in $R \in \Pi_{a, g}$ and writing $\operatorname{Diag}(g) R$ instead of the
  parametrization stated five lines earlier (`background.tex`, line 22):
  $P = Q \operatorname{Diag}(1 / g) R^T$ with $Q \in \Pi_{a, g}$, $R \in \Pi_{b, g}$, and
  $g \in \Delta_r^+$.
- **Formal counterexample and amended statement**:
  - `Papers.arxiv_2305_19727.exists_counterexample_eq_lot_printed`
    (`Papers/arxiv_2305_19727/Formulations.lean`) constructs a concrete `Fin 2` instance with
    all-ones cost $C$, positive simplices $a \neq b \in \Delta_2^+$, $g = (1/2, 1/2)$,
    $Q \in \Pi_{a, g}$, $R_a \in \Pi_{a, g}$, and $R_b \in \Pi_{b, g}$ proving
    $Q \operatorname{Diag}(g) R_a \notin \Pi_{a, b}$,
    $Q \operatorname{Diag}(g) R_b \notin \Pi_{a, b}$, strict cost inequalities
    $\langle C, Q \operatorname{Diag}(g) R_{a, b} \rangle = 1/4 < 1 = \mathrm{LOT}_2(C, a, b)$,
    and strict non-equality of the `sInf` values under both $R' \in \Pi_{a, g'}$ and
    $R' \in \Pi_{b, g'}$ to $\mathrm{LOT}_2(C, a, b) = 1$.
  - `Papers.arxiv_2305_19727.lowRankBalancedSet`, `Papers.arxiv_2305_19727.lowRankOT`, and
    `Papers.arxiv_2305_19727.lowRankBalancedSet_eq_transportPolytope_inter_nonnegRank`
    (`Papers/arxiv_2305_19727/Formulations.lean`) formalize the line-22 parameterization
    $Q \operatorname{Diag}(1/g) R^T$ with $R \in \Pi_{b, g}$.

---

### 2. Marginal Vector `b` vs. `a` in `c₂` of Proposition 2 (`contrib.tex`, `appendix.tex`)

- **Location in `arXiv:2305.19727v1`**:
  Section 3.2, Proposition 2 (`\label{prop-TI}`, `sections/contrib.tex`,
  line 140), and repeated in Appendix C.3 (`sections/appendix.tex`,
  line 354). (Also note `appendix.tex`, lines 329 and 333 omit the `- 1` constant inside
  $F_{\tau_i, \cdot}^*(s)$ after dropping the additive constant $C$ at lines 318–322, whereas
  lines 256–261 and 273–275 use the exact conjugate $F_{\tau, z}^*(s) = \tau \langle e^{s/\tau} - 1, z \rangle$.)
- **Note**:
  In the statement of Proposition 2, the numerator of $c_2$ prints $a$ instead of the target
  marginal $b \in \Delta_m^+$:
  $$c_2 := \log\left(\frac{\langle \exp(-\tilde f_2 / \tau_2), a \rangle}{\langle \exp(-\gamma(\tilde h_1 + \tilde h_2)), \xi^{(3)} \rangle}\right).$$
  Both Algorithm 2 (`\label{alg-compute-lamb}`, `sections/contrib.tex`, line 153) and the
  derivation in Appendix C.3 (`sections/appendix.tex`, lines 333, 339, 344) use $b$ in the
  numerator.
- **Formal counterexample and amended statement**:
  - `Papers.arxiv_2305_19727.exists_counterexample_tiC2_with_a_instead_of_b`
    (`Papers/arxiv_2305_19727/TranslationDuality.lean`) constructs a concrete $n = m = 2, r = 1$
    instance satisfying all standing hypotheses where using $a$ in $c_2$ yields a strictly
    suboptimal translation pair $(\lambda_1, \lambda_2)$.
  - `Papers.arxiv_2305_19727.tiC2`, `Papers.arxiv_2305_19727.translatedDualObj_le_tiLambdaOpt`,
    and `Papers.arxiv_2305_19727.translatedDualObj_eq_tiLambdaOpt_iff`
    (`Papers/arxiv_2305_19727/TranslationInvariant.lean`) formalize Proposition 2 with $b$ in
    $c_2$ and prove global maximality and uniqueness.

---

### 3. ULGW Proximal Gradients, Sign discrepancies, and Low-Rank Factorization (`contrib.tex`)

- **Location in `arXiv:2305.19727v1`**:
  Section 3.3 (`sections/contrib.tex`, lines 202–205, Algorithm 4
  `\label{alg-prox-ulgw}` lines 215–217, and low-rank factorization line 226).
- **Note**:
  For $\mathcal{Q}_{A, B}(Q, R, g) = \langle A^{\odot 2} Q \mathbf{1}_r, Q \mathbf{1}_r \rangle + \langle B^{\odot 2} R \mathbf{1}_r, R \mathbf{1}_r \rangle - 2 \langle A P B, P \rangle$
  with symmetric $A, B$:
  1. Lines 202–203 and 215–216 omit $A^{\odot 2}$ and $B^{\odot 2}$ in the quadratic marginal terms
     and flip the cross-term sign from $-4$ to $+4$ (`2 A^{\odot 2} Q \mathbf{1}_r \mathbf{1}_r^T - 4 A P B R \operatorname{Diag}(1/g)`).
  2. Line 204 writes $\xi_k^{(3)} = g_k \odot \exp(+4 \gamma_k \omega_k / g_k^2)$ with $+4$
     instead of $-\gamma_k \nabla_g = -4 \gamma_k \omega_k / g_k^2$ (so the true derivative is
     $\nabla_g = +4 \omega_k / g_k^2$), and Algorithm 4 line 217 writes $-\omega / g^2$ (missing
     the factor $-4$).
  3. Line 226 writes $B \simeq B_1 B_2$ instead of $B \simeq B_1 B_2^T$ (for $B_1, B_2 \in \mathbb{R}^{m \times d_Y}$).
- **Formal counterexample and amended statement**:
  - `Papers.arxiv_2305_19727.exists_counterexample_ulgwGrad_printed`
    (`Papers/arxiv_2305_19727/GromovWasserstein.lean`) exhibits a concrete `Fin 2` symmetric
    pseudometric instance with positive simplex marginals $a, b \in \Delta_2^+$ and nonnegative
    exact factor matrices $B = B_1 B_2^T$ where all printed gradient formulas fail `HasDerivAt`
    and $B_1 B_2 \neq B_1 B_2^T$.
  - `Papers.arxiv_2305_19727.ulgwGradQ`, `ulgwGradR`, `ulgwGradG`, and
    `hasDerivAt_gwFactoredEnergy_{Q,R,g}` (`Papers/arxiv_2305_19727/GWGradients.lean`), together
    with `ulgwKernel*`, `klDivTuple_ulgwKernel_eq`, `ulgwGrad*_of_symm_lowRank`, and
    `ulgwProxStep*` (`Papers/arxiv_2305_19727/GromovWasserstein.lean`), formalize the exact
    derivatives and Algorithm 4 step.

---

### 4. ULFGW Kernel Index and Gradient Discrepancies (`contrib.tex`)

- **Location in `arXiv:2305.19727v1`**:
  Section 3.4 (`sections/contrib.tex`, lines 254–257 and
  Algorithm 5 `\label{alg-prox-ulfw}` lines 267–270).
- **Note**:
  1. Line 254 prints $\xi_k^{(2)} := R_k \odot \exp(-\gamma_k \nabla_Q \mathcal{H}_k)$ using
     $\nabla_Q \mathcal{H}_k$ instead of $\nabla_R \mathcal{H}_k$ (whereas Algorithm 5 line 272
     correctly uses $\nabla_R$).
  2. Lines 255–257 and 267–270 inherit the omitted $A^{\odot 2}, B^{\odot 2}$ and flipped $+4$
     cross-term signs in $\nabla_Q, \nabla_R$, and the flipped $-4 \bar\alpha \omega^{\text{quad}} / g^2$
     sign (instead of $+4 \bar\alpha \omega^{\text{quad}} / g^2$) in $\nabla_g \mathcal{H}$.
- **Formal counterexample and amended statement**:
  - `Papers.arxiv_2305_19727.exists_counterexample_ulfgwGrad_printed`
    (`Papers/arxiv_2305_19727/FusedGW.lean`) constructs a concrete `Fin 2` instance with
    asymmetric $C$ and $\alpha = 1/2$ demonstrating $\nabla_Q \mathcal{H} \neq \nabla_R \mathcal{H}$,
    mismatch of the line-254 $\xi_k^{(2)}$ kernel, and `HasDerivAt` failures for all printed
    gradients.
  - `Papers.arxiv_2305_19727.ulfgwGradQ`, `ulfgwGradR`, `ulfgwGradG`,
    `hasDerivAt_ulfgwSmoothEnergy_{Q,R,g}`, `ulfgwKernel*`, and `ulfgwProxStep*`
    (`Papers/arxiv_2305_19727/FusedGW.lean`) formalize the exact derivatives and Algorithm 5 step.

---

### 5. Sign of the Entropic Regularization Term `± ε H(ζ)` (`appendix.tex`)

- **Location in `arXiv:2305.19727v1`**:
  Appendix C.4 (`sections/appendix.tex`, `\label{eq-barycenter-uelgw}`
  at line 370 and display at line 380).
- **Note**:
  With $H(p) := -\sum_i p_i (\log p_i - 1)$ (`appendix.tex`, line 366), lines 363 and 376 define
  and absorb the regularizer with $-\varepsilon H(\bm{\zeta})$, yielding
  $\gamma_\varepsilon = (1/\gamma + \varepsilon)^{-1}$ and
  $\xi_\varepsilon = \xi^{\gamma_\varepsilon / \gamma}$. Displays `\eqref{eq-barycenter-uelgw}`
  (line 370) and line 380 instead print $+\varepsilon H(\bm{\zeta})$.
- **Formal counterexample and amended statement**:
  - `Papers.arxiv_2305_19727.exists_counterexample_plus_eps_entropy` and
    `Papers.arxiv_2305_19727.klAtom_sub_entropyAtom_eq`,
    `barycenterEntropicObj_eq_barycenterPrimalObj_add_const`,
    `isMinOn_barycenterEntropicObj_iff` (`Papers/arxiv_2305_19727/EntropicULOT.lean`).

---

### 6. Step-Size Overwrite `γ ← γ_ε` in Algorithm 7 (`appendix.tex`)

- **Location in `arXiv:2305.19727v1`**:
  Appendix C.4, Algorithm 7 (`\label{alg-prox-uelot}`,
  `sections/appendix.tex`, lines 397–399).
- **Note**:
  Line 397 overwrites the scalar variable $\gamma \gets (1/\gamma + \varepsilon)^{-1}$ *before*
  computing $\bm{\xi} \gets \bm{\zeta} \odot \exp(-\gamma \nabla)$ (line 398) and
  $\bm{\xi} \gets \bm{\xi}^{\gamma_\varepsilon / \gamma}$ (line 399), whereas line 378 derives
  $\gamma_\varepsilon = (1/\gamma + \varepsilon)^{-1}$ and
  $\bm{\xi}_\varepsilon = (\bm{\zeta} \odot \exp(-\gamma \nabla))^{\gamma_\varepsilon / \gamma}$
  using the un-damped adaptive step size $\gamma$ inside the exponential kernel.
- **Formal counterexample and amended statement**:
  - `Papers.arxiv_2305_19727.exists_counterexample_alg_prox_uelot_overwrite`
    (`Papers/arxiv_2305_19727/EntropicULOT.lean`) proves under all standing hypotheses
    (including positive simplex marginals $a, b \in \Delta_2^+$) that both the full overwrite
    interpretation ($\gamma_\varepsilon / \gamma_\varepsilon = 1$) and partial overwrite
    interpretation produce distinct kernels and distinct subproblem minimizers from the line-378
    kernel $\bm{\xi}_\varepsilon$.
  - `Papers.arxiv_2305_19727.ulotEntropicProxStep`, `ulotEntropicProxStep_spec`, and
    `barycenterEntropic_attained_and_unique` (`Papers/arxiv_2305_19727/EntropicULOT.lean`)
    formalize the un-overwritten Algorithm 7 step matching lines 376–384.

## Source & Attribution

- **Title**: *Unbalanced Low-rank Optimal Transport Solvers*
- **Author(s)**: Meyer Scetbon, Michal Klein, Giovanni Palla, Marco Cuturi
- **Copyright**: Copyright © 2023 Meyer Scetbon, Michal Klein, Giovanni Palla, Marco Cuturi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.19727 (`arXiv:2305.19727v1`); arXiv cs.LG (2023) (Note: `arxiv_metadata.json` records `Michal Klein`, whereas `main.tex:87` prints `Michael Klein`.)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a modular Lean 4 formalization of the mathematical formulations,
reparameterization equivalences, convex duality theorems, closed-form alternating maximization
updates, translation-invariant dual updates, Danskin envelope derivatives, quadratic
Gromov–Wasserstein and Fused Gromov–Wasserstein extensions, entropic absorption identities,
and downstream evaluation operators from *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`).

All mathematical statements in this formalization are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
Six Case-1 typographical/sign discrepancies in displayed equations of `arXiv:2305.19727v1` are
documented in `## Formalization Notes`, each accompanied by a formal counterexample
theorem and amended statements matching the consistent mathematical derivations and algorithms.

Section 4 (`sections/experiments.tex`) and Appendix B (`sections/appendix.tex`, lines 20–188)
also present empirical benchmarks on spatial transcriptomics and brain fMRI mesh datasets; the
mathematical evaluation operators defined in Section 4 (target-to-source barycentric projection,
Pearson correlation, argmax label inference, and macro/micro/weighted F1 scores) are formalized
in `Papers/arxiv_2305_19727/BarycentricMetrics.lean`.

## Section-to-Module Mapping

| Source Section (`arXiv:2305.19727v1`) | Lean 4 Module(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 2 (`sections/background.tex`, lines 1–36) | `Carriers.lean`, `KullbackLeibler.lean`, `LowRankFactorization.lean`, `Formulations.lean` | Positive probability simplex $\Delta_n^+$ (`IsPosSimplexVec`, `toStdSimplex`, `toPMF`, `discreteMeasure`), marginals (`Matrix.HasMarginals`), diagonal scaling (`Matrix.IsDiagonalScaling`), cost matrices (`intraCostMatrix`, `crossCostMatrix`), generalized KL divergence (`klAtom`, `klDivVec`, `klDivMat`, `klDivTuple`), Kantorovich OT (`\label{eq-ot}`: `Matrix.transportPolytope`, `Matrix.unregularizedTransportValue`, `Matrix.exists_isMinOn_unregularizedTransportCost`, `ofReal_unregularizedTransportValue_eq_transportCost`), balanced LOT (`\label{eq-lot}`: `factoredCoupling`, `lowRankBalancedSet`, `lowRankOT`, `exists_counterexample_eq_lot_printed`), and unbalanced OT (`\label{eq-uot}`: `uotObj`, `unbalancedOT`). |
| Section 2 (`sections/background.tex`, lines 37–42) | `GWDecomposition.lean` | 4-way Gromov–Wasserstein quadratic energy $\mathcal{Q}_{A, B}(P)$, `TauCeti.gromovWassersteinDistortion` bridge, and matrix decomposition identity `\label{eq-obj-GW}` (`gwQuadEnergy`, `gwMatrixDecomp`, `gwQuadEnergy_eq_of_transpose`, `gwQuadEnergy_eq_gwMatrixDecomp`). |
| Section 3.1 (`sections/contrib.tex`, lines 1–40; Algorithm 1 `\label{alg-prox-ulot}`, lines 100–114) | `LowRankFactorization.lean`, `Formulations.lean`, `ProximalKernels.lean`, `StrongDuality.lean` | Nonnegative matrix rank $\mathrm{rk}_+(P) \le r$ (`HasNonnegRankLe` via `Matrix.nonnegRank`), factor sets $\Pi_r$ / $\Pi_r^+$ (`lowRankFactorSet`, `posLowRankFactorSet`), marginal/mass identities, characterization `{P | rk₊(P) ≤ r}` (`hasNonnegRankLe_iff_exists_mem_lowRankFactorSet`), primal/factored ULOT equivalence (`ulotPrimal_eq_ulotReformulated`), `HasDerivAt` gradients (`ulotGrad*`), running kernels (`ulotKernel*`), linearized KL equivalence (`klDivTuple_ulotKernel_eq`), low-rank gradient factorizations, adaptive step size (`adaptiveStepSize`), and Algorithm 1 step (`IsUlotProxStep`, `ulotProxStep`, `ulotProxStep_spec`, `exists_ulotProxStep_nonvacuous`). |
| Section 3.1 Proposition 1, Remark, Appendix A (Algorithm 6 `\label{alg-dykstra-ulot}`), Appendix C.1, Appendix C.2 | `KullbackLeibler.lean`, `SubproblemDuality.lean`, `Duality.lean`, `GeneralConvexDuality.lean`, `PrimalAttainment.lean`, `StrongDuality.lean`, `DykstraPotential.lean`, `Dykstra.lean` | Fenchel conjugate (`klPenaltyConj_eq`), `Q`-subproblem strong duality (`subproblemPrimalQ_attained_and_strongDuality`), primal–dual gap (`barycenterPrimalObj_sub_barycenterDualObj`), weak/strong duality & KKT equivalence, strict convexity & uniqueness, generic convex regularizer duality (`generalBarycenter*`, `InFenchelSubdiff`), unconditional attainment & Proposition 1 (`barycenterPrimal_attained_and_strongDuality`), potential-space & scaling-space Algorithm 6 Dykstra updates (`dykstraScalingIter_exp`, `dykstraScalingOutput_iter_succ_mem_posLowRankFactorSet`), KKT fixed-point optimality, monotone dual ascent, and stopping criterion equivalence. |
| Section 3.2 (`sections/contrib.tex`), Proposition 2, Algorithm 2, Algorithm 3, Appendix C.3 | `TranslationInvariant.lean`, `TranslationDuality.lean`, `TIScalingUpdates.lean`, `TISweeps.lean`, `TIDanskin.lean` | Translation-invariant dual `\label{eq-dual-reformulated}` (`translatedDualObj`, `tiBarycenterDualObj`), closed-form optimal translations `\label{eq:lambda1}`–`\label{eq:lambda2}` (`tiC1`, `tiC2`, `tiLambda1Opt`, `tiLambda2Opt`), global maximality & uniqueness, equivalence with `\label{eq-dual-barycenter}` (`sSup_tiBarycenterDualObj_eq_sSup_barycenterDualObj`), Case-1 `c₂` counterexample (`exists_counterexample_tiC2_with_a_instead_of_b`), scaling-space Algorithms 2–3 (`computeLambda*`, `tiDykstraScalingSweep`, `tiDykstraOutput_mem_posLowRankFactorSet`), monotone dual ascent, KKT fixed-point optimality, and Danskin envelope derivative (`hasDerivAt_tiBarycenterDualObj`). |
| Section 3.3 (`sections/contrib.tex`, lines 176–227; Algorithm 4 `\label{alg-prox-ulgw}`) | `GWDecomposition.lean`, `GWGradients.lean`, `GromovWasserstein.lean` | Balanced LGW `\label{eq-GW}` (`lowRankGW`), constant marginal terms on $\Pi_{a, b}$, primal/factored ULGW equivalence (`ulgwPrimal_eq_ulgwReformulated`), repaired gradients and `HasDerivAt` (`ulgwGrad*`, `hasDerivAt_gwFactoredEnergy_*`), kernels (`ulgwKernel*`), linearized KL equivalence, low-rank cost factorizations, Algorithm 4 step (`ulgwAdaptiveStepSize`, `IsUlgwProxStep`, `ulgwProxStep`, `ulgwProxStep_spec`, `exists_ulgwProxStep_nonvacuous`), and Case-1 counterexample (`exists_counterexample_ulgwGrad_printed`). |
| Section 3.4 (`sections/contrib.tex`, lines 228–280; Algorithm 5 `\label{alg-prox-ulfw}`) | `FGWFormulations.lean`, `FusedGW.lean` | Balanced FGW `\label{eq-fgw}`, 4-way composite cost identity (`fgwFourWayCost`), mass-homogenized ULFGW equivalence (`ulfgwPrimal_eq_ulfgwReformulated`), $\alpha = 0, 1$ specializations, repaired gradients & `HasDerivAt`, kernels (`ulfgwKernel*`), low-rank gradient factorizations, Algorithm 5 step (`ulfgwAdaptiveStepSize`, `IsUlfgwProxStep`, `ulfgwProxStep`, `ulfgwProxStep_spec`, `exists_ulfgwProxStep_nonvacuous`), and Case-1 counterexample (`exists_counterexample_ulfgwGrad_printed`). |
| Appendix C.4 (`sections/appendix.tex`, lines 358–404; Algorithm 7 `\label{alg-prox-uelot}`) | `EntropicULOT.lean` | Double low-rank & entropic regularization $\mathrm{ULOT}_{r, \varepsilon}$, damped step size $\gamma_\varepsilon$ and kernels $\bm{\xi}_\varepsilon$, exact KL–entropy absorption identity, minimizer equivalence (`isMinOn_barycenterEntropicObj_iff`), `barycenterEntropic_attained_and_unique`, Algorithm 7 step (`IsUlotEntropicProxStep`, `ulotEntropicProxStep`, `ulotEntropicProxStep_spec`, `exists_ulotEntropicProxStep_nonvacuous`), and Case-1 counterexamples (`exists_counterexample_plus_eps_entropy`, `exists_counterexample_alg_prox_uelot_overwrite`). |
| Section 4 (`sections/experiments.tex`, line 6, Tables 1–2) | `BarycentricMetrics.lean` | Marginal-scaled barycentric projection and low-rank factored evaluation (`barycentricProjection`, `barycentricProjection_factoredCoupling`), sample Pearson correlation (`barycentricPearson` via `ProbabilityTheory.empiricalCorrelation`), argmax label inference (`argmaxLabel`), and macro/micro/weighted F1 scores via `ProbabilityTheory.ConfusionMatrix`. |
