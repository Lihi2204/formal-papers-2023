# Formalization of `arXiv:2311.18092v1`: *Fully lifted interpolating comparisons of bilinearly indexed random processes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Mihailo Stojnic's preprint
*"Fully lifted interpolating comparisons of bilinearly indexed random processes"*
(`arXiv:2311.18092v1`, `nflgscompxy.tex`). Every declaration lives in
`namespace Papers.arxiv_2311_18092` and is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `nflgscompxy.tex` of `arXiv:2311.18092v1` (Mihailo Stojnic, *"Fully lifted interpolating comparisons of bilinearly indexed random processes"*, submitted 2023-11-29). Notice that when $\mathbf{p}_0 = 1$ — in particular in the unit-variance specialization $\mathbf{p}_0 = \mathbf{q}_0 = 1$ of Theorem 1 (specifically Eq. (242), `nflgscompxy.tex` line 3442) — the residual terms $\phi_{01}^{(r)}$ and $\phi_{02}^{(r)}$ vanish identically, so Eq. (242) holds verbatim without modification.

### 1. Sign of the Same-Row Residual Term $\phi_{02}^{(r)}$

- **Compiled source location (`arXiv:2311.18092v1`)**:
  - Section 2, the $\phi_{02}^{(1)}$ display equation (`nflgscompxy.tex` line 1215) and Proposition 1 (lines 1219–1234).
  - Section 3, the $\phi_{02}^{(2)}$ display equation (`nflgscompxy.tex` line 2651) and Proposition 2 (lines 2656–2675).
  - Section 4.3, the $\phi_{02}^{(r)}$ display equation (`nflgscompxy.tex` line 3434) and Theorem 1 (lines 3401–3444).
- **Description**:
  Summing the same-row $(s - 1)$ contributions in $\Omega_G + \Omega_1 + \Omega_2 + \Omega_3$ from the intermediate $\Omega$-equations in Section 2 (`nflgscompxy.tex` lines 1160–1203; and analogously in Sections 3 and 4) yields
  $$(s - 1)\bigl[(1 - \mathbf{p}_0)(\mathbf{y}^{(p_2)})^T \mathbf{y}^{(i_2)} - (\mathbf{q}_0 - \mathbf{p}_0 \mathbf{q}_0)\|\mathbf{y}^{(i_2)}\|_2 \|\mathbf{y}^{(p_2)}\|_2\bigr] = -(s - 1)(1 - \mathbf{p}_0)\bigl(\mathbf{q}_0 \|\mathbf{y}^{(i_2)}\|_2 \|\mathbf{y}^{(p_2)}\|_2 - (\mathbf{y}^{(p_2)})^T \mathbf{y}^{(i_2)}\bigr).$$
  In the summary display equations for Proposition 1 (line 1215), Proposition 2 (line 2651), and Theorem 1 (line 3434), $\phi_{02}^{(r)}$ is written without the leading minus sign.
- **Lean counterexample (`Papers/arxiv_2311_18092/ErrataCounterexamples.lean`)**:
  For $r = 1$, $l = 1$, $n = m = 1$, $\mathbf{x}^{(1)} = (1)$, $\mathbf{y}^{(1)} = (1)$, $\mathbf{p} = [0, 0, 0]$, $\mathbf{q} = [0, 0, 0]$, $\mathbf{m} = [1, 1, 0]$, $\beta = 1$, $s = 2$, and $t = 1/2$ (`standing_assumptions_cex1`), the interpolating functional satisfies $\psi(t) = 0$ for all $t \in \mathbb{R}$ (`psiInterp_cex1_eq_zero`), so $\frac{d\psi}{dt}(1/2) = 0$ (`deriv_psiInterp_cex1_eq_zero`). Evaluating the right-hand side with the printed positive sign (`phi02TermPrinted`) gives $-1 \neq 0$ (`printed_rhs_cex1_eq_neg_one`, `deriv_psiInterp_cex1_ne_printed_rhs`), whereas `phi02Term` gives $0$ (`deriv_psiInterp_cex1_eq_repaired_rhs`).
- **Formalized statement**:
  `Papers.arxiv_2311_18092.phi02Term` in `Defs.lean` includes the factor $-(s - 1)(1 - \mathbf{p}_0)$, and Proposition 1 (`hasDerivAt_psiInterp_level1`), Proposition 2 (`hasDerivAt_psiInterp_level2`), and Theorem 1 (`hasDerivAt_psiInterp`, `deriv_psiInterp`) in `MainResults.lean` are proved in full generality with `phi02Term`.

### 2. Normalization of the Same-Row Two-Replica Gibbs Weight $\gamma_{02}^{(r)}$

- **Compiled source location (`arXiv:2311.18092v1`)**:
  - Section 2, the $\gamma_{02}^{(1)}$ definition (`nflgscompxy.tex` line 645).
  - Section 3, the $\gamma_{02}^{(2)}$ definition (`nflgscompxy.tex` line 1618).
  - Section 4.1, the $\gamma_{02}^{(r)}$ definition (`nflgscompxy.tex` line 3112; along with the corresponding Section 4.1 scaling identity), and Section 4.3, the corresponding display in Theorem 1 (`nflgscompxy.tex` line 3424).
- **Description**:
  Differentiating $(C^{(i_1)})^{s - 1}$ with respect to the Gaussian coordinates in the $\Theta_1$ expansion (`nflgscompxy.tex` line 633; see also line 3275) produces
  $$(s - 1)\frac{(C^{(i_1)})^{s - 2} A^{(i_1, i_2)} A^{(i_1, p_2)}}{Z} = (s - 1)\frac{(C^{(i_1)})^s}{Z}\frac{A^{(i_1, i_2)}}{C^{(i_1)}}\frac{A^{(i_1, p_2)}}{C^{(i_1)}} = (s - 1)\,\gamma_0(i_1, i_2)\frac{A^{(i_1, p_2)}}{C^{(i_1)}},$$
  whose weights sum over $(i_1, i_2, p_2)$ to $1$. In the printed definitions of $\gamma_{02}^{(1)}$ (line 645), $\gamma_{02}^{(2)}$ (line 1618), and $\gamma_{02}^{(r)}$ (lines 3112 and 3424), the base weight inside $\gamma_{02}^{(r)}$ is written as $\gamma_0(i_1, i_2) \times \gamma_0(i_1, p_2)$, which contains an extra factor of $(C^{(i_1)})^s / Z$.
- **Lean counterexample (`Papers/arxiv_2311_18092/ErrataCounterexamples.lean`)**:
  For $r = 1$, $l = 2$, $n = m = 1$, $\mathbf{x}^{(1)} = \mathbf{x}^{(2)} = (1)$, $\mathbf{y}^{(1)} = \mathbf{y}^{(2)} = (1)$, $\mathbf{p} = [0, 0, 0]$, $\mathbf{q} = [0, 0, 0]$, $\mathbf{m} = [1, 1, 0]$, $\beta = 1$, $s = 2$, and $t = 1/2$ (`standing_assumptions_cex2`), $\psi(t) = \frac{1}{2}\log 8$ is constant in $t$ (`psiInterp_cex2_eq_const`), so $\frac{d\psi}{dt}(1/2) = 0$ (`deriv_psiInterp_cex2_eq_zero`). On this configuration `gamma02Printed` sums over $(i_1, i_2, p_2)$ to $1/2 \neq 1$ (`sum_gamma02Printed_cex2_eq_half`), yielding right-hand side $-3/4 \neq 0$ with the printed sign (`printed_rhs_cex2_eq_neg_three_quarters`) and $-1/4 \neq 0$ even after adjusting the sign (`sign_repaired_unnormalized_rhs_cex2_eq_neg_quarter`), whereas the normalized weight `gamma02` sums to $1$ (`sum_gamma02_cex2_eq_one`) and yields $0$ (`deriv_psiInterp_cex2_eq_repaired_rhs`).
- **Formalized statement**:
  `Papers.arxiv_2311_18092.gamma02Base` and `Papers.arxiv_2311_18092.gamma02` in `Defs.lean` reweight $\gamma_0(i_1, i_2)\,(A^{(i_1, p_2)} / C^{(i_1)})$ (`sum_gamma02Base_eq_one`, `sum_gamma02_eq_one`), under which Proposition 1, Proposition 2, and Theorem 1 hold across all admissible cascade parameters (`MainResults.lean`, `LevelScaling.lean`).

### 3. Omission of the Factor $(s - 1)$ in $\phi_{02}^{(2)}$ of Proposition 2

- **Compiled source location (`arXiv:2311.18092v1`)**:
  - Section 3, the $\phi_{02}^{(2)}$ display equation (`nflgscompxy.tex` line 2651) and Proposition 2 (lines 2656–2675).
- **Description**:
  In Section 3's intermediate expressions for $\Omega_G, \Omega_1, \Omega_2, \Omega_3$ (lines 2576–2637), every same-row two-replica expectation carries the factor $(s - 1)$ (as in Proposition 1 line 1215 and Theorem 1 line 3434), so the term vanishes at $s = 1$. In the summary display equation for $\phi_{02}^{(2)}$ (line 2651), the factor $(s - 1)$ is omitted.
- **Lean counterexample (`Papers/arxiv_2311_18092/ErrataCounterexamples.lean`)**:
  For $r = 2$, $l = 1$, $n = m = 1$, $\mathbf{x}^{(1)} = (1)$, $\mathbf{y}^{(1)} = (1)$, $\mathbf{p} = [0, 0, 0, 0]$, $\mathbf{q} = [0, 0, 0, 0]$, $\mathbf{m} = [1, 1, 1, 0]$, $\beta = 1$, $s = 1$, and $t = 1/2$ (`standing_assumptions_cex3`), $\psi(t) = 0$ for all $t \in \mathbb{R}$ (`psiInterp_cex3_eq_zero`), so $\frac{d\psi}{dt}(1/2) = 0$ (`deriv_psiInterp_cex3_eq_zero`). Evaluating the right-hand side of Proposition 2 without the $(s - 1)$ factor (`phi02Prop2Printed`) gives $-1/2 \neq 0$ (`printed_prop2_rhs_cex3_eq_neg_half`) and $+1/2 \neq 0$ with negated sign (`neg_printed_prop2_rhs_cex3_eq_half`), whereas `phi02Term` gives $0$ (`deriv_psiInterp_cex3_eq_repaired_rhs`).
- **Formalized statement**:
  Proposition 2 (`hasDerivAt_psiInterp_level2` in `MainResults.lean`) uses `phi02Term` with prefactor $-(s - 1)(1 - \mathbf{p}_0)$, matching Section 3's intermediate derivation and the $r = 2$ case of Theorem 1.

## Source & Attribution

- **Title**: *Fully lifted interpolating comparisons of bilinearly indexed random processes*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2023 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.18092 (`arXiv:2311.18092v1`, submitted 2023-11-29); arXiv `math.PR` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All results are formalized on canonical shared `Mathlib` and `TauCeti` carriers under standard Lean
axioms:
- Index vectors lie in `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with Euclidean
  norm `‖·‖` and inner product `⟪·, ·⟫_ℝ`.
- The coupling matrix `G : Matrix (Fin m) (Fin n) ℝ` is distributed according to the standard
  matrix normal law `TauCeti.Probability.matrixNormalMeasure 0 1 1` and acts via
  `Matrix.toEuclideanLin`.
- Each auxiliary lifting level $\mathcal{U}_{k+1} = (u^{(4,k+1)}, u^{(2,k+1)}, h^{(k+1)})$ lies in
  `LevelSample m n := ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` under the product of
  `ProbabilityTheory.gaussianReal` and isotropic `ProbabilityTheory.multivariateGaussian` measures.

### Formalized Results & Module Guide

- **`Defs.lean`**: Canonical Gaussian measures and coordinatewise `MeasurePreserving` product-space
  equivalences (`map_toLp_pi_gaussianReal`, `measurePreserving_piToMatrix`); the bilinearly indexed
  interpolating field `bilinearProcess` ($D_0^{(i_1, i_2)}$), normalized coordinates `u1Norm` and
  `u3Norm`, Boltzmann weights `boltzmannWeight` ($A^{(i_1, i_2)}$), inner sums `innerPartition`
  ($C^{(i_1)}$), partition sum `partitionZ` ($Z$), nested fractional moment cascade `zetaCascade`
  ($\zeta_k$), interpolating functional `psiInterp` ($\psi$), reweighting operators `phiOp` and
  `phiChain` ($\Phi_{\mathcal{U}_k}$), replica Gibbs measures `gamma0`, `gamma01`, `gamma02`, and
  `gammaPair`, and overlap functionals `phiTerm`, `phi01Term`, and `phi02Term`.
- **`CascadeBounds.lean`**: Entrywise $\ell^1$ envelopes (`matrixL1Norm`, `levelL1Norm`,
  `tailL1Norm`), Gaussian exponential moment integrability, two-sided linear-exponential bounds on
  `zetaCascade` (`zetaCascade_exp_bounds_Icc_gen`), strict positivity (`zetaCascade_pos`), joint
  continuity (`continuous_zetaCascade`), and lower-level update invariance
  (`zetaCascade_update_of_lt`).
- **`Reweighting.lean`**: Level-invariance (`IsLevelInvariant`), tail-exponential regularity
  (`HasTailExpBound`), algebraic and positivity properties of `phiOp`, `phiChain`, `rawOp`, and
  `rawChain`, joint product Gaussian law `fullGaussianMeasure`, Radon–Nikodym cascade weights
  (`cascadeWeightFrom`, `cascadeWeight`), and Fubini collapse identities
  (`expectOuter_phiChain_eq_integral_full`, `expectOuter_rawChain_div_eq_integral_full`).
- **`GibbsContinuity.lean`**: Pointwise `[0, 1]` bounds and unit-sum normalizations of the
  reweighted Gibbs measures (`sum_gamma01_eq_one`, `sum_gamma02_eq_one`, `sum_gammaPair_eq_one`),
  full-product replica integral bridges (`integral_cascadePowerProd_boltzmann`,
  `integral_cascadePowerProd_sameRow`, `integral_cascadePowerProd_twoReplica`), and continuity of
  `psiInterp`, `phi01Term`, `phi02Term`, and `phiTerm` on `[0, 1]`.
- **`ParametricDeriv.lean`**: Directional shift derivatives of the nested cascade
  (`hasDerivAt_zetaCascade_dir`, `hasDerivAt_zetaCascade_rpow_dir`) and parametric interior
  $t$-differentiation (`hasDerivAt_zetaCascade_time`, `hasDerivAt_psiInterp_decomp`, corresponding
  to the Section 4.1 parametric $t$-derivative identities).
- **`GaussianIBP.lean`**: Coordinatewise Gaussian integration by parts on `matrixStdGaussian` and
  `levelMeasure` via `TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal` and
  `TauCeti.integral_integral_update_pi`, Leibniz directional differentiation of the cascade product
  (`hasDerivAt_cascadePowerProd_boltzmann_matrix`, `hasDerivAt_cascadePowerProd_boltzmann_update`),
  and full-product replica integral evaluations (`integral_cascadeBoltzmannDeriv_cutoff`).
- **`LevelScaling.lean`**: Closed-form evaluation of the $T_G$ coupling-matrix expectation group
  (`sum_termTGEntry_eq`, Section 4 $T_G$-group derivation), levelwise evaluations and recursive scaling
  relations for the $T_{k,1,j}$, $T_{k,2}$, and $T_{k,3}$ groups (`sum_termTk1_succ_rec`,
  `sum_termTk2_succ_rec`, `sum_termTk3_succ_rec`, Section 4 scaled cancellation derivation),
  summation by parts across lifting levels (`sum_all_termTk1_eq`, `sum_all_termTk2_eq`,
  `sum_all_termTk3_eq`), and assembly into `phiTerm`, `phi01Term`, and `phi02Term`
  (`sum_termTG_sub_termTk_eq_phi`).
- **`MainResults.lean`**:
  - **Theorem 1**: `hasDerivAt_psiInterp`, `deriv_psiInterp`, and the unit-variance specialization
    $\mathbf{p}_0 = 1$ covering $\mathbf{p}_0 = \mathbf{q}_0 = 1$ (`hasDerivAt_psiInterp_unitVar`,
    `deriv_psiInterp_unitVar`, Eq. (242), where $\phi_{01}^{(r)}$ and $\phi_{02}^{(r)}$ vanish
    identically).
  - **Proposition 1** ($r = 1$): `hasDerivAt_psiInterp_level1`, `deriv_psiInterp_level1`, and
    `hasDerivAt_psiInterp_level1_vec`.
  - **Proposition 2** ($r = 2$): `hasDerivAt_psiInterp_level2`, `deriv_psiInterp_level2`, and
    `hasDerivAt_psiInterp_level2_vec`.
  - **Integrated endpoint comparison**: `psiInterp_one_sub_zero`, `psiInterp_one_sub_zero_unitVar`,
    and `coupledFreeEnergy_eq_psiInterp_zero_add_integral` (`t = 1` minus `t = 0` via the
    Fundamental Theorem of Calculus on `[0, 1]`).
  - **Ambient probability-space bridges**: realization of `psiInterp` and `fullGaussianMeasure`
    expectations via independent Gaussian random variables satisfying `HasLaw`, `IndepFun`, and
    `iIndepFun` (`psiInterp_eq_integral_of_hasLaw_indepFun`,
    `hasLaw_fullGaussianMeasure_of_iIndepFun`, `integral_fullGaussianMeasure_eq_of_iIndepFun`,
    `canonical_joint_gaussian_realization`), together with concrete $r = 3$ multi-level witnesses
    (`witness3_hypotheses`, `hasDerivAt_psiInterp_witness3`, `psiInterp_one_sub_zero_witness3`).
- **`Examples.lean`**: Exact $t = 1$ Gaussian MGF cascade identities (`psiInterp_one_unit_norm`,
  `psiInterp_one_level1_eq_coupledFreeEnergy`), finite-$(n, m)$ zero-temperature ($\beta \to \infty$)
  ground-state limits for $s > 0$ (max–max) and $s < 0$ (negative min–max) under both fixed and
  Parisi-rescaled cascades (`tendsto_unliftedFreeEnergy_pos`, `tendsto_unliftedFreeEnergy_neg`,
  `tendsto_psiInterp_one_parisiScale_pos`, `tendsto_psiInterp_one_parisiScale_neg`), and the
  concrete inner optimization identities for the Hopfield, asymmetric Little, and spherical/binary
  perceptron models (Section 5). Note that in Section 5, the source discusses joint thermodynamic
  expressions $\lim_{n, \beta \to \infty}$ in proportional-growth regimes $m / n = \alpha$ while
  deferring asymptotic $n \to \infty$ analysis to separate papers; `Examples.lean` proves the exact
  finite-$(n, m)$ zero-temperature ($\beta \to \infty$) limits and ground-state variational
  identities.
- **`ErrataCounterexamples.lean` & `## Formalization Notes`**: Formal counterexamples and
  documentation for three sign/normalization/prefactor discrepancies in the non-unit-variance
  residual term $\phi_{02}^{(r)}$ and same-row weight $\gamma_{02}^{(r)}$ (`## Formalization Notes`).
  Note that in the unit-variance specialization $\mathbf{p}_0 = \mathbf{q}_0 = 1$ (Eq. (242)),
  $\phi_{02}^{(r)} = 0$ identically and the source formula holds verbatim.
