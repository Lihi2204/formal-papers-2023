# Formalization of *FedDRO: Federated Compositional Optimization for Distributionally Robust Learning*

## Source & Attribution

- **Title**: *FedDRO: Federated Compositional Optimization for Distributionally Robust Learning*
- **Author(s)**: Prashant Khanduri, Chengyin Li, Rafi Ibn Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu
- **Copyright**: Copyright © 2023 Prashant Khanduri, Chengyin Li, Rafi Ibn Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12652 (`arXiv:2311.12652v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Target version**: `arXiv:2311.12652v1` (2023-11-21).
- **Namespace**: All declarations across all 15 `.lean` modules live strictly inside `namespace Papers.arxiv_2311_12652` and compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**: Formalizes all mathematical definitions, objectives, DRO reformulations, assumptions, intermediate vector/measure/descent lemmas, counterexamples, convergence rates, and sample/communication complexity results in Sections 1–5 and Appendices A.1, C, D, E, and F, strictly using canonical Mathlib Euclidean spaces (`EuclideanSpace ℝ (Fin d)`), probability simplices (`Convexity.StdSimplex ℝ (Fin m)`), and iterated product probability spaces (`MeasureTheory.Measure.pi`, `MeasureTheory.Measure.prod`).
- **Empirical sections**: Section 6 ("Experiments"), Table 1 benchmark entries, and Appendix B ("Detailed experiment setup and additional experiments", including experimental figures on CIFAR10-ST, CIFAR100-ST, and Adult datasets) report empirical evaluations rather than mathematical theorems. Figure 4 (in Appendix D) illustrates the proved invariant $\bar{x}^{sI} \ge 0.5$ (`caseII_barX_commRound_ge_half`), which is formally proved.
- **Repaired source statements**: Five mathematical discrepancies in `arXiv:2311.12652v1` (the $\chi^2$-DRO sign/mean term in Eq. (5), the Case II time-varying step-size quantifier in Theorems 4.1/D.1, the $B_g < 1$ tracking coefficient in Lemma F.2, the synchronization-step drift jump in Lemma F.4 for state-dependent inner noise, and the momentum stability condition $\beta \le 1$ in Theorems 5.1/F.1 and Lemma F.5/Theorem F.6) are documented with compiling counterexamples and proved repairs in [Formalization Notes](#formalization-notes). Theorem F.6 and the main convergence theorems also generalize past the $I \mid (T - 1)$ restriction (`main.tex` line 929) to hold for every $T > 0$.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2311_12652.lean`](Papers/arxiv_2311_12652/) | Top-level re-export umbrella for the formalization |
| [`Defs.lean`](Papers/arxiv_2311_12652/Defs.lean) | Appendix C vector & empirical-variance lemmas, Hilbert `adjointJacobian` chain rule, CO objectives (`basicCompositeObj`, `fedCompositeObj`, `nonDistCompositeObj`) |
| [`Smoothness.lean`](Papers/arxiv_2311_12652/Smoothness.lean) | `LipAssump`, `StochLipAssump`, `BoundedVarAssump`, `BoundedHeteroAssump`, `phiSmoothConst`, Lemma 3.1 (`isLipschitzSmoothScalar_fedCompositeObj`), `IsEpsStationaryPoint`, complexity defs |
| [`DROReformulation.lean`](Papers/arxiv_2311_12652/DROReformulation.lean) | KL and $\chi^2$ DRO variational dualities on `Convexity.StdSimplex ℝ (Fin m)`, distributed decompositions, repaired $\chi^2$-DRO (`chiSqDRORepairedCompositeObj`), Eq. (5) counterexample |
| [`VanillaFedAvg.lean`](Papers/arxiv_2311_12652/VanillaFedAvg.lean) | Algorithm 1 (Cases I & II), time-varying step-size convergence of Case II (`caseII_converges_for_timeVarying_eta`), Appendix D two-client counterexample (`counterexampleF`, `counterexampleG`) |
| [`VanillaNonConvergence.lean`](Papers/arxiv_2311_12652/VanillaNonConvergence.lean) | Case I & Case II non-convergence invariants and `vanillaFedAvg_nonconvergence` (Theorems 4.1 / D.1) |
| [`StochasticIterates.lean`](Papers/arxiv_2311_12652/StochasticIterates.lean) | Iterated product spaces `(FedDROHistSpace, fedDROHistMeasure)`, Algorithm 2 (`FedDRO`) trajectories, one-step displacement identities, and client-drift unrolling |
| [`StochasticRegularity.lean`](Papers/arxiv_2311_12652/StochasticRegularity.lean) | Inductive `StronglyMeasurable` and $L^2$-`Integrable` regularity for all Algorithm 2 iterates, gradients, drifts, and tracking errors |
| [`StochasticProcess.lean`](Papers/arxiv_2311_12652/StochasticProcess.lean) | Conditional unbiasedness, product-measure orthogonality, minibatch variance bounds, and one-step tracking recursion (`integral_y_tracking_succ_bound`) |
| [`DescentLemmas.lean`](Papers/arxiv_2311_12652/DescentLemmas.lean) | Appendix F Lemmas F.2, F.3, and F.4 (`descent_phi_repaired`, `descent_phi_of_one_le_bg`, `client_drift_bound`, `descent_y_repaired`, `descent_y_of_not_sync`) plus tightened variants |
| [`PotentialDescent.lean`](Papers/arxiv_2311_12652/PotentialDescent.lean) | `IsStateIndepInnerNoise`, `repairedCBeta`, `barLfg`, Lemma F.5 (`descent_potential_repaired`, `descent_potential_stateIndep`), horizon drift sums, Theorem F.6 (`potential_telescope_repaired`, `potential_telescope_stateIndep`) |
| [`RademacherModel.lean`](Papers/arxiv_2311_12652/RademacherModel.lean) | Non-Dirac `rademacherMeasure`, state-dependent (`radNonDeg*`) and additive-noise state-independent (`radAdd*`) two-client models satisfying Assumptions 1–3 with positive variance and heterogeneity |
| [`StochasticCounterexamples.lean`](Papers/arxiv_2311_12652/StochasticCounterexamples.lean) | Genuine `fedDROHistMeasure` counterexamples (`descent_phi_unrepaired_false_of_bg_lt_one`, `descent_y_unrepaired_false_at_sync`, `descent_potential_unrepaired_false_of_beta_gt_one`, `fedDRO_convergence_unrepaired_false_of_beta_gt_one`) |
| [`ModifiedFedAvg.lean`](Papers/arxiv_2311_12652/ModifiedFedAvg.lean) | Exact bridge from Modified FedAvg ($h = 0$) to `fedDROIterates` ($\beta = 1, b_h = b_g = 1$), `modifiedFedAvg_stationarity_bound`, `modifiedFedAvg_convergence` (Theorems 4.2 / E.1), and Appendix D instantiation |
| [`Convergence.lean`](Papers/arxiv_2311_12652/Convergence.lean) | `uniformFinMeasure`, `fedDRORandomOutput`, Theorems 5.1 / F.1 (`fedDRO_convergence_stateIndep`, `fedDRO_convergence_thm5_stateIndep`, `fedDRO_convergence_repaired`, `fedDRO_convergence_thm5_repaired`), deterministic corollary, Corollaries 1 / 3 / 2, and Rademacher non-vacuity |

## Source-to-Lean Correspondence

| Paper Location (`arXiv:2311.12652v1`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 1, Eq. (1) (Basic Compositional Optimization) | `basicCompositeObj` (`Defs.lean`) |
| Sec. 2, Eq. (2) (Federated Compositional Problem) | `globalNonCompObj`, `globalInnerObj`, `fedCompositeObj` (`Defs.lean`) |
| Sec. 2, Remark 1 & App. A.1, Eq. (9) (Comparison with Non-Distributed CO) | `nonDistCompositeObj`, `exists_fedCompositeObj_ne_nonDistCompositeObj` (`Defs.lean`) |
| Sec. 2.1, Eqs. (3)–(5) (General, KL-, and $\chi^2$-DRO Formulations) | `generalDROInnerObj`, `klDROCompositeObj`, `generalDROInnerObj_kl_le`, `generalDROInnerObj_kl_softmax_eq`, `klDROCompositeObj_eq_fedCompositeObj`, `chiSqDRORepairedCompositeObj`, `generalDROInnerObj_chiSq_le_repaired`, `generalDROInnerObj_chiSq_optSimplex_eq_repaired`, `chiSqDRORepairedCompositeObj_eq_fedCompositeObj`, `chiSqDROCompositeObj_unrepaired_counterexample`, `chiSqDROCompositeObj_argmin_counterexample` (`DROReformulation.lean`) |
| Sec. 3, Def. 3.1 (Lipschitzness) & Assump. 1–3 (Lipschitzness, Bounded Variance, Bounded Heterogeneity) | `IsLipschitzSmoothScalar`, `IsLipschitzSmoothVec`, `IsLipschitzFun`, `IsMeanSquaredLipschitz`, `LipAssump`, `StochLipAssump`, `StochLipAssump.toLipAssump`, `BoundedVarAssump`, `BoundedHeteroAssump` (`Smoothness.lean`) |
| Sec. 3, Lemma 3.1 (Lipschitzness of $\Phi$), Defs. 3.2–3.3 ($\epsilon$-stationary point, Sample & Communication Complexity) | `phiSmoothConst`, `isLipschitzSmoothScalar_fedCompositeObj`, `isLipschitzSmoothScalar_fedCompositeObj_of_stoch`, `IsEpsStationaryPoint`, `totalSampleComplexity`, `clientSampleComplexity`, `commRounds` (`Smoothness.lean`) |
| Sec. 4.1, Alg. 1 (Vanilla FedAvg), Eq. (8), Thm. 4.1 & App. D, Thm. D.1 (Vanilla FedAvg: Non-Convergence for CO) | `detLocalGrad`, `vanillaFedAvgStepCaseI`, `vanillaFedAvgStepCaseII`, `caseII_converges_for_timeVarying_eta` (`VanillaFedAvg.lean`), `vanillaFedAvg_nonconvergence` (`VanillaNonConvergence.lean`) |
| Sec. 4.1, Thm. 4.2 & App. E, Thm. E.1 (Modified FedAvg: Convergence for CO) | `modifiedFedAvgStep`, `modifiedFedAvgIter`, `modifiedFedAvg_stationarity_bound`, `modifiedFedAvg_convergence`, `modifiedFedAvg_convergence_fixed_I`, `modifiedFedAvg_converges_on_counterexample` (`ModifiedFedAvg.lean`), `fedDRO_deterministic_convergence` (`Convergence.lean`) |
| Sec. 4.2, Alg. 2 (FedDRO), Eqs. (6)–(7), Step 10 | `localStochGrad`, `localEmbeddingUpdate`, `fedDROHistMeasure`, `fedDROIterates`, `fedDROX`, `fedDROY`, `fedDROBarX`, `fedDROBarY` (`StochasticIterates.lean`), `uniformFinMeasure`, `fedDRORandomOutput` (`Convergence.lean`) |
| Sec. 5, Thm. 5.1 & App. F, Thm. F.1 (Convergence of FedDRO) | `fedDRO_convergence_stateIndep`, `fedDRO_convergence_thm5_stateIndep`, `fedDRO_convergence_repaired`, `fedDRO_convergence_thm5_repaired` (`Convergence.lean`) |
| Sec. 5, Cor. 1 & App. F, Cor. 3 (Local Updates) | `fedDRORateCoeff_eq_inv_sqrt`, `fedDRORateCoeff_le_of_le_quarter`, `fedDRO_localUpdates_stateIndep`, `fedDRO_localUpdates_repaired` (`Convergence.lean`) |
| Sec. 5, Cor. 2 (Sample and Communication Complexities) | `fedDRO_complexity_stateIndep`, `fedDRO_complexity_repaired` (`Convergence.lean`) |
| App. C, Lemmas C.1–C.2 (Sum of Vectors & Empirical Variance Lemmas) | `norm_sum_sq_le_card_mul_sum_norm_sq`, `sum_norm_sub_clientAverage_sq_le` (`Defs.lean`) |
| App. F, Lemmas F.2–F.4 (Descent of $\Phi$, Client Drift, Descent of $y$) | `descent_phi_repaired`, `descent_phi_of_one_le_bg`, `client_drift_bound`, `descent_y_repaired`, `descent_y_of_not_sync` (`DescentLemmas.lean`), `integral_y_tracking_succ_bound_stateIndep` (`PotentialDescent.lean`) |
| App. F, Lemma F.5 (Potential Descent) & Thm. F.6 (Potential Telescoping) | `descent_potential_repaired`, `descent_potential_stateIndep`, `potential_telescope_repaired`, `potential_telescope_stateIndep` (`PotentialDescent.lean`) |

## Formalization Notes

This section records statement discrepancies found in the compiled LaTeX of `arXiv:2311.12652v1` (*FedDRO: Federated Compositional Optimization for Distributionally Robust Learning* by Prashant Khanduri, Chengyin Li, Rafi Ibn Sultan, Yao Qiang, Joerg Kliewer, and Dongxiao Zhu) that are mathematically false as stated under the paper's standing assumptions, together with the compiling counterexamples and sharp repairs formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), as well as three minor technical adjustments.

---

### 1. $\chi^2$-DRO Compositional Reformulation (Section 2.1, Eq. (5))

- **Compiled location**: `main.tex`, Section 2.1, Eq. (5) ($\chi^2$-DRO reformulation, lines 234–237).
- **Discrepancy**: For the uniform $\chi^2$-divergence penalty $D_{\chi^2}(p, \mathbf{1}/m) = \frac{m}{2}\sum_{i=1}^m (p_i - 1/m)^2$, the variational objective $\max_{p \in P_m} \big\{\sum_{i=1}^m p_i \ell_i(x) - \lambda D_{\chi^2}(p, \mathbf{1}/m)\big\}$ attains $\bar{\ell}(x) + \frac{1}{2\lambda m} \sum_{i=1}^m (\ell_i(x) - \bar{\ell}(x))^2 = \frac{1}{2\lambda m}\sum_{i=1}^m \ell_i(x)^2 + \bar{\ell}(x) - \frac{1}{2\lambda}\bar{\ell}(x)^2$ on the interior simplex regime where $\bar{\ell}(x) - \ell_i(x) \le \lambda$ for all $i$. By contrast, Eq. (5) writes $-\frac{1}{2\lambda m}\sum_{i=1}^m \ell_i(x)^2 + \frac{1}{2\lambda}\bar{\ell}(x)^2 = -\frac{1}{2\lambda m}\sum_{i=1}^m (\ell_i(x) - \bar{\ell}(x))^2$, omitting the linear mean term $\bar{\ell}(x)$ and reversing the sign on the empirical variance.
- **Counterexample**: [`chiSqDROCompositeObj_unrepaired_counterexample`](Papers/arxiv_2311_12652/DROReformulation.lean) constructs smooth losses $\ell_0 \equiv 2, \ell_1 \equiv 1$ ($\lambda = 1$, $m = 2$, satisfying $\bar{\ell}(0) - \ell_i(0) \le \lambda$ for all $i$) on `Convexity.StdSimplex ℝ (Fin 2)` where the true inner maximum is $13/8$ (`chiSqDRORepairedCompositeObj`) while Eq. (5) (`chiSqDROCompositeObj`) evaluates to $-1/8$. Moreover, [`chiSqDROCompositeObj_argmin_counterexample`](Papers/arxiv_2311_12652/DROReformulation.lean) ($\ell_0(x) = x_0^2$, $\ell_1(x) = 0$, $\lambda = 1$) shows Eq. (5) is not even minimization-equivalent ($\arg\min_x$-equivalent) to Eq. (3): $x = 0$ is the unique global minimizer of the true $\chi^2$-DRO objective while Eq. (5) attains $-1/8 < 0$ at $x = (1)$.
- **Repair**: [`chiSqDRORepairedCompositeObj`](Papers/arxiv_2311_12652/DROReformulation.lean) (with $h(x) = \frac{1}{2\lambda m}\sum_{i=1}^m \ell_i(x)^2$, $f(y) = y - \frac{y^2}{2\lambda}$, $g(x) = \bar{\ell}(x)$), verified via [`chiSqDRORepairedCompositeObj_eq_add_empVar`](Papers/arxiv_2311_12652/DROReformulation.lean), [`generalDROInnerObj_chiSq_le_repaired`](Papers/arxiv_2311_12652/DROReformulation.lean), [`generalDROInnerObj_chiSq_optSimplex_eq_repaired`](Papers/arxiv_2311_12652/DROReformulation.lean), and [`chiSqDRORepairedCompositeObj_eq_fedCompositeObj`](Papers/arxiv_2311_12652/DROReformulation.lean).

---

### 2. Step-Size Quantifier in Case II Non-Convergence of Vanilla FedAvg (Theorems 4.1 and D.1)

- **Compiled location**: `main.tex`, Section 4.1, Theorem 4.1 (Vanilla FedAvg: Non-Convergence for CO, lines 416–419) and Appendix D, Theorem D.1 (lines 734–737).
- **Discrepancy**: Theorems 4.1 and D.1 assert non-convergence "for any $0 < \eta^t < C_\eta$" for both Cases I and II of Algorithm 1 (Vanilla FedAvg), whereas Appendix D's proof (`main.tex` line 759) assumes a *constant* step size $\eta^t = \eta \in (0, C_\eta)$. Under arbitrary time-varying step sizes $0 < \eta^t < C_\eta$, Case II evaluates exact global gradients $\nabla \Phi(\bar{x}^{sI})$ at the first local step of every communication round $t = sI$ (since $y_k^{sI} = \bar{y}^{sI} = g(\bar{x}^{sI})$). Choosing $\eta^{sI} = \eta_0$ on round-start steps and summably small $\eta^t$ on intermediate local steps $t \not\equiv 0 \pmod I$ guarantees convergence to stationarity on every smooth Lipschitz bounded-below problem instance.
- **Counterexample**: [`caseII_converges_for_timeVarying_eta`](Papers/arxiv_2311_12652/VanillaFedAvg.lean) proves that for *every* smooth Lipschitz bounded-below $K$-client instance ($h = 0$), *every* $I \ge 1$, *every* $C_\eta > 0$, *every* shared initialization, and every $\varepsilon > 0$, there exist strictly positive time-varying step sizes $0 < \eta^t < C_\eta$ driving $\min_{s < S} \|\nabla \Phi(\bar{x}^{sI})\|^2 \le \varepsilon$.
- **Repair**: [`vanillaFedAvg_nonconvergence`](Papers/arxiv_2311_12652/VanillaNonConvergence.lean) formalizes the exact valid statement matching Appendix D's proof: Case I fails to converge for *all* time-varying step-size sequences $0 < \eta^t < 1/22$ from local-embedding initialization, and both Case I and Case II fail to converge for *all constant* step sizes $0 < \eta < 1/22$ from shared initialization.

---

### 3. Function-Descent Tracking-Error Coefficient When $B_g < 1$ (Appendix F, Lemma F.2)

- **Compiled location**: `main.tex`, Appendix F, Lemma F.2 (Descent of $\Phi$, lines 957–967).
- **Discrepancy**: The lemma writes $4 B_g^4 L_f^2 \eta^t$ on $\mathbb{E}\big\|\bar{y}^t - \frac{1}{K}\sum_{k=1}^K g_k(x_k^t)\big\|^2$, whereas the Cauchy-Schwarz/Lipschitz step bounding Term III (`main.tex` lines 1017 and 1025) yields $4 B_g^2 L_f^2 \eta^t$. When $0 < B_g < 1$, we have $B_g^4 < B_g^2$, making the stated coefficient too small.
- **Counterexample**: [`descent_phi_unrepaired_false_of_bg_lt_one`](Papers/arxiv_2311_12652/StochasticCounterexamples.lean) exhibits a smooth 1-client instance ($B_g = 1/10 < 1$) satisfying Assumptions 1–3 on `fedDROHistMeasure` where Lemma F.2 with $4 B_g^4 L_f^2 \eta^0$ fails strictly at $t = 0$.
- **Repair**: [`descent_phi_repaired`](Papers/arxiv_2311_12652/DescentLemmas.lean) proves the sharp bound with coefficient $4 B_g^2 L_f^2 \eta^t$ for all $B_g > 0$ (and [`descent_phi_of_one_le_bg`](Papers/arxiv_2311_12652/DescentLemmas.lean) recovers $4 B_g^4 L_f^2 \eta^t$ when $1 \le B_g$). Downstream constants `repairedCBeta` ($4 \max(B_g^2, B_g^4) L_f^2$) and `barLfg` ($10 L_h^2 + B_f^2 L_g^2 + 40 \max(B_g^2, B_g^4) L_f^2$) in [`PotentialDescent.lean`](Papers/arxiv_2311_12652/PotentialDescent.lean) and [`Convergence.lean`](Papers/arxiv_2311_12652/Convergence.lean) reduce verbatim to the paper's expressions whenever $1 \le B_g$.

---

### 4. Synchronization-Step Drift Jump in Embedding Tracking (Appendix F, Lemma F.4)

- **Compiled location**: `main.tex`, Appendix F, Lemma F.4 (Descent of $y$, lines 1174–1185).
- **Discrepancy**: Lemma F.4 bounds $\mathbb{E}\big\|x_k^{t+1} - x_k^t\big\|^2$ in Term V using $x_k^{t+1} - x_k^t = -\eta^t \nabla \Phi_k(x_k^t; \bar{\xi}_k^t)$ (`main.tex` line 1212). While this identity holds on non-synchronization steps $(t+1) \bmod I \neq 0$, at every synchronization step $(t+1) \bmod I = 0$ with $I > 1$ the server reset sets $x_k^{t+1} = \bar{x}^{t+1} = \bar{x}^t - \eta^t \frac{1}{K}\sum_{m=1}^K \nabla \Phi_m(x_m^t; \bar{\xi}_m^t)$, contributing an unscaled client-drift term $(x_k^t - \bar{x}^t)$ whenever the inner stochastic noise $g_k(x; \zeta) - g_k(x)$ depends on $x$.
- **Counterexample**: [`descent_y_unrepaired_false_at_sync`](Papers/arxiv_2311_12652/StochasticCounterexamples.lean) constructs a non-degenerate state-dependent 2-client Rademacher model (`radSync*`) satisfying Assumptions 1–3, $B_g = 1 \ge 1$, $T = 800 \ge T_{\mathrm{th}}$, and $\beta \in (0, 1)$, proving that the unrepaired Lemma F.4 inequality fails strictly at synchronization round $t + 1 = I = 11$.
- **Repair**: [`descent_y_repaired`](Papers/arxiv_2311_12652/DescentLemmas.lean) establishes the complete one-step bound incorporating the synchronization-round indicator `if (t + 1) % I = 0 then 2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 / (b_g * K ^ 2) * DSum_t else 0`, while [`descent_y_of_not_sync`](Papers/arxiv_2311_12652/DescentLemmas.lean) recovers Lemma F.4 verbatim when $(t + 1) \bmod I \neq 0$. Moreover, under state-independent inner stochastic noise [`IsStateIndepInnerNoise`](Papers/arxiv_2311_12652/PotentialDescent.lean) ($g_k(x_1; \zeta) - g_k(x_1) = g_k(x_2; \zeta) - g_k(x_2)$), the estimator increment cancels without bounding $\|x_k^{t+1} - x_k^t\|^2$ ([`integral_y_tracking_succ_bound_stateIndep`](Papers/arxiv_2311_12652/PotentialDescent.lean)), yielding the paper's verbatim Theorems 5.1, F.1, F.6, and Corollaries 1–3 for all $I \ge 1$ ([`fedDRO_convergence_thm5_stateIndep`](Papers/arxiv_2311_12652/Convergence.lean), [`fedDRO_complexity_stateIndep`](Papers/arxiv_2311_12652/Convergence.lean)). For arbitrary state-dependent inner noise, [`fedDRO_convergence_thm5_repaired`](Papers/arxiv_2311_12652/Convergence.lean) retains the $O((I - 1)^2 / (I \sqrt{|b| K T}))$ synchronization-step tracking correction (which vanishes at $I = 1$, yielding [`fedDRO_complexity_repaired`](Papers/arxiv_2311_12652/Convergence.lean)).

---

### 5. Missing Momentum Stability Condition $\beta \le 1$ (Theorems 5.1, F.1, F.6, and Lemma F.5)

- **Compiled location**: `main.tex`, Section 5, Theorem 5.1 (Convergence of FedDRO, lines 536–547); Appendix F, Theorem F.1 (lines 932–946), Lemma F.5 (Potential Descent, lines 1262–1275), and Theorem F.6 (Potential Telescoping, lines 1295–1309).
- **Discrepancy**: Setting $\beta = c_\beta \eta$ with $c_\beta = 4 B_g^4 L_f^2$ and $\eta = \sqrt{|b| K / T}$, the horizon condition $T \ge T_{\mathrm{th}}$ enforces $\eta \le \eta_{\mathrm{Bd1}}$ and $\eta \le \eta_{\mathrm{Bd2}}$ (as well as $\eta \le (3 I \sqrt{24 L_h^2 + 24 B_f^2 L_g^2})^{-1}$), which do not imply $\beta = c_\beta \eta \le 1$ when $L_f$ and $B_g$ are large. Lemma F.5's cancellation steps require both $(1 - \beta)^2 \le 1 - \beta$ and $(1 - \beta)^2 \le 1$, which hold only when $0 \le \beta \le 1$. When $\beta > 1$, the momentum tracker oscillates with amplification factor $|1 - \beta|$.
- **Counterexamples**: Both [`descent_potential_unrepaired_false_of_beta_gt_one`](Papers/arxiv_2311_12652/StochasticCounterexamples.lean) ($\beta = 10 > 1$, $T = 1600 \ge T_{\mathrm{th}}$, with all stated step-size bounds satisfied) and [`fedDRO_convergence_unrepaired_false_of_beta_gt_one`](Papers/arxiv_2311_12652/StochasticCounterexamples.lean) ($\beta = 2 > 1$, $T = 4 \times 10^8 \ge T_{\mathrm{th}}$, where $\bar{y}^t$ enters a period-2 oscillation at critical points of $f$ and freezes $\bar{x}^t$ at $\|\nabla \Phi(\bar{x}^t)\|^2 = 1$) show strict violation of Lemma F.5, Theorem F.6, Theorem F.1, and Theorem 5.1 when $\beta \le 1$ is omitted.
- **Repair**: Imposing $c_\beta \eta \le 1$ (equivalently $T \ge \mathrm{fedDROBetaThresh}(|b|, K, B_g, L_f) = c_\beta^2 |b| K$) in [`PotentialDescent.lean`](Papers/arxiv_2311_12652/PotentialDescent.lean) and [`Convergence.lean`](Papers/arxiv_2311_12652/Convergence.lean).

---

### 6. Minor Technical Adjustments

- **Missing square in Lemma F.3 (`client_drift_bound`)**: In Appendix F, Lemma F.3, the left-hand side of the client-drift bound in the source preprint omits the square on $\|x_k^t - \bar{x}^t\|$. The formalization (`client_drift_bound` in [`DescentLemmas.lean`](Papers/arxiv_2311_12652/DescentLemmas.lean)) restores the square $\|x_k^t - \bar{x}^t\|^2$ to match Term IV and the proof in Appendix F.
- **0-indexed uniform sampling in Algorithm 2, Step 10 (`fedDRORandomOutput`)**: Algorithm 2, Step 10 writes $a(T) \sim \mathcal{U}\{1,\ldots,T\}$, whereas the iterates $x_k^t$ are 0-indexed ($t = 0,\ldots,T-1$) and the convergence proof sums over $t = 0,\ldots,T-1$. The formalization (`uniformFinMeasure`, `fedDRORandomOutput` in [`Convergence.lean`](Papers/arxiv_2311_12652/Convergence.lean)) samples $a(T) \sim \mathcal{U}\{0,\ldots,T-1\}$ to match the proof.
- **Tightened $B_f^2 L_g^2$ coefficient in `barLfg` vs. Theorem F.6**: In Appendix F, Theorem F.6, the constant $\bar{L}_{fg}$ has coefficient $20 B_f^2 L_g^2$ (preserved in `potential_telescope_repaired_thm7` and `potential_telescope_stateIndep_thm7`). In `barLfg` and the non-`_thm7` variants (`potential_telescope_repaired`, `potential_telescope_stateIndep` in [`PotentialDescent.lean`](Papers/arxiv_2311_12652/PotentialDescent.lean)), this coefficient is tightened to $1 \cdot B_f^2 L_g^2$.
