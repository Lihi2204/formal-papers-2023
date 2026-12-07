# Robust Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers (`arXiv:2311.13219v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2311.13219v1** (*Robust Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers*, Gao Huang, Song Li, Hang Xu, `2023-11-22`), verified inside `namespace Papers.arxiv_2311_13219` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Robust Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers*
- **Author(s)**: Gao Huang, Song Li, Hang Xu
- **Copyright**: Copyright © 2023 Gao Huang, Song Li, Hang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.13219 (`arXiv:2311.13219v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Source text**: `Adversarial_PhaseLift.tex` (1,501 compiled lines up to `\end{document}`, `arXiv:2311.13219v1`).
- **Verification scope**: Formalizes all compiled mathematical definitions, propositions, lemmas, corollaries, and theorems in Sections 1–6.1 and Appendix A (`Proposition 1`, `Lemmas 1–12`, `Corollary 1`, `Theorems 1–4`) inside `namespace Papers.arxiv_2311_13219` with zero `sorry`s, together with non-vacuity witnesses (`theorem1_nonvacuous_witness`, `theorem2_nonvacuous_witness`, `theorem3_nonvacuous_witness`) and explicit Lean counterexamples and repaired statements documented in [Formalization Notes](#formalization-notes). Sections 6.2 and 7 report empirical numerical simulations (`Figpr11` and `Fig_successrate`) rather than mathematical theorems.
- **Canonical shared carriers**: Uses `Mathlib` matrices, Euclidean inner product spaces, Gaussian and Lebesgue measures, modified Bessel functions (`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`), Orlicz $\psi_1/\psi_2$ norms (`PaperLib.Probability.Moments.OrliczPsiNorm`, `ExpPowerOrlicz`), Hermite covariance and Gaussian Mills ratios (`HermiteCovariance`, `MillsRatio`), empirical CDF concentration (`EmpiricalCdf`), sub-Gaussian covariance/RIP machinery (`SubgaussianMatrixRIP`), singular subspace / trace-norm inequalities (`SingularSubspacePerturbation`, `DaySo`), Cantelli/Rosenthal inequalities (`Cantelli`, `Rosenthal`), and `TauCeti` Rademacher/Gaussian/$\chi^2$/quantile/covering modules.

## Source Statement Correspondence

| Source item (`Adversarial_PhaseLift.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §1, §3 Robust-PhaseLift & observation equation | `Defs.lean` | `IsRobustPhaseLiftMinimizer`, `IsRobustPhaseLiftSuboptimal`, `rankOneLift`, `symOuter`, `measureOp`, `measureAdjoint`, `projTangent`, `projTangentPerp` |
| §3 Def ($\ell_1/\ell_2$-RIP, L294) & Def $s$-ROBC | `Defs.lean` | `HasL1L2RIP`, `HasUpperNuclearRIP`, `HasPSDUpperNuclearRIP`, `HasROBCOn`, `HasROBC`, `HasTangentROBC` |
| §2 Theorem 1 (`Adversarial_PhaseLift.tex:239`) Exact noiseless recovery | `MainResults.lean` | `theorem1_exact_recovery`, `theorem1_nonvacuous_witness` |
| §2 Theorem 2 (`Adversarial_PhaseLift.tex:249`) Stable recovery (repaired eigenvector bounds) | `MainResults.lean`, `TruncatedMoments.lean` | `theorem2_stable_recovery`, `theorem2_nonvacuous_witness`, `not_unconditional_eigenvector_min_bound`, `theorem2_erratum_nonvacuous_witness`, `leadingEigenvectorEstimate_error_le_min` |
| §2 Theorem 3 (`Adversarial_PhaseLift.tex:278`) & §6.1 Failure above $s^*$ | `RecoveryImpossibility.lean` | `theorem3_counterexample_recovery_failure`, `theorem3_boundary_dim_one`, `theorem3_boundary_zero_signal`, `theorem3_nonvacuous_witness` |
| §3.1 Lemma 1 (`Adversarial_PhaseLift.tex:359`) PDF of $Z_\rho = XY$ and $\rho \to \pm 1$ limits | `GaussianProduct.lean`, `BalanceFunction.lean` | `corrProdRV`, `corrGaussianProdPDF`, `map_corrProdRV_bivariateStdGaussian`, `tendsto_corrGaussianProdPDF_nhdsLT_one`, `tendsto_corrGaussianProdPDF_nhdsGT_neg_one` |
| §3.1 Lemma 2 (`Adversarial_PhaseLift.tex:398`) PDF of $|Z_\rho|$ | `GaussianProduct.lean` | `absCorrProdRV`, `absCorrGaussianProdPDF`, `map_absCorrProdRV_bivariateStdGaussian`, `nullSingletonClass_map_absCorrProdRV` |
| §3.1 Def. 3 (`Adversarial_PhaseLift.tex:408–422`, Eq. (10)) CDF, balance & minimum balance function | `BalanceFunction.lean` | `absCorrGaussianProdCDF`, `absCorrGaussianProdQuantile`, `balanceH1`, `balanceH2`, `balanceFun`, `scaledBalanceFun`, `minBalanceFun` |
| §3.1 Proposition 1(a)–(d) (`Adversarial_PhaseLift.tex:425`) & App. A.2 | `CriticalOutlierRatio.lean`, `CriticalOutlierRatioBounds.lean` | `minBalanceFun_zero`, `minBalanceFun_one`, `strictAntiOn_minBalanceFun`, `continuousOn_minBalanceFun`, `exists_lipschitz_minBalanceFun_on_Icc`, `not_exists_global_lipschitz_minBalanceFun`, `criticalOutlierRatio`, `minBalanceFun_eq_zero_iff`, `exists_linear_lower_bound_minBalanceFun`, `exists_rho_balanceFun_criticalOutlierRatio_eq_zero`, `criticalOutlierRatio_lt_three_twentieths`, `exists_outlierRatio_gt_criticalOutlierRatio_balanceFun_one_pos`, `one_tenth_lt_criticalOutlierRatio`, `criticalOutlierRatio_lt_thirteen_hundredths` |
| §3.2 Theorem 4 (`Adversarial_PhaseLift.tex:450`) Uniform $s$-ROBC on bilinear cone | `ROBCConcentration.lean` | `thm4SampleConst`, `thm4RateConst`, `theorem4_robc` |
| §3.2 Corollary 1 (`Adversarial_PhaseLift.tex:461`) Outlier-free $\ell_1/\ell_2$ lower bound | `ROBCConcentration.lean` | `cor1SampleConst`, `cor1RateConst`, `corollary1_cone_l1_lower_bound` |
| §3.2 Lemma 3 (`Adversarial_PhaseLift.tex:473`) Fixed-matrix partial $\ell_1$ concentration | `ROBCConcentration.lean` | `lemma3RateConst`, `lemma3_fixed_symOuter_robc_parts`, `lemma3_fixed_symOuter_robc_diff` |
| §4 Lemma 4 (`Adversarial_PhaseLift.tex:744`) & §4.1–4.3 Uniform dual certificate | `DualCertificatePerp.lean`, `DualCertificateTangent.lean`, `DualCertificate.lean`, `DualCertificateCounterexample.lean` | `dualCert_perp_posDef_fixed_unit`, `dualCert_tangent_frob_fixed_unit`, `lemma4_dual_certificate`, `lemma4_dual_certificate_of_le_half`, `lemma4_literal_linear_delta_counterexample` |
| §4.1 Lemma 5 (`Adversarial_PhaseLift.tex:810`) & App. A.4 Rademacher–Wishart norm | `RademacherWishart.lean` | `lemma5SampleConst`, `lemma5RateConst`, `lemma5_rademacher_wishart_spectralNorm`, `lemma5_rademacher_wishart_finset` |
| §5.1 Lemma 6 (`Adversarial_PhaseLift.tex:985`) Deterministic core recovery | `CoreRecovery.lean` | `lemma6_core_recovery`, `lemma6_core_recovery_of_hasPSDUpperNuclearRIP`, `deterministic_recovery_of_robc_and_dualCertificate`, `exact_recovery_of_robc_and_dualCertificate` |
| §5.1 Lemma 7 (`Adversarial_PhaseLift.tex:1006`) Norm-cone inequality | `CoreRecovery.lean` | `lemma7_norm_cone_bound`, `lemma7_norm_cone_bound_of_hasPSDUpperNuclearRIP` |
| §6.1 Lemma 8 (`Adversarial_PhaseLift.tex:1141`) Converse fixed-matrix upper bound | `ROBCConcentration.lean` | `lemma12Const`, `lemma12_fixed_symOuter_upper_exact_card`, `lemma12_fixed_symOuter_upper` |
| App. A.1 Lemma 9 (`Adversarial_PhaseLift.tex:1239`) Empirical quantile concentration | `AuxiliaryConcentration.lean` | `lemma8_quantile_weak_concentration`, `lemma8_quantile_strict_of_noAtoms`, `lemma8_strict_counterexample_dirac` |
| App. A.1 Lemma 10 (`Adversarial_PhaseLift.tex:1247`) Sub-exponential Bernstein inequality | `AuxiliaryConcentration.lean` | `bernsteinSubexpConst`, `lemma9_bernstein_subexponential`, `lemma9_bernstein_subexponential_centered` |
| App. A.1 Lemma 11 (`Adversarial_PhaseLift.tex:1258`) Isotropic sub-Gaussian covariance | `AuxiliaryConcentration.lean` | `covSubgaussianConstC`, `covSubgaussianConstc`, `lemma10_subgaussian_isotropic_covariance`, `lemma10_stdGaussian_covariance`, `lemma10_literal_gaussian_counterexample` |
| App. A.1 Lemma 12 (`Adversarial_PhaseLift.tex:1269`) Upper nuclear-norm RIP | `AuxiliaryConcentration.lean` | `upperNuclearRIPConstC`, `upperNuclearRIPConstc`, `lemma11_upperNuclearRIP`, `measureL1_posSemidef_le_of_fixed`, `lemma11_literal_rate_counterexample` |

## Module Architecture

The package exposes 17 concrete modules directly inside `Papers/arxiv_2311_13219/` (with no umbrella `.lean` file):

1. `Defs.lean` — PhaseLift carriers, tangent projections, measurement operators, RIP, and $s$-ROBC.
2. `CoreRecovery.lean` — deterministic cone reduction, subgradient pairing, and Lemmas 6 & 7.
3. `GaussianProduct.lean` — correlated normal product laws (Lemmas 1 & 2), moments, and $\psi_1$ Orlicz bounds.
4. `BalanceFunction.lean` — $\rho \to \pm 1$ density limits, CDF $F_\rho$, quantile $F_\rho^{-1}$, and balance functions $H_1, H_2, H, \mathcal{H}^*$.
5. `CriticalOutlierRatio.lean` — Proposition 1(a)–(d), local Lipschitz repair + $s_1 = 0$ counterexample, unique root $s^* < 3/20$, and $s^* < s_0 < s_{\rho=1}$ separation.
6. `CriticalOutlierRatioBounds.lean` — sharper quantitative rational enclosure `1 / 10 < criticalOutlierRatio < 13 / 100` (`0.10 < s* < 0.13`).
7. `AuxiliaryConcentration.lean` — Gaussian/Rademacher product measures and Auxiliary Lemmas 9–12 (with Dirac and $\chi^2$ counterexamples).
8. `ROBCAlgebra.lean` — unit-sphere scaling, threshold variational inequalities, and sphere-covering nuclear-norm perturbation.
9. `TruncatedMoments.lean` — truncated Gaussian moments $\alpha_0, \beta_0, \eta_0$, dual-certificate structure, and leading-eigenvector error bounds.
10. `ROBCConcentration.lean` — Lemma 3, Lemma 8 (`lemma12_*`), Theorem 4, and Corollary 1.
11. `RademacherWishart.lean` — subset restrictions, exact Eq. (23) expectation, and Lemma 5.
12. `DualCertificatePerp.lean` — Section 4.1 $T^\perp$ positive definiteness via isotropic truncated completion.
13. `DualCertificateTangent.lean` — Section 4.2 tangent Frobenius concentration with quadratic-in-$\Delta$ scaling.
14. `DualCertificate.lean` — Section 4.3 sphere-covering dual certificate and Lemma 4.
15. `DualCertificateCounterexample.lean` — fourth-moment Rosenthal / Paley–Zygmund counterexample to linear-in-$\Delta$ Lemma 4.
16. `MainResults.lean` — measurability of uniform cone events, Theorems 1 & 2, large-noise refutation, and non-vacuity witnesses.
17. `RecoveryImpossibility.lean` — Theorem 3 counterexample, $n = 1$ and $x_0 = 0$ boundary witnesses, and non-vacuity witness.

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2311_13219.MainResults Papers.arxiv_2311_13219.RecoveryImpossibility Papers.arxiv_2311_13219.CriticalOutlierRatioBounds Papers.arxiv_2311_13219.DualCertificateCounterexample
lake exe axioms --module Papers.arxiv_2311_13219.MainResults --module Papers.arxiv_2311_13219.RecoveryImpossibility --module Papers.arxiv_2311_13219.CriticalOutlierRatioBounds --module Papers.arxiv_2311_13219.DualCertificateCounterexample
```

## Formalization Notes

This note records verified discrepancies between literal statements in `arXiv:2311.13219v1` (`Adversarial_PhaseLift.tex`) and the corresponding Lean 4 theorems in `Papers.arxiv_2311_13219`, together with compiled Lean counterexamples and repaired statements.

1. **Proposition 1(c) (`Adversarial_PhaseLift.tex:434`) and Corollary 1 proof (`Adversarial_PhaseLift.tex:461,693`) — local vs. global Lipschitz bound for $\mathcal{H}^*$**
   - *Source statement*: Proposition 1(c) asserts a global Lipschitz constant $L_0 > 0$ such that $\mathcal{H}^*(s_1) - \mathcal{H}^*(s_2) \le L_0(s_2 - s_1)$ for all $0 \le s_1 \le s_2 \le 1$, and the proof of Corollary 1 evaluates this bound at $s_1 = 0$.
   - *Counterexample*: `not_exists_global_lipschitz_minBalanceFun` (`CriticalOutlierRatio.lean`) proves that no such global $L_0 > 0$ exists on $[0, 1]$, because at $s_1 = 0$ the quantile $F_\rho^{-1}(1 - s)$ diverges as $s \to 0^+$ and the difference quotient $(\mathcal{H}^*(0) - \mathcal{H}^*(s)) / s$ is unbounded.
   - *Repair*: `minBalanceFun_sub_le_of_ge` and `exists_lipschitz_minBalanceFun_on_Icc` prove the Lipschitz bound on every compact subinterval $[\delta, 1]$ with $\delta > 0$ (explicit constant $2\sqrt{2}/\delta$). Corollary 1 (`corollary1_cone_l1_lower_bound` in `ROBCConcentration.lean`) holds as stated and is proved directly at $s = 0$ using untruncated sub-exponential Bernstein concentration and unit-sphere covering.

2. **Appendix A.1 Lemma 9 (`Adversarial_PhaseLift.tex:1239`) — atomless hypothesis for strict empirical quantile bounds**
   - *Source statement*: Asserts the strict two-sided inequality $F^{-1}(\eta - \epsilon) < \widehat{F}^{-1}(\eta) < F^{-1}(\eta + \epsilon)$ with probability at least $1 - 4 e^{-2 m \epsilon^2}$ for *any* distribution function $F$ on $\mathbb{R}$.
   - *Counterexample*: `lemma8_strict_counterexample_dirac` (`AuxiliaryConcentration.lean`) shows that for the Dirac point mass $Q = \delta_0$, $m = 16$, $\eta = 1/2$, and $\epsilon = 1/4$, every quantile equals $0$, so the strict-inequality event is empty (probability $0 < 1 - 4 e^{-2}$).
   - *Repair*: `lemma8_quantile_weak_concentration` proves the weak inequalities $F^{-1}(\eta - \epsilon) \le \widehat{F}^{-1}(\eta) \le F^{-1}(\eta + \epsilon)$ for every distribution $Q$, and `lemma8_quantile_strict_of_noAtoms` proves the strict inequalities under `[NullSingletonClass Q]` (which holds for the correlated product laws $|Z_\rho|$ by `nullSingletonClass_map_absCorrProdRV`).

3. **Appendix A.1 Lemma 11 (`Adversarial_PhaseLift.tex:1258`) — explicit constants in Gaussian covariance concentration**
   - *Source statement*: The specialization at line 1265 states that when the rows of $A \in \mathbb{R}^{N \times n}$ are i.i.d. standard normal, $\|N^{-1} A^{\mathsf{T}} A - I\| \le \max(\delta, \delta^2)$ holds for $\delta = \sqrt{n/N} + t/\sqrt{N}$ ($C = 1$) with probability at least $1 - 2 e^{-t^2/2}$.
   - *Counterexample*: `lemma10_literal_gaussian_counterexample` (`AuxiliaryConcentration.lean`) sets $N = 100$, $n = 1$, and $t = 6$ ($\delta = 7/10$) and uses lower tail estimates on $\chi^2(100)$ to prove that the probability is strictly less than $1 - 2 e^{-18}$.
   - *Repair*: `lemma10_subgaussian_isotropic_covariance` and `lemma10_stdGaussian_covariance` establish the general isotropic sub-Gaussian covariance bound using explicit positive constants `covSubgaussianConstC K` and `covSubgaussianConstc K`.

4. **Appendix A.1 Lemma 12 (`Adversarial_PhaseLift.tex:1269`) — quadratic vs. linear $\delta$-dependence in upper nuclear-norm RIP**
   - *Source statement*: States that for $\delta \in (0, 1/2)$ and $m \ge 20 \delta^{-2} n$, $m^{-1} \|\mathcal{A}(X)\|_1 \le (1 + \delta) \|X\|_1$ holds for all symmetric $X$ with probability at least $1 - 2 e^{-m\delta/8}$.
   - *Counterexample*: `lemma11_literal_rate_counterexample` (`AuxiliaryConcentration.lean`) evaluates at $n = 1$, $\delta = 1/4$, and $m = 640 \ge 20 \delta^{-2} n = 320$, showing via $\chi^2(640)$ tail bounds that the probability is strictly below $1 - 2 e^{-640 \cdot (1/4) / 8} = 1 - 2 e^{-20}$.
   - *Repair*: `lemma11_upperNuclearRIP` proves the bound for $\delta \in (0, 1]$ with calibrated sample constant `upperNuclearRIPConstC` and the standard quadratic tail exponent `-upperNuclearRIPConstc * m * δ^2` (matching Candès–Strohmer–Voroninski 2013, Theorem 2.3).

5. **Section 4 Lemma 4 (`Adversarial_PhaseLift.tex:744`) and Section 4.2 (`Adversarial_PhaseLift.tex:852-943`) — quadratic vs. linear $\Delta$-scaling for dual certificates**
   - *Source statement*: Section 4.2 bounds $\|Y_T\|_F^2 \le 2\Delta/3$ under $m \ge C \Delta^{-1} n$ with failure probability $5 e^{-c m \Delta}$ (lines 853, 861, 890, 940), and omits taking the square root in Lemma 4 (`\|Y_T\|_F \le \Delta`), stating sample complexity $m \ge C \max(\lambda^{-2}, \Delta^{-1}) \ln(\min(\lambda,\Delta)^{-1}) n$ and success probability $1 - 6 e^{-c_0 m \lambda^2} - 5 e^{-c_0 m \Delta}$.
   - *Counterexample*: Using fourth-moment Rosenthal and Paley–Zygmund anti-concentration at $n = 1$, $S = \emptyset$, $u_0 = ![1]$, `lemma4_literal_linear_delta_counterexample` (`DualCertificateCounterexample.lean`) proves that for every $C, c_0 > 0$ there exist $m = k^4$ and $\Delta = 1/(40 k^2)$ satisfying both $C \Delta^{-1} \le m$ and $C \Delta^{-1} \max(1, \ln(\Delta^{-1})) \le m$ for which the Section 4.2 dual-certificate matrix $Y = \mathrm{dualCertMatrix}$ obeys $\mathbb{P}(\|Y_T\|_F \le \Delta) < 1 - 5 e^{-c_0 m \Delta}$.
   - *Repair*: `dualCert_tangent_frob_fixed_unit` (`DualCertificateTangent.lean`) and `lemma4_dual_certificate` (`DualCertificate.lean`) prove the repaired quadratic-in-$\Delta$ sample complexity (`max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + log (min lam Δ)⁻¹)`) and tail probability `1 - 6 exp (-dualCertRateConst * m * lam^2) - 5 exp (-dualCertRateConst * m * Δ^2)`. Because Theorems 1 and 2 select $\Delta = \Theta(\gamma)$, the main recovery sample complexity $m \gtrsim \gamma^{-2}\ln(\gamma^{-1}) n$ and failure bound $O(e^{-c m \gamma^2})$ remain unchanged.

6. **Section 2 Theorem 2 (`Adversarial_PhaseLift.tex:249-263`) — bounded-SNR regime for the leading-eigenvector `min` bound**
   - *Source statement*: States unconditionally for all $x_0 \in \mathbb{R}^n$ and all $\omega \in \mathbb{R}^m$ that the leading-eigenvector estimate $\hat{x}$ satisfies $\min_{k \in \{0,1\}} \|\hat{x} - (-1)^k x_0\|_2 \le (C_1/\gamma + C_2) \min(\|x_0\|_2, \|\omega\|_1 / (m \|x_0\|_2))$.
   - *Counterexample*: When $\|\omega\|_1 / m$ grows arbitrarily large relative to $\|x_0\|_2^2$, $\min(\|x_0\|_2, \|\omega\|_1 / (m\|x_0\|_2)) \le \|x_0\|_2$ stays bounded while $\|\hat{x} - \pm x_0\|_2$ grows without bound (and at $x_0 = 0$, $\|\omega\|_1 / (m \|x_0\|_2)$ is undefined). Under the full Theorem 2 Gaussian/Rademacher ensemble (`phaseLiftJointMeasure m n`) and arbitrary standing parameters (`0 ≤ s`, `0 < γ`, `s + 2γ ≤ s*`, `|S| ≤ s m`, `m ≥ thm2SampleConst * (log γ⁻¹ / γ²) * n`, and any `x₀ ≠ 0`), `not_unconditional_eigenvector_min_bound` (`MainResults.lean`, together with `theorem2_erratum_nonvacuous_witness` at `n = 2`, nonempty `S`) proves that for every `C_bound > 0`, with probability `1` there exist sparse outlier $\eta$ supported on $S$ (nonzero on $S$ with $\varepsilon_i \eta_i = |\eta_i|$), dense noise $\xi$, and an exact global Robust-PhaseLift minimizer $\widehat{X}$ violating the unrestricted `min` bound.
   - *Repair*: `theorem2_stable_recovery` (`MainResults.lean`) proves simultaneously: (i) the unconditional Frobenius matrix error bound $O(\|\xi\|_1 / m)$, (ii) the unconditional two-regime vector bound $\min(\|\hat{x} - x_0\|_2, \|\hat{x} + x_0\|_2) \le 4\sqrt{K_{\mathrm{err}} \|\xi\|_1 / m}$, (iii) for $x_0 \neq 0$, the linear signal-normalized bound $4 K_{\mathrm{err}} \|\xi\|_1 / (m \|x_0\|_2)$, and (iv) under the bounded-SNR hypothesis $x_0 \neq 0$ and $\|\xi\|_1 / m \le K_{\mathrm{err}} \|x_0\|_2^2$ (where $K_{\mathrm{err}} = \mathrm{thm2ErrC1}/\gamma + \mathrm{thm2ErrC2}$), the stated `min` bound $4 K_{\mathrm{err}} \min(\|x_0\|_2, \|\xi\|_1 / (m \|x_0\|_2))$.

7. **Section 2 Theorem 3 (`Adversarial_PhaseLift.tex:278`) and Section 6.1 (`Adversarial_PhaseLift.tex:1136-1208`) — non-degeneracy hypotheses and scaling factor $m$**
   - *Source statement*: States recovery failure for any $x_0 \in \mathbb{R}^n$ and any $s > s^* + 2\gamma$ without restricting $n \ge 2$, $x_0 \neq 0$, or $s < 1$; in Section 6.1 (lines 1200–1205), omits a factor of $m$ when bounding $\|\mathcal{A}(H_{T^\perp})\|_1 \le 2 m \|H_{T^\perp}\|_1$ (writing $2 \|H_{T^\perp}\|_1$) while setting $\alpha = 2 / \sqrt{m r_0 \gamma}$.
   - *Boundary counterexamples*: In `RecoveryImpossibility.lean`, `theorem3_boundary_dim_one` ($n = 1$) and `theorem3_boundary_zero_signal` ($x_0 = 0$) prove that there exists $s_1 \in (s^*, 3/20)$ strictly above the critical outlier ratio at which `rankOneLift x₀` remains the unique global Robust-PhaseLift minimizer with high probability even against arbitrary non-Rademacher sparse outliers (reflecting the strict separation $s^* < s_0 < s_{\rho = 1}$ proved in `exists_outlierRatio_gt_criticalOutlierRatio_balanceFun_one_pos`). Moreover, $s < 1$ is needed so that $\lfloor s m \rfloor \ge 1$ and $S^c$ is nondegenerate.
   - *Repair*: `theorem3_counterexample_recovery_failure` (`RecoveryImpossibility.lean`) states explicitly $2 \le n$, $x_0 \neq 0$, and $s \in (s^* + 2\gamma, 1)$, and uses the corrected dimension-free scaling $\alpha = 2 / \sqrt{r_0 \gamma}$ (`p_thm3_loss_strict`), restoring the strict gap $-(1/2) m r_0 \gamma < 0$ for all $m \ge 1$.

8. **Section 3.1 Proposition 1(d) (`Adversarial_PhaseLift.tex:439`) — numerical constants $s^* \approx 0.1185$ and $\rho^* = 0.795$**
   - *Source statement*: States from 3D numerical plots that the unique root satisfies $s^* \approx 0.1185$ and $H(\rho^*, s^*) = 0$ at $\rho^* = 0.795$.
   - *Formalization*: `CriticalOutlierRatio.lean` and `MainResults.lean` define `criticalOutlierRatio` rigorously as the unique root of `minBalanceFun` on $[0, 1]$, prove existence of $\rho \in [0, 1]$ with `balanceFun ρ criticalOutlierRatio = 0` (`exists_rho_balanceFun_criticalOutlierRatio_eq_zero`), prove the explicit slope lower bound `robcSlopeConst > 0` (`exists_linear_lower_bound_minBalanceFun`), and prove the initial rational enclosure `1 / 10^6 ≤ criticalOutlierRatio < 3 / 20` (`criticalOutlierRatio_ge_one_div_million`, `criticalOutlierRatio_lt_three_twentieths`); `CriticalOutlierRatioBounds.lean` refines this to `1 / 10 < criticalOutlierRatio < 13 / 100` (`one_tenth_lt_criticalOutlierRatio`, `criticalOutlierRatio_lt_thirteen_hundredths`) bracketing $s^* \approx 0.1185$ without asserting the informal 4-digit decimal approximations.
