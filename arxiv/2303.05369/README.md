# Data-Dependent Generalization Bounds via Variable-Size Compressibility (`arXiv:2303.05369v3`)

Complete Lean 4 formalization of Milad Sefidgaran and Abdellatif Zaidi, *Data-Dependent Generalization Bounds via Variable-Size Compressibility* (`arXiv:2303.05369v3`, *IEEE Transactions on Information Theory*, 2024).

## Source & Attribution

- **Title**: *Data-Dependent Generalization Bounds via Variable-Size Compressibility*
- **Author(s)**: Milad Sefidgaran, Abdellatif Zaidi
- **Copyright**: Copyright © 2024 Milad Sefidgaran, Abdellatif Zaidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05369 (`arXiv:2303.05369v3`); DOI: https://doi.org/10.1109/tit.2024.3414266; *IEEE Transactions on Information Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes all mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and proofs in Sections 1–4, Appendices A–C, and Appendix E of `Arxiv_Final_Single_Column.tex` (`arXiv:2303.05369v3`). Empirical plots and experimental protocol descriptions in Section 5 (Experiments) and Appendix D (Experimental Details, Figure 1) contain no mathematical theorems and are out of scope.
- Mathematical discrepancies and convention clarifications identified during formalization are documented with compiling counterexamples and repaired statements under `## Formalization Notes` below.

## Module Map

Root export module: [`Papers/arxiv-2303.05369.lean`](Papers/arxiv_2303_05369/) (`namespace Papers.«arxiv-2303.05369»`).

1. [`Papers/arxiv-2303.05369/Defs.lean`](Papers/arxiv_2303_05369/Defs.lean) — Problem setup (Section 1.1): population/empirical risk, generalization error, trajectory generalization error, $\mathcal{G}_X^\delta(P)$, $\mathcal{S}_X(g)$, variational functionals $\mathfrak{T}$ and $\mathfrak{T}_R$, and rate-distortion functions $R_{Q_{S,W}}(\epsilon)$ and $R(\delta, \epsilon)$.
2. [`Papers/arxiv-2303.05369/Compressibility.lean`](Papers/arxiv_2303_05369/Compressibility.lean) — Section 2 & Appendix C: fixed-size compressibility (Definition 1), variable-size compressibility (Definition 2), variable-size compressibility generalization bound (Theorem 1), repaired type-covering theorem (Theorem 2), and prior-KL equivalence (Section 2).
3. [`Papers/arxiv-2303.05369/CompressibilityExamples.lean`](Papers/arxiv_2303_05369/CompressibilityExamples.lean) — Section 2 & Appendix C.2 witnesses: active `[Nontrivial Bool]` non-vacuity witness (`exists_nontrivial_compressibility_witness`) and single-alphabet `Fin 3` counterexample disproving the subtracted-KL covering condition of Theorem 2 (`erratum_covering_sub_kl_counterexample`).
4. [`Papers/arxiv-2303.05369/GeneralTailBounds.lean`](Papers/arxiv_2303_05369/GeneralTailBounds.lean) — Section 3.1, Appendix C, & Appendices E.3, E.7, E.8: general KL and Rényi tail lemmas (Lemma 1, Lemma 2), general tail bounds (Theorem 3 Parts i & ii and lossless eq. `(20)`), and stochastic-algorithm corollary (Corollary 1 Parts i & ii).
5. [`Papers/arxiv-2303.05369/GeneralBounds.lean`](Papers/arxiv_2303_05369/GeneralBounds.lean) — Sections 3.2–3.3 & Appendices E.4–E.5: tail bounds on posterior expectations (Theorem 4 Parts i & ii and lossless eq. `(27)`), in-expectation bounds (Theorem 5 Parts i & ii), and Xu–Raginsky mutual-information bound recovery.
6. [`Papers/arxiv-2303.05369/ApplicationsRD.lean`](Papers/arxiv_2303_05369/ApplicationsRD.lean) — Section 4.1: rate-distortion tail bound (eq. `(28)`, recovering Sefidgaran et al. Theorem 10) and fast-rate $\mathcal{O}(1/n)$ Seeger–Maurer–Tolstikhin–Seldin binary-KL bounds.
7. [`Papers/arxiv-2303.05369/ApplicationsPAC.lean`](Papers/arxiv_2303_05369/ApplicationsPAC.lean) — Section 4.2 & Appendix E.6: lossy PAC-Bayes bounds (Proposition 1 Parts i & ii), Rivasplata et al. PAC-Bayes bounds (eq. `(29)` and disintegrated form), and Bégin et al. Rényi PAC-Bayes bound.
8. [`Papers/arxiv-2303.05369/ApplicationsPACExamples.lean`](Papers/arxiv_2303_05369/ApplicationsPACExamples.lean) — Section 4.2 examples & repairs: continuous-parameter Gaussian PAC-Bayes bounds and repaired Lipschitz/bounded distortion criteria.
9. [`Papers/arxiv-2303.05369/DimensionBounds.lean`](Papers/arxiv_2303_05369/DimensionBounds.lean) — Section 4.3 & Appendices E.7–E.8: trajectory rate-distortion bounds (Theorem 6, Theorem 7).
10. [`Papers/arxiv-2303.05369/SGDGridCoverings.lean`](Papers/arxiv_2303_05369/SGDGridCoverings.lean) — Appendix B preliminaries: Euclidean grid coverings ($\mathcal{N}_\epsilon$, $\mathcal{N}_\epsilon(s|u)$, $N_\epsilon(s|u)$), $\varepsilon / 2$ covering-number comparison, $\sigma$-algebras $\mathfrak{F}, \mathfrak{G}$, Assumption M (`HasSGDMCoupling`), and trajectory discretization distortion bound.
11. [`Papers/arxiv-2303.05369/HausdorffSGDFinite.lean`](Papers/arxiv_2303_05369/HausdorffSGDFinite.lean) — Appendix B (covering-number tail bound): finite-sample grid-covering generalization tail bound (`prob_supTrajAbsGenError_le_of_sgdGridCover`).
12. [`Papers/arxiv-2303.05369/HausdorffSGD.lean`](Papers/arxiv_2303_05369/HausdorffSGD.lean) — Appendix B: covering-event formulation, asymptotic recovery of the Hausdorff / upper-box dimension bound of Şimşekli et al. `[Theorem 2]` (Theorem 9), and concrete `dimH = 1` witness on `[0, 1]`.
13. [`Papers/arxiv-2303.05369/LimitationsDynamics.lean`](Papers/arxiv_2303_05369/LimitationsDynamics.lean) — Appendix A.1: stochastic convex optimization (SCO) counter-example construction of Haghifam et al., bad-coordinate Chernoff concentration, and projected gradient descent trajectory characterization (Lemma 3).
14. [`Papers/arxiv-2303.05369/LimitationsBounds.lean`](Papers/arxiv_2303_05369/LimitationsBounds.lean) — Appendix A.2 & Proof E.9: $\mathcal{O}(1/n)$ in-expectation generalization bound (eq. `(38)`) and $\mathcal{O}(1/n)$ high-probability tail bound (eq. `(39)`) for the SCO counter-example.

### Supporting Reusable `PaperLib` Modules

- `PaperLib.InformationTheory.KullbackLeibler.CondMutualInfo` — Conditional mutual information $I(X; Y \mid Z)$, chain rule $I(X; (Y, Z)) = I(X; Z) + I(X; Y \mid Z)$, and Markov-kernel data processing inequality.
- `PaperLib.InformationTheory.Renyi.DonskerVaradhan` — Rényi Donsker–Varadhan variational representation.
- `PaperLib.InformationTheory.Renyi.Kernel` — Measurability of kernel Rényi divergence, joint convexity / Jensen under composition products, and conditional variational bounds.
- `PaperLib.Probability.Concentration.MaurerKL` — Maurer's $\mathbb{E}[\exp(n\,\mathrm{kl}(\hat{p} \Vert p))] \le 2\sqrt{n}$ binomial-KL moment bound.
- `PaperLib.Probability.LargeDeviations.TypeCovering` — Sanov sublevel bounds and Berger's conditional type-covering lemma for finite alphabets.
- `PaperLib.Probability.Moments.SquaredSubgaussianMGF` — Exponential moment bounds for squared sub-Gaussian random variables.
- `PaperLib.Statistics.CoinBetting.BinaryInverseTolstikhin` — Tolstikhin–Seldin multiplicative upper-inverse binary-KL inequality $\mathrm{kl}^{-1}_+(p, b) \le p + \sqrt{2pb} + 2b$.

## Theorem Correspondence

| Source Reference (`Arxiv_Final_Single_Column.tex`) | Lean Declaration (`Papers.«arxiv-2303.05369».*`) | Module |
| :--- | :--- | :--- |
| Section 1.1, eqs. `(1)`–`(3)` (`popRisk`, `empRisk`, `genError`) | `popRisk`, `empRisk`, `genError`, `trajGenError` | `Defs.lean` |
| Section 1.1, eqs. `(4)`–`(5)` ($\mathcal{G}_X^\delta$, $\mathcal{S}_X(g)$) | `gDeltaSet`, `fSupportSet`, `fDeltaSet` | `Defs.lean` |
| Section 2, Definition 1 (`eq. (6)`) | `IsFixedSizeCompressible`, `oldDistortion` | `Compressibility.lean` |
| Section 2, Definition 2 (`eqs. (10)`–`(11)`) | `IsVarCompressible`, `avgDistortion`, `sqGenDistortion` | `Compressibility.lean` |
| Section 2, Theorem 1 (Proof E.1) | `prob_genError_le_of_isVarCompressible` | `Compressibility.lean` |
| Section 2, Theorem 2 (Appendix C.2) | `isVarCompressible_of_covering` | `Compressibility.lean` |
| Section 2, prior-KL remark | `prior_kl_condition_eq` | `Compressibility.lean` |
| Section 2 witness & covering counterexample | `exists_nontrivial_compressibility_witness`, `erratum_covering_sub_kl_counterexample` | `CompressibilityExamples.lean` |
| Appendix E.3 & E.10, Lemma 1 | `log_measure_gt_le_lemTailKL`, `real_log_measure_gt_le_lemTailKL` | `GeneralTailBounds.lean` |
| Appendix E.3 & E.11, Lemma 2 | `log_measure_gt_le_lemTailRenyi`, `real_log_measure_gt_le_lemTailRenyi` | `GeneralTailBounds.lean` |
| Section 3.1, Theorem 3 i & ii + eq. `(20)` | `prob_le_of_cond_renyi_kl`, `prob_le_of_cond_renyi_alpha`, `prob_le_of_lossless_kl`, `prob_le_of_lossless_kl_llr` | `GeneralTailBounds.lean` |
| Appendix C, Corollary 1 i & ii (`eqs. (45)`–`(47)`) | `prob_le_of_cond_renyi_kl_with_rand`, `prob_le_of_cond_renyi_alpha_with_rand` | `GeneralTailBounds.lean` |
| Section 3.2, Theorem 4 i & ii + eq. `(27)` | `prob_forall_expectation_le_of_kl_on`, `prob_forall_expectation_le_of_kl`, `prob_forall_expectation_le_of_lossless_kl`, `prob_forall_expectation_le_of_alpha_on`, `prob_forall_expectation_le_of_alpha` | `GeneralBounds.lean` |
| Section 3.3, Theorem 5 i & ii + Xu–Raginsky | `expectation_le_of_kl`, `log_expectation_le_of_renyi`, `real_log_expectation_le_of_renyi` | `GeneralBounds.lean` |
| Section 4.1, rate-distortion tail bound (`eq. (28)`) | `prob_genError_le_of_rdGenSup` | `ApplicationsRD.lean` |
| Section 4.1, fast-rate binary-KL bound | `prob_genError_le_binaryKL`, `prob_genError_le_binaryKL_of_sigma`, `prob_genError_le_binaryKL_of_empRisk_zero` | `ApplicationsRD.lean` |
| Section 4.2, Rivasplata PAC-Bayes (`eq. (29)`) & disintegrated | `prob_forall_expectation_le_rivasplata`, `prob_le_rivasplata_disintegrated` | `ApplicationsPAC.lean` |
| Section 4.2, Bégin Rényi PAC-Bayes | `prob_forall_expectation_le_begin_renyi` | `ApplicationsPAC.lean` |
| Section 4.2, Proposition 1 i & ii (`eqs. (30)`–`(31)`, Proof E.6) | `prop_PAClossy_part1_on`, `prop_PAClossy_part1`, `prop_PAClossy_part2` | `ApplicationsPAC.lean` |
| Section 4.2, Gaussian PAC-Bayes & Lipschitz distortion | `erratum_global_quadratic_lipschitz_const`, `prob_genError_gaussian_toy_pacLossy`, `prob_genError_gaussian_toy_bound`, `tailDistortionSet_of_lipschitz_bounded`, `tailExpDistortionSet_of_lipschitz_bounded` | `ApplicationsPACExamples.lean` |
| Section 4.3, Theorem 6 (Proof E.7) | `prob_trajGenError_le_of_rdProcessSup`, `prob_trajGenError_le_of_rdProcessSup_const` | `DimensionBounds.lean` |
| Section 4.3, Theorem 7 (Proof E.8) | `prob_trajGenError_le_of_rdProcessCond_kernel`, `prob_trajGenError_le_of_rdProcessCond` | `DimensionBounds.lean` |
| Appendix B, grid coverings & Assumption M | `sgdGridCover`, `sgdGridCoverCard`, `sgdGridIndices_ncard_le_mul_coveringNumber`, `HasSGDMCoupling`, `supTrajAbsGenError_sq_le_of_sgdGridIndices` | `SGDGridCoverings.lean` |
| Appendix B, finite-sample covering tail bound (`eqs. (41)`–`(42)`) | `prob_supTrajAbsGenError_le_of_sgdGridCover` | `HausdorffSGDFinite.lean` |
| Appendix B, Theorem 9 (Şimşekli et al. `[Theorem 2]`) | `prob_supTrajAbsGenError_le_of_coveringEvent`, `prob_supTrajAbsGenError_le_of_dimH`, `exists_nontrivial_hausdorffSGD_witness` | `HausdorffSGD.lean` |
| Appendix A.1, SCO setup & bad-coordinate concentration | `scoLoss`, `scoGDAlg`, `scoBadCount_prob_mem_Icc_ge` | `LimitationsDynamics.lean` |
| Appendix E.9, Lemma 3 | `scoGDAlg_apply_of_badCount_mem_Icc` | `LimitationsDynamics.lean` |
| Appendix A.2, SCO in-expectation bound (`eq. (38)`) | `in_expectation_genError_scoGDAlg_le` | `LimitationsBounds.lean` |
| Appendix A.2, SCO tail bound (`eq. (39)`) | `prob_genError_scoGDAlg_gt_le` | `LimitationsBounds.lean` |

## Formalization Notes

During formalization of `arXiv:2303.05369v3` (`Arxiv_Final_Single_Column.tex`), several discrepancies and implicit convention choices were identified in the manuscript and addressed via compiling counterexamples, repaired theorem statements, and explicit domain/integrability guards under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Subtracted Joint KL Divergence in the Variable-Size Covering Theorem (Theorem 2, eq. `(12)`, Appendix C.2)**
   - **Discrepancy**: Equation `(12)` in Theorem 2 and the second proof in Appendix C.2 subtract $D_{\mathrm{KL}}(\nu_{S,W} \Vert P_{W|S}\nu_S)$ on the left-hand side of the conditional covering-rate hypothesis (requiring only $\inf_{p,q} D_{\mathrm{KL}}(p_{\hat{W}|S}\nu_S \Vert q_{\hat{W}}\nu_S) - D_{\mathrm{KL}}(\nu_{S,W} \Vert P_{W|S}\nu_S) \le \mathbb{E}_{\nu_{S,W}}[R_{S,W}]$, and Appendix C.2 applies a union bound over excess-distortion events that does not hold for general couplings). In addition, Theorem 2 prints $\sigma$ in place of $\delta$ in the compressibility parameter tuple $(R_{S,W}+\nu_1, \epsilon+\nu_2, \sigma; d_m)$.
   - **Counterexample (`Papers.«arxiv-2303.05369».erratum_covering_sub_kl_counterexample`, `Papers/arxiv-2303.05369/CompressibilityExamples.lean`)**: Take $Z = W = \mathrm{Fin}\,3$, $n = 1$, $\hat{\mathcal{W}} = \mathrm{Set.univ}$ (full $\mathrm{Fin}\,3$), $\mu = \mathrm{Unif}(\mathrm{Fin}\,3)$, $P = \mu^{\otimes 1} \otimes \mathrm{Unif}(\mathrm{Fin}\,3)$ (independent $S$ and $W$), $\ell(z, w) = \mathbf{1}_{z = w}$, $R(s, w) \equiv 0$, $\varepsilon = 0$, and $\delta = 1/100$. For every $\nu \in \mathcal{G}_{S,W}^\delta(P)$, choosing $p_{\hat{W}|S} = \nu_{W|S}$ and $q_{\hat{W}} = \mathrm{Unif}(\mathrm{Fin}\,3)$ achieves exact zero expected distortion $\mathbb{E}[\mathrm{gen}(S, W)^2 - \mathrm{gen}(S, \hat{W})^2] = 0 \le \varepsilon$ and finite difference $D_{\mathrm{KL}}(p_{\hat{W}|S}\nu_S \Vert q_{\hat{W}}\nu_S) - D_{\mathrm{KL}}(\nu_{S,W} \Vert P_{W|S}\nu_S) \le 0 = \mathbb{E}_\nu[R(S, W)]$, yet $P$ fails `(1/20, 1/100, 1/100; d_m)`-variable-size compressibility (`\nu_1 = 1/20`, `\nu_2 = 1/100`).
   - **Repaired formalization**: `Papers.«arxiv-2303.05369».isVarCompressible_of_covering` (`Papers/arxiv-2303.05369/Compressibility.lean`) follows Appendix C.2's First Proof without the subtracted $-D_{\mathrm{KL}}(\nu_{S,W} \Vert P_{W|S}\nu_S)$ term and with error probability $\delta$.

2. **Posterior-Dependent Existential Quantifier Inside the Probability Event in Theorem 6 (Section 4.3, Proof E.7)**
   - **Discrepancy**: Theorem 6 states $\mathbb{P}_S(\exists \pi,\, \Delta(\pi) < \mathrm{gen}(S, \pi)) \le \delta$ with an existential quantifier over posteriors $\pi$ inside the $\mathbb{P}_S$-event, whereas Proof E.7 selects a single $S$-independent Lagrange multiplier $\lambda = 4n(\Delta(\pi) - \epsilon)$ and proves the tail bound for a fixed posterior or Markov kernel $\pi_S$.
   - **Counterexample (`Papers.«arxiv-2303.05369».erratum_thRDProcessSup_forall_counterexample`, `Papers/arxiv-2303.05369/DimensionBounds.lean`)**: For $Z = W = \mathrm{Bool}$, $\iota = \mathrm{Fin}\,1$, $T = \{0\}$, $n = 2$, $\mu = \mathrm{Unif}(\mathrm{Bool})$, $\ell(z, w) = \mathbf{1}_{z \ne w}$, $\epsilon = 0$, and $\delta = 2/5$, choosing constant posterior $\pi_{s_0}$ on the diagonal datasets $s = (\mathrm{false},\mathrm{false})$ and $s = (\mathrm{true},\mathrm{true})$ gives $\mathrm{gen}(s, \pi_{s_0}) = 1/2 > \Delta(\pi_{s_0})$ with $\mu^{\otimes 2}$-probability $1/2 > 2/5$.
   - **Repaired formalization**: `Papers.«arxiv-2303.05369».prob_trajGenError_le_of_rdProcessSup` (fixed Markov kernel $\pi_S$) and `Papers.«arxiv-2303.05369».prob_trajGenError_le_of_rdProcessSup_const` (fixed posterior $\pi$) in `Papers/arxiv-2303.05369/DimensionBounds.lean`.

3. **Global Quadratic Smoothness Assumption and Parameter Scaling in Section 4.2**
   - **Discrepancies**: (a) The Gaussian toy example in Section 4.2 assumes $|\ell(Z, w) - \ell(Z, \hat{w})| \le \mathfrak{L}\|w - \hat{w}\|^2$ globally for all $w, \hat{w} \in \mathbb{R}^d$, which forces $\ell(z, \cdot)$ to be constant on $\mathbb{R}^d$; furthermore, it uses Gaussian variance $\epsilon/(2\mathfrak{L} d)$ instead of $\epsilon/(2\mathfrak{L} d \lambda)$ when $f = g = \lambda\,\mathrm{gen}$, and picks $\epsilon, \lambda$ depending on the data-dependent norm $\|W(S)\|$ rather than a deterministic bound $R$. Under Taylor smoothness $|\ell(z, w+u) - \ell(z, w) - \langle g(z, w), u\rangle| \le \mathfrak{L}\|u\|^2$ and $v = \epsilon/(2\mathfrak{L} d \lambda)$, the fixed-$(\epsilon,\lambda)$ bound holds everywhere and yields a `(1/3)`-power rate on $\{\|W(S)\| \le R\}$. (b) The Lipschitz/bounded distortion criterion in Section 4.2 states $\mathbb{E}[\rho(W, \hat{W})] \le 4 B \mathfrak{L} \lambda \epsilon$ (and $\mathbb{E}[\|Z\|] \le 4 B \mathfrak{L} \epsilon$) instead of $\mathbb{E}[\rho(W, \hat{W})] \le \epsilon / (4 B \mathfrak{L} \lambda)$.
   - **Counterexample & repaired formalization**: `Papers.«arxiv-2303.05369».erratum_global_quadratic_lipschitz_const` proves global quadratic smoothness forces constancy; `Papers.«arxiv-2303.05369».prob_genError_gaussian_toy_pacLossy`, `Papers.«arxiv-2303.05369».prob_genError_gaussian_toy_bound`, `Papers.«arxiv-2303.05369».tailDistortionSet_of_lipschitz_bounded`, and `Papers.«arxiv-2303.05369».tailExpDistortionSet_of_lipschitz_bounded` (`Papers/arxiv-2303.05369/ApplicationsPACExamples.lean`) formalize the repaired bounds.

4. **Lower Range Bound on the Counter-Example SCO Loss Function (Appendix A.1, eq. `(35)`, & Proof E.9)**
   - **Discrepancy**: The text states $\ell(\mathbf{z}, \mathbf{w}) \ge 0$ (and $\ell(\mathbf{z}, \hat{\mathbf{w}}) \in [0, 2/(5n) + 1/(4n^2))$ in Proof E.9). Because of the linear term $\lambda_n \langle \mathbf{w}, \mathbf{z}\rangle$, $\ell(\mathbf{z}, \mathbf{w})$ takes negative values down to $-1/(4n^2) \ge -1/n$ on the unit ball (and down to $-1/(4n^2)$ on the quantized support in Proof E.9).
   - **Counterexample & repaired formalization**: `Papers.«arxiv-2303.05369».exists_nontrivial_limitationsDynamics_witness` (`Papers/arxiv-2303.05369/LimitationsDynamics.lean`) exhibits $n = 1$, $d_1 = 3$, $\mathbf{s}_0 = ((0, 1, 0))$, $\mathbf{z}_1 = (0, 1, 0)$ with $\ell(\mathbf{z}_1, \mathcal{A}(\mathbf{s}_0)) < 0$; `Papers.«arxiv-2303.05369».scoLoss_mem_Icc` and `Papers.«arxiv-2303.05369».scoLoss_mem_Icc_of_quantSupport` establish the exact ranges $[-1/n, 2 + 1/n]$ and $[-1/(4n^2), 2/(5n) + 1/(4n^2)]$, preserving the $\mathcal{O}(1/n)$ bounds of eqs. `(38)` and `(39)`.

5. **Stochastic-Algorithm Corollary (Corollary 1 Part ii, Appendix C) and Rényi Tail Guards (Theorem 3, Theorem 4, Corollary 1)**
   - **Omitted `- D_KL` term in Corollary 1 Part ii**: Appendix C's Rényi condition for Corollary 1 Part ii omits the term $-D_{\mathrm{KL}}(\nu_{U,S,W} \Vert P_{W|U,S}\nu_{U,S})$ arising from specializing Theorem 3 Part ii to $U \times S$. `prob_le_of_cond_renyi_alpha_with_rand` (`Papers/arxiv-2303.05369/GeneralTailBounds.lean`) retains this nonnegative subtracted term directly from the $U \times S$ specialization.
   - **Positivity and integrability guards in Part ii**: In Part ii of Theorem 3, Theorem 4, and Corollary 1, the infimum explicitly guards `0 < ∫ Δ` (or `0 < Δ`), `Integrable` of `Δ`, and `Integrable` of `log ∫ Δ` (or `log Δ`) so Mathlib's `Real.log 0 = 0`, Bochner `0` on non-integrable maps, and `EReal` `⊤ - ⊤ = ⊥` cannot trigger unsound passes (guard sharpness is verified in `guard_sharpness_delta_zero_generalTail` and `guard_sharpness_nonintegrable_generalTail` in `GeneralBounds.lean`).

6. **Lossless `llr` Guards in Theorem 3 (Section 3.1, eq. `(20)`) and `mutualInfo` Formulation in Theorem 7 (Section 4.3)**
   - **Lossless eq. `(20)` `llr` guards**: Equation `(20)` in Section 3.1 writes $\mathbb{E}_{\nu_{S,W}}[\log(\frac{\mathrm{d} P_{W|S}}{\mathrm{d} q_{W|S}})]$ in place of $\mathbb{E}_{\nu_S}[D_{\mathrm{KL}}(\nu_{W|S}\Vert q_{W|S})] - D_{\mathrm{KL}}(\nu_{S,W}\Vert P_{W|S}\nu_S)$. Because Mathlib's `llr` defaults to `Real.log 0 = 0` on `q`-null sets, `prob_le_of_lossless_kl` uses `frakTEReal 1` while `prob_le_of_lossless_kl_llr` (`Papers/arxiv-2303.05369/GeneralTailBounds.lean`) explicitly guards with `ν ≪ ν.fst ⊗ₘ q` and `Integrable` hypotheses.
   - **Theorem 7 coupling coefficient**: In Theorem 7, $\sup_{\nu_S \in \mathcal{G}_S^\delta} \mathbb{E}_{\pi_S}[\log(\mathrm{d}\pi_S / \mathrm{d}[\pi_S\nu_S]_{W^{\mathbb{T}}})] \le \log M$ is stated equivalently via `mutualInfo (ν ⊗ₘ π_S) ≤ ENNReal.ofReal (Real.log M)` in `prob_trajGenError_le_of_rdProcessCond_kernel` and `prob_trajGenError_le_of_rdProcessCond` (`Papers/arxiv-2303.05369/DimensionBounds.lean`) to avoid `Real.log 0 = 0` totalization artifacts on `llr`.

7. **Binary-KL Argument Order and Constant Scaling in Section 4.1 (`ApplicationsRD.lean`)**
   - **Argument order & scaling**: Section 4.1 prints $D_{\mathrm{KL}}(\hat{\mathcal{L}}(w) \Vert \mathcal{L}(s, w))$ with swapped arguments of $\hat{\mathcal{L}}$ and $\mathcal{L}$ and defines $C = 4\sigma^2(\sup_{\nu_{S,W} \in \mathcal{G}_{S,W}^\delta} I(S; W) + \log(2\sqrt{n}/\delta))$ (with $\sigma = 1/2$ for `[0, 1]`-valued losses). The formalization uses the mathematically valid $D_{\mathrm{KL}}(\hat{\mathcal{L}}(s, w) \Vert \mathcal{L}(w))$ with $C = 2(\sup I(S; W) + \log(2\sqrt{n}/\delta))$ in `prob_genError_le_binaryKL`, and provides the explicit variance-proxy parameterization $C = 4\sigma^2 \cdot 2(\sup I(S; W) + \log(2\sqrt{n}/\delta))$ for $\sigma \ge 1/2$ in `prob_genError_le_binaryKL_of_sigma` (`Papers/arxiv-2303.05369/ApplicationsRD.lean`).

8. **Minor Notation Clarifications in Section 1.1 (`Defs.lean`)**
   - Eq. `(2)` prints $\frac{1}{n} \sum_{i=1}^m \ell(z_i, w)$ with $m$ instead of $n$; `empRisk` uses the $n$-sample average `(n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) w`.
   - Eq. `(5)` quantifies over $\mathrm{supp}(\nu_X)$ without a topology; `fSupportSet` models this measure-theoretically as `∀ᵐ x ∂ν, 0 < g x`.
   - Eq. `(32)` writes $\Delta t \coloneqq t_2 - t_1$ for discrete $[t_1 : t_2]$; `trajGenError` normalizes by the exact finset cardinality `(T.card : ℝ)⁻¹`.
