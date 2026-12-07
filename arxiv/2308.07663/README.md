# Coherent Set Identification via Direct Low Rank Maximum Likelihood Estimation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2308.07663v3`:
**Coherent set identification via direct low rank maximum likelihood estimation**
by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, and Péter Koltai.

## Source & Attribution

- **Title**: *Coherent set identification via direct low rank maximum likelihood estimation*
- **Author(s)**: Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai
- **Copyright**: Copyright © 2023 Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07663 (`arXiv:2308.07663v3`, submitted 2023-08-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2308_07663/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2308.07663v3`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and exact unperturbed ($\varepsilon = 0$) analytical models from `arXiv:2308.07663v3` are formalized in Lean 4 inside `namespace Papers.arxiv_2308_07663`:

- **Weighted Euclidean geometry, stochastic matrices, and discrete Kullback–Leibler divergence** (Section 2, `WeightedInner.lean`): $w$-weighted inner products $\langle x, y \rangle_w$ and norms $\|x\|_w$, diagonal scaling matrices $D_w^{1/2}, D_w^{-1/2}, D_w^{-1}$, Frobenius inner product and norm, probability vectors, rectangular left stochastic matrices, subset indicator vectors $\mathds{1}_E$, and discrete Kullback–Leibler divergence $\mathrm{D_{KL}}(u \| v)$ with Gibbs' nonnegativity inequality.
- **Coherent sets, empirical count-matrix estimators, and Ulam discretization** (Section 3.1, Section 4 setup, Appendix A, `Notation.lean`): Ulam continuous-to-discrete transition matrices $P_{ij} = \mu(B_j \cap T^{-1}(C_i)) / \mu(B_j)$ (Equations (37)–(38)) with left stochasticity and pushforward transport $q = P p$, discrete random variable coupling $(X, Y)$, coherent pairs and nontrivial partitions, bijection between hard affiliation matrices $\Gamma \in \{0, 1\}^{r \times n}$ (Definition 1) and cluster assignments $\gamma : n \to r$, empirical frequency estimators $(\hat{p}, \hat{q}, \widehat{P})$ (Equation (4)), closed-form DBMR factor `dbmrLambda` (Equation (15)), and constraint set $\mathcal{D}_\Lambda^r$ (Equation (17)).
- **Courant–Fischer min–max principle, Ky Fan variational principles, and Eckart–Young–Mirsky optimality** (Section 3.2, Appendix D, `CourantFischer.lean`, `CoherenceSVD.lean`, `ClassicalReduction.lean`): density-normalized and symmetrically rescaled transition matrices $P' = D_q^{-1} P D_p$ and $\widetilde{P} = D_q^{-1/2} P D_p^{1/2}$ (Equation (5)), degree of $r$-coherence $\mathcal{C}_r(p, P) = \sum_{i=1}^r \sigma_i(\widetilde{P})$ (Definition 2), contraction $\|\widetilde{P} x\|_2 \le \|x\|_2$ and $\sigma_1(\widetilde{P}) = 1$, complete coherence characterization ($\mathcal{C}_r(p, P) = r$ iff $P$ is block-diagonal with respect to nontrivial $r$-partitions), Courant–Fischer Theorem 27 (Equation (41)) and repaired Ky Fan / squared-norm principles, weighted Ky Fan upper bound and attainment, and Eckart–Young–Mirsky Frobenius and spectral optimality of `classicalReducedMatrix` (Problem 1, Algorithm 1).
- **Direct Bayesian Model Reduction (DBMR) and orthogonal NMF** (Section 4, `DBMR.lean`): full data likelihood (Equation (10)), exact and Jensen-relaxed low-rank log-likelihood objectives $\ell(\lambda, \Gamma)$ and $\hat{\ell}(\lambda, \Gamma)$ (Equations (13)–(14), Problem 2), closed-form alternating updates (Equations (15)–(16)), finite-step convergence of Algorithm 2, diagonal row-Gram structure $\Gamma \Gamma^\top$ (Remark 4), constrained equivalence of $\ell$ and $\hat{\ell}$ on $\mathcal{D}_\Lambda^r$ (Lemma 5), maximum-likelihood / Kullback–Leibler correspondence (Remark 6), and the rank-identification counterexample (Remark 7).
- **DBMR as a projection and singular-value comparison** (Section 5, Appendix B, `Projection.lean`): Example 8, symmetry and idempotence of $\widetilde{\Pi}$ and $p^{-1}$-symmetry and idempotence of $\Pi$ (Lemma 24), the factorization $\lambda \Gamma = \widehat{P} \Pi$, rank identity $\mathrm{rank}(\Pi) = \#\mathrm{Ran}\,\gamma$, cluster eigenvector decomposition $\mathrm{Span}\{a^{(k)} : k \in \mathrm{Ran}\,\gamma\} = \mathrm{Ran}\,\Pi$, marginal preservation $(\lambda \Gamma)\hat{p} = \hat{q}$ (Theorem 10, Remark 11), Frobenius orthogonality (Equation (30)) and Pythagorean best approximation (Corollary 12, Equations (28)–(29)), and pointwise singular-value monotonicity $\sigma_i(\widetilde{P} \widetilde{\Pi}) \le \sigma_i(\widetilde{P})$ (Proposition 13, Equation (31)).
- **Balancedness, weighted $\ell^2$ Pinsker inequalities, and Frobenius–likelihood bounds** (Section 6, Appendix C, Appendix E, `WeightedPinsker.lean`, `FrobeniusKL.lean`): vector balancedness $\mathfrak{B}(x) \in [1/m, 1]$ and $q$-balancedness $\mathfrak{B}_q(x) \in [\min_i q_i, 1]$ (Definition 15, Remark 16), cubic logarithmic Taylor bound $\log(1 + x) \le x - x^2/2 + x^3/3$ for $x > -1$ (Lemma 25), classical $\ell^1$ Pinsker inequality (Equation (40)) and four Hölder/Taylor weighted $\ell^2$ Pinsker inequalities (Proposition 26), a priori and a posteriori Frobenius–KL bounds relating $\|\widetilde{P} - \widetilde{\Lambda}\|_F^2$ and $\mathcal{C}_r(\Lambda)$ to $\hat{\ell}(\widehat{P}, \mathrm{Id}_n) - \hat{\ell}(\lambda, \Gamma)$ (Theorem 17 Equation (33), Remark 18, Corollary 19 Equation (34)), and the Appendix E singular-value Frobenius norm identity.
- **Analytical models and discretizations in Section 7** (`ExamplesDiscrete.lean`, `ExamplesTripling.lean`, `ExamplesDoubleGyre.lean`): the periodic perturbation operator in Equation (35), the $100 \times 100$ three-coherent-set model case (Example 20 and Table 1 exact unperturbed $\varepsilon = 0$ values), the $90 \times 90$ piecewise expanding tripling map from Figure 2 (Example 21, Remark 22, and Table 2 exact unperturbed $\varepsilon = 0$ values), and the periodically perturbed double-gyre stream function (Equation (36)), divergence-free Hamiltonian velocity field, level-set tangency (Figure 3), temporal periodicity, and uniform $64 \times 32 = 2048$ box partition (Example 23). (Perturbed numerical entries $\varepsilon \in \{2, 10\}$ in Table 1 and $\varepsilon \in \{1, 4\}$ in Table 2, continuous RK4 ODE trajectory integration in Example 23, and Monte-Carlo ensemble histograms/scatter plots in Figures 1–4 and Appendix E Figures 5–8 are numerical experiments/visualizations without separate formal theorem statements.)

Four minor statement discrepancies in `arXiv:2308.07663v3` (in Equation (8) and Theorem 27 Equation (42), Corollary 12 Equation (29), Corollary 19, and Algorithm 1 step 4) are documented with concrete positive-count-matrix counterexamples and repaired formulations under `## Formalization Notes` below.

## Module Mapping

| Source section(s) in `arXiv:2308.07663v3` | Lean module |
| :--- | :--- |
| Section 2 (Notation) | `Papers/arxiv_2308_07663/WeightedInner.lean` |
| Section 3.1, Section 4 setup, Appendix A | `Papers/arxiv_2308_07663/Notation.lean` |
| Section 3.2, Appendix D (singular values, Courant–Fischer Theorem 27, Eckart–Young–Mirsky) | `Papers/arxiv_2308_07663/CourantFischer.lean` |
| Sections 3.1–3.2 (degree of coherence, contraction, complete coherence, Eq. (8) and Theorem 27 Eq. (42) note) | `Papers/arxiv_2308_07663/CoherenceSVD.lean` |
| Section 3.2 (weighted Ky Fan attainment, Algorithm 1 optimality and step 4 scaling repair) | `Papers/arxiv_2308_07663/ClassicalReduction.lean` |
| Section 4 (Likelihood-based estimation from data: Problem 2, Algorithm 2, Remark 4, Lemma 5, Remarks 6–7) | `Papers/arxiv_2308_07663/DBMR.lean` |
| Section 5, Appendix B (Example 8, Lemma 24, Theorem 10, Remark 11, Corollary 12 repair, Proposition 13) | `Papers/arxiv_2308_07663/Projection.lean` |
| Section 6 (Definition 15, Remark 16), Appendix C (Eq. (40), Lemma 25, Proposition 26) | `Papers/arxiv_2308_07663/WeightedPinsker.lean` |
| Section 6 (Theorem 17, Remark 18, Corollary 19 repair), Appendix E | `Papers/arxiv_2308_07663/FrobeniusKL.lean` |
| Section 7 (Equation (35), Example 20 / Table 1 unperturbed values) | `Papers/arxiv_2308_07663/ExamplesDiscrete.lean` |
| Section 7 (Example 21 / Remark 22 / Table 2 unperturbed values) | `Papers/arxiv_2308_07663/ExamplesTripling.lean` |
| Section 7 (Example 23 periodically perturbed double-gyre flow and $64 \times 32$ grid) | `Papers/arxiv_2308_07663/ExamplesDoubleGyre.lean` |

## Formalization Notes

During the Lean 4 formalization of `arXiv:2308.07663v3`, four minor statement discrepancies were identified; for each, a concrete positive-count-matrix counterexample and the sharp repaired statement are proved under standard Lean axioms in `namespace Papers.arxiv_2308_07663`.

### 1. Unsquared Orthonormal Norm Sum in Equation (8) and in Theorem 27 (Equation (42))

- **Source locations (`arXiv:2308.07663v3`)**:
  - **Section 3.2, Equation (8)** (`bibliography.tex`, lines 463–470): writes the relaxed coherence problem as $\max_{(\tilde{e}_1, \dots, \tilde{e}_r)\text{ orthonormal}} \sum_{k=1}^r \|\widetilde{P} \tilde{e}_k\|_2$ (equivalently $\max_{(e_1, \dots, e_r)\text{ }p\text{-orthonormal}} \sum_{k=1}^r \|P' e_k\|_q$) and states that its optimal value equals $\sum_{k=1}^r \sigma_k(\widetilde{P})$.
  - **Appendix D, Theorem 27, Equation (42)** (`bibliography.tex`, lines 2131–2152 and 2181–2188): states $\max_{(e_1, \dots, e_r)\text{ orthonormal}} \sum_{k=1}^r \|M e_k\|_2 = \sum_{k=1}^r \sigma_k(M)$.
- **Mathematical note**: At the leading right singular vectors $e_k = V_{\bullet k}$, $\sum_{k=1}^r \|M V_{\bullet k}\|_2 = \sum_{k=1}^r \sigma_k(M)$. Over arbitrary orthonormal families $(e_1, \dots, e_r)$, however, it is the sum of *squared* norms $\sum_{k=1}^r \|M e_k\|_2^2$ that is bounded above by $\sum_{k=1}^r \sigma_k(M)^2$; by strict concavity of $t \mapsto \sqrt{t}$, rotating distinct leading singular vectors strictly increases $\sum_{k=1}^r \|M e_k\|_2$. Requiring *both* families $(\tilde{f}_1, \dots, \tilde{f}_r)$ and $(\tilde{e}_1, \dots, \tilde{e}_r)$ in the bilinear form (Equation (7)) to be orthonormal yields the intended maximum $\sum_{k=1}^r \sigma_k(M)$.
- **Counterexample (`Papers/arxiv_2308_07663/CoherenceSVD.lean`)**: On the positive $2 \times 2$ count matrix $N = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ (`erratumCountMatrix`, `isPosCountMatrix_erratumCountMatrix`), $M = \widetilde{P} = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ has singular values $\sigma_1 = 1$, $\sigma_2 = 1/2$ ($\sigma_1 + \sigma_2 = 3/2$), while the standard orthonormal basis gives $\|M e_1\|_2 + \|M e_2\|_2 = \sqrt{10}/2 > 3/2$ (`counterexample_unsquared_orthonormal_sum_gt_sum_singularValues`).
- **Repaired statements (`CourantFischer.lean`, `ClassicalReduction.lean`)**: Attainment at right singular vectors (`sum_norm_toEuclideanLin_rightSingularBasis_eq`), squared-norm Ky Fan bound (`sum_sq_norm_toEuclideanLin_orthonormal_le`), and bilinear Ky Fan maximization over pairs of orthonormal families (`sum_inner_toEuclideanLin_orthonormal_le`, `exists_orthonormal_sum_inner_toEuclideanLin_eq`, `sum_weightedInner_densityTransitionMatrix_le_degreeOfCoherence`, `exists_weightedOrthonormal_sum_weightedInner_eq_degreeOfCoherence`).

### 2. `\argmax` Typo for `\argmin` in Corollary 12, Equation (29)

- **Source location (`arXiv:2308.07663v3`)**: Section 5.1, Corollary 12, Equation (29) (`bibliography.tex`, lines 920–935), which prints $\widetilde{\Lambda} \in \arg\max_{\lambda' \in \mathbb{R}^{m \times r}} \|\widetilde{P} - D_q^{-1/2} \lambda' \Gamma D_p^{1/2}\|_F$.
- **Mathematical note**: Both the surrounding prose ("the best approximation of $\widetilde{P}$ in Frobenius norm") and the Pythagorean orthogonality proof (Equations (28) and (30)) establish that $\widetilde{\Lambda}$ is the *minimizer* (`\argmin`), not the maximizer (`\argmax`), of the Frobenius distance.
- **Counterexample (`Papers/arxiv_2308_07663/Projection.lean`)**: For $N = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ (`erratumCountMatrix`) and $\Gamma = I_2$, the DBMR choice $\lambda = P$ achieves Frobenius error $0$, whereas $\lambda' = I_2$ yields strictly positive Frobenius error (`counterexample_cor12_argmax`).
- **Repaired statements (`Projection.lean`)**: `frobenius_norm_sub_rescaledTransitionMatrix_mul_hardAffiliation_sq`, `frobenius_norm_sub_rescaledTransitionMatrix_dbmr_sq`, and `frobenius_norm_sub_rescaledTransitionMatrix_dbmr_le` prove the Pythagorean decompositions and sharp minimization inequality over all $\lambda' \in \mathbb{R}^{m \times r}$.

### 3. Omitted DBMR Partial-Maximizer Hypothesis $\lambda = \mathrm{dbmrLambda}\,N\,\Gamma$ in Corollary 19

- **Source location (`arXiv:2308.07663v3`)**: Section 6, Corollary 19, Equation (34) (`bibliography.tex`, lines 1228–1253), stated "Under the assumptions of Theorem 17" without restricting $\lambda$ to the DBMR partial maximizer of Equation (15).
- **Mathematical note**: The proof invokes Corollary 12 to rewrite $\|\widetilde{\Lambda}\|_F^2 = \|\widetilde{P}\|_F^2 - \|\widetilde{P} - \widetilde{\Lambda}\|_F^2$, which requires $\lambda = \mathrm{dbmrLambda}\,N\,\Gamma$ (so that $\widetilde{\Lambda} = \widetilde{P}\widetilde{\Pi}$); for an arbitrary left stochastic matrix $\lambda$, the cross term need not vanish.
- **Counterexample (`Papers/arxiv_2308_07663/FrobeniusKL.lean`)**: For $N = \begin{pmatrix} 9 & 1 \\ 1 & 9 \end{pmatrix}$ (`erratumCor19CountMatrix`), $\Gamma = I_2$, and $\lambda = \begin{pmatrix} 7/10 & 3/10 \\ 3/10 & 7/10 \end{pmatrix}$ (`erratumCor19Lam`), all assumptions of Theorem 17 hold yet $\mathcal{C}_2(\hat{p}, \lambda \Gamma) = 7/5$ is strictly less than the claimed right-hand side (`counterexample_cor19_relating_objectives`).
- **Repaired statements (`FrobeniusKL.lean`)**: Under the DBMR choice $\lambda = \mathrm{dbmrLambda}\,N\,\Gamma$ (with `IsPosCountMatrix N` and `IsHardAffiliation Γ`, from which `HasDBMRSupport N (dbmrLambda N Γ) Γ` is proved internally), `degreeOfCoherence_dbmr_ge_of_kappaPost` and `degreeOfCoherence_dbmr_ge_of_kappaPrior` prove the sharp coherence lower bounds for both $\kappa^{\mathrm{post}}$ and $\kappa^{\mathrm{pr}}$.

### 4. Inverted Scaling Exponents in Algorithm 1, Step 4

- **Source location (`arXiv:2308.07663v3`)**: Section 3.2, Algorithm 1, step 4 (`bibliography.tex`, line 525), which prints $P_{\textup{red}} := D_q^{-1/2} \widetilde{P}_{\textup{red}} D_p^{1/2}$.
- **Mathematical note**: Since $\widetilde{P} = D_q^{-1/2} P D_p^{1/2}$ (Equation (5)), inverting the diagonal scalings requires $P_{\textup{red}} := D_q^{1/2} \widetilde{P}_{\textup{red}} D_p^{-1/2}$ (`classicalReducedMatrix`); the printed exponents produce $D_q^{-1} P D_p$ at full rank, which is in general neither left stochastic nor transport-preserving ($P' p \ne q$).
- **Counterexample (`Papers/arxiv_2308_07663/ClassicalReduction.lean`)**: For $N = \begin{pmatrix} 1 & 1 \\ 2 & 4 \end{pmatrix}$ (`alg1ErratumCountMatrix`) at full rank $r = 2$, the printed formula fails left stochasticity (column-0 sum $5/6 \ne 1$) and marginal transport, whereas `classicalReducedMatrix 2 p q P` recovers $P$ exactly (`counterexample_alg1_rescaling_sign`).
- **Repaired statements (`CoherenceSVD.lean`, `ClassicalReduction.lean`)**: `classicalReducedMatrix`, `classicalReducedMatrix_eq_self_of_rank_le`, `frobenius_norm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`, and `opNorm_sub_rescaledTransitionMatrix_classicalReducedMatrix_le`.
