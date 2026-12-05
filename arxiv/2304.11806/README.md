# Prohorov Metric-Based Nonparametric Estimation of the Distribution of Random Parameters in Abstract Parabolic Systems with Application to the Transdermal Transport of Alcohol

Lean 4 formalization of the mathematical framework and theorems in `arXiv:2304.11806v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a minor discrepancy identified in `main.tex` (`arXiv:2304.11806v1`) during formalization.

### 1. Rational vs. Real Simplex Weights in `\mathcal{P}_M(Q)` (Sections 2, 4, and 6.1)

- **Source location**: `main.tex` (`arXiv:2304.11806v1`), lines 243–245, 529–531, 578–581, and 706–719.
- **Note**: In lines 244 and 530 (and repeated in line 707), the finite-node family `\mathcal{P}_M(Q)` is defined as a subset of the countable rational-weight family `\tilde{\mathcal{P}}_d(Q)`:
  $$\mathcal{P}_M(Q) = \Big\{ P \in \tilde{\mathcal{P}}_d(Q) \;\Big|\; P = \sum_{j=1}^M p_j \delta_{\bm{q}_j},\; \bm{q}_j \in \{\bm{q}_j\}_{j=1}^M \Big\},$$
  which restricts the weights `p_j` to `[0, 1] \cap \mathbb{Q}`. However, in line 578 and Theorem 4.1 (lines 527–541), the finite-dimensional optimization problem is formulated over the real probability simplex `\widetilde{\mathbb{R}^M} = \{\tilde{\bm{p}} \mid p_j \in \mathbb{R}^+,\; \sum_{j=1}^M p_j = 1\}` (and solved numerically via MATLAB's continuous constrained optimizer `FMINCON`, line 720). If `\mathcal{P}_M(Q)` is restricted to rational weights `p_j \in [0, 1] \cap \mathbb{Q}`, `\mathcal{P}_M(Q)` is not closed in `(\mathcal{P}(Q), \rho)`, and a minimizer `\hat{P}_{n,m,M}^N \in \mathcal{P}_M(Q)` need not exist even when `(Q, d)` is finite and **B1–B3** hold.
- **Formal counterexample**: In `Papers/arxiv-2304.11806/Approximation.lean`, we formalize this discrepancy on the compact separable metric space `Q = Bool` (`M = 2` nodes `false, true`) with forward outputs `h(false) = (1, 0)`, `h(true) = (0, 1)` and observations `(1 / \sqrt{2}, 1 - 1 / \sqrt{2})`:
  - `Papers.«arxiv-2304.11806».exists_real_simplex_minimizer_counterexample` proves that the real-weight simplex `simplexMeasures counterexampleQSeq 2` admits a global minimizer attaining `J = 0` at weight `p_0 = 1 / \sqrt{2}`.
  - `Papers.«arxiv-2304.11806».not_exists_rational_simplex_minimizer` proves that no minimizer exists on the rational-weight restriction `rationalSimplexMeasures counterexampleQSeq 2` because `1 / \sqrt{2} \notin \mathbb{Q}` and rational weights can approximate `1 / \sqrt{2}` arbitrarily closely.
- **Resolution in formalization**: In `ProhorovModel.lean` (`simplexMeasures`) and `Approximation.lean` (`exists_simplex_minimizer`, `approx_minimizer_subseq_converges`, `isMinOn_simplexMeasures_iff_isMinOn_probSimplex`), `\mathcal{P}_M(Q)` is defined using real simplex weights `p_j \in \mathbb{R}_{\ge 0}` with `\sum_{j=1}^M p_j = 1`, matching line 578 and ensuring compactness of `\mathcal{P}_M(Q)` and existence of `\hat{P}_{n,m,M}^N`.

## Source & Attribution

- **Title**: *Prohorov Metric-Based Nonparametric Estimation of the Distribution of Random Parameters in Abstract Parabolic Systems with Application to the Transdermal Transport of Alcohol*
- **Author(s)**: Lernik Asserian, Susan E. Luczak, I. G. Rosen
- **Copyright**: Copyright © 2023 Lernik Asserian, Susan E. Luczak, I. G. Rosen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.11806 (`arXiv:2304.11806v1`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, and corollaries in Sections 2–6 of `main.tex` (`arXiv:2304.11806v1`) under standard Lean axioms:

- **Section 2 & Corollary 1 (`ProhorovModel.lean`)**: Lévy–Prokhorov metric space `LevyProkhorov (ProbabilityMeasure Q)`, exact Dirac distance `dist (diracProb q₁) (diracProb q₂) = min (dist q₁ q₂) 1`, equivalence of compactness between separable `(Q, d)` and `(LevyProkhorov (ProbabilityMeasure Q), ρ)` (`compactSpace_iff_compactSpace_levyProkhorov`), countable dense rational Dirac combinations (`rationalDiracMeasures`, `\tilde{\mathcal{P}}_d(Q)`), compact finite-node real probability simplices (`simplexMeasures`, `\mathcal{P}_M(Q)`), and multi-subject discrete-time nonlinear least-squares objectives.
- **Section 3 (`Consistency.lean`)**: Borel-measurable existence of the global Prohorov least-squares estimator `\hat{P}_{\bm{n},m}` via nested compact ball selection (Theorem 3.1, `exists_measurable_argmin` and `exists_measurable_leastSquares_argmin`), almost-sure pointwise and uniform convergence `(m n)⁻¹ J_{n,m}(Y; P) → J_0(P)` under Assumptions **A0–A5** (Theorem 3.2, `uniformGridLoss_tendstoUniformly_ae`), and strong consistency `\rho(P_{n,m}, P_0) → 0` almost surely as `n → ∞` (Theorem 3.3, `estimator_tendsto_true_ae`).
- **Section 4 (`Approximation.lean`)**: Approximation assumptions **B1–B3**, existence of finite-dimensional simplex minimizers `\hat{P}_{n,m,M}^N ∈ \mathcal{P}_M(Q)` and convergence of a subsequence as `M, N → ∞` to a global minimizer `\hat{P}_{n,m}^* ∈ \mathcal{P}(Q)` (Theorem 4.1, `exists_simplex_minimizer`, `approx_minimizer_subseq_converges`, `exists_simplex_minimizer_seq_and_subseq_converges`), Frobenius matrix norm reduction `‖Y - H D_p‖_F^2` over the Euclidean probability simplex (Proposition 4.3, `approxLoss_eq_frobenius_norm_sq` and `isMinOn_simplexMeasures_iff_isMinOn_probSimplex`), existence of a real simplex minimizer for the Tikhonov-regularized 2D tensor grid objective (`exists_regularized_simplex_minimizer`), and a concrete counterexample for the rational-weight restriction in `main.tex` lines 244 and 530 (`not_exists_rational_simplex_minimizer`; see `## Formalization Notes`).
- **Section 5 (`ParabolicSystems.lean`)**: Gelfand triple `V ↪ H ↪ V^*` via `ContinuousLinearMap.gelfandDual`, parameter-dependent sesquilinear form conditions **C1–C4**, uniform-in-`q` Lax–Milgram resolvents for the shifted coercive form `a_λ(q; ·, ·)`, Céa's quasi-optimality bound (`cea_lemma`), uniform-in-`q` Galerkin resolvent convergence on compact `Q` (`tendstoUniformly_galerkinResolvent`), finite-dimensional Galerkin semidiscrete and zero-order hold discrete-time operators, and Propositions 5.1–5.3 verifying **B1–B3** (`satisfies_B1`, `satisfies_B2`, `satisfies_B3`, `parabolic_galerkin_satisfies_B1_B2_B3`).
- **Section 6 (`TransdermalTransport.lean`)**: Weak formulation of the 1D transdermal ethanol diffusion PDE on the Sobolev Gelfand triple `H^1(0, 1) ↪ L^2(0, 1) ↪ H^{-1}(0, 1)` realized via `TauCeti.W1p`, verification of **C1–C3** and uniform operator continuity of `B(q)` and `C(q)` on compact `Q ⊆ ℝ₊ × ℝ₊`, uniform-mesh linear spline ("hat") subspaces `V^N` with `dim(V^N) = N + 1` (`N ≥ 1`), verification of **C4** (`transdermal_satisfies_C4`) and **B1** (`transdermal_galerkin_satisfies_B1`), validation error metrics `RMSE_i`, `NRMSE_i`, and `NRMSE_{mean}`, and a joint non-vacuity witness on `Q = [1/2, 2] × [1/2, 2]` (`transdermal_nonvacuity_witness`).

Empirical MATLAB simulations, MCMC Metropolis sampling, two-dimensional Kolmogorov–Smirnov Monte Carlo p-value tables, and human-subject WrisTAS7 / SCRAM biosensor dataset figures and tables in Sections 6.1–6.2 (`Tables 1–3`, `Figures 1–7`) are numerical experiments rather than mathematical theorems and are not formalized.

## Module Structure

- `Papers/arxiv-2304.11806.lean` — Root entry point importing all five submodules.
- `Papers/arxiv-2304.11806/ProhorovModel.lean` — Section 2 & Corollary 1.
- `Papers/arxiv-2304.11806/Consistency.lean` — Section 3 (Theorems 3.1, 3.2, and 3.3).
- `Papers/arxiv-2304.11806/Approximation.lean` — Section 4 (Theorem 4.1, Proposition 4.3, regularized 2D simplex minimizer, and rational-weight counterexample).
- `Papers/arxiv-2304.11806/ParabolicSystems.lean` — Section 5 (**C1–C4**, Lax–Milgram/Céa resolvents, Galerkin discrete-time system, and Propositions 5.1–5.3).
- `Papers/arxiv-2304.11806/TransdermalTransport.lean` — Section 6 (1D transdermal diffusion PDE on `TauCeti.W1p`, **C1–C4**, **B1**, `RMSE`/`NRMSE`, and non-vacuity witness).
