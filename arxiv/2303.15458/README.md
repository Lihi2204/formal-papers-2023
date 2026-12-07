# A Stochastic Method for Solving Time-Fractional Differential Equations (`arXiv:2303.15458v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nicolas L. Guidotti, Juan A. Acebrón, and José Monteiro, *A Stochastic
Method for Solving Time-Fractional Differential Equations* (`arXiv:2303.15458v6`, DOI:
`10.1016/j.camwa.2024.02.020`, *Computers & Mathematics with Applications* 159 (2024), 240–253).

All definitions, proofs, repairs, and discrepancy witnesses in `Papers/arxiv_2303_15458/` are
verified with zero `sorry`s solely under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A Stochastic Method for Solving Time-Fractional Differential Equations*
- **Author(s)**: Nicolas L. Guidotti, Juan A. Acebrón, José Monteiro
- **Copyright**: Copyright © 2023 Nicolas L. Guidotti, Juan A. Acebrón, José Monteiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.15458v6 (`arXiv:2303.15458v6`); DOI: https://doi.org/10.1016/j.camwa.2024.02.020; Computers & Mathematics with Applications, Volume 159, 1 April 2024, Pages 240–253
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

The formalization covers all compiled mathematical definitions, Theorem 1, Algorithms 1–2 and their
error/duality analysis, Kozubowski's Mittag-Leffler random variate generator, and the analytical
results in Sections 4.2–4.3 (2D discrete Laplacian spectral decomposition and stiffness ratio,
fractional Poisson expected jump count in Eq. (38), 2D random walk return probability and variance
asymptotics, FEM variation-of-constants formula, and higher-order Mittag-Leffler derivatives).
Sections 4.1, 4.4, 4.5, the empirical C++/MATLAB/MPI timing and histogram plots in Sections 4.2–4.3,
and Section 5 (Conclusion) are computational benchmarks or prose discussions without additional
mathematical theorems.

Several localized formula discrepancies in the compiled preprint—most notably the sign of $r_i$ in
Eq. (8) used in Theorem 1, the normalization of the 2D Laplacian eigenvectors in Eq. (36), the
denominator $1/(2n)$ vs. $1/2^n$ in the 2D return probability (Eq. (37)), the sign of the argument
of $P_0$, the logarithmic factor in the digamma-to-$\xi$ asymptotic (Eqs. (41)–(42)), the
$E_\alpha$ vs. $E_{\alpha,\alpha}$ kernel in the inhomogeneous FEM integral (Eq. (46)), and
index/transpose typos in Algorithms 1–2—are documented with formal discrepancy witnesses and sharp
proved repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2303_15458/Defs.lean`](Papers/arxiv_2303_15458/Defs.lean): Mittag-Leffler
  matrix-vector and scalar rate solutions (including direct Caputo ODE verification
  `caputoDeriv_scalarRateSolution`, Eq. (1), and Section 2's Mittag-Leffler definition), Caputo
  derivative normalization comparison (Eq. (2)), generator decomposition $\mat{A} = \mat{D} +
  \mat{M}$ and Hadamard factorizations via `Matrix.hadamard` (Eqs. (7)–(8)), and Mittag-Leffler
  sojourn density, survival probability, and Laplace transform formulas (Eq. (28)).
- [`Papers/arxiv_2303_15458/RenewalPathSpace.lean`](Papers/arxiv_2303_15458/RenewalPathSpace.lean):
  Bridges between `mlDensity`/`mlSurvival` and `ProbabilityTheory.mittagLefflerMeasure`, product
  sojourn-time probability measures on path space (`sojournMeasure`, `etaJumpsEvent`,
  `sojournMeasure_etaJumpsEvent_eq`), and the unified Volterra-convolution renewal series engine.
- [`Papers/arxiv_2303_15458/RenewalTheorem.lean`](Papers/arxiv_2303_15458/RenewalTheorem.lean):
  Transition probabilities `etaStepTransProb` and `transProb`, the renewal integral equation
  (Eq. (14)) and row stochasticity, the Volterra integral operator `volterraOp` (Eq. (23)), the
  Laplace-inversion proof of repaired Theorem 1 (`repairedProbRep_eq_fractionalRateSolution`,
  Eq. (10)), exact evaluation of the literal weight (`literalProbRep_eq_flipped`), and concrete
  discrepancy witnesses.
- [`Papers/arxiv_2303_15458/AlgorithmsAndSampling.lean`](Papers/arxiv_2303_15458/AlgorithmsAndSampling.lean):
  Section 3.2 Monte Carlo sample-mean unbiasedness, variance $\sigma^2 / N_p$, standard deviation
  $\sigma N_p^{-1/2}$, and Chebyshev error bound (Eq. (32)); Section 3.3 importance-sampled
  full-vector transpose representation (`fractionalRateSolution_eq_sum_transpose`,
  `repairedProbRep_eq_sum_transpose`) and Algorithm 1–2 discrepancy witnesses; Section 3.4 complete
  pushforward-measure proof of Kozubowski's Mittag-Leffler random variate formula
  (`map_kozubowskiSample_eq_mittagLefflerMeasure`, Eq. (33)) and non-monotonicity witness for
  $\alpha = 2 > 1$.
- [`Papers/arxiv_2303_15458/DiffusionSpectrum.lean`](Papers/arxiv_2303_15458/DiffusionSpectrum.lean):
  Section 4.2 2D discrete Laplacian `discreteLaplacian2D`, eigenpairs, orthonormal spectral
  solution (`fractionalRateSolution_diffusionMatrix_eq_spectral`, Eq. (36)),
  unnormalized-eigenvector discrepancy witness at $t > 0$ (`rawEigenvecMatrix_spectral_ne_two`),
  and stiffness ratio asymptotic `4 m² / π²` (`tendsto_stiffnessRatio_div_asymptotic`).
- [`Papers/arxiv_2303_15458/VarianceAndFEM.lean`](Papers/arxiv_2303_15458/VarianceAndFEM.lean):
  Section 4.2 fractional Poisson expected jump count (`expectedJumpCount_eq_const_diag`,
  `expectedJumpCount_diffusionMatrix`, Eq. (38)), 2D random walk return-probability asymptotic
  (`tendsto_walkReturnProb2D_asymptotic`, Eq. (37)), Mittag-Leffler no-event asymptotic
  (`tendsto_noEventProb_asymptotic`), digamma harmonic sums, explicit `xiApprox` logarithmic
  asymptotic and discrepancy witnesses (Eq. (41)), and Bernoulli variance scaling (Eq. (42));
  Section 4.3 FEM lumped-mass equivalence (Eq. (45)), repaired inhomogeneous Duhamel formula
  (`realLaplaceTransform_repairedFemSolution`, Eq. (46)), and higher-order Mittag-Leffler
  derivative series (`hasSum_iteratedDeriv_complex_mittagLefflerOne`,
  `hasSum_iteratedDeriv_real_mittagLefflerOne`, Eq. (47)).

## Main Results Correspondence

| Source Reference | Description | Lean Declaration (`Papers.arxiv_2303_15458.*`) |
| --- | --- | --- |
| Section 1, Eq. (1) (`sections/introduction.tex:12-14`) | Linear fractional rate solution and $\alpha = 1$ exponential reduction | `fractionalRateSolution`, `fractionalRateSolution_zero`, `fractionalRateSolution_one` |
| Section 2, Eq. (2) and Mittag-Leffler definition (`sections/background.tex:12-35`) | Caputo derivative normalization comparison; scalar Mittag-Leffler solution, Caputo ODE verification, and Laplace transform | `unnormalizedCaputoIntegral_eq_gamma_mul_caputoDerivOrder`, `unnormalizedCaputoIntegral_ne_caputoDerivOrder_half`, `hasSum_scalarRateSolution`, `caputoDeriv_scalarRateSolution`, `realLaplaceTransform_scalarRateSolution` |
| Section 3.1, Eqs. (7)–(8) (`sections/method.tex:10-26`) | Generator splitting $\mat{A} = \mat{D} + \mat{M}$, row stochasticity of $\mat{Q}$, Hadamard factorizations | `diagPart_add_offDiagPart`, `sum_transitionMatrix_row`, `offDiagPart_eq_diagPart_mul_literalWeight_mul_hadamard`, `posWeight_mul_hadamard_eq_neg_inv_diagPart_mul_offDiagPart` |
| Section 3.1, Theorem 1, Eqs. (10), (14), (23)–(31) (`sections/method.tex:28-132`) | Path-space sojourn probability, renewal equation, row stochasticity, repaired Theorem 1, and literal-weight counterexample | `sojournMeasure_etaJumpsEvent_eq`, `transProb_renewal_eq`, `sum_transProb_row`, `repairedProbRep_eq_fractionalRateSolution`, `literalProbRep_eq_flipped`, `literalProbRep_ne_fractionalRateSolution_witness` |
| Section 3.2, Algorithm 1, Eq. (32) (`sections/method.tex:135-178`) | Monte Carlo estimator unbiasedness, variance $\sigma^2/N_p$, standard error $\sigma N_p^{-1/2}$, Chebyshev bound | `integral_mcMean`, `variance_mcMean`, `sqrt_variance_mcMean`, `meas_ge_abs_mcMean_sub_mean_le`, `mittagLefflerMeasure_ne_of_ne_rate` |
| Section 3.3, Algorithm 2 (`sections/method.tex:180-224`) | Full-vector importance-sampled transpose representation and Algorithm 2 witnesses | `sum_initialStateProb_eq_one`, `fractionalRateSolution_eq_sum_transpose`, `repairedProbRep_eq_sum_transpose`, `exists_transpose_transitionMatrix_not_row_stochastic`, `algorithm2_initial_state_accumulation_witness` |
| Section 3.4, Eq. (33) (`sections/method.tex:226-235`) | Kozubowski Mittag-Leffler random variate distribution equality, $\alpha = 1$ exponential case, $\alpha > 1$ non-monotonicity | `kozubowskiSample_one`, `stieltjes_integral_mittagLeffler`, `integral_exp_neg_mul_kozubowskiSample`, `map_kozubowskiSample_eq_mittagLefflerMeasure`, `not_antitoneOn_mittagLefflerOne_two_neg` |
| Section 4.2, Eq. (36) (`sections/results.tex:18-71`) | 2D discrete Laplacian eigenpairs, orthonormal spectral solution, unnormalized witness at $t > 0$, stiffness ratio $r \sim 4 m^2 / \pi^2$ | `diffusionMatrix_mulVec_rawEigenvec`, `fractionalRateSolution_diffusionMatrix_eq_spectral`, `rawEigenvecMatrix_spectral_ne_two`, `stiffnessRatio_eq_cot_sq`, `tendsto_stiffnessRatio_div_asymptotic` |
| Section 4.2, Eqs. (37)–(42) (`sections/results.tex:99-145`) | Fractional Poisson mean jump count $\bar{n} = m^2 t^\alpha / \Gamma(\alpha + 1)$, 2D walk return probability, $P_0$ asymptotic, digamma sums, `xiApprox` logarithmic asymptotic/witness, and Bernoulli variance scaling | `expectedJumpCount_eq_const_diag`, `expectedJumpCount_diffusionMatrix`, `tendsto_walkReturnProb2D_asymptotic`, `literalReturnFormula_four_ne`, `tendsto_noEventProb_asymptotic`, `sum_inv_add_eq_digamma_sub`, `sum_asympReturnProb_eq_digamma`, `tendsto_xiApproxRepaired_log_asymptotic`, `not_tendsto_xiApproxRepaired_mul_scale_one`, `tendsto_bernoulliOutcomeVariance_xiApprox_asymptotic`, `tendsto_bernoulliOutcomeVariance_noEventProb_asymptotic` |
| Section 4.3, Eqs. (45)–(47) (`sections/results.tex:178-228`) | Lumped-mass FEM system, repaired Duhamel formula and witness, higher-order Mittag-Leffler derivative series | `fem_lumped_system_iff`, `realLaplaceTransform_repairedFemSolution`, `literalFemSolution_ne_repairedFemSolution_witness`, `hasSum_iteratedDeriv_complex_mittagLefflerOne`, `hasSum_iteratedDeriv_real_mittagLefflerOne` |

## Formalization Notes

This section records mathematical discrepancies found in the compiled LaTeX source of Nicolas L.
Guidotti, Juan A. Acebrón, and José Monteiro, *A Stochastic Method for Solving Time-Fractional
Differential Equations* (`arXiv:2303.15458v6`, DOI `10.1016/j.camwa.2024.02.020`), together with
formal discrepancy witnesses and sharp repairs verified under standard Lean axioms.

1. **Missing normalization factor $1/\Gamma(n - \alpha)$ in the Caputo derivative display**
   (Section 2, Eq. (2), `sections/background.tex:12`):
   - *Source statement*: Eq. (2) writes
     $^C D_t^\alpha f(t) = \int_0^t \frac{f^{(n)}(\tau)}{(t - \tau)^{\alpha + 1 - n}}\,d\tau$
     for $n - 1 < \alpha < n$, omitting the standard factor $1/\Gamma(n - \alpha)$ required for
     $y(t) = y_0 E_\alpha(-\lambda t^\alpha)$ in Eqs. (3)–(5) to solve
     $^C D_t^\alpha y(t) = -\lambda y(t)$.
   - *Witness and repair*: `Papers.arxiv_2303_15458.unnormalizedCaputoIntegral_eq_gamma_mul_caputoDerivOrder`
     proves that the displayed integral equals $\Gamma(n - \alpha)$ times the normalized Caputo
     derivative `MeasureTheory.caputoDerivOrder`,
     `Papers.arxiv_2303_15458.unnormalizedCaputoIntegral_ne_caputoDerivOrder_half` proves they
     differ at $n = 1$, $\alpha = 1/2$, $f(t) = t$, $t = 1$ ($2 \ne 2/\sqrt{\pi}$), and
     `Papers.arxiv_2303_15458.caputoDeriv_scalarRateSolution` verifies that $y(t) = y_0
     E_\alpha(-\lambda t^\alpha)$ solves the normalized Caputo rate equation.

2. **Sign of the diagonal weight $r_i$ in Eq. (8) and $\beta = 1$ scope of Theorem 1**
   (Section 3.1: Eq. (8) at `sections/method.tex:19-25`; Theorem 1, Eq. (10), and proof at
   `sections/method.tex:7-8, 28-39, 74-132`):
   - *Source statement*: Eq. (8) defines $r_i = (\sum_{j=1}^n |m_{ij}|)/d_i$ for $d_i = a_{ii} < 0$,
     so $r_i < 0$ whenever row $i$ has a nonzero off-diagonal entry. In Theorem 1's proof, the
     waiting-time density $f_i(s) = -d_i s^{\alpha-1} E_{\alpha,\alpha}(d_i s^\alpha)$ is positive
     because of the leading $-d_i = |d_i| > 0$, so substituting $\mat{R}(\mat{G}*\mat{Q}) =
     \mat{D}^{-1}\mat{M}$ yields $\boldsymbol{\nu}_{\mathrm{lit}}^{(\eta)} = +\mat{H}^\eta
     E_\alpha(\mat{D} t^\alpha)\vec{u}$ rather than $(-1)^\eta \mat{H}^\eta E_\alpha(\mat{D}
     t^\alpha)\vec{u}$ (Eq. (25), line 104), and the literal multiplicative expectation in Eq. (10)
     equals $E_\alpha((\mat{D} - \mat{M}) t^\alpha)\vec{u}$ instead of $E_\alpha((\mat{D} +
     \mat{M}) t^\alpha)\vec{u}$. Separately, for Theorem 1's scope, `sections/method.tex:8`
     introduces two-parameter $E_{\alpha,\beta}(\mat{A} t^\alpha)\vec{u}$ for $\beta > 0$, whereas
     Theorem 1 and its proof apply to $\beta = 1$, i.e., $E_\alpha(\mat{A} t^\alpha)\vec{u}$;
     Eqs. (25)–(27) (`sections/method.tex:104, 108, 112`) also write $E_\alpha(\mat{D} t)$ for
     $E_\alpha(\mat{D} t^\alpha)$.
   - *Witness and repair*: `Papers.arxiv_2303_15458.literalProbRep_eq_flipped` proves that the
     literal weight $r_i$ from Eq. (8) yields $E_\alpha((\mat{D} - \mat{M}) t^\alpha)\vec{u}$.
     `Papers.arxiv_2303_15458.literalProbRep_ne_fractionalRateSolution_witness` exhibits the
     $2 \times 2$ Markov generator $\mat{A} = \bigl(\begin{smallmatrix} -1 & 1 \\ 1 & -1
     \end{smallmatrix}\bigr)$, $\vec{u} = (1, 1)$, $\alpha = 1$, $t = 1$ (satisfying both
     `HasNegDiag A` and `HasNonzeroOffDiag A`), where the literal expectation equals $e^{-2} \ne 1
     = (E_1(\mat{A})\vec{u})_0$. Replacing $r_i$ with $r_i^+ = (\sum_{j=1}^n |m_{ij}|)/|d_i| =
     -r_i$ (`posWeightVec`, matching the nonnegative outcome $\{0, c m^2\}$ in Section 4.2,
     `sections/results.tex:99`) repairs Theorem 1 completely:
     `Papers.arxiv_2303_15458.repairedProbRep_eq_fractionalRateSolution` proves equality with
     $E_\alpha(\mat{A} t^\alpha)\vec{u}$ for all $\alpha \in (0, 1]$, all `HasNegDiag A`, all
     $\vec{u}$, and all $t \ge 0$.
     `Papers.arxiv_2303_15458.mittagLefflerAction_beta_ne_one_witness` witnesses that
     $E_{\alpha,\beta}(\mat{A} t^\alpha)\vec{u}$ differs from $E_\alpha(\mat{A} t^\alpha)\vec{u}$
     when $\beta = 3 \ne 1$ at $t = 0$ ($1/2 \ne 1$).

3. **Pseudocode index and transpose discrepancies in Algorithms 1 and 2**
   (Sections 3.2–3.3, `sections/method.tex:151, 153, 199–201, 203, 206`):
   - *Algorithm 1 (`sections/method.tex:151`) and Algorithm 2 (`sections/method.tex:201`)*: Inside
     the `while` loop, the sojourn time for the newly transitioned state $X_{k+1}$ is sampled from
     $ML_\alpha(d_{X_k})$ before $k$ is incremented (lines 153 and 203) rather than from
     $ML_\alpha(d_{X_{k+1}})$. `Papers.arxiv_2303_15458.mittagLefflerMeasure_ne_of_ne_rate` shows
     that distinct negative diagonal rates $d_0 \ne d_1$ induce distinct Mittag-Leffler probability
     measures.
   - *Algorithm 2 (`sections/method.tex:199–200`)*: Selecting the next state from $\mat{Q}^\intercal$
     (line 199) assumes $\mat{Q}(\mat{A})^\intercal$ is row-stochastic and equals
     $\mat{Q}(\mat{A}^\intercal)$, which fails in general—already for symmetric $\mat{A}$ with
     non-uniform off-diagonal row sums (including the Section 4.2 2D discrete Laplacian for
     $m \ge 3$) as well as for asymmetric $\mat{A}$. Moreover, line 200 ($\omega = \omega \times
     r_{X_k} g_{X_k, X_{k+1}}$) uses $\mat{A}$'s weights $r_{X_k}$ and signs $g_{X_k, X_{k+1}}$
     rather than those of $\mat{A}^\intercal$. In general, the transpose generator $\mat{A}^\intercal$
     requires all three jump matrices formed from $\mat{A}^\intercal$: $\mat{Q}(\mat{A}^\intercal)$,
     $\mat{R}^+(\mat{A}^\intercal)$ (column sums of $|\mat{M}|$ divided by $|d_k|$), and
     $\mat{G}(\mat{A}^\intercal)$ ($g_{X_{k+1}, X_k}$), as done in
     `Papers.arxiv_2303_15458.repairedProbRep_eq_sum_transpose`. Specifically,
     `Papers.arxiv_2303_15458.transitionMatrix_transpose_eq_self_of_isSymm` proves
     $\mat{Q}(\mat{A}^\intercal) = \mat{Q}(\mat{A})$ (not $\mat{Q}(\mat{A})^\intercal$) when
     $\mat{A}$ is symmetric, and
     `Papers.arxiv_2303_15458.transitionMatrix_transpose_eq_transpose_of_const_offDiagRowSum` proves
     $\mat{Q}(\mat{A}^\intercal) = \mat{Q}(\mat{A})^\intercal$ when $\mat{A}$ and $\mat{A}^\intercal$
     share a common constant off-diagonal absolute row sum $c$.
     `Papers.arxiv_2303_15458.exists_transpose_transitionMatrix_not_row_stochastic` constructs a
     $3 \times 3$ matrix with `HasNegDiag A`, `HasNonzeroOffDiag A`, and `HasNonzeroOffDiag Aᵀ`
     whose $\mat{Q}(\mat{A})^\intercal$ has row-0 sum $2/3 \ne 1$.
   - *Algorithm 2 accumulation (`sections/method.tex:206`)*: The full-vector estimator must
     accumulate into the terminal state $y_{X_k}$ (as written on line 206 of v6) rather than the
     initial state $y_{X_0}$, which would leave every coordinate $i$ with $u_i = 0$ identically
     zero. `Papers.arxiv_2303_15458.algorithm2_initial_state_accumulation_witness` witnesses this
     on $\mat{A} = \bigl(\begin{smallmatrix} -1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$, $\vec{u} =
     (1, 0)$, $\alpha = 1$, $t = 1$, where $p_1^{(0)} = 0$ while $(E_1(\mat{A})\vec{u})_1 = (1 -
     e^{-2})/2 > 0$. The repaired full-vector dual identity is proved in
     `Papers.arxiv_2303_15458.fractionalRateSolution_eq_sum_transpose` and wired directly to
     `repairedProbRep` on $\mat{A}^\intercal$ in
     `Papers.arxiv_2303_15458.repairedProbRep_eq_sum_transpose`.

4. **Unnormalized eigenvectors in the 2D spectral solution formula**
   (Section 4.2, Eq. (36), `sections/results.tex:61, 67`):
   - *Source statement*: Line 61 defines the eigenvectors $v_{(i,j)} = \sin(ix\pi/(m+1))
     \sin(jy\pi/(m+1))$, whose Euclidean norm squared is $(m+1)^2/4$ rather than $1$, and then
     Eq. (36) (line 67) writes $\hat{u}(t) = \mat{V} E_\alpha(\mat{D} t^\alpha) \mat{V}^\intercal
     \hat{u}_0$.
   - *Witness and repair*: `Papers.arxiv_2303_15458.rawEigenvecMatrix_spectral_eq_smul` proves that
     the unnormalized matrix $\mat{V}_{\mathrm{raw}}$ yields $\frac{(m+1)^2}{4} E_\alpha(\mat{A}
     t^\alpha)$, and `Papers.arxiv_2303_15458.rawEigenvecMatrix_spectral_ne_two` witnesses strict
     inequality at $m = 2$ for every $\alpha \in (0, 1]$, $\mu \ne 0$, and $t > 0$. Scaling columns
     by $2/(m+1)$ gives the orthonormal matrix `unitEigenvecMatrix m`, and
     `Papers.arxiv_2303_15458.fractionalRateSolution_diffusionMatrix_eq_spectral` proves the exact
     spectral identity $\mat{V} E_\alpha(\mat{D} t^\alpha) \mat{V}^\intercal \hat{u}_0 =
     E_\alpha(\mat{A} t^\alpha)\hat{u}_0$.

5. **Discrepancies in the 2D random walk return probability, $P_0$ sign, and digamma-to-$\xi$
   asymptotic** (Section 4.2, Eqs. (37), (41), (42), `sections/results.tex:102, 126, 139-145`):
   - *Eq. (37) (`sections/results.tex:102`)*: Writes $h_n = \bigl[\binom{n}{n/2} \frac{1}{2n}\bigr]^2$
     instead of $\bigl[\binom{n}{n/2} \frac{1}{2^n}\bigr]^2$.
     `Papers.arxiv_2303_15458.literalReturnFormula_four_ne` proves the literal formula gives
     $9/16 \ne 9/64$ at $n = 4$, and `Papers.arxiv_2303_15458.one_lt_literalReturnFormula_six`
     proves it exceeds $1$ at $n = 6$. The repaired formula `walkReturnProb2D` satisfies the
     stated asymptotic $h_{2k} \sim \frac{2}{\pi(2k+1)}$
     (`Papers.arxiv_2303_15458.tendsto_walkReturnProb2D_asymptotic`).
   - *`sections/results.tex:126`*: Writes $P_0 = E_\alpha(m^2 t^\alpha)$ with a positive argument
     instead of $E_\alpha(-m^2 t^\alpha)$. `Papers.arxiv_2303_15458.one_lt_mittagLefflerOne_pos_arg`
     proves $E_\alpha(m^2 t^\alpha) > 1$ for all $m \ge 1, t > 0, \alpha > 0$, whereas
     `Papers.arxiv_2303_15458.tendsto_noEventProb_asymptotic` proves the stated asymptotic
     $E_\alpha(-m^2 t^\alpha) \sim [m^2 t^\alpha \Gamma(1 - \alpha)]^{-1}$ as $m \to \infty$ for
     $\alpha \in (0, 1)$.
   - *Eq. (41) (`sections/results.tex:139`)*: The digamma sum $\sum_{k=1}^N \frac{2}{\pi(2k+1)}$
     evaluates to $\frac{1}{\pi}\bigl[\psi(\frac{3}{2} + N) - \psi(\frac{3}{2})\bigr]$
     (`Papers.arxiv_2303_15458.sum_asympReturnProb_eq_digamma`), whereas Eq. (41) subtracts
     $\psi(\frac{5}{2}) = \psi(\frac{3}{2}) + \frac{2}{3}$
     (`Papers.arxiv_2303_15458.digamma_five_halves_sub_three_halves`).
   - *Eqs. (41)–(42) (`sections/results.tex:139-145`, digamma-to-$\xi$ logarithmic factor)*: From
     the digamma approximation in Eq. (41), $\xi_{\mathrm{approx}}(m) = P_0 +
     \frac{P_0}{\pi}\bigl[\psi(\frac{3}{2} + \frac{1}{P_0}) - \psi(\frac{3}{2})\bigr]$ (or with
     $\psi(\frac{5}{2})$), and $P_0 = E_\alpha(-m^2 t^\alpha) \sim [m^2 t^\alpha
     \Gamma(1-\alpha)]^{-1}$, line 141 claims $\xi \sim [m^2 t^\alpha \Gamma(1-\alpha)]^{-1}$,
     omitting the logarithmic growth $\psi(\frac{3}{2} + P_0^{-1}) \sim 2 \ln m$. Both
     `Papers.arxiv_2303_15458.tendsto_xiApproxRepaired_mul_scale_atTop` /
     `not_tendsto_xiApproxRepaired_mul_scale_one` and
     `Papers.arxiv_2303_15458.tendsto_xiApproxLiteral_mul_scale_atTop` /
     `not_tendsto_xiApproxLiteral_mul_scale_one` prove that $\xi_{\mathrm{approx}}(m) \cdot m^2
     t^\alpha \Gamma(1-\alpha) \to +\infty$ (not $1$). The sharp logarithmic asymptotics are
     proved in `Papers.arxiv_2303_15458.tendsto_xiApproxRepaired_log_asymptotic` ($\xi_{\mathrm{approx}}(m)
     \sim \frac{2 \ln m}{\pi m^2 t^\alpha \Gamma(1-\alpha)}$) and
     `Papers.arxiv_2303_15458.tendsto_bernoulliOutcomeVariance_xiApprox_asymptotic`
     ($\sigma^2 \sim \frac{2 c^2 m^2 \ln m}{\pi t^\alpha \Gamma(1-\alpha)}$), while
     `Papers.arxiv_2303_15458.tendsto_bernoulliOutcomeVariance_noEventProb_asymptotic` shows that
     Eq. (42)'s $c^2 m^2 t^{-\alpha}/\Gamma(1-\alpha)$ scaling matches the leading no-event
     contribution `noEventProb α t m`.

6. **One-parameter $E_\alpha$ instead of two-parameter $E_{\alpha,\alpha}$ in the inhomogeneous
   FEM Duhamel integral** (Section 4.3, Eq. (46), `sections/results.tex:189`):
   - *Source statement*: Eq. (46) writes the forcing term as
     $\int_0^t (t - s)^{\alpha - 1} E_\alpha(\mat{A}(t - s)^\alpha)\vec{v}\,ds$ instead of
     $\int_0^t (t - s)^{\alpha - 1} E_{\alpha,\alpha}(\mat{A}(t - s)^\alpha)\vec{v}\,ds$.
     (Note that on line 191 the paper immediately sets $\vec{h} = 0$, so the forcing term vanishes
     for the numerical experiments.)
   - *Witness and repair*: `Papers.arxiv_2303_15458.literalFemSolution_ne_repairedFemSolution_witness`
     proves that at $\alpha = 1/2$, $\mat{A} = 0$, $\vec{u}_0 = 0$, $\vec{v} = (1)$, $t = 1$, the
     literal integral equals $2$ while the exact solution equals $2/\sqrt{\pi} \ne 2$.
     `Papers.arxiv_2303_15458.realLaplaceTransform_repairedFemSolution` proves that replacing
     $E_\alpha$ by $E_{\alpha,\alpha}$ (`repairedFemSolution`) satisfies the exact Laplace-domain
     inhomogeneous Caputo system $(s^\alpha \mat{I} - \mat{A})\hat{\vec{u}}(s) = s^{\alpha - 1}
     \vec{u}_0 + s^{-1}\vec{v}$.
