# Multivariate Meixner Polynomials as Birth and Death Polynomials (`arXiv:2310.04968v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were observed between displayed formulas in the compiled preprint `main.tex` (`arXiv:2310.04968v1`, 2023-10-07) and their mathematical content. Each entry cites the exact compiled location, supplies a formal counterexample verified under standard Lean axioms, and identifies the repaired formal statement.

1. **Section 5.2, compatibility identity after `\label{BDMeidef}` (`main.tex` line 491)**
   - **Printed formula**:
     $$\frac{B_j(\bm{x})}{D_j(\bm{x}+\bm{e}_j)}\frac{B_k(\bm{x}+\bm{e}_j)}{D_k(\bm{x}+\bm{e}_j+\bm{e}_k)} = \frac{c_k c_k (\beta+|x|)(\beta+|x|+1)}{(x_j+1)(x_k+1)}.$$
   - **Note**: The numerator repeats $c_k c_k$ rather than $c_j c_k$, which fails whenever $c_j \neq c_k$.
   - **Counterexample**: `Papers.arxiv_2310_04968.erratum_line491_counterexample` (`TransitionProb.lean`) at $n = 2$, $\beta = 1$, $\mathbf{c} = (1/4, 2/5)$, $\mathbf{x} = (0, 0)$, $j = 0$, $k = 1$, where the left-hand side evaluates to $1/5$ while the middle expression evaluates to $8/25 \neq 1/5$.
   - **Amended formalization**: `Papers.arxiv_2310_04968.satisfiesBDCompatibility_meixner` (`BirthDeathHamiltonian.lean`) proves the outer compatibility equality `\eqref{compcond}` in full generality for all $\mathbf{c}$ with $c_i > 0$.

2. **Section 5.2, negative binomial summation formula `\eqref{sumform}` (`main.tex` line 508)**
   - **Printed formula**:
     $$\sum_{n=0}^\infty \frac{(\gamma)_n}{n!} z^n = (1 - |z|)^{-\gamma}.$$
   - **Note**: For negative real $z \in (-1, 0)$, the series converges to $(1 - z)^{-\gamma}$ rather than $(1 - |z|)^{-\gamma}$. (Because the paper subsequently restricts to $c_j > 0$, where $|c_j| = c_j$, the parameter range `\eqref{cjrange}` itself is unaffected.)
   - **Counterexample**: `Papers.arxiv_2310_04968.erratum_line508_counterexample` (`TransitionProb.lean`) at $\gamma = 1$, $z = -1/2$, where the series equals $2/3$ while $(1 - |z|)^{-\gamma} = 2 \neq 2/3$.
   - **Amended formalization**: `Papers.arxiv_2310_04968.hasSum_pochhammer_div_factorial_mul_pow` (`TransitionProb.lean`) proves $\sum_{k=0}^\infty \frac{(\gamma)_k}{k!} z^k = (1 - z)^{-\gamma}$ for all $|z| < 1$.

3. **Section 5.4, intermediate shift step `(**)` (`main.tex` line 739)**
   - **Printed formula**:
     $$\sum_{i=1}^n c_i^{-1} x_i (1 - e^{\partial_i}) G(\beta, \bm{u}, \bm{x}; \bm{t}).$$
   - **Note**: The line prints the upward shift $e^{\partial_i}$ in place of the downward shift $e^{-\partial_i}$ from `\eqref{HtMeix}` (line 518), line 719, and the evaluated expression on line 741.
   - **Counterexample**: `Papers.arxiv_2310_04968.erratum_line739_counterexample` (`EigenSystem.lean`) at $n = 1$, $\beta = 1$, $\mathbf{c} = (1/2)$, $\mathbf{x} = (1)$, $\mathbf{t} = (1/4)$, where $(1 - e^{\partial_0})$ gives $16/27$ while $(1 - e^{-\partial_0})$ gives $-8/9 \neq 16/27$.
   - **Amended formalization**: `Papers.arxiv_2310_04968.bdDiffOp_mvMeixnerGenFun` (`EigenSystem.lean`) proves `\eqref{genform}` using the downward shift `latticeShiftDown`.

4. **Section 5.5, normalization and factored series in `\label{sec:BDsol}` (`main.tex` lines 834, 838–839, and 842–843)**
   - **Printed formulas**: Line 834 writes $\hat{\phi}_{\bm{0}}(\beta, \bm{u}; \bm{x}) = \sqrt{W(\beta, \bm{c}; \bm{x})} \sqrt{\bar{W}(\beta, \bar{\bm{c}}; \bm{m})}$, and lines 838–839 and 842–843 consequently write $\bar{W}(\beta, \bar{\bm{c}}; \bm{m})$ outside the summation over $\bm{m} \in \mathbb{N}_0^n$ instead of inside the summand.
   - **Note**: Since $\bar{W}(\beta, \bar{\bm{c}}; \bm{0}) = 1$, $\hat{\phi}_{\bm{0}}(\beta, \bm{u}; \bm{x}) = \sqrt{W(\beta, \bm{c}; \bm{x})}$, and $\bar{W}(\beta, \bar{\bm{c}}; \bm{m})$ depends on the summation index $\bm{m}$ and cannot be factored outside the sum.
   - **Counterexample**: `Papers.arxiv_2310_04968.erratum_lines834_838_counterexample` (`TransitionProb.lean`) at $n = 1$, $\beta = 1$, $\mathbf{c} = (1/2)$, $\mathbf{m} = (1)$, $\mathbf{x} = \mathbf{y} = (0)$, $t = 1$, giving a counterexample to both line 834 ($\bar{W}(1, (1/2); (1)) = 1/2 \neq 1$) and lines 838–839.
   - **Amended formalization**: `Papers.arxiv_2310_04968.mvMeixnerEigenvec_zero`, `Papers.arxiv_2310_04968.mvMeixnerTransitionProb_eq`, and `Papers.arxiv_2310_04968.hasDerivAt_mvMeixnerTransitionProb` (`TransitionProb.lean`) keep $\bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m})$ inside the $\mathbf{m}$-series.

## Source & Attribution

- **Title**: *Multivariate Meixner polynomials as Birth and Death polynomials*
- **Author(s)**: Ryu Sasaki
- **Copyright**: Copyright © 2023 Ryu Sasaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04968 (`arXiv:2310.04968v1`, 2023-10-07); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, intermediate lemmas, propositions, theorems, and proof arguments in `main.tex` (`arXiv:2310.04968v1`, 0 figures) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Single-variable background (Section 2)** is formalized in the reusable library module [`PaperLib.Analysis.OrthogonalPolynomials.Meixner`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/Meixner.lean) (`Polynomial.meixnerPoly`, `meixnerDiffOpPoly`, `meixnerWeight`, `meixnerDualNormWeight`, `meixnerGenFun`, `meixnerDiffOp`).
- **Multivariate weight and moments (Section 4, Section 5.3)** reuse the canonical negative-multinomial distribution and moment API from `TauCeti.Probability.Distributions.NegativeMultinomial`.
- **Formalization notes**: Four typographical/statement discrepancies in the compiled preprint (`main.tex` lines 491, 508, 739, and 834/838–843) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`PaperLib.Analysis.OrthogonalPolynomials.Meixner`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/Meixner.lean) | §2 (`sec:sMei`) | Univariate Meixner polynomials, generating function, orthogonality, difference operator |
| [`Papers.arxiv_2310_04968.BirthDeath`](Papers/arxiv_2310_04968/BirthDeath.lean) | §5.1 (`sec:nBDview`) | Shift operators $e^{\pm \partial_j}$, $L_{\mathrm{BD}}$, detailed balance, compatibility, stationary weights |
| [`Papers.arxiv_2310_04968.BirthDeathHamiltonian`](Papers/arxiv_2310_04968/BirthDeathHamiltonian.lean) | §5.1–§5.2 (`sec:nBDview`, `sec:nBDrates`) | Symmetric Hamiltonian $\mathcal{H}$, ladder factorization $\mathcal{A}_j^T \mathcal{A}_j$, $\widetilde{\mathcal{H}}$, Meixner rates, degree filtration |
| [`Papers.arxiv_2310_04968.CharMatrix`](Papers/arxiv_2310_04968/CharMatrix.lean) | §5.3, §5.6 | Characteristic matrix $F(\mathbf{c})$, secular equation $\mathcal{F}(\lambda)$, multiplicity bound |
| [`Papers.arxiv_2310_04968.CharSpectrum`](Papers/arxiv_2310_04968/CharSpectrum.lean) | §5.3, §5.6 | Root interlacing $\lambda_j$, $u_{ij}$, algebraic Iliev identities, $n = 2$ formulas |
| [`Papers.arxiv_2310_04968.MeixnerWeight`](Papers/arxiv_2310_04968/MeixnerWeight.lean) | §4, §5.2–§5.3 | Weight $W(\beta,\mathbf{c};\mathbf{x})$, negative-multinomial bridge, 1st/2nd moments, detailed balance |
| [`Papers.arxiv_2310_04968.IlievCompletion`](Papers/arxiv_2310_04968/IlievCompletion.lean) | §4 (`sec:frame`) | Iliev constraints `IsIlievParam`, $\bar{c}_j$, $(n+1)\times(n+1)$ orthogonal completion, transpose duality, $\det u \ne 0$ |
| [`Papers.arxiv_2310_04968.MvMeixnerPoly`](Papers/arxiv_2310_04968/MvMeixnerPoly.lean) | §4, §5.3 | Dual weight $\bar{W}$, generating function $G$, hypergeometric $P_{\mathbf{m}}$, self-duality, $n=1$ match, degree-1 eigenpolynomials and norms |
| [`Papers.arxiv_2310_04968.MvMeixnerGenFun`](Papers/arxiv_2310_04968/MvMeixnerGenFun.lean) | §4 (`nmpoly`) | Multivariate generating-function expansion `\eqref{GPolexp}`, majorant bound, polydisc uniqueness |
| [`Papers.arxiv_2310_04968.MvMeixnerOrthogonality`](Papers/arxiv_2310_04968/MvMeixnerOrthogonality.lean) | §4, §5.3 | Orthogonality theorems `\label{theoort}` and `\label{Pmort}` |
| [`Papers.arxiv_2310_04968.EigenSystem`](Papers/arxiv_2310_04968/EigenSystem.lean) | §5.4 (`sec:Hteigen`) | Linear spectrum `\label{lineareig}`, generating PDE `\eqref{genform}`, eigenpolynomial identity `\eqref{Pmeigpol}`, $\mathfrak{S}_n$ symmetry `\label{Snsymm}` |
| [`Papers.arxiv_2310_04968.ExceptionalCases`](Papers/arxiv_2310_04968/ExceptionalCases.lean) | §5.3, §5.6 (`sec:excep`) | Degree-1 eigenpolynomial converse, $n=2$ coincident eigenbasis, distinctness necessity `\label{theo:distinct}` |
| [`Papers.arxiv_2310_04968.MeixnerSpectral`](Papers/arxiv_2310_04968/MeixnerSpectral.lean) | §5.2, §5.4, §5.6 | $L^2(W)$ symmetry of $\widetilde{\mathcal{H}}$, polynomial completeness `\label{eigproof}`, singular-case eigenbases `\label{theo:sing}` |
| [`Papers.arxiv_2310_04968.TransitionProb`](Papers/arxiv_2310_04968/TransitionProb.lean) | §5.5 (`sec:BDsol`) | Orthonormal vectors $\hat{\phi}_{\mathbf{m}}$, dual orthogonality `\eqref{dualort}`, transition probability $\mathcal{T}$, BD PDE, Chapman–Kolmogorov, stationary limit, formalization notes witnesses |

## Section-by-Section Coverage

- **Section 2 (`sec:sMei`, single-variable Meixner polynomials)**:
  - Hypergeometric definition `\eqref{sMeiform}` (`Polynomial.meixnerPoly`), generating function `\eqref{sMeigen}` (`Polynomial.meixnerGenFun`, `hasSum_meixnerGenFun`), weight `\eqref{sMeiW}` & orthogonality `\eqref{sMeiorth}` (`meixnerWeight`, `meixnerDualNormWeight`, `tsum_meixnerWeight_mul_meixnerPoly`), difference equations `\eqref{sMeiHth}`–`\eqref{sMeieq}` (`meixnerDiffOpPoly`, `meixnerDiffOp`, `meixnerDiffOp_meixnerPoly`), and generating PDE `\eqref{htgensMei}` (`meixnerDiffOp_meixnerGenFun`).
- **Section 4 (`sec:frame`, Iliev's framework)**:
  - Weight `\eqref{IdefWG}`/`\eqref{nMeiWdef}` (`mvMeixnerWeight`, `hasSum_mvMeixnerWeight`), constraints `\eqref{ocond1}`–`\eqref{ocond2}`/`(I.2.3a)`–`(I.2.3b)` (`IsIlievParam`, `ilievB`, `isIlievParam_iff_ilievB`), dual parameters `\label{cbardef}`/`\eqref{barcdef}` (`mvMeixnerDualParam`, `sum_mvMeixnerDualParam`, `isIlievParam_transpose`, `mvMeixnerDualParam_transpose`).
  - Generating function `\label{ngenfundef}`/`\eqref{nGdef}` (`mvMeixnerGenFun`), series expansion `\label{nmpoly}`/`\eqref{GPolexp}` (`hasSum_mvMeixnerGenFun`, `tsum_mvMeixnerGenFun_eq`), hypergeometric polynomial form `\label{nPform}`/`\eqref{Pm}` (`mvMeixnerPoly`, `eval_natCast_mvMeixnerPoly_symm`), and general orthogonality `\label{theoort}`/`\eqref{ortrel}`/`\eqref{barWdef}` (`mvMeixnerDualWeight`, `tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam`).
- **Section 5.1–5.2 (`sec:nBDview`, `sec:nBDrates`, Birth-and-Death setup & Meixner rates)**:
  - Generator $L_{\mathrm{BD}}$ `\eqref{bdeqformal2}`–`\eqref{LBDop1}` (`bdOperator`, `bdOperatorMatrix`), detailed balance & compatibility `\eqref{zerocond}`–`\eqref{compcond}` (`SatisfiesDetailedBalance`, `SatisfiesBDCompatibility`, `existsUnique_satisfiesDetailedBalance`), symmetric Hamiltonian $\mathcal{H}$ and ladder factorization `\eqref{Hdef}`–`\eqref{zeromodes}` (`bdLadderOp`, `bdLadderOpAdj`, `bdHamiltonian`, `bdHamiltonian_eq_sum_ladderOpAdj_ladderOp`), difference operator $\widetilde{\mathcal{H}}$ `\eqref{Hthdef}`–`\eqref{Hthzero}` (`bdDiffOp`), Meixner rates `\label{BDMeidef}` (`meixnerBirthRate`, `meixnerDeathRate`, `satisfiesDetailedBalance_meixner`, `bdOperator_mvMeixnerWeight_eq_zero`), and total-degree filtration `mvMeixnerDiffOpPoly_mem_restrictTotalDegree`.
- **Section 5.3 (`sec:nMort`, degree-1 construction & orthogonality)**:
  - Degree-1 eigenpolynomial equations `\eqref{deg1form}`–`\eqref{lambdaeq}` (`mvMeixnerDiffOpPoly_mvMeixnerPoly_single`, `mvMeixnerDiffOpPoly_one_add_linear_eq_iff`, `mvMeixnerDiffOpPoly_one_add_linear_coeff_eq`), characteristic polynomial and secular equation `\eqref{chareq}`–`\eqref{clambrel}` (`meixnerCharMatrix`, `meixnerCharPoly`, `roots_meixnerCharPoly`, `canonicalMeixnerParam`), degree-1 orthogonality and norms `\eqref{0jort}`–`\eqref{jkort}` (`tsum_mvMeixnerWeight_mul_mvMeixnerPoly_single_{zero,ne,sq}`), and orthogonality Theorem `\label{Pmort}` (`tsum_mvMeixnerWeight_mul_mvMeixnerPoly`).
- **Section 5.4 (`sec:Hteigen`, full eigensystem & symmetry)**:
  - Linear spectrum Proposition `\label{lineareig}` (`meixnerSpectrum`, `meixnerSpectrum_eq_of_mvMeixnerDiffOpPoly_eq`), generating-function PDE `\eqref{genform}` (`bdDiffOp_mvMeixnerGenFun`), eigenpolynomial equation `\eqref{Pmeigpol}` (`bdDiffOp_mvMeixnerPoly`, `mvMeixnerDiffOpPoly_mvMeixnerPoly`), $L^2(W)$ symmetry & completeness Theorem `\label{eigproof}` (`meixnerInner_mvMeixnerDiffOpPoly_symm`, `span_mvMeixnerPoly_eq_top`, `isEigenpolynomial_iff_mem_span_spectrum`), and $\mathfrak{S}_n$ symmetry Proposition `\label{Snsymm}` (`mvMeixnerPoly_perm_cols`, `rename_mvMeixnerPoly_canonical`).
- **Section 5.5 (`sec:BDsol`, transition probability & Chapman–Kolmogorov)**:
  - Orthonormal basis $\hat{\phi}_{\mathbf{m}}$ `\eqref{ortphiderf}`, direct and dual orthogonality `\eqref{ortrel2}`, `\eqref{dualort}` (`mvMeixnerEigenvec`, `tsum_mvMeixnerEigenvec_mul`, `tsum_mvMeixnerEigenvec_dual`), transition probability `\eqref{Tran1}` (`mvMeixnerTransitionProb`, `mvMeixnerTransitionProb_eq`, `mvMeixnerTransitionProb_zero`), Birth-and-Death PDE (`hasDerivAt_mvMeixnerTransitionProb`, `deriv_mvMeixnerTransitionProb_eq_bdOperator`), Chapman–Kolmogorov identity (`tsum_mvMeixnerTransitionProb_mul_mvMeixnerTransitionProb`), total mass (`tsum_mvMeixnerTransitionProb_eq_one`), and stationary limit (`tendsto_mvMeixnerTransitionProb_atTop`).
- **Section 5.6 (`sec:excep`, exceptional cases)**:
  - Explicit $n = 2$ eigenvalues and coincident orthogonal eigenbasis `\label{sec:n2exc}` (`meixnerEigenvalue_two_zero`, `meixnerEigenvalue_two_one`, `coincidentTwoPoly0`, `coincidentTwoPoly1`), singular-parameter orthogonal eigenbasis Theorem `\label{theo:sing}` (`exists_orthogonal_eigenpoly_basis_restrictTotalDegree`, `exists_complete_orthogonal_eigenpoly_family`), and distinctness necessity Theorem `\label{theo:distinct}` (`not_exists_isIlievParam_and_deg1_eigenpoly_of_not_injective`, `exists_isIlievParam_and_deg1_eigenpoly_iff_injective`, `X_sub_X_notMem_span_unit_const_deg1_eigenpoly`).
