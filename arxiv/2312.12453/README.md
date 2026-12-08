# Overdrawing Urns using Categories of Signed Probabilities (`arXiv:2312.12453`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bart Jacobs and Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*, formally verifying Sections 2–8 and Appendices A–C of `act_main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Overdrawing Urns using Categories of Signed Probabilities*
- **Author(s)**: Bart Jacobs, Dario Stein
- **Copyright**: Copyright © 2023 Bart Jacobs, Dario Stein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.12453 (`arXiv:2312.12453v1`); DOI: https://doi.org/10.4204/EPTCS.397.11; EPTCS 397, 2023, pp. 172-189
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `act_main.tex` (`arXiv:2312.12453v1`, corresponding to the published EPTCS 397 text). Uncompiled helper/comment blocks (`eptcsdata.tex`, `\hide{...}`, `\ifignore ... \fi`, and `%`-comments) are excluded.
- **Formalization notes**: Two compiled-source discrepancies (the $(B^{\mathrm{T}} \cdot S)^{-1}$ transpose formula in Appendix C and a multiset print slip $2\ket{1}$ for $1\ket{2}$ in Appendix A, Example 5) are documented with compiling counterexamples and repaired statements, together with explicit domain side conditions and the joint-measure disintegration form of Theorem 1(3), in [Formalization Notes](#formalization-notes).

## Canonical Mathematical Carriers

- **Multisets** $\mathcal{M}(X)$ and $\mathcal{M}[K]\,(X)$: `X →₀ ℕ` (`Finsupp`) and `MltK X K`.
- **Discrete probability distributions** $\mathcal{D}(X)$: `Convexity.StdSimplex ℝ X` (`Mathlib.Analysis.Convex.StdSimplex`), bridged to `TauCeti.Probability.{multinomialMeasure, multivariateHypergeometricMeasure, dirichletMultinomialMeasure}`.
- **Signed discrete distributions** $\mathcal{S}(X)$ and Bayesian inversion (`†`): `ProbabilityTheory.SignedDist ℝ X`, `IsSignedDagger`, and `signedDagger` (`PaperLib.Probability.Distributions.SignedDistribution.Basic`).
- **Simplex reference measure, Dirichlet measures, and continuous bind**: `TauCeti.Probability.dirichletMeasure` and `ProbabilityTheory.{simplexRefMeasure, simplexIntegral, IsSignedSimplexDensity, signedSimplexMeasure, continuousBind}` (`PaperLib.Probability.Distributions.SignedDistribution.Simplex`).
- **Polynomial Hilbert spaces and dual bases**: `MvPolynomial.SimplexHomogPoly`, `MvPolynomial.dualMultinomialPoly`, and `Polynomial.dualBernsteinPoly` (`PaperLib.Analysis.MvPolynomial.DualMultinomial.*` and `PaperLib.Analysis.Polynomial.DualBernstein.*`).

## Module Map

| Module | Paper Coverage |
| :--- | :--- |
| [`Multisets.lean`](Papers/arxiv_2312_12453/Multisets.lean) | Section 2 (Definition 1) and Section 3 discrete Kleisli operations |
| [`DiscreteDraws.lean`](Papers/arxiv_2312_12453/DiscreteDraws.lean) | Section 3 (Eqs. (3)–(5), Definition 2, Proposition 1 items 1–8) |
| [`SignedAndDualBasis.lean`](Papers/arxiv_2312_12453/SignedAndDualBasis.lean) | Sections 5–6 (Definitions 4–7, Eqs. (8)–(12), Propositions 2–3) |
| [`DualBasisExamples.lean`](Papers/arxiv_2312_12453/DualBasisExamples.lean) | Appendix A, Example 4 ($n=3, K=2$) and $1\lvert 0\rangle + 1\lvert 1\rangle + 1\lvert 2\rangle$ dual basis polynomial |
| [`Dirichlet.lean`](Papers/arxiv_2312_12453/Dirichlet.lean) | Section 4 & Appendix B (Definition 3, Eqs. (6)–(7), Figure 1 / `Mulnom-dagger-proof.tikz`, Theorem 1 items 1–4) |
| [`SignedHypergeometric.lean`](Papers/arxiv_2312_12453/SignedHypergeometric.lean) | Sections 7–8 (Definition 8, Theorem 2, Corollary 1, Propositions 4–5 + $\mathtt{DD}$ counterexample, Definition 9, Theorem 3 / `Dirichlet-Swap.tikz`) |
| [`Examples.lean`](Papers/arxiv_2312_12453/Examples.lean) | Section 8 $\mathtt{dmn}[2]$ example and Appendix A, Example 5 ($K=2,3,4$ on $1\lvert 0\rangle + 1\lvert 1\rangle + 1\lvert 2\rangle$) |
| [`Bivariate.lean`](Papers/arxiv_2312_12453/Bivariate.lean) | Appendix C ($\mathtt{bn}[K]$, Bernstein/Hilbert matrices $(B \cdot S)^{-1}$ and $(S \cdot B^{\mathrm{T}})^{-1}$, $(B^{\mathrm{T}} \cdot S)^{-1}$ counterexamples, `Figures/dual.pdf`, Eq. (13) $\mathtt{bshg}[L, K]$ commuting square, Example 6: $\mathtt{bshg}[3, 4]\,(2)$ and $\mathtt{bshg}[3, 5]\,(2)$) |

Supporting reusable library modules in `PaperLib/`:

- `PaperLib.Probability.Distributions.SignedDistribution.{Basic,Simplex}`
- `PaperLib.Analysis.MvPolynomial.DualMultinomial.{HilbertSpace,DualBasis}`
- `PaperLib.Analysis.Polynomial.DualBernstein.{GramMatrix,OrthogonalAtoms,DualBasis}`

## Formalization Notes

The following clarifications and minor compiled-source discrepancies were identified when formalizing `act_main.tex` (`arXiv:2312.12453v1`, EPTCS 397, 2023, pp. 172–189):

1. **Appendix C (`act_main.tex:2541`): matrix transpose in the dual Bernstein formula**
   - **Compiled statement**: With the $(K+1)\times(K+1)$ change-of-basis matrix $B$ defined by $B_{i, K-j} = \binom{K}{i}\binom{K-i}{j}(-1)^{K-i-j}$ (`act_main.tex:2517`, printed as $(n+1)\times(n+1)$ at `act_main.tex:2513`) and the Hilbert Gram matrix $S_{i,j} = \int_0^1 r^i r^j \,\mathrm{d}r = \frac{1}{i+j+1}$ (`act_main.tex:2530–2538`), the text states at `act_main.tex:2541` that the dual basis of the Bernstein polynomials $\mathfrak{b}_i$ is given by $(B^{\mathrm{T}} \cdot S)^{-1}$.
   - **Discrepancy**: Under `act_main.tex:2517`, row $i$ of $B$ records the monomial coefficients of $\mathfrak{b}_i(r) = \sum_{m=0}^K B_{i,m} r^m$. Consequently, $\int_0^1 \mathfrak{b}_i(r) r^s \,\mathrm{d}r = (B \cdot S)_{i,s}$, so biorthogonality $\int_0^1 \mathfrak{b}_i(r) \mathfrak{d}_j(r) \,\mathrm{d}r = \delta_{i,j}$ requires $(B \cdot S) \cdot M = I$; hence the monomial coefficients of the dual basis $\mathfrak{d}_j$ are the columns of $(B \cdot S)^{-1}$ — or equivalently, since $S^{\mathrm{T}} = S$, the rows of $(S \cdot B^{\mathrm{T}})^{-1} = ((B \cdot S)^{-1})^{\mathrm{T}}$ — rather than $(B^{\mathrm{T}} \cdot S)^{-1}$.
   - **Formalized counterexamples and repair (`Papers/arxiv_2312_12453/Bivariate.lean`, `PaperLib/Analysis/Polynomial/DualBernstein/DualBasis.lean`)**:
     - `bernsteinMatrix_mul_hilbert_mul_transpose_inv_ne_one` and `bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_ne_one` prove at $K = 2$ that neither the columns nor the rows of $(B^{\mathrm{T}} \cdot S)^{-1}$ invert $B \cdot S$ (producing $(0,0)$ entries $0 \neq 1$ and $3 \neq 1$, respectively, also expressed integrally in `integral_Icc_bernstein_two_transpose_inv_ne_one`).
     - `dualBernsteinPoly_monomial_formula` (backed by `Polynomial.dualBernsteinPoly_eq_sum_inv_mul`) and `dualBernsteinPoly_monomial_formula_row` prove the biorthogonal expansions $\mathfrak{d}_j(r) = \sum_m ((B \cdot S)^{-1})_{m,j} r^m = \sum_m ((S \cdot B^{\mathrm{T}})^{-1})_{j,m} r^m$ for every degree $K \in \mathbb{N}$.

2. **Appendix A (`act_main.tex:2315`, Example 5): typographical multiset term in $\mathsf{shg}[3]\,(\upsilon)$**
   - **Compiled statement**: For the urn $\upsilon = 1\ket{0} + 1\ket{1} + 1\ket{2}$, the displayed chain for $\mathsf{shg}[3]\,(\upsilon) = \mathsf{hg}[3]\,(\upsilon) = 1\ket{\upsilon}$ prints the middle expression $1\bigket{1\ket{0} + 1\ket{1} + 2\ket{1}}$ at `act_main.tex:2315`.
   - **Discrepancy**: Literally interpreted, $1\ket{0} + 1\ket{1} + 2\ket{1} = 1\ket{0} + 3\ket{1}$ has total multiset size $4 \neq 3$ and does not equal $\upsilon = 1\ket{0} + 1\ket{1} + 1\ket{2}$; the final term $2\ket{1}$ is a typographical slip for $1\ket{2}$.
   - **Formalized counterexample and repair (`Papers/arxiv_2312_12453/Examples.lean`)**:
     - `erratum_urn111_typo_ne` proves $1\ket{0} + 1\ket{1} + 2\ket{1} \neq \upsilon$, $\|1\ket{0} + 1\ket{1} + 2\ket{1}\| = 4$, and $1\bigket{1\ket{0} + 1\ket{1} + 2\ket{1}} \neq 1\ket{\upsilon}$ in $\mathcal{S}(\mathcal{M}(\mathbf{3}))$.
     - `signedHypergeometricDst_urn111_3_eq_single` and `hypergeometricDstK_urn111_3_eq_single` prove $\mathsf{shg}[3]\,(\upsilon) = \mathsf{hg}[3]\,(\upsilon) = 1\ket{\upsilon}$ for $\upsilon = 1\ket{0} + 1\ket{1} + 1\ket{2}$.

3. **Explicit domain guards and continuous-discrete Bayesian inversion (`Theorem 1` item 3)**
   - Necessary nonemptiness and positivity hypotheses stated implicitly or in surrounding prose in `act_main.tex` are carried explicitly as Lean binders: `[NeZero n]` ($n \ge 1$, `act_main.tex:866, 1150, 1252`), `m ≠ 0` / `0 < K` for frequentist learning $\mathsf{flrn}$ (`act_main.tex:931`), and `[Fintype X] [Nonempty X]` for full-support Pólya draws $\mathsf{pol}[K]$ (`act_main.tex:857`).
   - Theorem 1 item 3 (`act_main.tex:1266–1272`, Figure 1 / `Mulnom-dagger-proof.tikz`) is formalized in `Papers/arxiv_2312_12453/Dirichlet.lean` via the complete five-diagram string-diagram chain (`dirichletFig_right_step1`..`4`, `dirichletFig_right_chain`), the Cho–Jacobs joint-measure disintegration equality (`dirichletThmDag_joint`, `dirichletThmDag_setIntegral`, `dirichletThmDag_withDensity`), and both pushforward marginals (`dirichletThmDag_fst_marginal`, `dirichletThmDag_fst_marginal_bind`, `dirichletThmDag_snd_marginal`).
