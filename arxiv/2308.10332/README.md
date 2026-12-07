# Boson Operator Ordering Identities from Generalized Stirling and Eulerian Numbers

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Robert S. Maier, *Boson Operator Ordering Identities from Generalized Stirling and Eulerian Numbers*, `arXiv:2308.10332v4` (2023-08-20; published in *Adv. in Appl. Math.* 156 (2024), Paper No. 102678).

### 1. Diagonal Factor in Generalized Vandermonde LDU Decomposition (Eq. (38))

- **Compiled source location (`arXiv:2308.10332v4`)**: Section 4, Eq. (38) and the sentence immediately following it (`main.tex`, lines 1141–1147).
- **Note**: After establishing the LU decomposition $\mathcal{V}(\alpha, \beta; r) = \hat{\mathcal{S}}(\alpha, \beta; r)\,\mathcal{P}^t$ in Eq. (19) (`main.tex`, line 787), where $\hat{S}_{n,k}(\alpha, \beta; r) := \beta^k k!\, S_{n,k}(\alpha, \beta; r)$ (`main.tex`, line 714), lines 1141–1147 write the factorization in terms of the unscaled matrix $\mathcal{S}(\alpha, \beta; r)$ as
  $$
    \mathcal{V}(\alpha, \beta; r) = \mathcal{S}(\alpha, \beta; r)\,\mathcal{D}(\beta)\,\mathcal{P}^t,
  $$
  and state on line 1147 that the $(k, k)$ diagonal entry of $\mathcal{D}(\beta)$ equals $\beta^k / k!$. Since $\hat{S}_{n,k} = \beta^k k!\, S_{n,k}$ (matching the classical Stirling Vandermonde factorization of Cheon and Kim, *Linear Algebra Appl.* 329 (2001), 49–59, cited on line 1157), the $(k, k)$ diagonal entry of $\mathcal{D}(\beta)$ is $\beta^k k!$ rather than $\beta^k / k!$.
- **Lean counterexample**: `Papers.arxiv_2308_10332.vandermonde_ldu_div_factorial_counterexample` (`Papers/arxiv_2308_10332/Fundamentals.lean`) evaluates the $(n, x) = (2, 2)$ entry at the classical specialization $(\alpha, \beta; r) = (0, 1; 0)$ discussed on lines 1151–1157: using $1^k / k!$ gives $\sum_{k=0}^2 S_{2,k}(0,1;0)\,(1^k / k!)\,\binom{2}{k} = 5/2$, whereas $\mathcal{V}(0,1;0)_{2,2} = 2^2 = 4$.
- **Amended Lean theorem**: `Papers.arxiv_2308_10332.vandermonde_ldu` (`Papers/arxiv_2308_10332/Fundamentals.lean`) proves $\hat{\mathcal{S}}(\alpha, \beta; r) = \mathcal{S}(\alpha, \beta; r)\,\mathcal{D}(\beta)$ and $\mathcal{V}(\alpha, \beta; r) = \mathcal{S}(\alpha, \beta; r)\,\mathcal{D}(\beta)\,\mathcal{P}^t$ for all $\alpha, \beta, r \in \mathbb{C}$ with $\mathcal{D}(\beta)_{k,k} = \beta^k k!$ (`diagScalingMat`), together with unit diagonal entries on $\mathcal{S}(\alpha, \beta; r)$ and $\mathcal{P}^t$.

### 2. Scaling Factor in Finite-Difference Formula for Split-Excess Coefficients

- **Compiled source location (`arXiv:2308.10332v4`)**: Section 6, unnumbered displayed equation immediately following the split-excess cases of Theorem 6.5 (`main.tex`, lines 1838–1843).
- **Note**: Following Eq. (22a) of Theorem 4.1, which expresses the scaled number $\hat{S}_{n,k}(\alpha, \beta; r) = \beta^k k!\, S_{n,k}(\alpha, \beta; r)$ (`main.tex`, line 714), lines 1840–1842 write for $e, e' \ge 0$ ($L + R \ge 1$, $L' + R' \ge 1$):
  $$
    S_{n,k}(-e, -e';\, R - R') = \sum_{j=0}^k (-1)^{k-j}\, \frac{(R - R' - e' j)^{\overline{n}, e}}{j!\,(k - j)!}.
  $$
  While division by $k!$ cancels the $k!$ factor from $\hat{S}_{n,k} = (-e')^k k!\, S_{n,k}$, the factor $(-e')^k$ on the left-hand side (equivalently $(-e')^{-k}$ on the right-hand side when $e' \neq 0$) is omitted.
- **Lean counterexample**: `Papers.arxiv_2308_10332.generalizedStirling_neg_neg_unscaled_sum_counterexample` (`Papers/arxiv_2308_10332/StirlingOrdering.lean`) checks the parameters $(L, R, L', R') = (3, 0, 2, 0)$ (so $e = 2 \ge 0$ and $e' = 1 \ge 0$) at $(n, k) = (1, 1)$: $S_{1,1}(-2, -1; 0) = 1$, whereas the right-hand sum evaluates to $-1$.
- **Amended Lean theorems**: `Papers.arxiv_2308_10332.neg_pow_mul_generalizedStirling_neg_neg_eq_sum` (`Papers/arxiv_2308_10332/StirlingOrdering.lean`) proves the unconditional identity $(-e')^k S_{n,k}(-e, -e'; R - R') = \sum_{j=0}^k (-1)^{k-j} (R - R' - e' j)^{\overline{n}, e} / (j!\,(k - j)!)$ for all $e, e', R, R' \in \mathbb{C}$, and `Papers.arxiv_2308_10332.generalizedStirling_neg_neg_eq_sum` restores the $(-e')^{-k}$ prefactor for all $e' \neq 0$.

## Source & Attribution

- **Title**: *Boson Operator Ordering Identities from Generalized Stirling and Eulerian Numbers*
- **Author(s)**: Robert S. Maier
- **Copyright**: Copyright © 2023 Robert S. Maier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.10332 (`arXiv:2308.10332v4`); DOI: https://doi.org/10.1016/j.aam.2024.102678; Adv. in Appl. Math. 156 (2024), Paper No. 102678, 34 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, closed-form specializations, and the Section 5 integer-$r$ binomial-sum conjecture (Conjecture 5.3) of `arXiv:2308.10332v4` (`main.tex`, lines 1–2740). Every result is proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Two minor scaling discrepancies in the compiled source text (at `main.tex`, lines 1141–1147 and lines 1840–1842) are documented with compiling counterexamples and amended statements in `## Formalization Notes`. The Section 5 heuristic conjecture (Conjecture 5.3; `main.tex`, lines 1459–1467) is proved unconditionally as a theorem for all $0 \le k \le n$ and $r \in \mathbb{Z}$.

## Module & Section Map

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sections 2–3 | [`Algebra.lean`](Papers/arxiv_2308_10332/Algebra.lean) | Strided factorials; $W_{\mathbb{C}}$, $\tilde W_{\mathbb{C}}$, and $W_{\mathbb{C}}(s)$; anti-normal ordering (Eq. (11)); $E$-excess gradings and singly generated balanced subalgebras; Tait–Toscano–Viskov and symmetrized identities; Lemma 3.1 (generalized Boole identities); formal adjoint `*` |
| Section 4 | [`Fundamentals.lean`](Papers/arxiv_2308_10332/Fundamentals.lean) | Polynomial-basis definitions and uniqueness; infinite-matrix $\mathrm{LU}$/$\mathrm{LDU}$ decompositions and Spivey–Pan decomposition; finite-difference formulas (Theorem 4.1); binomial-transform duality (Theorem 4.2); row polynomials, Möbius transforms, formal and convergent complex bivariate EGFs (Theorem 4.3), PDEs, GKP recurrences (Theorem 4.4), reflection symmetry, $r$-difference equations (Theorem 4.5), and Gregory–Newton expansions |
| Section 5 | [`StirlingClosedForms.lean`](Papers/arxiv_2308_10332/StirlingClosedForms.lean) | $r$-Stirling, $r$-Lah, and $r$-Bessel families and shift identities; Theorem 5.1 (i)–(iv') and Theorem 5.2 (v)–(vi) via desingularized terminating Gauss series ${}_2\hat F_1$; proof of Conjecture 5.3 (`scaledGeneralizedStirling_neg_one_two_int_eq_sum`); probabilists' Hermite polynomial connection identities and positive-term summations |
| Sections 6 & 1 | [`StirlingOrdering.lean`](Papers/arxiv_2308_10332/StirlingOrdering.lean) | Normal ordering (Theorems 6.1–6.2), Katriel and $r$-Lah triples, symmetrized corollary (Corollary 6.3), four-family parametric expansions in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ (Theorem 6.4) and $W_{\mathbb{C}}$ (Theorem 6.5, Eq. (3)), split-excess cases, and explicit boson expansions for $({a^\dagger}^3 a)^n$ (Proposition 6.6), ${a^\dagger}^n ({a^\dagger}^2 a)^n$, $({a^\dagger}^2 a a^\dagger)^n$, and Hermite-coefficient triples |
| Section 7 | [`EulerianClosedForms.lean`](Papers/arxiv_2308_10332/EulerianClosedForms.lean) | Theorem 7.1 (i)–(vi), Section 8 specializations, formal and complex-analytic row-polynomial series, classical permutation descent and type-$B$ Eulerian bridges, and prefixed-word descent counts |
| Sections 8 & 1 | [`EulerianOrdering.lean`](Papers/arxiv_2308_10332/EulerianOrdering.lean) | Four-family parametric Eulerian expansions in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ (Theorem 8.1) and $W_{\mathbb{C}}$ (Theorem 8.2, Eq. (6)), reflection and adjoint equivalences, expansions of $({a^\dagger}^L a {a^\dagger}^R)^n$ in twistings of $a^n$, and explicit signed/odd-binomial expansions |
| Root export | [`../arxiv_2308_10332.lean`](Papers/arxiv_2308_10332/Umbrella.lean) | Public re-export of all paper modules |

## Upstream Reusable Library Modules Added

* `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Desingularized`: desingularized terminating ${}_2\hat F_1$ polynomials, binomial power-series representations, and $(1 \pm w)^\alpha (1 \mp w)^\beta$ coefficient identities.
* `PaperLib.RingTheory.WeylAlgebra.Extended`: extended Weyl algebra $\tilde W(R, E, \varphi, \sigma)$ as a `TauCeti.OreExtension`, $E$-excess grading, formal adjoint anti-automorphism, generalized Boole / Toscano–Maier identities, and embeddings of `WeylAlgebra R Unit` and `DeformedWeylAlgebra R s`.
* `PaperLib.Combinatorics.Enumerative.GeneralizedStirling`: three-parameter Hsu–Shiue generalized Stirling numbers $S_{n,k}(\alpha, \beta; r)$ and $\hat S_{n,k}(\alpha, \beta; r)$ over arbitrary commutative rings, matrix multiplication, finite differences, Newton shifts, and formal/complex EGFs.
* `PaperLib.Combinatorics.Derangements.GeneralizedEulerian`: three-parameter generalized Eulerian numbers $E_{n,k}(\alpha, \beta; r)$, row polynomials, Worpitzky expansions, binomial duality with $\hat S_{n,k}$, $r$-difference equations, and formal/complex EGFs.
