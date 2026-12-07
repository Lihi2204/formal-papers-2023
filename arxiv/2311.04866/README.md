# Centralizers of Jacobian Derivations (`arXiv:2311.04866`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of D. I. Efimov, A. P. Petravchuk, and M. S. Sydorov, *Centralizers of Jacobian derivations* (`arXiv:2311.04866`, `main.tex`).

## Formalization Notes

The notes below record minor mathematical discrepancies observed while formalizing `main.tex` (*Centralizers of Jacobian derivations*, `arXiv:2311.04866`, by D. I. Efimov, A. P. Petravchuk, and M. S. Sydorov).

### 1. Sign in the divergence coefficient in Remark 1 (`main.tex:222–226`)

- **Source statement**: Following Lemma 2 (`main.tex:175`), which states $[T, D_f] = D_{\lambda f} - (\mathrm{div}\,T) D_f$ whenever $T(f) = \lambda f$, Remark 1 (`main.tex:223–225`) observes $D_{\lambda f} = \lambda D_f + f D_\lambda$ and writes
  $$[T, D_f] = \lambda D_f + f D_\lambda - (\mathrm{div}\,T) D_f = f D_\lambda + (\mathrm{div}\,T - \lambda) D_f.$$
- **Note**: Substituting $D_{\lambda f} = \lambda D_f + f D_\lambda$ into $D_{\lambda f} - (\mathrm{div}\,T) D_f$ gives
  $$[T, D_f] = f D_\lambda + (\lambda - \mathrm{div}\,T) D_f,$$
  with $(\lambda - \mathrm{div}\,T)$ rather than $(\mathrm{div}\,T - \lambda)$ in the second term. In the proof of Theorem 1 (`main.tex:293, 311, 322–323`), the paper uses the corrected sign $(\psi'(p) - \mathrm{div}\,T) D_p$.
- **Formalization & witness**:
  - `Papers.arxiv_2311_04866.commutator_jacobianDeriv_of_apply_eq_mul_expanded` (`Papers/arxiv-2311.04866/Basic.lean`) proves the corrected identity $[T, D_f] = f \cdot D_\lambda + (\lambda - \mathrm{div}\,T) \cdot D_f$.
  - `Papers.arxiv_2311_04866.remark1_sign_discrepancy` (`Papers/arxiv-2311.04866/Basic.lean`) verifies over $\mathbb{Q}$ for $f(x, y) = x$, $\lambda = 1$, and $T = x \partial_x + y \partial_y$ (so $T(f) = \lambda f$ and $\mathrm{div}\,T = 2$) that $[T, D_x] = -D_x = f \cdot D_1 + (1 - 2) \cdot D_x \neq f \cdot D_1 + (2 - 1) \cdot D_x = D_x$.

### 2. Implicit nonconstant assumption $f \notin \mathbb{K}$ in Lemma 1(2) (`main.tex:162–164`), Lemma 3 (`main.tex:227–230`), Corollary 1(1) (`main.tex:256–257`), Theorem 1 (`main.tex:281–287`), and Corollary 2 (`main.tex:379–384`)

- **Source statements**:
  - Lemma 1(2) (`main.tex:162–164`) states that if $p$ is a generative closed polynomial for $f$, then $\ker D_f = \mathbb{K}[p]$, without explicitly requiring $f \notin \mathbb{K}$ (when $f \in \mathbb{K}$, $D_f = 0$ so $\ker D_f = \mathbb{K}[x, y]$, whereas $\mathbb{K}[p]$ has transcendence degree at most $1$).
  - Lemma 3 (`main.tex:227–230`) states that if $[T, D_f] = 0$ and $T(f) = c \in \mathbb{K}$, then $T = D_g$ for some $g \in \mathbb{K}[x, y]$, without explicitly requiring $f \notin \mathbb{K}$ (i.e., $D_f \neq 0$).
  - Corollary 1(1) (`main.tex:256–257`) similarly omits $f \notin \mathbb{K}$ (note that the proof on `main.tex:265–267` picks $h \in \mathbb{K}[x, y]$ algebraically independent from $f$ over $\mathbb{K}$, which requires $f \notin \mathbb{K}$).
  - Theorem 1 (`main.tex:282–283`) states "$f \in \mathbb{K}[x, y]$, $f = \theta(p)$ for a generative closed polynomial $p \in \mathbb{K}[x, y]$ with $\deg \theta \ge 1$" without explicitly stating $p \notin \mathbb{K}$ (if $p \in \mathbb{K}$, then $f = \theta(p) \in \mathbb{K}$ even when $\deg \theta \ge 1$, contradicting `main.tex:319` which notes $f \neq \mathrm{const}$).
  - Corollary 2 (`main.tex:379–384`) states that if $f \in \mathbb{K}[x, y]$ is a closed polynomial, then $T \in C_{W_2(\mathbb{K})}(D_f)$ if and only if $T(f) = \psi(f)$ for some $\psi \in \mathbb{K}[t]$ with $\mathrm{div}\,T = \psi'(f)$, without explicitly requiring $f \notin \mathbb{K}$ (when $f = 0$, $f$ is closed since $\mathbb{K}[0] = \mathbb{K}$ is integrally closed in $\mathbb{K}[x, y]$, and $T = x^2 \partial_x$ commutes with $D_0 = 0$ yet $\mathrm{div}\,T = 2x \notin \mathbb{K}$).
- **Counterexample when $f \in \mathbb{K}$**: Over any field $\mathbb{K}$ of characteristic zero, take $f = 0 \in \mathbb{K}[x, y]$ and $T = x \partial_x \in W_2(\mathbb{K})$. Then $D_0 = 0$, so $[T, D_0] = 0$ and $T(0) = 0 \in \mathbb{K}$, yet $\mathrm{div}\,T = 1 \neq 0$, whereas every Jacobian derivation $D_g$ satisfies $\mathrm{div}\,D_g = 0$; hence $T \neq D_g$ for all $g \in \mathbb{K}[x, y]$.
- **Formalization & witness**:
  - `Papers.arxiv_2311_04866.kerSubalgebra_jacobianDeriv_eq_adjoin` (Lemma 1(2)), `Papers.arxiv_2311_04866.exists_jacobianDeriv_eq_of_apply_eq_C` (Lemma 3), `Papers.arxiv_2311_04866.exists_mul_jacobianDeriv_eq_of_apply_eq_zero` / `Papers.arxiv_2311_04866.exists_rat_mem_ker_smul_eq_of_apply_eq_zero` (Corollary 1(1)), `Papers.arxiv_2311_04866.mem_centralizer_jacobianDeriv_iff` (Theorem 1), and `Papers.arxiv_2311_04866.mem_centralizer_jacobianDeriv_iff_of_isClosedPolynomial` (Corollary 2) include the explicit hypothesis $f \notin \mathbb{K}$ (or $p \notin \mathbb{K}$).
  - `Papers.arxiv_2311_04866.lemma3_constant_counterexample` (`Papers/arxiv-2311.04866/CentralizerCriterion.lean`) formalizes the counterexample $f = 0$, $T = x \partial_x$ over $\mathbb{Q}$.

## Source & Attribution

- **Title**: *Centralizers of Jacobian derivations*
- **Author(s)**: D. I. Efimov, A. P. Petravchuk, M. S. Sydorov
- **Copyright**: Copyright © 2023 D. I. Efimov, A. P. Petravchuk, M. S. Sydorov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.04866v1 (`arXiv:2311.04866v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

For a polynomial $f \in \mathbb{K}[x, y]$, the associated Jacobian derivation $D_f \in W_2(\mathbb{K}) = \mathrm{Der}_{\mathbb{K}}(\mathbb{K}[x, y])$ is defined by $D_f(h) = \det J(f, h) = \partial_x f \, \partial_y h - \partial_y f \, \partial_x h$. When $\mathbb{K}$ is an algebraically closed field of characteristic zero and $f \notin \mathbb{K}$ has generative closed polynomial $p \in \mathbb{K}[x, y]$ (so $\mathbb{K}[p]$ is integrally closed in $\mathbb{K}[x, y]$ and $f = \theta(p)$ for some $\theta \in \mathbb{K}[t]$), the kernel $\ker(D_f)$ equals $\mathbb{K}[p]$, and the centralizer $C_{W_2(\mathbb{K})}(D_f)$ is a $\mathbb{K}[p]$-submodule of $W_2(\mathbb{K})$.

- [`Papers/arxiv-2311.04866/Basic.lean`](Papers/arxiv_2311_04866/Basic.lean):
  Defines `jacobianDeriv` ($D_f$), `divergence` ($\mathrm{div}\,T$), `centralizer` ($C_{W_2(\mathbb{K})}(D)$), `IsClosedPolynomial`, and `IsGenerativeClosedFor`. Proves Lemma 1(1) (`commutator_smul_smul`), the $\ker(D)$-module structure on $C_{W_2(\mathbb{K})}(D)$ (`instModuleKerSubalgebraCentralizer`), Lemma 1(3) (`exists_jacobianDeriv_eq_of_divergence_eq_zero`), Lemma 2 (`commutator_jacobianDeriv_of_apply_eq_mul`), and Remark 1 (`commutator_jacobianDeriv_of_apply_eq_mul_expanded` and `remark1_sign_discrepancy`).
- [`Papers/arxiv-2311.04866/RatFuncLurothPoly.lean`](Papers/arxiv_2311_04866/RatFuncLurothPoly.lean):
  Proves the univariate polynomial Lüroth specialization (`exists_poly_generator_ratFunc`): any intermediate field $E \subseteq \mathbb{K}(t)$ over an algebraically closed field $\mathbb{K}$ containing a nonconstant polynomial is generated over $\mathbb{K}$ by a single polynomial.
- [`Papers/arxiv-2311.04866/PolyFibration.lean`](Papers/arxiv_2311_04866/PolyFibration.lean):
  Proves the bivariate polynomial Lüroth generator theorem (`exists_poly_generator_of_isAlgebraic_ratAdjoin`), affine invariance of closed polynomials (`IsClosedPolynomial.C_mul_add`, `IsClosedPolynomial.sub_C`), and irreducibility implies closedness (`IsClosedPolynomial.of_irreducible`, Corollary 2).
- [`Papers/arxiv-2311.04866/ClosedKernel.lean`](Papers/arxiv_2311_04866/ClosedKernel.lean):
  Extends $D_p$ to $R = \mathbb{K}(x, y)$ (`ratJacobianDeriv`), proves $\ker_R(D_p) = \mathbb{K}(p)$ (`ratJacobianDeriv_ker_eq_adjoin`), and deduces Lemma 1(2) (`kerSubalgebra_jacobianDeriv_eq_adjoin`: $\ker(D_f) = \mathbb{K}[p]$).
- [`Papers/arxiv-2311.04866/CentralizerCriterion.lean`](Papers/arxiv_2311_04866/CentralizerCriterion.lean):
  Proves Lemma 3 (`exists_jacobianDeriv_eq_of_apply_eq_C` and `lemma3_constant_counterexample`), Corollary 1(1)–(2) (`exists_mul_jacobianDeriv_eq_of_apply_eq_zero`, `exists_rat_mem_ker_smul_eq_of_apply_eq_zero`, `exists_jacobianPair_of_apply_eq_C_ne_zero`), Theorem 1 (`mem_centralizer_jacobianDeriv_iff`), Corollary 2 (`mem_centralizer_jacobianDeriv_iff_of_isClosedPolynomial`, `mem_centralizer_jacobianDeriv_iff_of_irreducible`), and the Section 2 eigenfunction family and concrete example $f(x, y) = x(x - 1)y$, $g(x, y) = x^3(x - 1)y^2$ (`examplePolyG_centralizer_two_independent`, `jacobianDeriv_examplePolyG_components`).
- [`Papers/arxiv-2311.04866/CentralizerRank.lean`](Papers/arxiv_2311_04866/CentralizerRank.lean):
  Proves the existence of generative closed polynomials (`exists_isGenerativeClosedFor`, Section 1) and the Section 3 main theorem (`centralizer_free_and_finrank_eq_one_or_two`: for nonconstant $f \in \mathbb{K}[x, y]$ with generative closed polynomial $p$, $C_{W_2(\mathbb{K})}(D_f)$ is a free $\mathbb{K}[p]$-module of rank $1$ or $2$) together with the rank-2 witness `examplePolyG_centralizer_finrank_eq_two`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1 definitions (`lines 124–152`) | `jacobianDeriv`, `divergence`, `centralizer`, `IsClosedPolynomial`, `IsGenerativeClosedFor`, `exists_isGenerativeClosedFor` |
| Lemma 1(1) (`lines 157–160`) | `commutator_smul_smul` |
| Lemma 1(2) (`lines 162–164`) | `kerSubalgebra_jacobianDeriv_eq_adjoin` |
| Lemma 1(3) (`line 166`) | `exists_jacobianDeriv_eq_of_divergence_eq_zero` |
| Lemma 2 (`lines 171–176`) | `commutator_jacobianDeriv_of_apply_eq_mul` |
| Remark 1 (`lines 222–226`) | `commutator_jacobianDeriv_of_apply_eq_mul_expanded`, `remark1_sign_discrepancy` |
| Lemma 3 (`lines 227–230`) | `exists_jacobianDeriv_eq_of_apply_eq_C`, `lemma3_constant_counterexample` |
| Corollary 1(1)–(2) (`lines 254–262`) | `exists_mul_jacobianDeriv_eq_of_apply_eq_zero`, `exists_rat_mem_ker_smul_eq_of_apply_eq_zero`, `exists_jacobianPair_of_apply_eq_C_ne_zero` |
| Theorem 1 (`lines 281–287`) | `mem_centralizer_jacobianDeriv_iff` |
| Corollary 2 (`lines 379–384`) | `IsClosedPolynomial.of_irreducible`, `mem_centralizer_jacobianDeriv_iff_of_isClosedPolynomial`, `mem_centralizer_jacobianDeriv_iff_of_irreducible` |
| Section 2 Example (`lines 390–399`) | `commutator_eigen_jacobianDeriv_eq_zero`, `linearIndependent_eigen_jacobianDeriv`, `examplePolyF`, `examplePolyG`, `jacobianDeriv_examplePolyF_examplePolyG`, `jacobianDeriv_examplePolyG_components`, `examplePolyG_centralizer_two_independent` |
| Section 3 Theorem (`lines 402–404`) | `centralizer_free_and_finrank_eq_one_or_two`, `examplePolyG_centralizer_finrank_eq_two` |
