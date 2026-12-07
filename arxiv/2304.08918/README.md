# Formalization of `arXiv:2304.08918`: Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the compiled mathematical statement discrepancies identified while formalizing Kwalombota Ilwale, *Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology* (`arXiv:2304.08918v1`, `symmetricsigmatau.tex`, submitted 2023-04-18). Each entry pairs the compiled preprint location with a compiling Lean 4 counterexample satisfying all stated assumptions and the corresponding repaired Lean declarations proved under standard Lean axioms.

### 1. Proposition 3.2 (Section 3.2, `symmetricsigmatau.tex` lines 748–753)

- **Compiled statement**: Assuming $(\sigma, \tau)$ is a strongly regular pair of endomorphisms on $\mathcal{A}$ and every $(\sigma,\tau)$-derivation $\mathcal{A} \to M$ is symmetric, the proposition concludes $H^1_{(\sigma,\tau)}(\mathcal{A}, M) = H^1_{(\tau,\sigma)}(\mathcal{A}, M) = 0$.
- **Note**: Symmetry of every $(\sigma,\tau)$-derivation implies $H^1_{(\sigma,\tau)}(\mathcal{A}, M) = 0$, but does not imply that every $(\tau,\sigma)$-derivation into $M$ is symmetric; hence $H^1_{(\tau,\sigma)}(\mathcal{A}, M)$ can still be nontrivial. Vanishing of both cohomology groups requires assuming that every $(\tau,\sigma)$-derivation into $M$ is symmetric as well (which holds automatically when $M = \mathcal{A}$ is commutative).
- **Counterexample (`Cohomology.lean`: `prop32_counterexample`)**: Over the commutative $\mathbb{Q}$-algebra $\mathcal{A} = \mathbb{Q} \times \mathbb{Q}[\varepsilon]/(\varepsilon^2)$ (`Prop32Alg`) with $\sigma = \mathrm{id}$, $\tau(c, a + b\varepsilon) = (a, c)$, and the $1$-dimensional bimodule $M = \mathbb{Q}$ (`Prop32CounterexampleBimodule`) with $(c, a + b\varepsilon) \cdot m = c m$ and $m \cdot (c, a + b\varepsilon) = a m$, the pair $(\sigma, \tau)$ is strongly regular and every $(\sigma,\tau)$-derivation $\mathcal{A} \to M$ vanishes (hence is symmetric), yet $(c, a + b\varepsilon) \mapsto b$ is an outer $(\tau,\sigma)$-derivation, so $H^1_{(\tau,\sigma)}(\mathcal{A}, M)$ is nontrivial.
- **Amended declarations (`Cohomology.lean`)**: `subsingleton_sigmaTauCohomology_one_of_stronglyRegular` (the unconditional $H^1_{(\sigma,\tau)}(\mathcal{A}, M) = 0$ half), `subsingleton_sigmaTauCohomology_one_both_of_stronglyRegular` (adding symmetry of $(\tau,\sigma)$-derivations for $H^1_{(\tau,\sigma)}(\mathcal{A}, M) = 0$), and `subsingleton_sigmaTauCohomology_one_comm_of_stronglyRegular` (the self-bimodule case on commutative algebras).

### 2. Proposition 4.10, Corollary 4.12, and Section 5 Matrix Connection (`symmetricsigmatau.tex`, lines 1125–1138, 1219–1225, and 1503–1527)

- **Compiled statements**: Proposition 4.10 asserts that whenever each $X_a$ is inner with witness $f_a \in \mathcal{A}$, setting $\nabla_{X_a}(m) = f_a \hat{\tau}_a(m) - \hat{\sigma}_a(m) f_a$ defines a $(\sigma,\tau)$-bimodule connection on $T\Sigma \times M$. Corollary 4.12 asserts that for every strongly regular symmetric $(\sigma,\tau)$-algebra and every left $\Sigma$-module $M$, there exists a unique symmetric left $(\sigma,\tau)$-connection on $M$. Similarly, Section 5's matrix worked example (Equation (5.5), lines 1503–1527) defines a left $(\sigma,\mathrm{id})$-connection on $M_N(\mathbb{C})$ from $\nabla_{X_a}(A) = A - U_a A U_a^{-1} \Gamma_a$ on generators.
- **Note**: The tangent space $T\Sigma$ is spanned over $\mathbb{K}$ by $\{X_a\}_{a \in I}$. Specifying $\nabla_{X_a}(m)$ on generators yields a well-defined $\mathbb{K}$-linear map $T\Sigma \to \mathrm{End}_{\mathbb{K}}(M)$ if and only if the assigned operators respect every $\mathbb{K}$-linear relation $\sum_a c_a X_a = 0$ in $T\Sigma$ (satisfied automatically when $\{X_a\}_{a \in I}$ is $\mathbb{K}$-linearly independent). Uniqueness in Proposition 4.11 and Corollary 4.12 holds unconditionally, whereas existence fails in general without this compatibility condition.
- **Counterexamples (`Connections.lean`: `prop410_counterexample`, `cor412_counterexample`; `MatrixCurvature.lean`: `matrixSymmConnection_counterexample`)**: Take $\mathcal{A} = \mathbb{Q}[X]$, $I = \mathrm{Fin}\,2$, $\sigma_a(p)(X) = p(X - 1)$, $\tau_a = \mathrm{id}$, $X_0 = \delta$, $X_1 = 2\delta$ (so $X_1 = 2 X_0$ in $T\Sigma$), $M = \mathbb{Q}[X]$ with $\hat{\sigma}_a = \sigma_0$, $\hat{\tau}_0 = \mathrm{id}$, $\hat{\tau}_1 = 2\,\mathrm{id}$, $f_0 = 1$, and $f_1 = 2$. Then $\Sigma$ is strongly regular and symmetric and each $X_a$ is inner with witness $f_a$, yet $f_1 \hat{\tau}_1(1) - \hat{\sigma}_1(1) f_1 = 2 \neq 0 = 2(f_0 \hat{\tau}_0(1) - \hat{\sigma}_0(1) f_0)$, ruling out any bimodule connection satisfying the pointwise formula and any symmetric left connection on $(M, \{(\hat{\sigma}_a, \hat{\tau}_a)\})$. Analogously, over $M_2(\mathbb{Q})$ with commuting $U_0 = U_1 = \mathrm{diag}(1, 2)$ (so $X_0 = X_1$ in $T\Sigma$), $\Gamma_0 = 0$, and $\Gamma_1 = \mathds{1}$, no left connection satisfies $\nabla_{X_a}(A) = A - U_a A U_a^{-1}\Gamma_a$.
- **Amended declarations (`Connections.lean`, `MatrixCurvature.lean`)**: `innerBimoduleConnection`, `innerBimoduleConnectionOfLinearIndependent`, `existsUnique_symmetric_leftConnection`, `existsUnique_symmetric_leftConnection_of_linearIndependent` (alongside unconditional uniqueness `LeftConnection.subsingleton_isSymmetric`), `matrixSymmConnection`, and `matrixSymmConnectionOfLinearIndependent`.

### 3. Proposition 6.2 and Corollary 6.3 (Section 6.1, `symmetricsigmatau.tex`, lines 1606–1613 and 1631–1635)

- **Compiled statements**: For a $(\sigma,\tau)$-derivation $X$ on a commutative algebra $\mathcal{A}$:
  - Proposition 6.2 asserts that if $g_0 \in \mathcal{A}$ satisfies $\delta(g_0) \mid \delta(f) X(g_0)$ for all $f \in \mathcal{A}$, then $X(f) = X(g_0)\delta(f)/\delta(g_0)$.
  - Corollary 6.3 asserts that $X$ is inner if and only if there exists $g_0 \in \mathcal{A}$ such that $\delta(g_0) \mid X(g_0)$.
- **Note**: Cancellation of $\delta(g_0)$ in $X(f)\delta(g_0) = X(g_0)\delta(f)$ requires $\delta(g_0) = \tau(g_0) - \sigma(g_0)$ to be a regular element (not a zero divisor) in $\mathcal{A}$. Without `IsRegular (τ g₀ - σ g₀)`, both Proposition 6.2 and Corollary 6.3 fail—trivially when $\delta(g_0) = 0$ (where $g_0 = 1$ always satisfies $\delta(1) = 0 \mid X(1) = 0$), and even when $(\sigma,\tau)$ is a regular pair and $\delta(g_0) \neq 0$ is a nonzero zero divisor. Moreover, the forward (`⇒`) implication of the biconditional in Corollary 6.3 requires `IsRegularPair σ τ` so that a regular $\delta(g_0)$ exists (when $\sigma = \tau$ on a nontrivial algebra, $0$ is inner while $\delta(g_0) = 0$ is never regular).
- **Counterexamples (`UfdDerivations.lean`: `prop62_counterexample_zero`, `prop62_counterexample_regular_pair`, `cor63_counterexample_regular_pair`)**:
  1. On $\mathbb{Q}[X]$ with $\sigma(p)(X) = p(2X)$, $\tau = \mathrm{id}$, $X = D_2$ (the outer Jackson derivative), and $g_0 = 1$, we have $\delta(1) = 0$ dividing both $X(1) = 0$ and $\delta(f) X(1) = 0$, while $D_2$ is neither $0$ nor inner.
  2. On $\mathbb{Q}[X] \times \mathbb{Q}[Y]$ with $\sigma(p, r) = (p(2X), r(2Y))$, $\tau = \mathrm{id}$, $X(p, r) = (D_2(p), 0)$, and $g_0 = (0, Y)$, the pair $(\sigma,\tau)$ is regular and $\delta(g_0) = (0, -Y) \neq 0$ divides $X(g_0) = (0, 0)$ and $\delta(f) X(g_0)$, yet $(0, 0) \neq X$ and $X$ is outer.
- **Amended declarations (`UfdDerivations.lean`)**: `sigmaTauDerivation_eq_quot_of_isRegular`, `sigmaTauDerivation_existsUnique_quot_of_isRegular`, `SigmaTauDerivation.isInner_of_isRegular_delta_dvd` (requiring `IsRegular (τ g₀ - σ g₀)`), and `SigmaTauDerivation.isInner_iff_exists_isRegular_delta_dvd` (requiring `IsRegularPair σ τ`).

### 4. Equation (6.5) (Section 6.2, `symmetricsigmatau.tex`, lines 1875–1892)

- **Compiled statement and derivation**: The paper defines $\nabla : T\Sigma_{\hat{g}} \times T\Sigma_{\hat{g}} \to T\Sigma_{\hat{g}}$ by $\nabla_{X_f}(X_g) = f X_{\delta(g)} = f(\hat{\tau}(X_g) - \hat{\sigma}(X_g))$ and claims this satisfies both twisted Leibniz rules.
- **Note**: In lines 1884–1885 (and 1890–1891), $f \delta(g) X_{\tau(h)}$ is rewritten as $X_f(g) \hat{\tau}(X_h)$, which omits the factor $1/\hat{g}$ because $X_f(g) = f\,\delta(g)/\hat{g}$ rather than $f\,\delta(g)$. Whenever $\hat{g} \neq 1$, the unscaled formula $\nabla_{X_f}(X_g) = f X_{\delta(g)}$ fails both twisted Leibniz rules.
- **Counterexample (`CommutativeCurvature.lean`: `eq65_counterexample`)**: On $\mathbb{Q}[X]$ with $\sigma(p)(X) = p(2X)$, $\tau = \mathrm{id}$, and $\hat{g} = -X$ (so $X_1 = D_2$ and $X_1(X) = 1$), the literal formula $T(X_f)(X_g) = f X_{\delta(g)}$ gives $T(X_1)(X \cdot X_1) = X_{-X}$ whereas $\sigma(X) T(X_1)(X_1) + X_1(X)\hat{\tau}(X_1) = X_1$, violating the left Leibniz rule since $X_{-X} \neq X_1$ in $T\Sigma_{\hat{g}}$.
- **Amended declarations (`CommutativeCurvature.lean`)**: `divTangentConnection` (defined by $\nabla_{X_f}(X_g) = f X_{\delta(g)/\hat{g}} = X_{X_f(g)}$), `isSymmetric_divTangentConnection` (satisfying both twisted Leibniz rules), `divTangentConnection_eq_eq65_of_gHat_eq_one` (recovering eq. (6.5) when $\hat{g} = 1$), and `divTangentConnection_eq_unique_of_stronglyRegular` (agreement with Corollary 4.12 when $(\sigma,\tau)$ is strongly regular).

### 5. Proposition 6.7 (Section 6.2, `symmetricsigmatau.tex`, lines 1906–1936)

- **Compiled statement and proof**: Under the $(\sigma,\mathrm{Id})$-Lie algebra structure on $T\Sigma_{\hat{g}}$ with $R(X_f \otimes X_g) = X_{\sigma(g)} \otimes X_{\sigma^{-1}(f)}$, Proposition 6.7 claims that any left $(\sigma,\mathrm{Id})$-connection $\nabla$ on a left $\Sigma_{\hat{g}}$-module $(M, \{(\hat{\sigma}, \hat{\tau})\})$ satisfying $\nabla_{f X_g}(m) = f\nabla_{X_g}(m)$ has zero curvature.
- **Note**: In lines 1927–1929, the proof expands $\nabla_{X_f}(g\nabla_{X_1}(m))$ as $\sigma(g)\nabla_{X_f}(\nabla_{X_1}(m)) + X_f(g)\nabla_{X_1}(m)$, dropping the $\hat{\tau}$ twist on $\nabla_{X_1}(m)$. Because $\tau = \mathrm{Id}$ only forces $\hat{\tau}(fm) = f\hat{\tau}(m)$ and does not require $\hat{\tau} = \mathrm{Id}_M$, the exact curvature is
  $$\mathrm{Curv}(X_f, X_g)(m) = \bigl(X_f(g) - X_{\sigma(g)}(\sigma^{-1}(f))\bigr)\bigl(\hat{\tau}(\nabla_{X_1}(m)) - \nabla_{X_1}(m)\bigr),$$
  which can be nonzero unless $\hat{\tau}(\nabla_{X_1}(m)) = \nabla_{X_1}(m)$ (in particular, when $\hat{\tau} = \mathrm{Id}_M$).
- **Counterexample (`CommutativeCurvature.lean`: `prop67_counterexample`)**: On $\mathbb{Q}[X]$ with $\sigma(p)(X) = p(X - 1)$, $\tau = \mathrm{id}$, $\hat{g} = 1$, $M = \mathbb{Q}[X]$, $\hat{\sigma} = \sigma$, $\hat{\tau} = 2\,\mathrm{id}$, and $\nabla_{X_f}(m) = 2 X_f(m)$, all stated hypotheses of Proposition 6.7 hold, yet $\mathrm{Curv}(X_1, X_X)(X) = 2 \neq 0$.
- **Amended declarations (`CommutativeCurvature.lean`)**: `divLieAlgebra_curvature_eq` (exact curvature identity), `divLieAlgebra_curvature_eq_zero_of_tauHat_eq_id` (vanishing when $\hat{\tau}_1 = \mathrm{Id}_M$), `divLieAlgebra_curvature_eq_zero_of_tauHat_all_eq_id`, and `divTangentConnection_curvature_eq_zero`.

### 6. Non-degeneracy side conditions (Sections 3.3, 4.2, and 6.2)

- **Proposition 3.6 (`symmetricsigmatau.tex`, lines 872–897; `Cohomology.lean`: `matrixComplexSigmaTauCohomologyZeroEquiv`)**: Requires `[NeZero N]` ($N \ge 1$). For $N = 0$, $M_0(\mathbb{C}) = \{0\}$ is the zero ring, so $H^0_{(\sigma,\tau)}(M_0(\mathbb{C})) = \{0\} \not\simeq \mathbb{C}$ (`subsingleton_matrixComplex_sigmaTauCohomology_zero_dim_zero`).
- **Example 4.7 (`symmetricsigmatau.tex`, lines 1044–1069; `SigmaTauAlgebras.lean`: `not_free_matrixProjModule`)**: Requires $2 \le N$ for non-freeness of $M_N(\mathbb{C})p \simeq \mathbb{C}^N$ as a left $M_N(\mathbb{C})$-module. For $N = 1$, $M_1(\mathbb{C})p \simeq \mathbb{C}^1$ is free of rank $1$ over $M_1(\mathbb{C}) \simeq \mathbb{C}$ (`free_matrixProjModule_one`).
- **$\Sigma_{\hat{g}}$-module structure on $T\Sigma_{\hat{g}}$ (`symmetricsigmatau.tex`, lines 1855–1868; `CommutativeCurvature.lean`: `divTangentLeftSigmaModule`)**: Requires `IsRegularPair σ τ` (assumed in the very next sentence at line 1870) so that $X_f \mapsto X_{\sigma(f)}$ and $X_f \mapsto X_{\tau(f)}$ are well-defined on $T\Sigma_{\hat{g}} \subseteq \mathrm{Der}_{(\sigma,\tau)}(\mathcal{A})$. Over $\mathbb{Q} \times \mathbb{Q}$ with $\sigma(u, v) = (u, u)$, $\tau = \mathrm{id}$, and $\hat{g} = 1$, we have $X_{(1,0)} = 0$ while $X_{\sigma(1,0)} = X_{(1,1)} \neq 0$ (`divTangentLeftSigmaModule_counterexample`).

## Source & Attribution

- **Title**: *Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
- **Author(s)**: Kwalombota Ilwale
- **Copyright**: Copyright © 2023 Kwalombota Ilwale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.08918v1 (`arXiv:2304.08918v1`, submitted 2023-04-18); arXiv math.QA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and mathematical examples from Sections 2–6 of `symmetricsigmatau.tex` (`arXiv:2304.08918v1`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `PaperLib.RingTheory.HochschildCohomology.SeparableVanishing` for low-degree Hochschild identifications and positive-degree vanishing on associative separable and matrix algebras).

All declarations are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms. Five substantive statement discrepancies and three non-degeneracy side conditions in `arXiv:2304.08918v1` discovered during formalization are documented with amended statements and compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| [`Derivations.lean`](Papers/arxiv_2304_08918/Derivations.lean) | Section 2 | `TwistedBimodule`, `SigmaTauDerivation`, center bimodule (Prop. 2.2), inner/symmetric derivations (Def. 2.3–2.4, Prop. 2.5), Jackson $q$-derivative, regular/strongly regular pairs (Def. 2.6), Lemma 2.7, Prop. 2.8, Cor. 2.9 |
| [`Cohomology.lean`](Papers/arxiv_2304_08918/Cohomology.lean) | Section 3 | `SigmaTauCohomology`, degree-$0$/$1$ equivalences, $H^0$ vanishing for regular commutative pairs (Prop. 3.1), $H^1$ vanishing for strongly regular symmetric pairs + counterexample (Prop. 3.2), $H^1_{(\sigma,\tau)}(K[x])$ (Prop. 3.3), $q$-dilation cohomology & Jackson derivative outerness (Prop. 3.4, Cor. 3.5), Skolem–Noether $H^0$ and positive-degree vanishing on matrix algebras (Prop. 3.6–3.7) |
| [`SigmaTauAlgebras.lean`](Papers/arxiv_2304_08918/SigmaTauAlgebras.lean) | Sections 4.1–4.2 | `SigmaTauAlgebra`, `tangentSpace`, `IsRegular`, `IsStronglyRegular`, `IsSymmetric` (Def. 4.1–4.4), `LeftSigmaModule`, `RightSigmaModule`, `SigmaBimodule` (Def. 4.5), free $\Sigma$-modules (Ex. 4.6), projective non-free matrix $\Sigma$-module $M_N(\mathbb{C})p \simeq \mathbb{C}^N$ for $N \ge 2$ (Ex. 4.7) |
| [`Connections.lean`](Papers/arxiv_2304_08918/Connections.lean) | Section 4.3 | `LeftConnection`, `RightConnection`, `BimoduleConnection` (Def. 4.8), `LeftConnection.IsSymmetric` (Def. 4.9), inner bimodule connection repair + counterexample (Prop. 4.10), unconditional uniqueness formula (Prop. 4.11), repaired existence/uniqueness + counterexample (Cor. 4.12) |
| [`Curvature.lean`](Papers/arxiv_2304_08918/Curvature.lean) | Section 5 (core) | `SigmaTauLieAlgebra`, `bracket`, `tensorFlip`, `SigmaTauLieAlgebra.ofComm` (Def. 5.1), `LeftConnection.curvature` (Def. 5.2), twisted linearity of curvature (Prop. 5.3, Cor. 5.4), Worked Example 1 and non-vanishing curvature witness |
| [`MatrixCurvature.lean`](Papers/arxiv_2304_08918/MatrixCurvature.lean) | Section 5 (matrices) | Matrix $(\sigma,\mathrm{id})$-Lie algebra, symmetric connection $\nabla_{X_a}(A) = A - U_a A U_a^{-1} \Gamma_a$ + counterexample, explicit commutator curvature formula, twisted linearity, and concrete $3 \times 3$ complex witness |
| [`UfdDerivations.lean`](Papers/arxiv_2304_08918/UfdDerivations.lean) | Section 6.1 | Subset GCD in UFDs, Hartwig–Larsson–Silvestrov theorem (Thm. 6.1), repaired quotient characterization and innerness criterion + counterexamples (Prop. 6.2, Cor. 6.3), polynomial $q$-dilation application |
| [`CommutativeAlgebras.lean`](Papers/arxiv_2304_08918/CommutativeAlgebras.lean) | Section 6.2 (part 1) | Quotient derivation $X_1 = \delta/\hat{g}$, rank-$1$ freeness of $\mathrm{Der}_{(\sigma,\tau)}(\mathcal{A})$ when $\hat{g} \in \mathrm{Im}(\delta)$ (Prop. 6.4), $\Sigma_{\hat{g}}$ and `DivTangentSpace`, rank-$1$ basis of $T\Sigma_{\hat{g}}$ (Prop. 6.5) |
| [`CommutativeCurvature.lean`](Papers/arxiv_2304_08918/CommutativeCurvature.lean) | Section 6.2 (part 2) | $(\sigma,\mathrm{id})$-Lie algebra on $T\Sigma_{\hat{g}}$ (Prop. 6.6), $\Sigma_{\hat{g}}$-module structure on $T\Sigma_{\hat{g}}$ + counterexample, repaired symmetric connection (eq. 6.5) + counterexample, exact curvature formula and repaired vanishing (Prop. 6.7) + counterexample, non-flat remark connection |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2304_08918.CommutativeCurvature
```
