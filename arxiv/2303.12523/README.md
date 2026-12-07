# Variations on a Result of Granville about Polynomial Invariance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Labib Haddad and Charles Helou, *"Variations on a result of Granville about polynomial invariance"* (`arXiv:2303.12523v1`).

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2303.12523v1`).

### 1. Positive-Characteristic Counterexamples to Lemma 3 and Complement (i) → (iii), (ii) → (iii)

- **Source location**: *The variation*, **Complement** (`main.tex:275–287`) and **Lemma 3** (`main.tex:300–326`), under the standing assumption *"Let $K$ be a commutative field"* (`main.tex:138`).
- **Note**: In positive characteristic $\operatorname{char}(K) = \ell > 0$, the additive translation $p(x, z) = z + 1$ has $q = 1$ and $r = 1 \ne 0$. Its iterates satisfy $p_k(x, z) = z + k$, so $p_\ell(x, z) = z + \ell = z$ and $T^\ell = \operatorname{id}_A$. Moreover, $z^\ell - z \in B \setminus K[x] = C$, so $C$ is nonempty and condition (ii) holds for $m = \ell \ge 2$. However, $p(x, z) = z + 1$ is not $1$-adequate (since $p \ne z$) and not $m$-adequate for any $m > 1$ (since $q = 1$ is not a primitive $m$-th root of unity). Note that this occurs even if $K$ is algebraically closed (e.g., $\overline{\mathbb{F}_2}$), so it is not resolved merely by assuming $K$ contains roots of unity.
- **Formalization & Counterexample**:
  - In [`AffineCyclicInvariants.lean`](Papers/arxiv_2303_12523/AffineCyclicInvariants.lean) and [`MultivariateVariation.lean`](Papers/arxiv_2303_12523/MultivariateVariation.lean), the equivalence $(i) \iff (ii)$ (`properInvariants_nonempty_iff_exists_iterate_eq_id` and `mvProperInvariants_nonempty_iff_exists_iterate_eq_id`) is proved over arbitrary integral domains of any characteristic, while Lemma 3 (`isAdequate_of_properInvariants_nonempty` and `mvIsAdequate_of_mvProperInvariants_nonempty`) and the full three-way equivalence (`tfae_invariant_conditions` and `mv_tfae_invariant_conditions`) are proved under `[CharZero R]`.
  - [`Errata.lean`](Papers/arxiv_2303_12523/Errata.lean) exhibits explicit counterexamples for $p(z) = z + 1$ over $\mathbb{F}_\ell$ (`ZMod ℓ` for any prime $\ell$) and over `AlgebraicClosure (ZMod 2)`.

### 2. Characteristic-2 Exception to "À la Granville iff 2-Adequate"

- **Source location**: *The variation*, line 192 (`main.tex:192`): *"So, $p(x, z)$ is 'à la Granville' if and only if it is $2$-adequate."*
- **Note**: When $\operatorname{char}(K) = 2$, $-1 = 1$ in $K$, so $p(x, z) = -z + r(x) = z + r(x)$ is *à la Granville*, whereas $K$ contains no primitive $2$-nd root of unity (any $q$ with $q^2 = 1$ satisfies $(q - 1)^2 = q^2 - 1 = 0$, hence $q = 1$).
- **Formalization & Counterexample**:
  - `isAlaGranville_iff_isAdequateOfOrder_two` ([`AffineCyclicInvariants.lean`](Papers/arxiv_2303_12523/AffineCyclicInvariants.lean)) and `mvIsAlaGranville_iff_mvIsAdequateOfOrder_two` ([`MultivariateVariation.lean`](Papers/arxiv_2303_12523/MultivariateVariation.lean)) include the exact hypothesis `(2 : R) ≠ 0`.
  - [`Errata.lean`](Papers/arxiv_2303_12523/Errata.lean) verifies over `ZMod 2` that $p(z) = -z + 1$ satisfies `IsAlaGranville` while failing `IsAdequateOfOrder p 2`.

### 3. Omitted Leading Coefficient $u$ in Equation (9)

- **Source location**: *The variation*, **Lemma 3**, Equation (9) (`main.tex:310–324`).
- **Note**: Writing $F = u z^m + v z^{m-1} + \cdots$ with $u \ne 0$ and substituting $z \mapsto qz + r$ yields
  $$TF = u q^m z^m + \bigl(u m q^{m-1} r + v q^{m-1}\bigr) z^{m-1} + \cdots.$$
  Identifying the coefficient of $z^{m-1}$ with $v$ gives $q^{m-1}(u m r + v) = v$. Equation (9) in the preprint prints $q^{m-1}(m r + v) = v$, omitting the leading coefficient $u$ (the subsequent deduction at line 326 that $q = 1 \implies r = 0$ still follows because $u \ne 0$).
- **Formalization & Counterexample**:
  - `linear_coeffs_of_mem_properInvariants` ([`AffineCyclicInvariants.lean`](Papers/arxiv_2303_12523/AffineCyclicInvariants.lean)) proves the exact relation $q^{m-1}(u m r + v) = v$.
  - [`Errata.lean`](Papers/arxiv_2303_12523/Errata.lean) instantiates $p(z) = -z + 1$ ($q = -1$, $r = 1$) and $F(z) = 2z(-z + 1) = -2z^2 + 2z \in C$ ($m = 2$, $u = -2$, $v = 2$) in $\mathbb{Q}[z]$, showing $q^{m-1}(mr + v) = (-1)^1(2 \cdot 1 + 2) = -4 \ne 2 = v$, whereas $q^{m-1}(u m r + v) = (-1)^1((-2)\cdot 2 \cdot 1 + 2) = 2 = v$.

### 4. Simple Roots of $K_p(t)$ at $0$ and $-1$ (Prose Typo at Line 48)

- **Source location**: *History*, line 48 (`main.tex:48`): *"Clearly, $K_p(0) = K_p(-1) = 0$ and $K'_p(0) = p,\ K'_p(-1) = -p \ne 0$, so $0$ and $1$ are simple roots of $K_p$..."*
- **Note**: Immediately after computing $K_p(0) = K_p(-1) = 0$, the prose refers to "$0$ and $1$" instead of "$0$ and $-1$". For any prime $p > 3$, $K_p(1) = 2^p - 2 \ne 0$.
- **Formalization & Counterexample**:
  - [`CauchyPolynomials.lean`](Papers/arxiv_2303_12523/CauchyPolynomials.lean) proves `cauchyK_eval_zero`, `cauchyK_eval_neg_one`, `derivative_cauchyK_eval_zero`, `derivative_cauchyK_eval_neg_one`, and `cauchyK_eval_one_ne_zero`, and [`Errata.lean`](Papers/arxiv_2303_12523/Errata.lean) verifies $(K_5)(1) = 30 \ne 0$ in $\mathbb{Z}$.

### 5. Coefficient Attribution Between $C_p(x, y)$ and $E_{2,p}(x, y)$ at Lines 80–81

- **Source location**: *History*, lines 80–81 (`main.tex:80–81`), which writes $C_p(x, y) = \sum_{k=0}^{p-3-2e} c_k x^{p-3-2e-k} y^k$ with $c_k = \frac{1}{p}\bigl(\binom{p-1}{k} - (-1)^k\bigr)$.
- **Note**: As the paper itself derives later at lines 94–95, the coefficients $\frac{1}{p}\bigl(\binom{p-1}{k} - (-1)^k\bigr)$ ($1 \le k \le p - 2$) are the coefficients of $E_{2,p}(x, y) = (x^2 + xy + y^2)^e C_p(x, y)$ (homogeneous of degree $p - 3$), rather than of $C_p(x, y)$ (homogeneous of degree $p - 3 - 2e$).
- **Formalization**:
  - [`CauchyPolynomials.lean`](Papers/arxiv_2303_12523/CauchyPolynomials.lean) proves both the exact factorization $E_{2,p}(x, y) = (x^2 + xy + y^2)^e C_p(x, y)$ (`cauchyE2_eq_factorization`) and the binomial expansion $E_{2,p}(x, y) = \sum_{k=1}^{p-2} \frac{\binom{p-1}{k} - (-1)^k}{p} x^{k-1} y^{p-k-2}$ (`cauchyE2_eq_sum`).

## Source & Attribution

- **Title**: *Variations on a result of Granville about polynomial invariance*
- **Author(s)**: Labib Haddad, Charles Helou
- **Copyright**: Copyright © 2023 Labib Haddad, Charles Helou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.12523 (`arXiv:2303.12523v1`); arXiv math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, intermediate lemmas, and main theorems of `arXiv:2303.12523v1` (both the *History* section on Cauchy polynomials, Granville's 2004 theorem, and Catalan's 1861/1885 identity, and *The variation* section characterizing invariant subalgebras under affine-cyclic substitutions $z \mapsto qz + r(x)$) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Where the source text omits hypotheses needed in positive characteristic or drops a leading coefficient in an intermediate coefficient identity, the main theorems are proved with their exact hypotheses (`[CharZero R]` for the converse implication from non-trivial invariants to adequacy, `(2 : R) ≠ 0` for the equivalence between *à la Granville* and $2$-adequacy, and the leading coefficient $u$ in Eq. (9)), while the characteristic-free direction $(i) \iff (ii)$ of the Complement is proved over arbitrary integral domains; see `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2303_12523/Errata.lean).

## Module Map

- [`Papers/arxiv_2303_12523/AffineCyclicInvariants.lean`](Papers/arxiv_2303_12523/AffineCyclicInvariants.lean) — Core one-variable variation theory over an integral domain $R$ (`varTransform`, `invariantSubalgebra`, `properInvariants`, `IsAlaGranville`, `IsAdequateOfOrder`, `IsAdequate`, Remark 2, Lemma 1, Theorem 3, Lemma 2, Lemma 3, Lemma 4, and the Complement).
- [`Papers/arxiv_2303_12523/MultivariateVariation.lean`](Papers/arxiv_2303_12523/MultivariateVariation.lean) — Multivariate formulation in $K[x_1, \dots, x_n, z]$ via `MvPolynomial.finSuccEquiv'`, root-of-unity constancy in polynomial rings, all multivariate results of *The variation*, and Andrew Granville's 2004 theorem for $\varphi : z \mapsto -(x + y + z)$ in $R[x, y, z]$ (including characteristic $2$).
- [`Papers/arxiv_2303_12523/CatalanIdentity.lean`](Papers/arxiv_2303_12523/CatalanIdentity.lean) — Catalan's 1861/1885 identity expressing $\frac{(x+y+z)^n - x^n - y^n - z^n}{(x+y)(y+z)(z+x)}$ for odd $n \ge 3$ in terms of complete homogeneous symmetric polynomials $H_m(x, y, z)$ and $H_{(n-3)/2}(x^2, y^2, z^2)$.
- [`Papers/arxiv_2303_12523/CauchyPolynomials.lean`](Papers/arxiv_2303_12523/CauchyPolynomials.lean) — Cauchy polynomials $F_p(x, y)$, $K_p(t)$, $C_p(x, y)$, $E_{2,p}(x, y)$, $H_p(x, y, z)$, $E_{3,p}(x, y, z)$, their explicit sum and double-sum representations, the expansion of $E_{3,p}$ as a monic polynomial in $b = z(x + y + z)$, and the coefficient identity $a_n + xy\,a_{n-1} = (x + y)^{p-3}$.
- [`Papers/arxiv_2303_12523/Errata.lean`](Papers/arxiv_2303_12523/Errata.lean) — Compiling counterexamples to the un-repaired source discrepancies and joint satisfiability witnesses on concrete domain objects.
- `## Formalization Notes` — Detailed mathematical notes on source statement discrepancies and their repairs.
