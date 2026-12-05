# Generalized Mahler Measures of Laurent Polynomials (`arXiv:2308.04601v2`)

This directory contains a Lean 4 formalization of Subham Roy, *Generalized Mahler measures of Laurent polynomials* (`arXiv:2308.04601v2`, `main.tex`). All 13 main theorems, propositions, and lemmas in Sections 1–6 (Theorems 1.2–1.6, Lemma 2.1, Lemma 3.1, Proposition 3.2, Proposition 4.1, Proposition 5.3, and Lemmas 6.1–6.3), together with the accompanying examples, are faithfully formalized and proved under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`). Edge-case statement gaps in Lemma 3.1, Propositions 3.2 and 4.1, and Theorems 1.4 and 1.5 are documented with formal counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes). The repository also includes `ExplicitRegionRefutation.lean` as supplementary geometric analysis of the Boyd torus image against an earlier draft whose elliptical-boundary claims were removed in `arXiv:2308.04601v2`.

## Source & Attribution

- **Title**: *Generalized Mahler measures of Laurent polynomials*
- **Author(s)**: Subham Roy
- **Copyright**: Copyright © 2024 Subham Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04601v2 (`arXiv:2308.04601v2`); DOI: https://doi.org/10.1007/s11139-023-00814-1; *The Ramanujan Journal*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2308_04601` and are re-exported by `Papers/arxiv_2308_04601.lean`:

| Module | Paper Sections & Formalized Results |
| :--- | :--- |
| `Defs.lean` | Definition 1.1 (`generalizedMahlerMeasure`, `generalizedMahlerMeasure2`, `standardMahlerMeasure`), Laurent polynomials (`AddMonoidAlgebra ℂ (Fin n → ℤ)`), torus images (`torusImage`), unbounded component (`unboundedComponent`), slice polynomials (`slicePoly`), root counts (`rootsInsideCount`), and Laurent orders (`laurentOrder`). |
| `ArgumentPrinciple.lean` | Lemma 3.1 counterexample (`lem1_counterexample`) and symmetric repair (`lem1_symmetric`); polynomial argument principle on circles; Propositions 3.2 and 4.1 (`prop_allin1`, `rootsInsideCount_const_on_torus`, `laurentOrder_const_on_torus`, `rootsInsideCount_const_on_connected`, `laurentOrder_const_on_connected`) and nonzero-zero-count counterexample (`prop_allin1_zeroCount_counterexample`). |
| `EtaAndJensen.lean` | Section 2: Jensen's formula on arbitrary circles, Bloch–Wigner dilogarithm bridge (`TauCeti.Polylog.blochWigner`), differential form $\eta$, Lemma 2.1 (all five parts), and Remark 2.2. |
| `PowerSeries.lean` | Section 3.1: Holomorphic series $\tilde{\mathrm{m}}_{a, b}$ (`mTilde`), period integral (`periodIntegral`), and derivative/period-integral identities (`deriv_mTilde_eq_standard`, `hasDerivAt_mTilde_eq_periodIntegral`). |
| `RonkinConvexity.lean` | Ronkin function `ronkinFunction` and its convexity (`convexOn_ronkinFunction`) via smoothed approximation. |
| `UnboundedComponent.lean` | Partial derivatives of the Ronkin function (`hasDerivAt_ronkinFunction_coord`), vanishing of `laurentOrder` on $U_{\mathfrak{a}}$, Theorem 1.2 (`theorem_nvarthm`), Theorem 1.3 (`theorem_mainthm`), and period-integral identities on the unbounded component (`periodIntegral_eq_standard_on_unbounded`, `periodIntegral_eq_on_unbounded`). |
| `BoundedComponent.lean` | Theorem 1.4 (`theorem_nvarconstant_inside`, `theorem_nvarconstant_outside`), Theorem 1.5 (`theorem_constant_y_inside`, `theorem_constant_y_outside`, `theorem_constant_x_inside`, `theorem_constant_x_outside`), sharpness counterexamples (`theorem_constant_inside_counterexample`, `theorem_constant_negPow_counterexample`), and the Section 1 Cassaigne–Maillot application (`torusImage_varX_add_varY`, `cassaigne_maillot_outside`, `cassaigne_maillot_inside`). |
| `ExplicitRegionRefutation.lean` | Supplementary geometric analysis of the Boyd core $q(x, y) = x + x^{-1} + y + y^{-1}$, $\mathcal{R}_{a, b}$ (`boydRegion`), $V_{a, b}$, `BigEllHyp`, `SmallEllHyp`, joint non-vacuity (`bigEll_smallEll_hypotheses_nonvacuous`), and proofs that the outer and inner boundaries of $\mathcal{R}_{a, b}$ are not elliptical (analyzing claims from an earlier draft not present in `arXiv:2308.04601v2`). |
| `BoydGeometry.lean` | Section 5.2: Joukowski-ellipse Minkowski-sum characterization of $\mathcal{R}_{a, b}$, Properties (A) and (B), and Proposition 5.3 (`prop_prop0Rh`). |
| `BoydFamily.lean` | Section 5.1 unbounded-component criteria (`boyd_mahler_eq_standard_on_unbounded`, `boyd_mahler_eq_standard_of_norm_gt`, `boyd_mahler_eq_standard_of_abs_im_gt`), Example 5.1 ($r = 8$, exact radical bounds), Example 5.2 ($r = 2i$, unique roots $a_0, a_1$), and Section 5.2 bounded-component evaluation (`boyd_boundedComponent_eq_log_of_gt`, `boyd_boundedComponent_eq_log`). |
| `Q4Aux.lean` | Section 6: $Q_4$, $R_4$, Boyd change of variables, Jensen reduction, and Lemmas 6.1–6.3 (`lemma_eta_zRoot`, `lemma_dArg_cayley`, `lemma_integral_dArg_cayley`). |
| `Q4Formula.lean` | Unified Bloch–Wigner antiderivative (`q4Antideriv`, `hasDerivAt_q4Antideriv`) and Theorem 1.6 (`theorem_k4`, all three regimes $\mathcal{A}_{c, d} \ge 1$, $\mathcal{A}_{c, d} \le -1$, and $|\mathcal{A}_{c, d}| < 1$). |

## Scope

- **Statement Repairs & Clarifications**: All edge-case statement gaps (Lemma 3.1, Propositions 3.2 and 4.1, Theorems 1.4 and 1.5, and the implicit $c \neq 1$ hypothesis in Lemma 6.3) are documented with formal counterexamples and sharp repaired theorems; see [Formalization Notes](#formalization-notes).
- **Cited Background Evaluations**: In Examples 5.1 and 5.2, the paper quotes external elliptic-curve $L$-value evaluations ($\mathrm{m}(Q_8) = 4 L'(E_{24}, 0)$ from Rogers–Zudilin and Lalín–Rogers, and $\mathrm{m}(Q_{2i}) = L'(E_{40}, 0)$ from Mellit) as background context; the paper's own contributions—equating $\mathrm{m}_{a, a}(Q_r)$ and $\mathrm{m}_{a, \sqrt{a}}(Q_r)$ to $\mathrm{m}(Q_r)$ on the exact intervals—are proved in `BoydFamily.lean`.

## Formalization Notes

Source file: `main.tex` (`arXiv:2308.04601v2`, Subham Roy, *Generalized Mahler measures of Laurent polynomials*).

### 1. Statement Repairs and Clarifications

#### 1.1 Lemma 3.1 (Section 3)

- **Issue**: Stated for general $Q_r(x, y) = r - Q(x, y)$ without symmetry assumptions on $Q$. Changing variables $(x, y) \mapsto (y, x)$, $(x^{-1}, y)$, or $(x^{-1}, y^{-1})$ preserves $\mathrm{m}(Q_r(ax, by))$ only when $Q$ itself is invariant under those transformations.
- **Counterexample**: For $Q(x, y) = x$ (which has zero constant term), $r = 0$, $a = 2$, $b = 1$: $\mathrm{m}_{2, 1}(Q_0) = \log 2$, whereas $\mathrm{m}_{1, 2}(Q_0) = 0$ and $\mathrm{m}_{1/2, 1}(Q_0) = -\log 2$ (`Papers.arxiv_2308_04601.lem1_counterexample`).
- **Repair**: Under invariance of $Q$ under $(x, y) \mapsto (y, x)$, $(x, y) \mapsto (x^{-1}, y)$, and $(x, y) \mapsto (x, y^{-1})$ (as satisfied by the Boyd family $q(x, y) = x + x^{-1} + y + y^{-1}$ where Lemma 3.1 is applied in Section 5), all four identities hold (`Papers.arxiv_2308_04601.lem1_symmetric`).

#### 1.2 Propositions 3.2 and 4.1 (Sections 3 and 4)

- **Issue**: Equation (3.1) identifies the root count $\varrho_{a, b, r}^2(w)$ with the number $Z_{w, b, r}^2$ of nonzero zeros of the Laurent slice $Q_r(w, y)$ in $|y| < b$ and also sets it equal to $\nu_{a, b, r}^2 + v_2$. When the coefficient of $y^{-v_2}$ in $Q_r(w, y)$ vanishes at some $w \in \mathbb{T}_a^1$, the pole order $P_{w, b, r}^2$ drops strictly below $v_2$, so $Z_{w, b, r}^2$ drops while the cleared-pole polynomial root count (counting roots at $y = 0$ of $y^{v_2} Q_r(w, y)$) remains constant.
- **Counterexample**: For $Q(x, y) = (x - 1) y^{-1} + y$ (which has zero constant term), $r = 0$, $a = 1$, $b = 10$, $0 \notin \mathcal{R}_{1, 10}$, the nonzero zero count of $Q_0(w, y)$ in $0 < |y| < 10$ is $0$ at $w = 1$ and $2$ at $w = -1$ (`Papers.arxiv_2308_04601.prop_allin1_zeroCount_counterexample`).
- **Repair**: Defining $\varrho$ as the root count of the cleared-pole polynomial $y^{v_2} Q_r(w, y)$ in $|y| < b$ (`rootsInsideCount`, so $\varrho = \nu + v_2$ everywhere on the torus), constancy holds across the torus and across connected components of $\mathbb{C} \setminus \mathcal{R}_{a, b}$ (and analogously in several variables for Proposition 4.1): `Papers.arxiv_2308_04601.rootsInsideCount_const_on_torus`, `Papers.arxiv_2308_04601.laurentOrder_const_on_torus`, `Papers.arxiv_2308_04601.rootsInsideCount_const_on_connected`, `Papers.arxiv_2308_04601.laurentOrder_const_on_connected`, and `Papers.arxiv_2308_04601.prop_allin1`.

#### 1.3 Theorems 1.4 and 1.5 (Section 1)

- **Issue**: In Case (I) ("all roots of $P_{k_0}(a_1, \dots, x_j, \dots, a_n)$ lie inside $\mathbb{T}_{a_j}^1$"), two edge cases can cause the literal phrasing to fail if roots are counted only as finite roots of the specialized slice polynomial:
  1. **Vanishing leading coefficient at the reference slice**: If the coefficient $P_{F, k_0}^j$ of the top power $x_j^{d_j}$ vanishes at $(a_1, \dots, \widehat{a_j}, \dots, a_n)$, the slice polynomial drops degree (a root moves to $\infty$), so every finite root can lie inside $|x_j| < a_j$ while $\nu_{\mathfrak{a}, k_0}^j < d_j - v_j$. Counterexample: $Q(x, y) = (x - 1) y^2 + 10 x y + x$ (which has zero constant term), $r_0 = 0$ lying in a bounded connected component of $\mathbb{C} \setminus \mathcal{R}_{1, 1}$, $a = b = 1$ (`Papers.arxiv_2308_04601.theorem_constant_inside_counterexample`).
  2. **Purely negative powers at $k_0 = 0$**: If every term of $P$ has negative $x_j$-degree ($v_j > d_j$, where $d_j = \deg_{x_j}(x_j^{v_j} P)$ is computed without $k_0$), then at $k_0 = 0$ the slice polynomial $x_j^{v_j} P_0$ has degree strictly less than $v_j$ whereas for $k \neq 0$ the constant term $k x_j^{v_j}$ raises the degree to $v_j$. Counterexample: $Q(x, y) = y^{-1}$ (zero constant term), $r_0 = 0$ and $r = 1/4$ in the bounded connected component $V = \{|z| < 1/2\}$ of $\mathbb{C} \setminus \mathcal{R}_{1, 2}$, $a = 1$, $b = 2$ (`Papers.arxiv_2308_04601.theorem_constant_negPow_counterexample`).
- **Repair**: Requiring the slice polynomial at the reference point to have `rootsInsideCount = degVar` (which rules out roots at $\infty$, i.e., nonvanishing leading coefficient) together with `poleOrderVar ≤ degVar ∨ k₀ ≠ 0` yields the sharp identities in Case (I), while `rootsInsideCount = 0` alone suffices for Case (II) (`Papers.arxiv_2308_04601.theorem_nvarconstant_inside`, `Papers.arxiv_2308_04601.theorem_nvarconstant_outside`, `Papers.arxiv_2308_04601.theorem_constant_y_inside`, `Papers.arxiv_2308_04601.theorem_constant_y_outside`, `Papers.arxiv_2308_04601.theorem_constant_x_inside`, `Papers.arxiv_2308_04601.theorem_constant_x_outside`).

#### 1.4 Lemma 6.3 (Section 6)

- **Clarification**: `Papers.arxiv_2308_04601.lemma_integral_dArg_cayley` includes the explicit hypothesis `c ≠ 1`, matching the paper's proof (which assumes $c \neq 1$ to avoid division by zero in $c - c^{-1}$ and zeros of $1 \pm i w$ on $|w| = 1$).

---

### 2. Minor Typographical Notes

- **Section 3.1**: The series defining $\tilde{\mathrm{m}}_{a, b}(r)$ writes $\sum_{n \ge 0} \frac{a_{n, a, b}}{n} r^{-n}$ (and similarly $\sum_{m \ge 0} \frac{a_{m, \mathfrak{a}}}{m} k^{-m}$ in the $n$-variable generalization); the $n = 0$ (resp. $m = 0$) term is absent and the sum starts at $n \ge 1$ (resp. $m \ge 1$).
- **Section 5.1, Example 5.1**: In the quoted background line $\mathrm{m}(Q_8(x, y)) = \mathrm{m}(Q_2(x, y)) = L'(E_{24}, 0)$, the factor $4$ is omitted (the surrounding displays correctly state $\mathrm{m}(Q_8) = 4 L'(E_{24}, 0)$).
- **Section 5.1, Example 5.2**: The defining equations for $a_0 \approx 0.530365$ and $a_1 \approx 1.88549$ are swapped in the text: $a_0 < 1$ satisfies $X - X^{-1} + \sqrt{X} - X^{-1/2} + 2 = 0$, while $a_1 > 1$ satisfies $X - X^{-1} + \sqrt{X} - X^{-1/2} - 2 = 0$ (`Papers.arxiv_2308_04601.example_r2I_sqrt_existsUnique_lower`, `Papers.arxiv_2308_04601.example_r2I_sqrt_existsUnique_upper`).

---

### 3. Supplementary Geometric Analysis (`ExplicitRegionRefutation.lean`)

The module `ExplicitRegionRefutation.lean` provides supplementary geometric analysis of the Boyd torus image $\mathcal{R}_{a, b} = \{x + x^{-1} + y + y^{-1} : |x| = a,\, |y| = b\}$ (`Papers.arxiv_2308_04601.boydRegion`) against an earlier draft of the preprint that proposed explicit elliptical equations for the outer and inner boundaries of $\mathcal{R}_{a, b}$. Those elliptical-boundary claims do not appear in the pinned manuscript `arXiv:2308.04601v2` (`main.tex`), and no results in `arXiv:2308.04601v2` depend on them.

Because $\mathcal{R}_{a, b}$ is the Minkowski sum of two non-homothetic Joukowski ellipses whenever $a \neq b$ and $a b \neq 1$, its outer and inner boundaries are not elliptical:
- **Outer boundary**: Under `BigEllHyp a b` (non-vacuously satisfied on $(a, b) = (10, 4)$, proved in `Papers.arxiv_2308_04601.bigEll_smallEll_hypotheses_nonvacuous`), `Papers.arxiv_2308_04601.refute_bigEll_forall`, `Papers.arxiv_2308_04601.refute_bigEll_frontier_forall`, `Papers.arxiv_2308_04601.refute_bigEll`, and `Papers.arxiv_2308_04601.refute_bigEll_frontier` show that points of $\mathcal{R}_{a, b}$ lie strictly outside the quadratic ellipse with semi-axes $(2(\cosh x + \cosh y),\, 2|\sinh x + \sinh y|)$ (where $x = \log a$, $y = \log b$).
- **Inner boundary**: For $a, b > 0$ with $a \neq b$ and $a b \neq 1$, `Papers.arxiv_2308_04601.refute_smallEll_of_mul_ne_one`, `Papers.arxiv_2308_04601.refute_smallEll_of_same_sign`, `Papers.arxiv_2308_04601.refute_smallEll_frontier_of_mul_ne_one`, `Papers.arxiv_2308_04601.refute_smallEll_frontier_of_same_sign`, `Papers.arxiv_2308_04601.refute_smallEll`, and `Papers.arxiv_2308_04601.refute_smallEll_frontier` show that $\mathcal{R}_{a, b}$ strictly penetrates the inner quadratic ellipse with semi-axes $(2|\cosh x - \cosh y|,\, 2|\sinh x - \sinh y|)$.
