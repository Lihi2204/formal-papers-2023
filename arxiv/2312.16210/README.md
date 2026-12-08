# Iterated Resultants and Rational Functions in Real Quantifier Elimination

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Davenport, England, McCallum, and Uncu, *Iterated Resultants and Rational Functions in Real Quantifier Elimination* (`arXiv:2312.16210v2`).

## Formalization Notes

This document records verified statement discrepancies in the compiled source of:

> James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu,
> *Iterated Resultants and Rational Functions in Real Quantifier Elimination*,
> `arXiv:2312.16210v2` (`main.tex`).

All counterexamples and sharp repairs below are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in
[`Papers/arxiv_2312_16210/EquationalComplexity.lean`](Papers/arxiv_2312_16210/EquationalComplexity.lean) inside
`namespace Papers.arxiv_2312_16210`.

### 1. Discriminant Degree Bound in Equation (4.4)

- **Location**: Section 4.2, Equation (4.4) (`main.tex:346`).
- **Source statement**: After two equational projection steps starting from $m$ polynomials of
  per-variable degree at most $d$, the $2m - 1$ discriminants $\operatorname{disc}_{x_{n-1}}(g_i)$
  are stated to have degree $8(d^4 - d^2)$.
- **Discrepancy**: Each Stage-1 projection polynomial $g_i$ has per-variable degree at most $e =
  2d^2$, so the Sylvester discriminant bound $2 e (e - 1)$ gives
  \[
    2 \cdot (2d^2)(2d^2 - 1) = 8d^4 - 4d^2,
  \]
  rather than $8(d^4 - d^2) = 8d^4 - 8d^2$. At $d = 1$, the stated formula evaluates to $8(1^4 -
  1^2) = 0$, whereas the sharp bound is $4$.
- **Counterexample and repair**:
  - `Papers.arxiv_2312_16210.eqSetting3_discr_counterexample` constructs $f_1 = (x + 1)z + xy + 1$
    and $f_2 = (y + 1)z + xy + 2$ in $\mathbb{Z}[x, y, z]$ with every per-variable degree $\le 1$,
    computes $\operatorname{disc}_y(\operatorname{res}_z(f_1, f_2)) = x^4 + 6x^2 + 4x + 1$, and
    verifies $\deg_x(\operatorname{disc}_y(\operatorname{res}_z(f_1, f_2))) = 4 > 0 = 8(1^4 - 1^2)$.
  - `Papers.arxiv_2312_16210.eqSetting3_stage2_bounds` proves the sharp Stage-2 bound
    $\deg_v(\operatorname{disc}_{x_{n-1}}(g_j)) \le 8d^4 - 4d^2$ for all $d \in \mathbb{N}$.

### 2. Discriminant Degree Bound in Equations (4.5) and (4.6)

- **Location**: Section 4.2, Equation (4.5) (`main.tex:350`) and Section 4.6,
  Equation (4.6) (`main.tex:462`).
- **Source statement**: After the third elimination starting from Stage-2 polynomials $h_i$ of
  per-variable degree at most $e = 8d^4$, the $4m - 3$ discriminants
  $\operatorname{disc}_{x_{n-2}}(h_i)$ are stated to have degree $128(d^8 - d^4)$.
- **Discrepancy**: Substituting $e = 8d^4$ into $2e(e - 1)$ yields
  \[
    2 \cdot (8d^4)(8d^4 - 1) = 128d^8 - 16d^4,
  \]
  rather than $128(d^8 - d^4) = 128d^8 - 128d^4$. At $d = 1$, $128(1^8 - 1^4) = 0 < 112 = 128 - 16$.
- **Counterexample and repair**:
  - `Papers.arxiv_2312_16210.eqSetting4_discr_counterexample` constructs $p_0 = (x_1 + 1)x_3 +
    x_2$ and $p_1 = x_2 x_3 + x_0 x_1 + 1$ in $\mathbb{Z}[x_0, x_1, x_2, x_3]$ with every
    per-variable degree $\le 1$, computes the Stage-3 discriminant
    $\operatorname{disc}_{x_1}(\operatorname{disc}_{x_2}(\operatorname{res}_{x_3}(p_0, p_1))) =
    16x_0^2 - 32x_0 + 16$, and verifies its $x_0$-degree is $2 > 0 = 128(1^8 - 1^4)$ (see also
    `Papers.arxiv_2312_16210.eqSetting_stage3_and_iter_gap`).
  - `Papers.arxiv_2312_16210.eqSetting4_and_5_stage3_bounds` proves the sharp Stage-3 bound
    $\deg_v(\operatorname{disc}_{x_{n-2}}(h_j)) \le 128d^8 - 16d^4$.

### 3. Iterated Degree Bound After $k$ Eliminations

- **Location**: Section 4.2 (`main.tex:352`) and Section 4.6 (`main.tex:458`).
- **Source statement**: After $k$ equational eliminations, the iterated resultant degree bound is
  written as $\mathcal{O}\bigl((2d)\,d^{2^k}\bigr)$.
- **Discrepancy**: Under the worst-case Sylvester degree recurrence $D(0) = d$, $D(k + 1) =
  2\,D(k)^2$, the exact Stage-$k$ bound is
  \[
    D(k) = 2^{2^k - 1} d^{2^k} = \frac{1}{2}(2d)^{2^k}.
  \]
  The printed factor $2d$ outside $d^{2^k}$ omits the $k$-dependent doubly exponential prefactor
  $2^{2^k - 1}$ (presumably a typographical misplacement of the exponent $2^k$ in $(2d)^{2^k}$).
  At $d = 1$ (or for any fixed $d \ge 1$ as $k$ grows), $(2d)d^{2^k}$ fails to dominate $D(k)$ even
  asymptotically.
- **Counterexample and repair**:
  - `Papers.arxiv_2312_16210.eqProjIter_deg_counterexample` constructs $q_0 = x_2 + x_0 x_1$,
    $q_1 = x_1 x_2 + x_0$, and $q_2 = x_0 x_2 + 1$ in $\mathbb{Z}[x_0, x_1, x_2]$ with every
    per-variable degree $\le 1$, computes the $2$-step iterated resultant
    $\operatorname{res}_{x_1}(\operatorname{res}_{x_2}(q_0, q_1), \operatorname{res}_{x_2}(q_0,
    q_2)) = x_0^5 - x_0$ of $x_0$-degree $5 > 2 = (2 \cdot 1)\cdot 1^{2^2}$, and
    `Papers.arxiv_2312_16210.eqSetting_stage3_and_iter_gap` proves $(2 \cdot 1)\cdot 1^{2^k} <
    \mathrm{degIter}\ 1\ k$ for all $k \ge 2$.
  - `Papers.arxiv_2312_16210.degIter_eq`, `two_mul_degIter_eq`, and `degreeOf_eqProjIter_le`
    establish the exact closed form $D(k) = 2^{2^k - 1} d^{2^k}$ ($2 D(k) = (2d)^{2^k}$) and prove
    the $k$-step projection degree bound $\deg_v(p) \le D(k)$ in general.

## Source & Attribution

- **Title**: *Iterated Resultants and Rational Functions in Real Quantifier Elimination*
- **Author(s)**: James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu
- **Copyright**: Copyright © 2024 James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.16210 (`arXiv:2312.16210v2`); DOI: https://doi.org/10.1007/s11786-025-00606-4; Mathematics in Computer Science, volume 19, article number 12, Springer, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic constructions, worked examples, counterexamples, propositions, theorems, and conjectures in `main.tex` are formalized inside `namespace Papers.arxiv_2312_16210` across the eight modules in [`Papers/arxiv_2312_16210/`](Papers/arxiv_2312_16210/). Software timing anecdotes and Maple/CAS implementation commentary in the source text are non-theorem prose and are not formalized as runtime benchmarks.

- **Unconditional verification under standard Lean axioms**: Every theorem in this formalization—including Theorem 5.1 (`theorem_5_1_variety_delineable`, instantiating `PaperLib`'s unconditional proof `AlgebraicGeometry.mcCallumBrown_variety_delineability`), Theorem 5.3 (`theorem_5_3_signInvariant_on_section`, `theorem_5_3_all_sections`), and the `t = 1` case of Conjecture 5.4—holds strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `megatheorem` axioms.
- **Open conjecture**: Conjecture 5.4 (`conjecture54Statement`) is formalized as a `Prop` via the canonical predicate `AlgebraicGeometry.EquationalVarietyDelineabilityConjecture` (not assumed as an axiom), and its `t = 1` case is proved unconditionally.
- **Section 4.7 CAS factorization**: For the Subsection 4.7 Bézout detection example (`sec4DetectF`, `sec4DetectG`, `sec4DetectH`), `sec4Detect_nonvanishing` proves `sec4DetectIterRes ≠ 0 ∧ sec4DetectMultiRes ≠ 0` unconditionally in `ℤ[x]` under standard Lean axioms, `sec4Detect_equationalConstraints` proves that both `sec4DetectIterRes` and `sec4DetectMultiRes` are equational constraints of the system, `sec4Detect_example` proves the exact total degrees `5` (Bézout bound `125`) and the Bézout degree-filtering inference, and `sec4Detect_example_iterRes` specializes `sec4Detect_example` directly to `A = sec4DetectIterRes` and `B = sec4DetectMultiRes` over any characteristic-zero field `K` while explicitly retaining `hBdeg : B.natDegree ≤ 125` and the Maple CAS factorization hypotheses (`p ∣ A`, `q ∣ A`, `p.natDegree = 378`, `q.natDegree = 89`).
- **Verified minor source discrepancies**: Three typographical degree-bound formulas in Section 4 (Equations (4.4), (4.5), (4.6) and the $k$-step iterated degree expression) are documented with counterexamples and sharp repairs in `## Formalization Notes`; the source paper's own refutation of uncorrected Theorem 5.2 (`refute_theorem_5_2_uncorrected`) and proof of corrected Theorem 5.3 are formalized in [`VarietyDelineability.lean`](Papers/arxiv_2312_16210/VarietyDelineability.lean) (see `## Module Map`).

## Module Map

### Paper Modules (`Papers/arxiv_2312_16210/`)

- [`Resultants.lean`](Papers/arxiv_2312_16210/Resultants.lean) (Section 2): Univariate resultants over `K[y][x]`, leading-coefficient-drop vanishing characterization (Subsection 2.1), squarefree/irreducible basis CAD convention (Remark 2.1), van der Waerden inertia forms, Macaulay generic multivariate resultant, and projective/affine multivariate resultant vanishing (`Definition 2.2`, `Propositions 2.3–2.5`).
- [`IteratedFactorisation.lean`](Papers/arxiv_2312_16210/IteratedFactorisation.lean) (Section 3 & Section 7.1): Iterated Sylvester resultants of $f = y^2 + z^2 + x + z - 1$, $g = -x^2 + y^2 + z^2 - 1$, and $h = x^2 + y + z$ under $z \succ y \succ x$ (Equations 3.1–3.6) and $x \succ y \succ z$ (Equations 3.7–3.10), pure lexicographic Gröbner-basis ideal equalities, genuine vs. spurious root loci, and the Section 7.1 real-root factor decomposition.
- [`EquationalConstraints.lean`](Papers/arxiv_2312_16210/EquationalConstraints.lean) (Subsections 4.1, 4.3, 4.5 & Section 7.1): Equational constraints, McCallum's semi-restricted projection $P^*_E(A)$ and irreducible-basis containment, $\operatorname{res}(B, Q)^2 \mid \operatorname{disc}(B Q)$ (`resultant_sq_dvd_discr_mul`), Remark 4.2 $A = B C D$ decomposition and Issues C/D counterexamples, general Sylvester resultant/discriminant variable-degree bounds, and the Section 7.1 common-zero vanishing theorem for $\operatorname{res}_y(\operatorname{res}_z(f, g), \operatorname{disc}_z(f))$ and $\operatorname{res}_{y,z}(f, g, \partial f / \partial z)$.
- [`BezoutNonvanishing.lean`](Papers/arxiv_2312_16210/BezoutNonvanishing.lean) (Subsection 4.7 helper): Modular `ZMod 7` (`x = 0`) reduction and weighted-Sylvester degree bounds establishing unconditional nonvanishing (`sec4Detect_nonvanishing_of_eq`) of $\operatorname{res}_y(\operatorname{res}_z(f, g), \operatorname{res}_z(f, h))$ and $\operatorname{res}_{y, z}(f, g, h)$ in `ℤ[x]`.
- [`EquationalComplexity.lean`](Papers/arxiv_2312_16210/EquationalComplexity.lean) (Subsections 4.2, 4.4, 4.6, 4.7): Doubly exponential degree-growth recurrences (`Equations 4.3–4.6`), counterexamples and sharp repairs for Equations (4.4)–(4.6) and the $k$-step formula, the 4-variable benchmark system (including the exact 40-term expansion of $g_1 = \operatorname{res}_w(f_1, f_2)$ and exact $(3, 1, 3)$-degree `sec4H1Hat`), and Bézout spurious-factor detection (`sec4Detect_nonvanishing`, `sec4Detect_equationalConstraints`, `sec4Detect_example`, `sec4Detect_example_iterRes`).
- [`VarietyDelineability.lean`](Papers/arxiv_2312_16210/VarietyDelineability.lean) (Subsections 5.1–5.3): Refutation of uncorrected Theorem 5.2 (`refute_theorem_5_2_uncorrected`), full proof of corrected Theorem 5.3 (`theorem_5_3_signInvariant_on_section`, `theorem_5_3_all_sections`) via ambient analytic order, Weierstrass preparation, and the principal-ideal Rückert Nullstellensatz, and Conjecture 5.4 with unconditional `t = 1` proofs.
- [`McCallumBrownLifting.lean`](Papers/arxiv_2312_16210/McCallumBrownLifting.lean) (Subsection 5.1): Theorem 5.1 (`theorem_5_1_variety_delineable`), the combined two-equation lifting pipeline (`mccallum_brown_two_equation_lifting`), and the standard-Lean-axioms joint-hypothesis witness (`mccallum_brown_lifting_witness`).
- [`RationalFunctions.lean`](Papers/arxiv_2312_16210/RationalFunctions.lean) (Section 6): Chris Brown's $\forall x,\, 1/x^2 \ge 0$ refutation of naive $\bar{A} \wedge D \neq 0$ preprocessing (Subsection 6.1), restricted-domain existential and universal equivalences (`Equations 6.1–6.4`), recursive polynomial translations for arbitrary multi-quantifier rational formulas, semialgebraicity, and real quantifier elimination.

### Reusable `PaperLib` Modules

- `PaperLib.RingTheory.MvPolynomial.InertiaForm`: Van der Waerden inertia forms, Macaulay generic multivariate resultant, and homogeneous/affine multivariate resultants with projective and affine vanishing characterizations.
- `PaperLib.AlgebraicGeometry.Real.VarietyDelineability.Basic`: Fiber total degree, generalized discriminants and resultants, local complex intersection multiplicity, Walker's implicit plane-curve intersection multiplicity lemma, and constant total complex multiplicity.
- `PaperLib.AlgebraicGeometry.Real.VarietyDelineability.AnalyticOrder`: Ambient analytic order on real analytic submanifolds, McCallum's order-constancy propagation lemma, principal-ideal Rückert Nullstellensatz, analytic variety delineability (`IsAnalyticVarietyDelineable`), `EquationalVarietyDelineabilityConjecture`, and the `t = 1` base case.
- `Papers.arxiv_2312_16210.Prerequisites.AlgebraicGeometry.Real.VarietyDelineability.McCallumBrown`: Unconditional formalization (under standard Lean axioms) of the two-equation variety delineability theorem `AlgebraicGeometry.mcCallumBrown_variety_delineability` (McCallum & Brown, *ISSAC 2009*, Theorem 4.1), unconditional base-case graph-pair witnesses, and the $S^1$ monodromy sharpness counterexample.
