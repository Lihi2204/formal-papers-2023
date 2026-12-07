# Averaging Operators on $q$-Deformed Witt and $q$-Deformed $W(2,2)$ Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Ismail Laraiedh and Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras* (`arXiv:2304.00662v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved assertions or external axioms.

## Source & Attribution

- **Title**: *Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras*
- **Author(s)**: Ismail Laraiedh, Sergei Silvestrov
- **Copyright**: Copyright © 2025 Ismail Laraiedh, Sergei Silvestrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.00662 (`arXiv:2304.00662v1`); DOI: https://doi.org/10.1080/00927872.2025.2460101
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions, main theorems, repaired classifications, and compiling counterexamples across Sections 2–4 of `main.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

General coordinate-free Hom-algebra, $\mathbb{Z}$-graded multiplicativity, and averaging operator theory are built on top of `Mathlib`, `TauCeti.QuantumGroups.QuantumInteger.Basic` (`TauCeti.quantumInteger`, `TauCeti.IsGenericQuantumParameter`), and `PaperLib.Algebra.NonAssociative.HomAlgebra.{Basic,Graded,Averaging}`. All paper-specific constructions and proofs live inside `namespace Papers.arxiv_2304_00662.QDeformedWitt`.

## Module Map

| Module | Mathematical Content | Source Correspondence |
| :--- | :--- | :--- |
| [`Papers.arxiv_2304_00662`](Papers/arxiv_2304_00662/) | Public module entry point re-exporting all nine paper submodules | Sections 2–4 |
| [`QNumbers.lean`](Papers/arxiv_2304_00662/QNumbers.lean) | Asymmetric $\{n\}_q$ (`qBrace`, bridged to `QAnalogue.signedQInt`) and symmetric $[n]_q$ (`qBracket`, bridged to `TauCeti.quantumInteger`), uniform factorization $[n]_q = q^{1-n}\{n\}_{q^2}$, vanishing/periodicity laws, and Hom-Jacobi scalar cancellation | Example 2.7, Example 2.9 |
| [`DeformedWitt.lean`](Papers/arxiv_2304_00662/DeformedWitt.lean) | $\mathbb{Z}$-graded $q$-deformed Witt Hom-Lie algebra $\mathcal{V}^q$ on `WittSpace K` ($\mathbb{Z} \to_0 K$), `wittBracket`, and degree-$k$ twist `wittTwistDeg` | Example 2.7, Example 2.8 |
| [`DeformedW22.lean`](Papers/arxiv_2304_00662/DeformedW22.lean) | Rank-two $\mathbb{Z}$-graded $q$-deformed $W(2,2)$ Hom-Lie algebra $\mathcal{W}^q$ on `W22Space K` ($(\mathbb{Z} \oplus \mathbb{Z}) \to_0 K$), `w22Bracket`, and degree-$k$ twist `w22TwistDeg` | Example 2.9, Example 2.10 |
| [`MultiplicativityAndAveraging.lean`](Papers/arxiv_2304_00662/MultiplicativityAndAveraging.lean) | Graded multiplicativity criteria, class separations, exact multiplicativity classifications for $(\mathcal{V}^q, \alpha_k)$ and $(\mathcal{W}^q, \beta_k)$, averaging/idempotent closures, repaired multivariable polynomial theorem, and counterexample | Sec. 2.1–2.2 |
| [`WittClassification.lean`](Papers/arxiv_2304_00662/WittClassification.lean) | Homogeneous degree-$d$ averaging classification on $\mathcal{V}^q$, induced Hom-Leibniz brackets, multiplicativity criteria, and $\mathbb{Q}$ counterexamples (including `exists_witt_degree_shift_discrepancy`) | Sec. 3 |
| [`W22ShiftedOperators.lean`](Papers/arxiv_2304_00662/W22ShiftedOperators.lean) | Homogeneous degree-$d$ operators `w22ShiftedOp` on $\mathcal{W}^q$, eight-equation scalar averaging system `W22ShiftedScalarEqs`, $(q,d) \in \{-1\} \times 2\mathbb{Z}$ / odd-$d$ reductions, and $d \neq 0$ classification | Sec. 4 (`(4.3)`–`(4.10)`, Proposition 4.10) |
| [`W22DegZeroClassification.lean`](Papers/arxiv_2304_00662/W22DegZeroClassification.lean) | Complete seven-family `(W1)`–`(W7)` classification of degree-$0$ averaging operators on $\mathcal{W}^q$ when $[n]_q = 0 \leftrightarrow n = 0$ | Sec. 4 (`d = 0` generic / $q = \pm 1$) |
| [`W22Case1Classification.lean`](Papers/arxiv_2304_00662/W22Case1Classification.lean) | Twist commutativity (`commute_w22Twist_w22ShiftedOp_iff`), full Case 1 ($q \neq \pm 1, q^d = 1$) classification `isAveragingOp_w22ShiftedOp_case1_iff` across generic and root-of-unity regimes, induced brackets, multiplicativity, and $\mathbb{Q}$ / $\mathbb{Q}(i)$ counterexamples | Sec. 4 Case 1 (Lemma 4.2–Proposition 4.8) |
| [`W22Case2Classification.lean`](Papers/arxiv_2304_00662/W22Case2Classification.lean) | Case 2 paper operators $P_0^1$–$P_0^5$, induced brackets $\{\cdot,\cdot\}^1$–$\{\cdot,\cdot\}^5$, multiplicativity at $q \in \{1, -1\}$ and $q^2 = -1$, and counterexamples | Sec. 4 Case 2 (Proposition 4.11–Proposition 4.15) |

## Formalization Notes

Where the compiled source omits parameter guards, states incomplete or overly broad families, or misprints an induced bracket formula, the formalization both proves the **sharp repaired theorem** and supplies a **compiling counterexample** over $\mathbb{Q}$ or $\mathbb{Q}(i)$. See [Formalization Notes](#formalization-notes) for exact compiled line references, mathematical explanations, and Lean witness declarations.

Source verified: Ismail Laraiedh and Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras*, `arXiv:2304.00662v1` (published in *Communications in Algebra*, DOI `10.1080/00927872.2025.2460101`), compiled TeX source `main.tex`.

Every discrepancy below was checked directly against the compiled TeX source (excluding commented-out lines) and is paired with both a compiling counterexample on the canonical carriers and a sharp repaired theorem over an arbitrary field $K$ of characteristic zero (`[CharZero K]`).

### 1. Example 2.7 (`main.tex:413`): missing $q \neq 1$ guard in $\{m\} = 0 \Leftrightarrow q^m = 1$

- **Compiled claim**: Equation (2.2) states $\{m\} = 0 \Leftrightarrow q^m = 1$ without excluding $q = 1$.
- **Discrepancy**: When $q = 1$, $\{m\}_1 = m$ vanishes only at $m = 0$, whereas $1^m = 1$ holds for every $m \in \mathbb{Z}$.
- **Counterexample**: `Papers.arxiv_2304_00662.QDeformedWitt.qBrace_one_two_ne_zero` in [`QNumbers.lean`](Papers/arxiv_2304_00662/QNumbers.lean) proves `qBrace (1 : K) 2 ≠ 0 ∧ (1 : K) ^ (2 : ℤ) = 1` over any field of characteristic zero.
- **Repaired formalization**: `qBrace_eq_zero_iff` proves `qBrace q m = 0 ↔ q ^ m = 1` under `hq : q ≠ 1`, `qBrace_one_eq_zero_iff` proves `qBrace (1 : K) m = 0 ↔ m = 0`, and `qBrace_eq_zero_iff_all` combines both regimes unconditionally.

### 2. Section 2.1 (`main.tex:485–693`): degree-$k$ multiplicativity of $\mathcal{V}^q$ and $\mathcal{W}^q$

- **Compiled claims**:
  - The Proposition at `main.tex:485–489` states that $(\mathcal{V}^q, [\cdot, \cdot], \alpha_k)$ is multiplicative iff $k = 0$ and $q = -1$ (for any $k \in \mathbb{Z}$).
  - The Proposition at `main.tex:649–654` states that $(\mathcal{W}^q, [\cdot, \cdot], \beta_k)$ is not multiplicative for any $q \in \mathbb{K} \setminus \{0\}$.
- **Discrepancies**:
  - In $\mathcal{V}^q$ with $\alpha_k(L_n) = (1 + q^{n - k}) L_{n + k}$, at $q = -1$ and any even $k \in 2\mathbb{Z}$ (including $k \neq 0$), both $\alpha_k([L_m, L_n])$ and $[\alpha_k(L_m), \alpha_k(L_n)]$ vanish identically, making $\alpha_k$ multiplicative.
  - In $\mathcal{W}^q$ with $\beta_k(L_n) = (q^{n - k} + q^{k - n}) L_{n + k}$ and $\beta_k(W_n) = (q^{n - k} + q^{k - n}) W_{n + k}$, whenever $q^2 = -1$ and $k$ is even (including $k \neq 0$), $\beta_k$ is multiplicative; the source proof sets $m = k + 1, n = k$ and asserts $2(q + q^{-1})^2 = 0$ cannot hold even when $q^2 = -1$ (over fields such as $\mathbb{C}$ or $\mathbb{Q}(i)$, where $q + q^{-1} = 0$).
- **Counterexamples**:
  - `isMultiplicative_witt_deg_neg_one_two` (`Witt` over $\mathbb{Q}$, $q = -1$, $k = 2 \neq 0$).
  - `exists_w22TwistDeg_two_multiplicative_counterexample` (`W(2,2)` over $\mathbb{Q}(i) = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-1)\,0$, $q = i$, $k = 2 \neq 0$).
- **Repaired formalization**: `isMultiplicative_witt_deg_iff` proves `HomBracket.IsMultiplicative (wittBracket K q) (wittTwistDeg K q k) ↔ q = -1 ∧ Even k`, and `isMultiplicative_w22_deg_iff` proves `HomBracket.IsMultiplicative (w22Bracket K q) (w22TwistDeg K q k) ↔ q ^ 2 = -1 ∧ Even k` (over any `Field K` of characteristic zero with $q \neq 0$).

### 3. Section 2.2 (`main.tex:802–803`): multivariable polynomials of commuting averaging operators

- **Compiled claim**: Proposition 2.19(iii) claims that if $\{P_j\}_{1 \le j \le n}$ are pairwise commuting averaging operators on a Hom-Lie algebra and $F \in \mathbb{K}[t_1, \dots, t_n]$ has zero constant term, then $F(P_1, \dots, P_n)$ is an averaging operator.
- **Discrepancy**: Unlike single monomials, a linear combination of products of pairwise commuting averaging operators does not automatically satisfy the linear-combination cross-compatibility condition in Proposition 2.19(i).
- **Counterexamples**: `HomBracket.commuting_averagingOp_add_not_isAveragingOp` (in [`PaperLib/Algebra/NonAssociative/HomAlgebra/Averaging.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/NonAssociative/HomAlgebra/Averaging.lean)) and `exists_commuting_averagingOp_mvPolynomial_not_averagingOp` (in [`MultiplicativityAndAveraging.lean`](Papers/arxiv_2304_00662/MultiplicativityAndAveraging.lean)) exhibit commuting averaging operators `P 0 = fstProjOp ℚ` and `P 1 = LinearMap.id` on the 2-dimensional Hom-Lie algebra `(ℚ × ℚ, affineBracket ℚ, LinearMap.id)` whose sum `(X 0 + X 1)(P)` is not averaging.
- **Repaired formalization**: `isAveragingOp_mvPolyEndAlgHom_monomial` proves closure for every single monomial without cross-compatibility, and `isAveragingOp_mvPolyEndAlgHom_of_constantCoeff_eq_zero` proves closure for all zero-constant-term multivariable polynomials under the pairwise cross-compatibility hypothesis `∀ i j x y, P i (B (P j x) y) = B (P i x) (P j y)`.

### 4. Section 3 (`main.tex:1053–1205`): homogeneous averaging classification on $\mathcal{V}^q$, induced brackets, and multiplicativity

- **Compiled claims**:
  - Proposition 3.3 (`main.tex:1053–1058`): at $q = 1, d = 0$, $f(m) = \mu f(0) + \nu \delta_{m, 0}$ with $(\nu, \mu) \in \mathbb{K} \times \{0, 1\}$.
  - Proposition 3.6 (`main.tex:1103–1107`): when $q \neq 1, q^d = 1$, $f(m) = \mu f(0) + \nu \delta_{q^m, 1}$.
  - Theorem 3.7 (`main.tex:1119–1127`): lists three families $P_d^1, P_d^2, P_d^3$ with unconstrained $(\beta, \nu, \gamma, \mu)$, including $P_d^2(L_m) = \mu \frac{m+d}{m+2d} \gamma \delta_{m+d,\mathbb{Z}\setminus\{-d\}} L_{m+d}$ (note also the missing parentheses around $(\beta + \nu \delta_{m+2d,0})$ and $(\beta + \nu \delta_{q^m,1})$ in the display of $P_d^1$ and $P_d^3$).
  - Theorem 3.8 (`main.tex:1132–1142`) and Proposition 3.9 (`main.tex:1160–1162`): claim that $P_d^1, P_d^2, P_d^3$ induce Hom-Leibniz brackets $\{L_m, L_n\}^1, \{L_m, L_n\}^2, \{L_m, L_n\}^3$ and state that the induced Hom-Leibniz algebra is multiplicative iff $i = 3$ and $q = -1$ (leaving the trivial case $\beta = \nu = 0$ out of the proposition statement, while placing $\beta = \nu = 0$ in the proof).
- **Discrepancies**:
  1. For $q = 1, d = 0$, $P_0$ is averaging iff $f$ is a constant multiple of the indicator of an additive subgroup $S \le \mathbb{Z}$ (`c • 1_S`), so $f(m) = \mu f(0) + \nu \delta_{m,0}$ is neither sufficient (e.g. $f(m) = 1 + \delta_{m,0}$) nor exhaustive (e.g. $f = \mathbf{1}_{2\mathbb{Z}}$).
  2. In Theorem 3.7, $P_d^1$ is averaging iff $\beta = 0$ or $(d = 0 \land \nu = 0)$; $P_d^2$ ($\mu \in \{0, 1\}, \gamma \neq 0$) is averaging iff $\mu = 0$ (identically zero, because Proposition 3.5 shows $f(0) \neq 0$ cannot hold at $d \neq 0$ by inspecting $m = 0$, and at $d = 0$ fails when taking $m = 1, n = -1$); and $P_d^3$ is averaging iff $\beta = 0 \lor \nu = 0$ (evaluating $n = 0, m = 1$ forces $\beta \nu = 0$).
  3. For $q \neq 1, q^d = 1$, $P_d$ is averaging iff either $f$ is supported on $\{m \mid q^m = 1\}$ (arbitrary profile there!) or $f = c \cdot \mathbf{1}_S$ for a subset $S \ni 0$ closed under the shift condition $q^{m - n} \neq 1 \implies (n \in S \leftrightarrow m + n \in S)$, so non-constant and non-$\delta$ solutions exist (e.g. $q = -1, d = 0$ with $f(m) = m \mathbf{1}_{2\mathbb{Z}}(m)$ or $f = \mathbf{1}_{\{0, 1\}}$).
  4. For non-averaging parameter choices in $P_d^1$ and $P_d^2$, the printed brackets $\{\cdot, \cdot\}^1$ and $\{\cdot, \cdot\}^2$ fail the Hom-Leibniz identity, and for $d \neq 0$ the induced bracket $[P_d^i(L_m), L_n]$ has degree $d$ rather than $0$.
- **Counterexamples** (`WittClassification.lean`, all on `WittSpace ℚ`):
  - `not_isAveragingOp_witt_one_add_delta`, `isAveragingOp_witt_even_indicator` (Proposition 3.3 / $q=1, d=0$).
  - `not_isAveragingOp_paperWittOp2_one`, `not_isAveragingOp_paperWittOp2_zero` ($P_d^2$ non-averaging).
  - `not_isAveragingOp_paperWittOp3_neg_one_one_one`, `isAveragingOp_witt_neg_one_nonconst_even`, `isAveragingOp_witt_neg_one_zero_one` ($P_d^3$ / $q \neq 1, q^d = 1$).
  - `not_isHomLeibniz_paperWittLeibniz1_one`, `not_isHomLeibniz_paperWittLeibniz1_zero_one_one`, `not_isHomLeibniz_paperWittLeibniz2`, `not_isHomLeibniz_paperWittLeibniz2_one`, `exists_witt_degree_shift_discrepancy` (failure of Hom-Leibniz and degree-shift discrepancy at $q = -1, d = 2$).
- **Repaired formalization** (`WittClassification.lean`): `isAveragingOp_wittShiftedOp_one_zero_iff`, `isAveragingOp_wittShiftedOp_one_ne_zero_iff`, `isAveragingOp_wittShiftedOp_of_ne_one_iff`, `isAveragingOp_wittShiftedOp_of_zpow_ne_one_iff`, `isAveragingOp_of_isHomogeneousOp_witt_iff`, and `isMultiplicative_paperWittLeibniz{1,2,3}_iff` / `isMultiplicative_averagingBracket_paperWittOp{1,2,3}_iff`.

### 5. Section 4 (`main.tex:1308–1925`): homogeneous averaging classification on $\mathcal{W}^q$, induced brackets, and multiplicativity

- **Compiled claims & discrepancies**:
  1. **Lemma 4.2 (`main.tex:1308–1310`)**: claims that for any nonzero homogeneous operator $P_d$ of degree $d$ on $\mathcal{W}^q$, $\alpha \circ P_d = P_d \circ \alpha \Leftrightarrow q^d = 1$. In fact, $(q^{m+d} + q^{-(m+d)}) - (q^m + q^{-m}) = q^{-(m+d)}(q^d - 1)(q^{2m+d} - 1)$ vanishes both when $q^d = 1$ and at any single-mode resonance $q^{2m+d} = 1$, so nonzero averaging operators supported on $\{L_{-m}, W_{-m}\}$ with $2m + d = 0$ satisfy $\alpha \circ P_d = P_d \circ \alpha$ even when $q^d \neq 1$.
     - *Counterexample*: `exists_w22ShiftedOp_averaging_zpow_ne_one` (`W22Case1Classification.lean`: $q = 2$, $d = -2$, $g_1(-1) = 1$ is nonzero homogeneous averaging with $2^{-2} \neq 1$).
     - *Repair*: `commute_w22Twist_w22ShiftedOp_iff` and `commute_w22Twist_w22ShiftedOp_iff_zpow_eq_one_of_exists`.
  2. **Section 4 Case 2 scope (`main.tex:1668–1847`)**: the heading and opening remark treat $(q, d) \in \{1\} \times \mathbb{Z} \cup \{-1\} \times 2\mathbb{Z}$, but the propositions analyze only $d = 0$ and omit $d \neq 0$.
     - *Formalization*: `isAveragingOp_w22ShiftedOp_neg_one_even_iff`, `isAveragingOp_w22ShiftedOp_neg_one_odd_iff`, and `isAveragingOp_w22ShiftedOp_of_ne_zero_iff` in [`W22ShiftedOperators.lean`](Papers/arxiv_2304_00662/W22ShiftedOperators.lean) establish the full classification for all $d \neq 0$.
  3. **Propositions 4.4, 4.5, 4.11, 4.12 and Theorems 4.6, 4.13 (`main.tex:1375–1545, 1698–1847`)**:
     - The proofs solve the scalar system only at $n = 0$, omit the $(\mu_2, \mu_3) = (0, 0)$ and $\mu_1 = 0$ branches, set $g_1(m) = 0$ instead of $g_1(0)$ in $(\mu_2, \mu_3) = (1, 1)$, and misread Propositions 4.4–4.5 and 4.11–4.12 over all $m$ rather than solving the full two-variable system for $m \neq n$.
     - Consequently: (a) the necessary conditions in Propositions 4.4, 4.5, 4.11, and 4.12 fail for solutions supported on subgroups or singletons outside $\{0\}$ (and, at roots of unity $q \neq \pm 1$ with $q^d = 1$, arbitrary non-constant profiles on $\{m \mid q^{2m} = 1\}$ and non-subgroup resonant-shift sets $\{0, 1\}$); (b) the five families $P_d^1, \dots, P_d^5$ in Theorems 4.6 and 4.13 are neither sufficient (leaving $\nu_1, \dots, \nu_4, \beta, \gamma$ unconstrained produces non-averaging operators) nor complete (omitting non-constant resonant or polynomial profiles and subgroup/coset indicators).
     - *Counterexamples*: `exists_w22Case1_prop2_counterexample`, `exists_w22Case1_prop3_counterexample`, `not_isAveragingOp_paperW22Case1Op1`..`5`, `isAveragingOp_w22Case1_linear_counterexample`, `exists_w22Case1_rootOfUnity_d_ne_zero_nonconst_counterexample`, `exists_w22Case1_rootOfUnity_nonSubgroup_counterexample` (`W22Case1Classification.lean`, covering both $\mathbb{Q}$ at $q = 2, d = 0$ and $\mathbb{Q}(i)$ at $q = i, d = 4$), and `exists_w22DegZeroOp_prop2_counterexample`, `exists_w22DegZeroOp_prop3_counterexample`, `not_isAveragingOp_paperW22DegZeroOp1`..`5`, `isAveragingOp_w22DegZero_linear_counterexample`, `isAveragingOp_w22DegZero_sq_counterexample` (`W22Case2Classification.lean`).
     - *Repaired formalization*: `isAveragingOp_w22ShiftedOp_case1_iff` (`W22Case1Classification.lean`) proves the complete `↔` classification across all $q \neq 0, \pm 1$ and $d \in \mathbb{Z}$ with $q^d = 1$ (including both generic and root-of-unity regimes), while `isAveragingOp_w22DegZeroOp_iff` (`W22DegZeroClassification.lean`) and `isAveragingOp_w22ShiftedOp_case1_generic_iff` (`W22Case1Classification.lean`) specialize to the exact seven-family `(W1)`–`(W7)` classification when $[n]_q = 0 \leftrightarrow n = 0$ ($q \in \{1, -1\}$ and non-root-of-unity $q$), supplemented by `isAveragingOp_w22ShiftedOp_of_supp_zpow_two_eq_one` and `exists_w22ShiftedOp_values_at_zpow_two_eq_one` at $q^{2m} = 1$.
  4. **Theorems 4.7 and 4.14 (`main.tex:1546–1598, 1848–1896`)**:
     - Both theorems list `{W_m, W_n}^1` as yielding $L_{m+n}$ in item (i) (`main.tex:1555, 1857`), whereas the proof calculation $[P_d^1(W_m), W_n]$ yields $W_{m+n}$ (`main.tex:1595, 1893`); even for genuine averaging choices, the printed $L_{m+n}$ formula fails `IsHomLeibniz`.
     - For non-averaging parameter choices in $P_d^1$–$P_d^5$, the printed brackets fail `IsHomLeibniz`.
     - In Case 1 (Theorem 4.7), when $d \neq 0$ with $q^d = 1$ (e.g. $q = i, d = 4$), the actual induced bracket $[P_d^i(L_m), L_n]$ has degree $d$ (landing in $L_{m+n+d}, W_{m+n+d}$), whereas the theorem statement drops $+d$ and prints $L_{m+n}, W_{m+n}$ (matching only $d = 0$).
     - *Counterexamples*: `not_isHomLeibniz_paperW22Case1Leibniz1_of_averagingOp`, `not_isHomLeibniz_paperW22Case1Leibniz1`..`5`, `exists_w22Case1_degree_shift_discrepancy` (`W22Case1Classification.lean`), and `not_isHomLeibniz_paperW22DegZeroLeibniz1`..`5` (`W22Case2Classification.lean`).
  5. **Proposition 4.15 (Case 2 multiplicativity, `main.tex:1898–1900`)**: sits inside Section 4 Case 2 ($(q, d) \in \{1\} \times \mathbb{Z} \cup \{-1\} \times 2\mathbb{Z}$), so $q \in \{1, -1\}$ (as well as $\beta \neq 0$ from Theorem 4.13) is the ambient parameter scope rather than being repeated in the proposition statement (its proof uses $\alpha(L_m) = 2 q^m L_m$, which holds for $q \in \{1, -1\}$). Under this ambient Case 2 scope, `isMultiplicative_paperW22DegZeroLeibniz_iff` in [`W22Case2Classification.lean`](Papers/arxiv_2304_00662/W22Case2Classification.lean) formalizes Proposition 4.15 faithfully; outside Case 2 (e.g. when $q^2 = -1$, $q \neq \pm 1$, as in Case 1 Proposition 4.8), `exists_w22DegZero_sq_eq_neg_one_multiplicative_counterexample` shows that $P_0^3$ with $\nu_1 = \nu_2 = \nu_3 = \nu_4 = 0$ and $\beta \neq 0$ induces a nontrivial multiplicative Hom-Leibniz algebra (compare `isMultiplicative_paperW22Case1Leibniz1_iff`–`5_iff` and `isMultiplicative_averagingBracket_paperW22Case1Op1_iff`–`5_iff` in [`W22Case1Classification.lean`](Papers/arxiv_2304_00662/W22Case1Classification.lean)).
