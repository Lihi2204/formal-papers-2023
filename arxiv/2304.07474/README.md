# A New Hyperbola-Based Approach to Factoring Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gilda Rech Bansimba, Regis Freguin Babindamana, and Basile Guy Richard Bossoto, *"A New Hyperbola based Approach to factoring Integers"* (`arXiv:2304.07474v1`).

## Formalization Notes

The notes below record the seven discrepancies between literal statements in Gilda Rech Bansimba, Regis Freguin Babindamana, and Basile Guy Richard Bossoto, *"A New Hyperbola based Approach to factoring Integers"* (`arXiv:2304.07474v1`, `Hyperbo_approach.tex`), and their mathematically valid formulations, together with compiling Lean 4 counterexamples and amended theorems in `Papers.arxiv_2304_07474`.

---

### 1. Non-Closure of Integral Points and Subgroup Orders on $\mathcal{B}_N$

- **Source location**: Section 1, Proposition `prop1` (`Hyperbo_approach.tex`, lines 111–127), Lemma `lem1` (lines 149–158), Theorem on $\mathcal{B}_N(x, y)_{\mid_{x \in \mathbb{Z}}}$ subgroups (lines 180–196), Remark (lines 198–204, line 202), and Subsection 1.3 (lines 206–220, line 219).
- **Literal claim**: Treats $\mathcal{B}_N(x, y)_{\mid_{\mathbb{Z}}}$ as an additive group closed under the hyperbola addition law; states in Proposition `prop1`(2) that $\{P_0, P_1, P_2\}$ generates $\mathcal{B}_{pq}(x, y)_{\mid_{\mathbb{Z}}}$; states in Lemma `lem1` that $\mathcal{B}_{p^\alpha}(x, y)_{\mid_{\mathbb{Z}}}$ admits a subgroup of odd prime order $2\alpha + 1$; states in the Theorem (`lines 180–196`) that for $N = p q$, $\mathcal{B}_N(x, y)_{\mid_{\mathbb{Z}}}$ (a) has subgroups of order $2$ and $3$, (b) is a soluble group, and (c) has a $3$-Sylow subgroup (of order $9$, since $v_3(18) = 2$); and states in the Remark (`line 202`) and Subsection 1.3 (`line 219`) that $\mathcal{B}_\omega(x, y)_{\mid_{\mathbb{Z}}}$ ($\omega = 2^{(n-1)/2}$) has subgroups of odd prime orders $p$ and $q$.
- **Note**:
  1. The integral locus $\mathcal{B}_N(\mathbb{Z})$ is not closed under the hyperbola addition law (so statements treating $\mathcal{B}_N(\mathbb{Z})$ as a finite or soluble group in Theorem part (b) fail): for $N = 15 = 5 \cdot 3$, the point $P_1 = (64, 16) \in \mathcal{B}_{15}(\mathbb{Z})$ satisfies $x(P_1 + P_1) = 1156 / 15 \notin \mathbb{Z}$.
  2. Under the isomorphism $\mathcal{B}_N(\mathbb{Q}) \xrightarrow{\sim} \mathbb{Q}^\times$, $(x, y) \mapsto \frac{x - 2N + y}{2N}$, the points $P_0, P_1, P_2$ map to positive rationals ($1$, $p/q$, and $q$), whereas $O = (0, 0)$ maps to $-1 < 0$. Consequently, $O \notin \langle P_0, P_1, P_2 \rangle$ inside $\mathcal{B}_{pq}(\mathbb{Q})$.
  3. Because $\mathbb{Q}^\times$ has torsion subgroup $\{\pm 1\} \cong \mathbb{Z}/2\mathbb{Z}$, every finite subgroup of $\mathcal{B}_N(\mathbb{Q})$ is contained in $\{O, \mathcal{O}\}$ and has cardinality dividing $2$. Consequently, no subgroup of $\mathcal{B}_N(\mathbb{Q})$ can have odd order $m \ge 3$ — refuting order $2\alpha + 1$ ($\alpha \ge 1$, Lemma `lem1`), order $3$ (Theorem (a)), the `3`-Sylow order $9$ (Theorem (c)), and odd prime orders $p, q$ on $\mathcal{B}_\omega$ (`Remark` line 202 and `§1.3` line 219) — nor cardinality $4\alpha + 2$ ($\alpha \ge 1$) or $18$.
- **Lean counterexamples** (`Papers/arxiv_2304_07474/HyperbolaGroup.lean`):
  - `erratum_hyperbolaZ_not_closed`: proves $(P_1 + P_1).x = 1156 / 15 \notin \mathbb{Z}$ for $N = 15$ (counterexample to closure and hence group solubility of $\mathcal{B}_N(\mathbb{Z})$ in Theorem (b)).
  - `erratum_origin_not_mem_closure_P0_P1_P2`: proves $O \notin \mathrm{AddSubgroup.closure}\ \{P_0, P_1, P_2\}$ for $N = 15$.
  - `addOrderOf_ne_odd_prime`, `finite_subgroup_card_dvd_two`, `not_exists_subgroup_card_odd`, `not_exists_subgroup_card_two_mul_add_one`, `not_exists_subgroup_card_nine`, `not_exists_subgroup_card_prime_pow`, `not_exists_subgroup_card_eighteen`: prove that no element has odd prime order $p, q$, every finite subgroup lies in $\{O, \mathcal{O}\}$ with cardinality dividing $2$, and no subgroup has order $2\alpha + 1$ ($\alpha \ge 1$), $3$, $9$, $4\alpha + 2$ ($\alpha \ge 1$), or $18$.
- **Repaired formalization** (`Papers/arxiv_2304_07474/HyperbolaGroup.lean`):
  - Group law on rational points `HyperbolaPointQ N` (`instAddCommGroupHyperbolaPointQ`, `hyperbolaMulEquiv`), generation of $\mathcal{B}_{pq}^+(\mathbb{Z})$ by $\{P_1, P_2\}$ (`pointPos_mem_closure_P1_P2`), generation of $\mathcal{B}_{pq}(\mathbb{Z})$ inside $\mathcal{B}_{pq}(\mathbb{Q})$ by $\{O, P_1, P_2\}$ (`pointZ_mem_closure_O_P1_P2`), exact set cardinalities `card_hyperbolaPointZ_prime_pow`, `card_hyperbolaPointZ_semiprime`, `card_hyperbolaPoint_omega`, and $3$-adic valuation `padicValNat_three_card_hyperbolaPointZ_semiprime`.

---

### 2. Underdetermined Bilinear Factorization System

- **Source location**: Section 2, first Proposition (`Hyperbo_approach.tex`, lines 229–237).
- **Literal claim**: States that for $N = p q$, finding integral solutions of $\mathcal{B}_N(x, y)_{\mid_{x \ge 4N}}$ (and thus factoring $N$) is equivalent to solving the system
  $$X_1 X_2 + Y_1 Y_2 = 2N(N^2 + 1), \qquad X_2 Y_1 + X_1 Y_2 = 2N(N^2 - 1)$$
  with $X_1, X_2, Y_1, Y_2 \in \mathbb{Z}_{>0}$.
- **Note**: Without requiring $(X_1 + 2N, Y_1)$ to lie on $\mathcal{B}_N$ (equivalently $X_1^2 - Y_1^2 = 4N^2$), the two bilinear equations only impose $(X_1 + Y_1)(X_2 + Y_2) = 4N^3$ and $(X_1 - Y_1)(X_2 - Y_2) = 4N$, which admit spurious positive integer solutions that do not lie on $\mathcal{B}_N(\mathbb{Z})$ and yield only trivial greatest common divisors with $N$. Specifically, for $N = 15 = 5 \cdot 3$, $(X_1, X_2, Y_1, Y_2) = (26, 150, 24, 120) \in \mathbb{Z}_{>0}^4$ satisfies both equations, yet $(X_1 + 2N, Y_1) = (56, 24)$ satisfies $56^2 - 4 \cdot 15 \cdot 56 = -224 \neq 576 = 24^2$ and $\gcd(56, 15) = 1$, $\gcd(180, 15) = 15$.
- **Lean counterexample** (`Papers/arxiv_2304_07474/HyperRoots.lean`):
  - `erratum_bilinear_system_spurious_solution`: verifies the spurious solution $(26, 150, 24, 120)$ at $N = 15$.
- **Repaired formalization** (`Papers/arxiv_2304_07474/HyperRoots.lean`):
  - `bilinearFactorSystem_repaired_iff`: proves that adjoining $X_1^2 - Y_1^2 = 4N^2$ makes the positive-integer system equivalent to $(X_1 + 2N, Y_1, X_2 + 2N, Y_2)$ being either $(P_2, P_3)$ or $(P_3, P_2)$ for distinct odd primes $q < p$.

---

### 3. Missing $(n^2 + 1)$ Factor in the Parabolic Equation Remark

- **Source location**: Section 2, Remark following Theorem `theoB` (`Hyperbo_approach.tex`, lines 513–522).
- **Literal claim**: Writes the linear coefficient of $X$ in the parabolic equation for $Y$ as
  $$\left[\frac{2(n^7 + 6n^5 + n^3)}{n^6 - 2n^4 + n^2} - \frac{8n^2}{(n^2 - 1)^2}\right] X.$$
- **Note**: The numerator of the second fraction omits the factor $(n^2 + 1)$; the exact expression is $\frac{8n^2(n^2 + 1)}{(n^2 - 1)^2}$, under which the quadratic simplifies to $Y = \frac{n}{(n + 1)^2}(X + (n - 1)^2)^2$. At $n = 15$, the point $(X, Y) = (188, 8640)$ satisfies $R_{15}(188, 8640) = 0$, whereas the literal formula evaluates to $15926895 / 1568 \neq 8640$.
- **Lean counterexample** (`Papers/arxiv_2304_07474/CurveTransformations.lean`):
  - `erratum_parabolic_remark_missing_factor`: verifies $R_{15}(188, 8640) = 0$ and shows the literal right-hand side equals $15926895 / 1568 \neq 8640$.
- **Repaired formalization** (`Papers/arxiv_2304_07474/CurveTransformations.lean`):
  - `parabolic_equation_repaired`: proves both the corrected expanded parabolic equation with $\frac{8n^2(n^2 + 1)}{(n^2 - 1)^2}$ and $Y = \frac{n}{(n + 1)^2}(X + (n - 1)^2)^2$.

---

### 4. Ordinate of the Fourth Parametric Special Point

- **Source location**: Section 2, Remark on special points of $J_Q(X, Z)$ (`Hyperbo_approach.tex`, line 577).
- **Literal claim**: Lists the fourth parametric point at $X = -(n^4 + 14n^2 + 1)$ as
  $$(X, Y) = \left(-(n^4 + 14n^2 + 1),\; \frac{n(n^4 + 15n^2 - 2n + 2)^2}{(n + 1)^2}\right)$$
  corresponding to $(X, Z) = (-(n^4 + 14n^2 + 1), (n^4 + 14n^2 + 8n + 2)(n^4 + 14n^2 + 1))$.
- **Note**: The $Y$-coordinate is repeated verbatim from the third special point ($X = +(n^4 + 14n^2 + 1)$). At $n = 15$, $R_{15}(-(15^4 + 14 \cdot 15^2 + 1), Y_{\mathrm{literal}}) \neq 0$. Applying $\mathcal{I}^{-1}$ to $(X, Z)$ gives the true ordinate $Y = \frac{n^3(n^3 + 13n + 2)^2}{(n + 1)^2}$.
- **Lean counterexample** (`Papers/arxiv_2304_07474/CurveTransformations.lean`):
  - `erratum_special_point_4_Y_mismatch`: proves $R_{15}(-(15^4 + 14 \cdot 15^2 + 1), Y_{\mathrm{literal}}) \neq 0$.
- **Repaired formalization** (`Papers/arxiv_2304_07474/CurveTransformations.lean`):
  - `special_point_4_repaired`: proves $R_n(X, Y) = 0$, $J_Q(X, Z)$, and $\mathcal{I}(X, Y) = (X, Z)$ for $Y = \frac{n^3(n^3 + 13n + 2)^2}{(n + 1)^2}$.

---

### 5. $J_Q$ Root Condition, Backward Reconstruction (`Theorem ntsukunu`), and $2$-Torsion on $E_w$

- **Source location**: Section 2, Proposition on $(X, Z) \in J_Q(X, Z)$ (`Hyperbo_approach.tex`, lines 532–535), Theorem `ntsukunu` (lines 671–678), and Comment on $E_w(x, y)_{\mid_{\mathbb{Q}}}$ rational torsion points (lines 716–724).
- **Literal claims**:
  1. Proposition (`lines 532–535`) states that $(X, Z) \in J_Q(X, Z)$ yields the sought semiprime solution $(x_{P_2} + x_{P_3}, x_{P_2} x_{P_3})$ if and only if $(X, Y) \in \mathbb{Z}_+ \times \mathbb{Z}_+$ under $\mathcal{I}^{-1}(X, Z) = (X, Y)$.
  2. Theorem `ntsukunu` (`lines 671–678`) states that for every $(X', Y') \in E_{k \neq 2, 3}$, backward reconstruction via $\mathcal{K}^{-1}$, $\mathcal{J}^{-1}$, $\mathcal{I}^{-1}$ produces $(X, Y) \in R_n(X, Y)$ and yields a prime factorization of $n$ whenever $(X, Y) \in \mathbb{Z}_{>0} \times \mathbb{Z}_{>0}$.
  3. The subsequent Comment (`lines 716–724`) identifies the point $P = \left(\frac{1}{3}\left(-2a_2 + \frac{a_1^2}{4}\right), \frac{1}{2}(a_1 a_2 - a_3)\right)$ arising from $(-2e, 0) \in E_w$ as a rational $2$-torsion point.
- **Note**:
  1. Both Proposition (`lines 532–535`) and Theorem `ntsukunu` (`lines 671–678`) require extra guards beyond $(X, Y) \in \mathbb{Z}_{>0}^2$:
     - **Positive branch and nonvanishing denominator in $\mathcal{J}^{-1}$**: On $J_Q$, one needs $Z > 0$ (as the negative branch blows down in $\mathcal{J}$; see §7), and Step 2 of `ntsukunu` divides by $y = (\mathcal{K}^{-1}(X', Y')).2$, which vanishes at the singular node $(-2e + A/3, 0) \in E_{k \neq 2, 3}(\mathbb{Q})$.
     - **Square discriminant condition**: Even on the positive branch $Z > 0$ of $J_Q$ with $(X, Y) \in \mathbb{Z}_{>0}^2$, the quadratic $t^2 - X t + Y = 0$ need not have real or rational roots unless $X^2 - 4Y$ is a square. At $n = 15 = 5 \cdot 3$, $(28, 51200) \in J_Q$ with $Z = 51200 > 0$ maps via $\mathcal{I}^{-1}$ to $(X, Y) = (28, 2940) \in \mathbb{Z}_{>0}^2$ (and lifts to $E_{k \neq 2, 3}$ with $y \neq 0$), yet $28^2 - 4 \cdot 2940 = -10976 < 0$ and $\gcd(28, 15) = 1$, $\gcd(2940, 15) = 15$.
     - **Upper bound excluding $\{P_0, P_4\}$**: Even when $Z > 0$, $X^2 - 4Y$ is a square, and $(X, Y) \in \mathbb{Z}_{>0}^2$, at $n = 15 = 5 \cdot 3$ the positive-branch point $(316, 115712) \in J_Q$ maps via $\mathcal{I}^{-1}$ to $(316, 15360) \in \mathbb{Z}_{>0}^2$ with $316^2 - 4 \cdot 15360 = 196^2$, and in general for every odd semiprime $n = p q$ the pair $(X, Y) = (n^2 + 6n + 1, 4n(n + 1)^2) \in \mathbb{Z}_{>0}^2$ satisfies $R_n(X, Y) = 0$ and $X^2 - 4Y = (n - 1)^4$ (lifting to $E_{k \neq 2, 3}$ with $y \neq 0$), yet splits into $(x_{P_4}, x_{P_0}) = ((n + 1)^2, 4n)$ with trivial $\gcd$s ($\gcd(316, 15) = 1$, $\gcd(15360, 15) = 15$, $\gcd((n + 1)^2, n) = 1$, $\gcd(4n, n) = n$). Imposing $X < n^2 + 6n + 1$ alongside $\mathrm{IsSquare}(X^2 - 4Y)$ isolates $\{P_2, P_3\}$.
  2. On $E_w(x, y)$, the point $(-2e, 0)$ (and its $\mathcal{K}$-image $\left(\frac{1}{3}\left(-2a_2 + \frac{a_1^2}{4}\right), \frac{1}{2}(a_1 a_2 - a_3)\right)$ on $E_{k \neq 2, 3}$) is a singular node where both partial derivatives vanish (`¬ Nonsingular`), rather than a smooth $2$-torsion point. Because $a_1 = -16n \neq 0$ and $a_3 = -32ne \neq 0$, the genuine nonsingular rational $2$-torsion point on $E_w$ is $(2e - 64n^2, 32n(e - 16n^2))$, which maps under $\mathcal{K}$ to $\left(\frac{8e - 128n^2}{3}, 0\right)$ on $E_{k \neq 2, 3}$.
- **Lean counterexamples & node/torsion lemmas** (`Papers/arxiv_2304_07474/FactorizationAlgorithm.lean`):
  - `erratum_jacobi_posBranch_counterexample`, `erratum_ntsukunu_node_zero_div`, `erratum_ntsukunu_nonreal_roots`, `erratum_ntsukunu_P0_P4_trivial_gcd`.
  - `weierstrassNodePoint_not_nonsingular`, `shortWeierstrassNodePoint_not_nonsingular`, `weierstrassTwoMulEPoint_nonsingular_not_two_torsion`.
- **Repaired formalization** (`Papers/arxiv_2304_07474/FactorizationAlgorithm.lean`):
  - `jacobi_posBranch_yields_semiprime_pair_iff`, `ntsukunu_repaired`, `ntsukunu_repaired_iff`, `semiprime_diagram_roundTrip`, `weierstrassTwoTorsionPoint_two_nsmul`, `shortWeierstrassTwoTorsionPoint_two_nsmul`.

---

### 6. Conjugate Reflections of $P_4$ on $\mathcal{B}_n(\mathbb{Z})$ (`Hyperbo_approach.tex`, line 227)

- **Source location**: Section 2 opening (`Hyperbo_approach.tex`, line 227).
- **Literal claim**: States that factoring $n = p q$ is equivalent to finding any $P \in \mathcal{B}_n(x, y)_{\mid_{\mathbb{Z}}} \setminus \{O = (0, 0), P_0, P_4\}$.
- **Note**: In addition to $P_4 = ((n + 1)^2, n^2 - 1)$, its three integral conjugate symmetries $((n + 1)^2, -(n^2 - 1))$ and $(-(n - 1)^2, \pm (n^2 - 1))$ also belong to $\mathcal{B}_n(\mathbb{Z}) \setminus \{O, P_0, P_4\}$, yet depend purely on $n$ and yield only trivial greatest common divisors ($\gcd(x, n) = 1$, $\gcd(\lvert x\rvert + \lvert y\rvert, n) = n$) without revealing $p$ or $q$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2304_07474/HyperRoots.lean`):
  - `erratum_P4_conjugates_trivial_gcd`: proves for every odd semiprime $n = p q$ ($q < p$) that all three conjugate symmetries of $P_4$ lie in $\mathcal{B}_n(\mathbb{Z}) \setminus \{O, P_0, P_4\}$ and map to $(n, 1)$ under `factorFromHyperbolaPoint`.
  - `factor_of_hyperbolaPointZ_ne`, `factorFromHyperbolaPoint_eq`: exclude the full six-point trivial locus $\{(0, 0), (4n, 0), ((n + 1)^2, \pm(n^2 - 1)), (-(n - 1)^2, \pm(n^2 - 1))\}$ to recover $p$ and $q$.

---

### 7. Negative-Branch Collapse of $\mathcal{J} : J_Q \to E_w$ (`Hyperbo_approach.tex`, lines 590–650)

- **Source location**: Section 2, Theorem defining Washington's birational transformation $\mathcal{J} : J_Q(X, Z) \to E_w(x, y)_{\mid_{\mathbb{Q}}}$ (`Hyperbo_approach.tex`, lines 590–650).
- **Literal claim**: States that $\mathcal{J} : J_Q(X, Z) \to E_w(x, y)_{\mid_{\mathbb{Q}}}$ and $\mathcal{J}^{-1} : E_w(x, y)_{\mid_{\mathbb{Q}}} \to J_Q(X, Z)$ are inverse isomorphisms on the affine curves ($\mathcal{J}^{-1} \circ \mathcal{J} = \mathrm{id}$).
- **Note**: On the negative branch $Z = -(X^2 - 8nX + e)$ of $J_Q(X, Z)$ with $X \neq 0$, $\mathcal{J}$ has nonzero denominators $X$ and $X^3$, yet blows down the entire negative branch to the single singular node $(-2e, 0) \in E_w(x, y)$, where $\mathcal{J}^{-1}$ divides by $y = 0$. Consequently, $\mathcal{J}$ is not injective on $J_Q \setminus \{X = 0\}$ without restricting to the regular/positive branch (`quarticToWeierstrassY ≠ 0`, `y ≠ 0`, or $Z > 0$ over $\mathbb{Q}$ for $n > 1$).
- **Lean counterexamples** (`Papers/arxiv_2304_07474/CurveTransformations.lean`, `FactorizationAlgorithm.lean`):
  - `mapJacobiToWeierstrass_minus_branch`: proves every negative-branch point $(X, -(X^2 - 8nX + e))$ with $X \neq 0$ maps under $\mathcal{J}$ to $(-2e, 0)$.
  - `erratum_jacobi_minus_branch_not_injective`: exhibits the two distinct negative-branch points at $X = 1$ and $X = 2$ (for $\mathrm{char}(K) \neq 2$) with $X \neq 0$ both collapsing to $(-2e, 0)$.
  - `weierstrassNodePoint_not_nonsingular`, `weierstrassTwoMulEPoint_nonsingular_not_two_torsion`: prove $(-2e, 0)$ is the singular node whereas $(2e, 0)$ is nonsingular and non-$2$-torsion.
- **Repaired formalization** (`Papers/arxiv_2304_07474/CurveTransformations.lean`):
  - `bijOnJacobiRegToWeierstrassReg`: restricts $\mathcal{J}$ to the regular locus $\{X \neq 0,\ \mathrm{quarticToWeierstrassY} \neq 0\} \leftrightarrow \{y \neq 0,\ x \neq -a_2\}$.
  - `equivJacobiPlusWeierstrassReg`: restricts $\mathcal{J}$ over $\mathbb{Q}$ ($n > 1$) to an explicit equivalence between the positive branch $\{X \neq 0,\ Z > 0\} \subset J_Q$ and $\{y \neq 0\} \subset E_w$.

## Source & Attribution

- **Title**: *A New Hyperbola based Approach to factoring Integers*
- **Author(s)**: Gilda Rech Bansimba, Regis Freguin Babindamana, Basile Guy Richard Bossoto
- **Copyright**: Copyright © 2023 Gilda Rech Bansimba, Regis Freguin Babindamana, Basile Guy Richard Bossoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07474v1 (`arXiv:2304.07474v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional proof of the $\Gamma(n)$ conjecture**: In Section 2, the paper conjectures that for an odd semiprime $n = p q$, the set $\Gamma(n) = \{i \in \mathbb{Z}_{>0} \mid f_1(n, i) = y^2 \text{ or } f_2(n, i) = z^2\}$ equals $\{\varepsilon_1, \varepsilon_2, n\}$ with $\varepsilon_1 + \varepsilon_2 = n - 1$, $|\Gamma(n)| = 3$, $\min \Gamma(n) = \varepsilon_1$, and $\max \Gamma(n) = n$. We prove this conjecture unconditionally in `conjecture_gammaSet_eq` (`Papers/arxiv_2304_07474/HyperRoots.lean`) for all distinct odd primes $q < p$ without assuming any unproved hypothesis or axiom.
- **Amended statements and counterexamples**: Where literal source statements omit necessary hypotheses or assert invalid subgroup properties (non-closure and non-group structure/solubility of integral points under addition, absent odd-order and $3$-Sylow subgroups, the conjugate reflections of $P_4$ on $\mathcal{B}_n(\mathbb{Z})$, the hyperbola equation in the bilinear factorization system, a missing $(n^2 + 1)$ factor in the parabolic remark, the ordinate of the fourth special point, the negative-branch blow-down of $\mathcal{J} : J_Q \to E_w$ to $(-2e, 0)$, the square-discriminant and upper-bound guards on $J_Q$ and in the 4-step backward reconstruction theorem, and the distinction between the singular node and the nonsingular rational $2$-torsion point on $E_w$), we formalize both the amended theorems and compiling counterexamples to the literal claims (documented in `## Formalization Notes`).

## Module Structure

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [HyperbolaGroup.lean](Papers/arxiv_2304_07474/HyperbolaGroup.lean) | Section 1 (`§1.1–1.2`) & Group Law | Rational hyperbola $\mathcal{B}_N(\mathbb{Q}) \cong \mathbb{Q}^\times$, $2$-torsion subgroup $\langle O \rangle = \{O, \mathcal{O}\}$, non-cyclicity, divisor-pair bijections, $|\mathcal{B}_{p^\alpha}^+(\mathbb{Z})| = \alpha + 1$, $|\mathcal{B}_{p^\alpha}(\mathbb{Z})| = 4\alpha + 2$, $|\mathcal{B}_{pq}^+(\mathbb{Z})| = 5$, $|\mathcal{B}_{pq}(\mathbb{Z})| = 18$ with $v_3(18) = 2$, generation by $\{O, P_1, P_2\}$, Lagrange and Cauchy bridges, and integral-closure / odd-subgroup counterexamples |
| [CurveTransformations.lean](Papers/arxiv_2304_07474/CurveTransformations.lean) | Section 2 (`Theorem theoB` – `Proposition prop27`) | Degree-$4$ curve $R_n(X, Y) = 0$ and additive decomposition, Jacobi quartic $J_Q(X, Z)$, affine isomorphism $\mathcal{I} : R_n \simeq J_Q$, parabolic remark repair and counterexample, quartic discriminant vanishing, four parametric special points (with fourth ordinate repair and counterexample), worked examples ($n = 15, 21, 35$), Washington's singular Weierstrass curve $E_w(x, y)$, birational equivalence $\mathcal{J} : J_Q^+ \simeq E_w^{\mathrm{reg}}$, and short Weierstrass isomorphism $\mathcal{K} : E_w \simeq E_{k \neq 2, 3}$ |
| [HyperRoots.lean](Papers/arxiv_2304_07474/HyperRoots.lean) | Section 2 (Opening – `Remark remark`) | Prime recovery from non-trivial integral points on $\mathcal{B}_n(\mathbb{Z})$ (with $P_4$-conjugate counterexample), bilinear system $(X_1, X_2, Y_1, Y_2)$ (repaired equivalence and spurious-solution counterexample), rational and linear polynomial links between $P_2$ and $P_3$, Hyper-X and Hyper-Y roots on $R_n(X, Y) = 0$, $\varepsilon$-parameterization and all 8 parameter identities, unconditional proof of $\Gamma(n) = \{\varepsilon_1, \varepsilon_2, n\}$, symmetric identities for $\varphi_{\varepsilon_i}$ and $X_{\varepsilon_i}$, and fiber characterization |
| [FactorizationAlgorithm.lean](Papers/arxiv_2304_07474/FactorizationAlgorithm.lean) | Section 2 (Discussion – `Theorem ntsukunu` & Torsion Comment) | Rational Root Theorem and integrality on $J_Q(X, Z)$, 4-step backward reconstruction and repaired factorization theorem (`ntsukunu_repaired`, `ntsukunu_repaired_iff`), 5-node commutative diagram round-trip (`semiprime_diagram_roundTrip`), three counterexamples to the unguarded reconstruction statement, singular node vs. genuine nonsingular rational $2$-torsion point on $E_w$ and $E_{k \neq 2, 3}$, and end-to-end factorizations for $n = 15, 21, 35$ |

## Key Formalized Results

1. **Hyperbola Group Structure and Enumeration (`HyperbolaGroup.lean`)**:
   - `hyperbolaMulEquiv`: explicit group isomorphism $\mathrm{Multiplicative}(\mathcal{B}_N(\mathbb{Q})) \simeq^\times \mathbb{Q}^\times$ via $(x, y) \mapsto \frac{x - 2N + y}{2N}$.
   - `twoTorsionSubgroup_eq_zmultiples` and `not_isAddCyclic_hyperbolaPointQ`: the $2$-torsion subgroup of $\mathcal{B}_N(\mathbb{Q})$ is $\langle (0, 0) \rangle = \{(0, 0), (4N, 0)\}$ of order $2$, and $\mathcal{B}_N(\mathbb{Q})$ is not cyclic.
   - `card_hyperbolaPointZ_eq_four_mul_sub_two`, `card_hyperbolaPointPos_prime_pow`, `card_hyperbolaPointZ_prime_pow`, `card_hyperbolaPointPos_semiprime`, `card_hyperbolaPointZ_semiprime`, `padicValNat_three_card_hyperbolaPointZ_semiprime`, `card_hyperbolaPoint_omega`: exact point-count formulas via divisor-pair bijections.
   - `pointPos_mem_closure_P1_P2` and `pointZ_mem_closure_O_P1_P2`: generation of $\mathcal{B}_{pq}^+(\mathbb{Z})$ by $\{P_1, P_2\}$ and $\mathcal{B}_{pq}(\mathbb{Z})$ by $\{O, P_1, P_2\}$ inside $\mathcal{B}_{pq}(\mathbb{Q})$.

2. **Birational Curve Chain (`CurveTransformations.lean`)**:
   - `equivRJacobi`: affine equivalence $\mathcal{I} : R_n(X, Y) \simeq J_Q(X, Z)$ over $\mathbb{Q}$ for $n > 1$.
   - `equivJacobiPlusWeierstrassReg`: birational equivalence $\mathcal{J}$ between the positive branch $Z > 0, X \neq 0$ of $J_Q(X, Z)$ and the nonsingular locus $y \neq 0$ of $E_w(x, y)$ (while `mapJacobiToWeierstrass_minus_branch` shows the negative branch blows down to the singular node $(-2e, 0)$).
   - `shortWeierstrassVarChange_smul` and `equivWeierstrassShort`: admissible Weierstrass variable change $\mathcal{K} : E_w(x, y) \simeq E_{k \neq 2, 3}(X', Y)$ in characteristic $\neq 2, 3$, with vanishing discriminants `jacobi_quarticDisc_eq_zero`, `weierstrassModel_Δ`, and `shortWeierstrassModel_Δ`.

3. **Hyper-X, Hyper-Y, and the $\Gamma(n)$ Conjecture (`HyperRoots.lean`)**:
   - `factorFromHyperbolaPoint_eq` and `bilinearFactorSystem_repaired_iff`: prime recovery from non-trivial integral points and repaired bilinear system characterization.
   - `hyperX_hyperY_satisfy_quarticR` and `eps_param_1_sum`–`eps_param_8_hyperX_ab`: quartic vanishing of $(\mathrm{Hyper\text{-}X}, \mathrm{Hyper\text{-}Y})$ and all eight $\varepsilon$-parameter identities including Euler's totient $\varphi(p q) = 2(\varepsilon + 1)$.
   - `conjecture_gammaSet_eq`, `lemma_phiEps_add_mul`, and `lemma_hyperXEps_add_sub`: unconditional proof that $\Gamma(n) = \{\varepsilon_1, \varepsilon_2, n\}$ for distinct odd primes $q < p$, together with the symmetric sum/product/difference relations.

4. **Backward Factorization Algorithm and $2$-Torsion Classification (`FactorizationAlgorithm.lean`)**:
   - `jacobiQuarticPoly_rational_root_dvd` and `jacobi_Z_isInt_of_X_isInt`: Rational Root Theorem and integer-coordinate lifting on $J_Q(X, Z)$.
   - `ntsukunu_repaired`, `ntsukunu_repaired_iff`, and `semiprime_diagram_roundTrip`: full round-trip between $\{P_2, P_3\} \subset \mathcal{B}_{pq}^+(\mathbb{Z})$ and $E_{k \neq 2, 3}(\mathbb{Q})$ recovering $q$ and $p$, instantiated concretely in `factorization_example_15`, `factorization_example_21`, and `factorization_example_35`.
   - `weierstrassNodePoint_not_nonsingular` and `weierstrassTwoTorsionPoint_two_nsmul`: distinction between the singular node $(-2e, 0)$ (mapped by $\mathcal{K}$ to $(\frac{1}{3}(-2a_2 + \frac{a_1^2}{4}), \frac{1}{2}(a_1 a_2 - a_3))$) and the genuine nonsingular rational $2$-torsion point $(2e - 64n^2, 32n(e - 16n^2))$ on $E_w$ (mapped to $(\frac{8e - 128n^2}{3}, 0)$ on $E_{k \neq 2, 3}$).
