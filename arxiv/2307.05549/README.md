# Characterization of Solutions of Refined Fermat-Type Functional Equations in $\mathbb{C}^n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors:** Molla Basir Ahamed, Sanju Mandal
* **Source:** [`arXiv:2307.05549v1`](https://arxiv.org/abs/2307.05549) (`math.CV`, 9 July 2023)
* **Formalization scope:** Complete formalization of Sections 3–4 (Theorems 3.1–3.4, Corollaries 3.1–3.3, Remarks 3.1(iii) and 3.5, and Examples 3.1–3.8) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with sharp boundary refinements and explicit counterexamples documented in `## Formalization Notes`.

## Formalization Notes

The following mathematical discrepancies and implicit conventions were identified while formalizing compiled statements from `main.tex` (`arXiv:2307.05549v1`, 9 July 2023). Each discrepancy is accompanied by a verified counterexample on genuine $\mathbb{C}^n$ carriers in [`Errata.lean`](Papers/arxiv_2307_05549/Errata.lean) and the corresponding amended statement in the main modules.

---

### 1. Non-constant $P(z)$, $a_1 \neq 0$, and Case (ii) Structure in Theorem 3.1 and Remark 3.1(iv)

* **Source location:** `main.tex`, Theorem 3.1 (lines 363–377) and Remark 3.1(iv) (line 388), `arXiv:2307.05549v1`.
* **Discrepancy:** Theorem 3.1 places the conclusion that $P(z)$ reduces to a nonzero constant before the Case (i)/(ii) disjunction, and Remark 3.1(iv) states that if $P(z)$ is non-constant then (2.2) admits no solutions. In Section 4.1 (Case 2, lines 800–811), however, when $h_2(z) - h_1(z)$ is constant, the polynomials $Q_1, Q_2$ merge into a single nonzero polynomial $\beta(z)$ satisfying
  $$a\beta(z)^2 + bP(z)^2\bigl(a_1\beta(z+c)e^{L_{21}(c)} + a_0\beta(z)\bigr)^2 = e^B Q(z),$$
  which imposes no constancy restriction on $P(z)$ and retains the factor $e^{L_{21}(c)}$ omitted on line 375. In Case (i), $P(z)$ equals both $s_a / (i s_b (a_0 + a_1 e^{L_1(c)}))$ and $-s_a / (i s_b (a_0 + a_1 e^{L_2(c)}))$ ($s_a^2 = a$, $s_b^2 = b$) rather than $\sqrt{a} / (i\sqrt{b}(a_0 \pm a_1 e^{(L_1(c)+L_2(c))/2}))$. In addition, the proof in Section 4.1 implicitly uses $a_1 \neq 0$ (so that the shift term $f(z + c)$ is present when applying Borel's lemma; if $a_1 = 0$, e.g. $a_1 = a_0 = 0$, equation (2.2) admits nonlinear exponents such as $g(z) = 2z^2$), and in Case (ii) the shift-difference decomposition $h_1(z + c) - h_1(z) = \text{const}$ yields $h_1(z) = L_{21}(z) + H_0(z) + k_3$ with a $c$-shift-invariant polynomial remainder $H_0(z)$ (and hence $g(z) = 2(L_{21}(z) + H_0(z)) + B$), while $\beta(z)$ is explicitly a polynomial in $\mathbb{C}[z_1, \dots, z_n]$.
* **Counterexamples ([`errata_theorem31_nonconst_P`](Papers/arxiv_2307_05549/Errata.lean), [`errata_theorem31_a1_zero`](Papers/arxiv_2307_05549/Errata.lean)):** Take $n = 1$, $c = 1$, $a = 1$, $b = 1$, $a_1 = 1$, $a_0 = 0$, $P(z) = z$, $Q(z) = 1 + e^2 z^2$, $g(z) = 2z$, and $f(z) = e^z$. Every standing and local hypothesis holds ($c \neq 0$, $ab \neq 0$, $a_1 \neq 0$, $P, Q, g \not\equiv 0$, and $f$ is transcendental entire of order $1$),
  $$1 \cdot (e^z)^2 + 1 \cdot z^2 \cdot (1 \cdot e^{z+1} + 0)^2 = (1 + e^2 z^2) e^{2z} = Q(z) e^{g(z)},$$
  and $P(z) = z$ is non-constant. For $a_1 = 0$, taking $n = 1$, $c = 1$, $a = b = P = Q = 1$, $a_1 = a_0 = 0$, $g(z) = 2z^2$, and $f(z) = e^{z^2}$ satisfies (2.2) with quadratic $g$.
* **Amended statement:** [`theorem31`](Papers/arxiv_2307_05549/Theorem31.lean) (and [`corollary31`](Papers/arxiv_2307_05549/Theorem31.lean)) adds the explicit non-degeneracy hypothesis $a_1 \neq 0$, places the corrected Case (i) reduction $P = C(p_0)$ inside Case (i) (`h₂ - h₁` non-constant), and in Case (ii) preserves the exact polynomial identity for $\beta(z)$ (including $e^{L_{21}(c)}$) with arbitrary nonzero $P(z)$ and the $c$-shift-invariant exponent remainder $H_0(z)$.

---

### 2. Non-constant $P(z)$ and $Q(z)$ in Theorem 3.2

* **Source location:** `main.tex`, Theorem 3.2 (lines 433–449), `arXiv:2307.05549v1`.
* **Discrepancy:** Theorem 3.2 states before the Case (i)/(ii) disjunction that both $P(z)$ and $Q(z)$ reduce to nonzero constants, and writes $(\xi_i + d_i)\gamma(z-c)$ in form (ii) (line 446). In Case (ii) (`h₂ - h₁` constant), the differential-difference equation for $\gamma(z)$
  $$a\gamma(z)^2 + bP(z)^2 e^{-2L_1(c)}\left(\frac{\partial \gamma(z-c)}{\partial z_i} + \left(\xi_i + \frac{\partial H(z-c)}{\partial z_i}\right)\gamma(z-c)\right)^2 = e^{r_5} Q(z)$$
  allows arbitrary nonzero polynomials $P(z)$ and $Q(z)$, and differentiating $H(s)$ with respect to $z_i$ produces $\partial_{z_i} H(z-c)$ rather than the constant $d_i$. In Case (i) (`h₂ - h₁` non-constant), when $n \ge 2$, the sub-branch $\partial_{z_i} h_1 = \partial_{z_i} h_2 = 0$ (with $\partial_{z_i} Q_1, \partial_{z_i} Q_2 \neq 0$) also permits non-constant $P(z)$ and $Q(z)$; and even when $\partial_{z_i} h_k \neq 0$ ($n = 1$) with $a_0 c_0 = 1$, linear polynomials $Q_1(z) = z + 2$ satisfy $a_0(Q_1(z+c) - Q_1(z)) = Q_1'(z)$, allowing non-constant $Q(z)$.
* **Counterexample ([`errata_theorem32_nonconst_PQ`](Papers/arxiv_2307_05549/Errata.lean)):** Take $n = 1$, $i = 0$, $c = 1$, $a = 1$, $b = 1$, $P(z) = z$, $Q(z) = 1 + e^{-2} z^2$, $g(z) = 2z$, and $f(z) = e^{z-1}$. Then $f$ is transcendental entire of order $1$,
  $$1 \cdot (e^z)^2 + 1 \cdot z^2 \cdot (e^{z-1})^2 = (1 + e^{-2} z^2) e^{2z} = Q(z) e^{g(z)},$$
  and both $P(z) = z$ and $Q(z) = 1 + e^{-2} z^2$ are non-constant.
* **Amended statement:** [`theorem32`](Papers/arxiv_2307_05549/Theorem32.lean) separates the main Case (i) branch ($\partial_{z_i} h_k \neq 0$, where $P = C(p_0)$) from the $n \ge 2$ Case (i) sub-branch ($\partial_{z_i} h_k = 0$) and uses $\xi_i + \partial_{z_i} H(z - c)$ in Case (ii).

---

### 3. Degenerate Branch $\partial_{z_i} f \equiv 0$ in Theorem 3.2 for $n \ge 2$

* **Source location:** `main.tex`, Theorem 3.2 (lines 433–449) and Section 4.2 (Case II, lines 892–905), `arXiv:2307.05549v1`.
* **Discrepancy:** In Section 4.2 (Case II), when $h_2 - h_1 = c_0$ is constant, the proof applies Borel's lemma to deduce that $h_1(z+c) - h_1(z)$ is constant, which requires $\partial_{z_i} \gamma(z) + \gamma(z)\partial_{z_i} h_1(z) \not\equiv 0$ (equivalently $\partial_{z_i} f \not\equiv 0$). For $n = 1$, $\partial_{z_0} f \equiv 0$ forces $f$ to be constant, which is excluded by transcendence. For $n \ge 2$, however, $\partial_{z_i} f \equiv 0$ can occur for transcendental entire $f$ independent of $z_i$, collapsing (2.3) to $a f(z+c)^2 = Q(z) e^{g(z)}$ without $g(z+c) - g(z)$ being constant.
* **Counterexample ([`errata_theorem32_degenerate_pderiv`](Papers/arxiv_2307_05549/Errata.lean)):** Take $n = 2$, $i = 0$, $c = (0, 1)$, $a = 1$, $b = 1$, $P(z) = 1$, $Q(z) = 1$, $g(z_0, z_1) = 2z_1^2 + 4z_1 + 2$, and $f(z_0, z_1) = e^{z_1^2}$. Then $f$ is transcendental entire of order $2$, $\partial_{z_0} f \equiv 0$, $1 \cdot f(z + c)^2 + 1 \cdot 1^2 \cdot (\partial_{z_0} f(z))^2 = e^{2z_1^2 + 4z_1 + 2} = Q(z) e^{g(z)}$, and $g(z+c) - g(z) = 4z_1 + 6$ is non-constant, so $g$ is not of the form $2(L_1(z) + H(z)) + r_5$ with $H$ $c$-periodic.
* **Amended statement:** [`theorem32_classification`](Papers/arxiv_2307_05549/Theorem32.lean) gives the complete three-way classification (including the degenerate $\partial_{z_i} f \equiv 0$ branch), [`theorem32`](Papers/arxiv_2307_05549/Theorem32.lean) includes the non-degeneracy hypothesis $\exists z,\, \partial_{z_i} f(z) \neq 0$, and [`theorem32_one_var`](Papers/arxiv_2307_05549/Theorem32.lean) proves it unconditionally for $n = 1$.

---

### 4. Necessity/Sufficiency, $\pi$ Regularity, and Case 3 Formula in Remark 3.5

* **Source location:** `main.tex`, Remark 3.5 (lines 548–579), `arXiv:2307.05549v1`.
* **Discrepancy:**
  1. In Cases 1–2 ($g$ constant or $c$-periodic), Remark 3.5 states that the periodic factor $\pi(z)$ is transcendental entire; however, $\pi$ need only be an *entire* $c$-periodic function (for instance, in Case 1 with $g = 0$, $f(z) = (-2)^z + 1/3$ is transcendental entire with $\pi \equiv 1$, and in Case 2 on $\mathbb{C}^2$ with $g(z_0,z_1) = z_1$, $f(z_0,z_1) = \frac{1}{3}e^{z_1/2}$ is transcendental entire with $\pi \equiv 0$).
  2. In Case 3 ($g$ non-constant and non-periodic), substituting $f(z) = \mu^{z/c}\pi(z) + \sigma_2 e^{g(z)/2}/D$ with $g(z) = L(z) + H_1(z) + B$ ($H_1$ $c$-shift-invariant) into (3.1) yields $D = \sqrt{a} \pm (\gamma_2 + \gamma_1 e^{L(c)/2})\sqrt{b}$ in the non-resonant regime (and a linear-exponential particular term $L_1(z)e^{g(z)/2}$ when $D = 0$), rather than the constant denominator $\sqrt{a} \pm (\gamma_1 + \gamma_2)\sqrt{b}$ (line 573) and the displayed relation $\pm e^{L(c)/2} = \pm(\sqrt{a} \pm \sqrt{b(\gamma_1 + \gamma_2)}) \mp 1$ (line 577).
* **Counterexample ([`errata_remark35_case3`](Papers/arxiv_2307_05549/Errata.lean)):** Take $n = 1$, $c = 1$, $a = 9$, $b = 1$, $\gamma_1 = \gamma_2 = 1$, $\omega = 3$, $g(z) = 4z$, and $f(z) = \frac{1}{e^2+4} e^{2z}$. Then $f$ is finite-order transcendental entire satisfying (3.1) and (2.4) with non-periodic $g$, yet none of the eight sign combinations on line 577 hold and $f$ cannot have the Case 3 formula on line 573 for any $c$-periodic $\pi$.
* **Formalization:** [`remark34_periodic_solution`](Papers/arxiv_2307_05549/Theorem33.lean) and [`remark35_periodic_solution_iff`](Papers/arxiv_2307_05549/Theorem33.lean) establish both necessity and sufficiency for Cases 1–2 ($g$ $c$-shift-invariant), while [`remark35_case3_nonresonant_iff`](Papers/arxiv_2307_05549/Theorem33.lean) and [`remark35_case3_resonant_iff`](Papers/arxiv_2307_05549/Theorem33.lean) establish the exact repaired necessary-and-sufficient characterizations for Case 3 when $g(z+c) - g(z)$ is constant.

---

### 5. Univariate $H(s)$ vs. General $c$-Shift-Invariant Polynomials in $\mathbb{C}^n$ ($n \ge 3$)

* **Source location:** `main.tex`, Theorems 3.1–3.4 (lines 367–371, 444, 463, 477, 630, 644) and Remark 3.2 (line 392), `arXiv:2307.05549v1`.
* **Discrepancy:** For $n = 2$ and $c = (c_1, c_2) \neq 0$, every $c$-shift-invariant polynomial is indeed a univariate polynomial $H(s)$ in $s = c_2 z_1 - c_1 z_2$. For $n \ge 3$, however, the $c$-shift-invariant subalgebra is a polynomial ring in $n - 1 \ge 2$ independent variables on the hyperplane $\ker(c^\perp)$ and is not generated by any single linear form $s = \sum_{i=1}^n d_i z_i$.
* **Counterexamples ([`errata_remark32_non_univariate`](Papers/arxiv_2307_05549/Errata.lean), [`errata_theorem31_non_univariate_shift_invariant`](Papers/arxiv_2307_05549/Errata.lean), [`errata_theorem33_non_univariate_shift_invariant`](Papers/arxiv_2307_05549/Errata.lean), [`errata_theorem34_non_univariate_shift_invariant`](Papers/arxiv_2307_05549/Errata.lean)):** In $\mathbb{C}^3$ with $c = (1, 0, 0)$, the polynomial $p(z) = z_0 + z_1^2 + z_2^2$ satisfies $p(z+c)-p(z)=1$ without admitting a univariate representation $L(z) + H(s) + B$; likewise $g(z) = 2z_1^2 + 2z_2^2$ with $f(z) = \cos(\frac{\pi}{2}z_0)e^{z_1^2+z_2^2}$ solves (2.2) (Theorem 3.1) and $g(z) = 2\pi i z_0 + 2z_1^2 + 2z_2^2$ with $f(z) = e^{\pi i z_0 + z_1^2 + z_2^2}$ solves (3.2) and (2.4) for both $\omega = 0$ and $\omega = 1/2 \neq 0, \omega^2 \neq ab$ (Theorems 3.3–3.4), with $g$ failing to decompose as $L(z) + H(s) + B$.
* **Amended statement:** [`theorem31`](Papers/arxiv_2307_05549/Theorem31.lean), [`theorem32`](Papers/arxiv_2307_05549/Theorem32.lean), [`theorem33`](Papers/arxiv_2307_05549/Theorem33.lean), and [`theorem34`](Papers/arxiv_2307_05549/Theorem33.lean) use `IsShiftInvariant c` for arbitrary $n$, and [`corollary31`](Papers/arxiv_2307_05549/Theorem31.lean), [`corollary32`](Papers/arxiv_2307_05549/Theorem33.lean), and [`corollary33`](Papers/arxiv_2307_05549/Theorem33.lean) recover the univariate $H(c_2 z_1 - c_1 z_2)$ form in dimension $n = 2$. Also note that `corollary32` drops the redundant hypothesis $\omega \neq 0$ (matching `main.tex`, Corollary 3.2, line 519, which only assumes $\omega^2 \neq ab$).

---

### 6. Numerical Constants in Examples 3.1–3.2

* **Source location:** `main.tex`, Examples 3.1–3.2 (lines 394–415), `arXiv:2307.05549v1`.
* **Discrepancy:** In Examples 3.1 and 3.2, the printed numerical vectors $L_1(c)$ and $L_2(c)$ do not satisfy the Theorem 3.1(i) compatibility conditions $s_a = i s_b p_0 (a_0 + a_1 e^{L_1(c)})$ and $-s_a = i s_b p_0 (a_0 + a_1 e^{L_2(c)})$ simultaneously with the printed constant coefficient $b P(z)^2$, and the sum $k_1 + k_2$ in the printed solution differs from the constant term printed in $g(z)$ ($\frac{\sqrt{3}\pi i}{7} + \frac{\sqrt{7}\pi}{11} \neq \frac{\pi i}{3}$ in Example 3.1; $\frac{\sqrt{5}\pi i}{2} + \frac{\sqrt{7}\pi i}{5} \neq \frac{\sqrt{17}\pi i}{15}$ in Example 3.2).
* **Formalization:** [`example31_shift_invariants`](Papers/arxiv_2307_05549/Examples.lean) and [`example32_shift_invariants`](Papers/arxiv_2307_05549/Examples.lean) verify the exact `c`-shift-invariant polynomials $s, Q_1, Q_2$, while [`example31_solution`](Papers/arxiv_2307_05549/Examples.lean) and [`example32_solution`](Papers/arxiv_2307_05549/Examples.lean) verify the resulting entire solutions parameterized over compatible Theorem 3.1(i) constants (`hrel1`, `hrel2`, $K = k_1 + k_2$).

## Source & Attribution

- **Title**: *Characterization of solutions of refined Fermat-type functional equations in $ \mathbb{C}^n $*
- **Author(s)**: Molla Basir Ahamed, Sanju Mandal
- **Copyright**: Copyright © 2023 Molla Basir Ahamed, Sanju Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05549 (`arXiv:2307.05549`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This formalization establishes the exact forms of finite-order transcendental entire solutions $f : \mathbb{C}^n \to \mathbb{C}$ (`(Fin n → ℂ) → ℂ`) of three families of Fermat-type functional and partial differential-difference equations with polynomial coefficients $P, Q, g \in \mathbb{C}[z_1, \dots, z_n]$ (`MvPolynomial (Fin n) ℂ`) and nonzero shift $c \in \mathbb{C}^n \setminus \{0\}$:

1. **Fermat-type difference equation with polynomial coefficients (equation (2.2)):**
   $$a f(z)^2 + b P(z)^2 \bigl(a_1 f(z + c) + a_0 f(z)\bigr)^2 = Q(z) e^{g(z)}.$$
2. **Fermat-type partial differential-difference equation (equation (2.3)):**
   $$a f(z + c)^2 + b P(z)^2 \left(\frac{\partial f(z)}{\partial z_i}\right)^2 = Q(z) e^{g(z)}.$$
3. **Quadratic trinomial and binomial difference equations (equations (2.4), (3.1), (3.2)):**
   $$a f(z)^2 + 2\omega f(z)\bigl(\gamma_1 f(z + c) + \gamma_2 f(z)\bigr) + b\bigl(\gamma_1 f(z + c) + \gamma_2 f(z)\bigr)^2 = e^{g(z)}.$$

## Module Inventory

| Module | Source Reference (`arXiv:2307.05549v1`) | Main Declarations |
|:--- |:--- |:--- |
| [`Equations.lean`](Papers/arxiv_2307_05549/Equations.lean) | Equations (2.2)–(2.4), (3.1), (3.2), Section 4 algebraic decompositions | `SatisfiesEq31`, `SatisfiesEq32`, `SatisfiesEq33`, `SatisfiesEq36`, `SatisfiesEq37`, `linForm`, `exists_linForm_add_isShiftInvariant_of_forall_eval_sub_eq_const`, `trinomial_factor_of_roots`, `binomial_factor_of_sq` |
| [`Lemmas.lean`](Papers/arxiv_2307_05549/Lemmas.lean) | Section 4, Lemmas 4.1–4.4 | `lemma41_finite_order_product_factor`, `lemma42_cexp_finite_order_poly`, `lemma43_borel_unit_sum`, `lemma44_borel_linear_indep`, `isFiniteMvOrder_partialDeriv`, `eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq` |
| [`Theorem31.lean`](Papers/arxiv_2307_05549/Theorem31.lean) | Theorem 3.1, Remark 3.1(iii), Corollary 3.1, Section 4.1 | `theorem31`, `remark31_no_solution_of_diff`, `corollary31` |
| [`Theorem32.lean`](Papers/arxiv_2307_05549/Theorem32.lean) | Theorem 3.2, Section 4.2 | `theorem32_classification`, `theorem32`, `theorem32_one_var` |
| [`Theorem33.lean`](Papers/arxiv_2307_05549/Theorem33.lean) | Theorem 3.3, Corollary 3.2, Remark 3.5, Theorem 3.4, Corollary 3.3, Section 4.3 | `theorem33`, `corollary32`, `remark34_periodic_solution`, `remark35_periodic_solution_iff`, `remark35_case3_nonresonant_iff`, `remark35_case3_resonant_iff`, `theorem34`, `corollary33` |
| [`Examples.lean`](Papers/arxiv_2307_05549/Examples.lean) | Section 3, Examples 3.1–3.8 | `example31_shift_invariants`, `example31_solution`, `example32_shift_invariants`, `example32_solution`, `example33_solution`, `example34_solution`, `example35_solution`–`example38_solution` |
| [`Errata.lean`](Papers/arxiv_2307_05549/Errata.lean) | Boundary counterexamples for Theorems 3.1–3.4, Remark 3.2, and Remark 3.5 | `errata_theorem31_nonconst_P`, `errata_theorem31_a1_zero`, `errata_theorem32_nonconst_PQ`, `errata_theorem32_degenerate_pderiv`, `errata_remark35_case3`, `errata_remark32_non_univariate`, `errata_theorem31_non_univariate_shift_invariant`, `errata_theorem33_non_univariate_shift_invariant`, `errata_theorem34_non_univariate_shift_invariant` |
