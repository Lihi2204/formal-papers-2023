# Characterization of Solutions of Refined Fermat-Type Functional Equations in $\mathbb{C}^n$

* **Authors:** Molla Basir Ahamed, Sanju Mandal
* **Source:** [`arXiv:2307.05549v1`](https://arxiv.org/abs/2307.05549) (`math.CV`, 9 July 2023)
* **Formalization scope:** Complete formalization of Sections 3–4 (Theorems 3.1–3.4, Corollaries 3.1–3.3, Remarks 3.1(iii) and 3.5, and Examples 3.1–3.8) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with sharp boundary refinements and explicit counterexamples documented in `## Formalization Notes`.

## Formalization Notes

The following mathematical discrepancies and implicit conventions were identified while formalizing compiled statements from `main.tex` (`arXiv:2307.05549v1`, 9 July 2023). Each discrepancy is accompanied by a verified counterexample on genuine $\mathbb{C}^n$ carriers in [`Errata.lean`](Papers/arxiv_2307_05549/Errata.lean) and the corresponding amended statement in the main modules.

---

### 1. Non-constant $P(z)$, $a_1 \neq 0$, and Case (ii) Structure in Theorem 3.1 and Remark 3.1(iv)

* **Source location:** `main.tex`, Theorem 3.1 (lines 363–377) and Remark 3.1(iv) (line 388), `arXiv:2307.05549v1`.
* **Discrepancy:** Theorem 3.1 places the conclusion that $P(z)$ reduces to a nonzero constant before the Case (i)/(ii) disjunction, and Remark 3.1(iv) states that if $P(z)$ is non-constant then (2.2) admits no solutions. In Section 4.1 (Case 2, lines 800–811), however, when $h_2(z) - h_1(z)$ is constant, the polynomials $Q_1, Q_2$ merge into a single nonzero polynomial $\beta(z)$ satisfying
  $$a\beta(z)^2 + bP(z)^2\bigl(a_1\beta(z+c) + a_0\beta(z)\bigr)^2 = e^B Q(z),$$
  which imposes no constancy restriction on $P(z)$. In addition, the proof in Section 4.1 implicitly uses $a_1 \neq 0$ (so that the shift term $f(z + c)$ is present when applying Borel's lemma), and in Case (ii) the shift-difference decomposition $h_1(z + c) - h_1(z) = \text{const}$ yields $h_1(z) = L_{21}(z) + H_0(z) + k_3$ with a $c$-shift-invariant polynomial remainder $H_0(z)$ (and hence $g(z) = 2(L_{21}(z) + H_0(z)) + B$), while $\beta(z)$ is explicitly a polynomial in $\mathbb{C}[z_1, \dots, z_n]$.
* **Counterexample ([`errata_theorem31_nonconst_P`](Papers/arxiv_2307_05549/Errata.lean)):** Take $n = 1$, $c = 1$, $a = 1$, $b = 1$, $a_1 = 1$, $a_0 = 0$, $P(z) = z$, $Q(z) = 1 + e^2 z^2$, $g(z) = 2z$, and $f(z) = e^z$. Every standing and local hypothesis holds ($c \neq 0$, $ab \neq 0$, $a_1 \neq 0$, $P, Q, g \not\equiv 0$, and $f$ is transcendental entire of order $1$),
  $$1 \cdot (e^z)^2 + 1 \cdot z^2 \cdot (1 \cdot e^{z+1} + 0)^2 = (1 + e^2 z^2) e^{2z} = Q(z) e^{g(z)},$$
  and $P(z) = z$ is non-constant.
* **Amended statement:** [`theorem31`](Papers/arxiv_2307_05549/Theorem31.lean) (and [`corollary31`](Papers/arxiv_2307_05549/Theorem31.lean)) adds the explicit non-degeneracy hypothesis $a_1 \neq 0$, places the reduction $P = C(p_0)$ inside Case (i) (`h₂ - h₁` non-constant), and in Case (ii) preserves the exact polynomial identity for the polynomial $\beta(z)$ with arbitrary nonzero $P(z)$ and the $c$-shift-invariant exponent remainder $H_0(z)$.

---

### 2. Non-constant $P(z)$ and $Q(z)$ in Theorem 3.2

* **Source location:** `main.tex`, Theorem 3.2 (lines 433–449), `arXiv:2307.05549v1`.
* **Discrepancy:** Theorem 3.2 states before the Case (i)/(ii) disjunction that both $P(z)$ and $Q(z)$ reduce to nonzero constants, and writes $(\xi_i + d_i)\gamma(z-c)$ in form (ii) (line 446). In Case (ii) (`h₂ - h₁` constant), the differential-difference equation for $\gamma(z)$
  $$a\gamma(z)^2 + bP(z)^2 e^{-2L_1(c)}\left(\frac{\partial \gamma(z-c)}{\partial z_i} + \left(\xi_i + \frac{\partial H(z-c)}{\partial z_i}\right)\gamma(z-c)\right)^2 = e^{r_5} Q(z)$$
  allows arbitrary nonzero polynomials $P(z)$ and $Q(z)$, and differentiating $H(s)$ with respect to $z_i$ produces $\partial_{z_i} H(z-c)$ rather than the constant $d_i$. In Case (i) (`h₂ - h₁` non-constant), when $n \ge 2$ and $c_i = 0$, the sub-branch $\partial_{z_i} h_1 = \partial_{z_i} h_2 = 0$ also permits non-constant $P(z)$ depending on coordinates other than $z_i$; and even when $\partial_{z_i} h_k \neq 0$ ($n = 1$) with $a_0 c_0 = 1$, linear polynomials $Q_1(z) = z + 2$ satisfy $a_0(Q_1(z+c) - Q_1(z)) = Q_1'(z)$, allowing non-constant $Q(z)$.
* **Counterexample ([`errata_theorem32_nonconst_PQ`](Papers/arxiv_2307_05549/Errata.lean)):** Take $n = 1$, $i = 0$, $c = 1$, $a = 1$, $b = 1$, $P(z) = z$, $Q(z) = 1 + e^{-2} z^2$, $g(z) = 2z$, and $f(z) = e^{z-1}$. Then $f$ is transcendental entire of order $1$,
  $$1 \cdot (e^z)^2 + 1 \cdot z^2 \cdot (e^{z-1})^2 = (1 + e^{-2} z^2) e^{2z} = Q(z) e^{g(z)},$$
  and both $P(z) = z$ and $Q(z) = 1 + e^{-2} z^2$ are non-constant.
* **Amended statement:** [`theorem32`](Papers/arxiv_2307_05549/Theorem32.lean) separates the main Case (i) branch ($\partial_{z_i} h_k \neq 0$, where $P = C(p_0)$) from the $n \ge 2, c_i = 0$ Case (i) sub-branch ($\partial_{z_i} h_k = 0$) and uses $\xi_i + \partial_{z_i} H(z - c)$ in Case (ii).

---

### 3. Degenerate Branch $\partial_{z_i} f \equiv 0$ in Theorem 3.2 for $n \ge 2$

* **Source location:** `main.tex`, Theorem 3.2 (lines 433–449) and Section 4.2 (Case II, lines 892–905), `arXiv:2307.05549v1`.
* **Discrepancy:** In Section 4.2 (Case II), when $h_2 - h_1 = c_0$ is constant, the proof applies Borel's lemma to deduce that $h_1(z+c) - h_1(z)$ is constant, which requires $\partial_{z_i} \gamma(z) + \gamma(z)\partial_{z_i} h_1(z) \not\equiv 0$ (equivalently $\partial_{z_i} f \not\equiv 0$). For $n = 1$, $\partial_{z_0} f \equiv 0$ forces $f$ to be constant, which is excluded by transcendence. For $n \ge 2$, however, $\partial_{z_i} f \equiv 0$ can occur for transcendental entire $f$ independent of $z_i$, collapsing (2.3) to $a f(z+c)^2 = Q(z) e^{g(z)}$ without $g(z+c) - g(z)$ being constant.
* **Counterexample ([`errata_theorem32_degenerate_pderiv`](Papers/arxiv_2307_05549/Errata.lean)):** Take $n = 2$, $i = 0$, $c = (0, 1)$, $a = 1$, $b = 1$, $P(z) = 1$, $Q(z) = 1$, $g(z_0, z_1) = 2z_1^2 + 4z_1 + 2$, and $f(z_0, z_1) = e^{z_1^2}$. Then $f$ is transcendental entire of order $2$, $\partial_{z_0} f \equiv 0$, $1 \cdot f(z + c)^2 + 1 \cdot 1^2 \cdot (\partial_{z_0} f(z))^2 = e^{2z_1^2 + 4z_1 + 2} = Q(z) e^{g(z)}$, and $g(z+c) - g(z) = 4z_1 + 6$ is non-constant, so $g$ is not of the form $2(L_1(z) + H(z)) + r_5$ with $H$ $c$-periodic.
* **Amended statement:** [`theorem32_classification`](Papers/arxiv_2307_05549/Theorem32.lean) gives the complete three-way classification (including the degenerate $\partial_{z_i} f \equiv 0$ branch), [`theorem32`](Papers/arxiv_2307_05549/Theorem32.lean) includes the non-degeneracy hypothesis $\exists z,\, \partial_{z_i} f(z) \neq 0$, and [`theorem32_one_var`](Papers/arxiv_2307_05549/Theorem32.lean) proves it unconditionally for $n = 1$.

---

### 4. Sign and Radical Formula in Remark 3.5 (Case 3)

* **Source location:** `main.tex`, Remark 3.5 (lines 571–578), `arXiv:2307.05549v1`.
* **Discrepancy:** For (3.1) with $\omega = \pm\sqrt{a}\sqrt{b}$ when $g(z) = L(z) + H_1(s) + B$ is non-periodic, substituting $f(z) = \mu^{z/c}\pi(z) \pm \frac{e^{g(z)/2}}{\sqrt{a} \pm (\gamma_1 + \gamma_2)\sqrt{b}}$ into (3.1) requires
  $$\sqrt{a} \pm \sqrt{b}\bigl(\gamma_1 e^{L(c)/2} + \gamma_2\bigr) = \sqrt{a} \pm (\gamma_1 + \gamma_2)\sqrt{b},$$
  i.e., $e^{L(c)/2} = 1$ (so $e^{g(z)/2}$ is $c$-periodic, reducing to Cases 1–2); the displayed relation $\pm e^{L(c)/2} = \pm(\sqrt{a} \pm \sqrt{b(\gamma_1 + \gamma_2)}) \mp 1$ on line 577 contains typographical sign/radical misprints.
* **Formalization:** [`remark34_periodic_solution`](Papers/arxiv_2307_05549/Theorem33.lean) formalizes the exact periodic-exponential solution construction for (3.1) when $g$ is $c$-shift-invariant (Cases 1–2 of Remark 3.5).

## Source & Attribution

- **Title**: *Characterization of solutions of refined Fermat-type functional equations in $ \mathbb{C}^n $*
- **Author(s)**: Molla Basir Ahamed, Sanju Mandal
- **Copyright**: Copyright © 2023 Molla Basir Ahamed, Sanju Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05549 (`arXiv:2307.05549`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Attribution and License

Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal, *"Characterization of solutions of refined Fermat-type functional equations in $\mathbb{C}^n$"*, `arXiv:2307.05549v1`, https://arxiv.org/abs/2307.05549. Original paper copyright (c) 2023 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.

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
| [`Theorem33.lean`](Papers/arxiv_2307_05549/Theorem33.lean) | Theorem 3.3, Corollary 3.2, Remark 3.5, Theorem 3.4, Corollary 3.3, Section 4.3 | `theorem33`, `corollary32`, `remark34_periodic_solution`, `theorem34`, `corollary33` |
| [`Examples.lean`](Papers/arxiv_2307_05549/Examples.lean) | Section 3, Examples 3.1–3.8 | `example31_shift_invariants`, `example31_solution`, `example32_shift_invariants`, `example32_solution`, `example33_solution`, `example34_solution`, `example35_solution`–`example38_solution` |
| [`Errata.lean`](Papers/arxiv_2307_05549/Errata.lean) | Boundary counterexamples for Theorems 3.1 and 3.2 | `errata_theorem31_nonconst_P`, `errata_theorem32_nonconst_PQ`, `errata_theorem32_degenerate_pderiv` |
