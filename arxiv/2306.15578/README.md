# Fourier Analysis on $\mathbb{T}^m \times \mathbb{R}^n$ and Applications to Global Hypoellipticity

Lean 4 formalization of André Pedroso Kowacs, *Fourier Analysis on $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity* (`arXiv:2306.15578`), inside `namespace Papers.«arxiv-2306.15578»` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following six discrepancies appear in the compiled LaTeX source `main_atual.tex` (`arXiv:2306.15578v1`). Each item is accompanied by a constructive counterexample or repaired formal statement verified under standard Lean axioms.

1. **Integrability of mixed partial Fourier transforms for general $f \in L^1(\mathbb{T}^m \times \mathbb{R}^n)$ (Section 2, Definition 2.1, line 123)**:
   - *Statement in source*: Immediately after defining $\widehat{\widehat{f}}(k, \xi) = \mathcal{F}_{\mathbb{T}^m}(\mathcal{F}_{\mathbb{R}^n}(f))(k, \xi)$ for $f \in L^1(\mathbb{T}^m \times \mathbb{R}^n)$, the text asserts that $\widehat{\widehat{f}}(k, \cdot) \in L^1(\mathbb{R}^n)$ for every $k \in \mathbb{Z}^m$.
   - *Discrepancy*: An $L^1$ function need not have an $L^1$ Euclidean Fourier transform. For $m = 1, n = 1$ and $f(t, x) = \mathbf{1}_{(0, \infty)}(x) e^{-x} \in L^1(\mathbb{T}^1 \times \mathbb{R})$, one has $\widehat{\widehat{f}}(0, \xi) = (1 + i\xi)^{-1}$, which does not belong to $L^1(\mathbb{R})$.
   - *Formalization & counterexample*: `not_integrable_mixedPartialFourier_expIndicator` (`Papers/arxiv_2306_15578/PartialFourier.lean`) constructs this explicit $L^1$ counterexample; Fourier inversion (`invPartialFourierTorus_partialFourierTorus`, `invPartialFourierRn_partialFourierRn`, `invMixedPartialFourier_mixedPartialFourier` in `Papers/arxiv_2306_15578/SchwartzDecay.lean`) is proved on $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$.

2. **Missing normalization factor $(2\pi)^{-n}$ in displayed $\mathcal{F}_{\mathbb{R}^n}^{-1}(g)$ (Section 2, line 233)**:
   - *Statement in source*: The displayed definition of the inverse partial Euclidean Fourier transform reads $\mathcal{F}_{\mathbb{R}^n}^{-1}(g)(t, x) = \int_{\mathbb{R}^n} g(t, \xi) e^{i x \cdot \xi}\,d\xi$ (omitting $(2\pi)^{-n}$, whereas line 220 and Section 3.2 lines 641 and 651 include $(2\pi)^{-n}$).
   - *Discrepancy*: Without $(2\pi)^{-n}$, $\mathcal{F}_{\mathbb{R}^n}^{-1}(\mathcal{F}_{\mathbb{R}^n}(f)) = (2\pi)^n f \neq f$. On the Gaussian $f(t, x) = e^{-\|x\|^2}$ in $m = 1, n = 1$, $\int_{\mathbb{R}} \widehat{f}(0, \xi) e^{i \cdot 0 \cdot \xi}\,d\xi = 2\pi \neq 1 = f(0, 0)$.
   - *Formalization & counterexample*: `unnormalizedInvPartialFourierRn_gaussian_zero_ne` (`Papers/arxiv_2306_15578/SchwartzDecay.lean`) proves this inequality; `invPartialFourierRn` includes the $(2\pi)^{-n}$ prefactor so $\mathcal{F}_{\mathbb{R}^n}^{-1} \circ \mathcal{F}_{\mathbb{R}^n} = \mathrm{id}$.

3. **Fourier symbol convention and axis-alignment hypothesis in Theorem 3.1 and Eq. (3.2) (Section 3.1, lines 466–519)**:
   - *Statement in source*: For $L = p(\partial_x) + q(\partial_t)$ on $\mathbb{T}^1 \times \mathbb{R}$ where $p, q$ are non-constant polynomials and one has real coefficients, Theorem 3.1 states that $L$ is SGH iff Eq. (3.2), $Z = \{p(\xi) + q(k) = 0 \mid (k, \xi) \in \mathbb{Z} \times \mathbb{R}\} = \emptyset$, holds.
   - *Discrepancies*:
     - Under $\widehat{\partial_x u}(k, \xi) = i\xi \widehat{u}(k, \xi)$ and $\widehat{\partial_t u}(k, \xi) = ik \widehat{u}(k, \xi)$, the differential symbol of $p(\partial_x) + q(\partial_t)$ is $p(i\xi) + q(ik)$ rather than $p(\xi) + q(k)$. For $p(X) = X^2 + 1$ and $q(X) = X^2 + 1$, $\{p(\xi) + q(k) = 0\} = \emptyset$, whereas $p(i \cdot 1) + q(i \cdot 1) = 0$, so $L = (\partial_x^2 + 1) + (\partial_t^2 + 1)$ annihilates $v(t, x) = (2\pi)^{-1} e^{i(t + x)} \in \mathcal{S}' \setminus \mathcal{S}$ and is not SGH.
     - Even after replacing $p(\xi) + q(k)$ by $p(i\xi) + q(ik)$, if $p$ is an odd real-coefficient polynomial and $q$ is an even real-coefficient polynomial (for example $p(X) = X^3 - X$ and $q(X) = X^2 + 1$), $p(i\xi) \in i\mathbb{R}$ and $q(ik) \in \mathbb{R}$, so $\mathrm{Re}(p(i\xi)) \equiv 0$ and the proof's lower-bound step requires that $p(i\cdot)$ or $q(i\cdot)$ is axis-aligned (real-valued or purely imaginary-valued on $\mathbb{R}$, as holds for all first-order operators in Corollaries 3.1–3.2).
   - *Formalization & counterexamples*: `theorem3_1_literal_counterexample` (`Papers/arxiv_2306_15578/ConstantCoeffHypoellipticity.lean`) provides a counterexample to the literal $\{p(\xi) + q(k) = 0\} = \emptyset$ criterion, `exists_mixed_parity_real_poly_fourierSymbol_inf_zero` (`Papers/arxiv_2306_15578/PolynomialBounds.lean`) exhibits vanishing infimum for mixed-parity real polynomials, and `isSchwartzGloballyHypoelliptic_constCoeffPolyOp_iff` proves the sharp corrected equivalence.

4. **Divisibility condition for $L_1 = \partial_t + (a + bi)\partial_x + q$ in Example 3.1 (Section 3.1, Example 3.1, lines 618–628)**:
   - *Statement in source*: For $a, b, \mathrm{Re}(q), \mathrm{Im}(q) \in \mathbb{Z}$ with $b \neq 0$, Example 3.1 states that both $L_1 = \partial_t + (a + bi)\partial_x + q$ and $L_2 = (a + bi)\partial_t + \partial_x + q$ are SGH iff $b \nmid \mathrm{Re}(q)$.
   - *Discrepancy*: By Corollary 3.2, $L_1$ is SGH iff $a \frac{\mathrm{Re}(q)}{b} + \mathrm{Im}(q) \notin \mathbb{Z}$, which for integers $a, b, \mathrm{Re}(q), \mathrm{Im}(q)$ is equivalent to $b \nmid a\,\mathrm{Re}(q)$ (reducing to $b \nmid \mathrm{Re}(q)$ when $\gcd(a, b) = 1$, whereas $L_2$ always has criterion $b \nmid \mathrm{Re}(q)$). For $a = 2, b = 2, q = 1$, $2 \nmid 1$ holds, yet $(k, \xi) = (-1, 1/2) \in \mathbb{Z} \times \mathbb{R}$ solves $k + (2 + 2i)\xi - i = 0$, so $L_1 = \partial_t + (2 + 2i)\partial_x + 1$ is not SGH.
   - *Formalization & counterexample*: `example3_1_operator2_iff`, `example3_1_operator1_iff`, `example3_1_operator1_iff_of_isCoprime`, and `example3_1_operator1_counterexample` (`Papers/arxiv_2306_15578/ConstantCoeffHypoellipticity.lean`).

5. **Typographical slip in displayed intertwining identity of Corollary 3.3 (Section 3.2, Corollary 3.3, line 706)**:
   - *Statement in source*: Line 706 displays $L_0 \circ \Psi = L \circ \Psi$ (whereas line 712 of its proof writes the intended identity $L_0 \circ \Psi = \Psi \circ L$).
   - *Discrepancy*: Because $\Psi$ is invertible, $L_0 \circ \Psi = L \circ \Psi$ would imply $L_0 = L$. For $a(t) = \sin t + 1$ and $q(t) = 0$, $a_0 = 1$ and $q_0 = 0$, so $L_0 = \partial_t + \partial_x \neq \partial_t + (\sin t + 1)\partial_x = L$ and $L_0 \circ \Psi \neq L \circ \Psi$.
   - *Formalization & counterexample*: `corollary3_3_intertwine` proves $L_0 \circ \Psi = \Psi \circ L$, and `corollary3_3_typo_counterexample` (`Papers/arxiv_2306_15578/VariableCoeffHypoellipticity.lean`) proves $L_0 \circ \Psi \neq L \circ \Psi$.

6. **Added $L^1$ integrability hypothesis in Corollary 2.1 (Section 2, Corollary 2.1, line 229)**:
   - *Statement in source*: Corollary 2.1 states that for $f \in C^\infty(\mathbb{T}^m \times \mathbb{R}^n)$, $f \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n) \iff \mathcal{F}_{\mathbb{R}^n}(f) \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$.
   - *Discrepancy*: Without $f \in L^1(\mathbb{T}^m \times \mathbb{R}^n)$, $\mathcal{F}_{\mathbb{R}^n}(f)$ is not defined in the $L^1$ sense of Definition 2.1; in Lean, Bochner integration assigns $0$ to non-integrable functions, so for $f \equiv 1 \in C^\infty(\mathbb{T}^m \times \mathbb{R}^n) \setminus \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ one would have $\mathcal{F}_{\mathbb{R}^n}(f) \equiv 0 \in \mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$.
   - *Formalization*: `memTorusEuclidSchwartz_iff_partialFourierRn_mem` (`Papers/arxiv_2306_15578/SchwartzDecay.lean`) adds the hypothesis `hf_int : Integrable f`.

## Source & Attribution

- **Title**: *Fourier Analysis on $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity*
- **Author(s)**: André Pedroso Kowacs
- **Copyright**: Copyright © 2023 André Pedroso Kowacs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15578 (`arXiv:2306.15578`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all compiled definitions, propositions, theorems, corollaries, and examples in `main_atual.tex` (`arXiv:2306.15578`) under standard Lean axioms:

1. **Partial and Mixed Fourier Analysis on $\mathbb{T}^m \times \mathbb{R}^n$ (Section 2)**:
   - Partial torus Fourier coefficients $\mathcal{F}_{\mathbb{T}^m}(f)(k, x)$, partial Euclidean Fourier transforms $\mathcal{F}_{\mathbb{R}^n}(f)(t, \xi)$, and mixed partial Fourier transforms $\widehat{\widehat{f}}(k, \xi)$ on $L^1(\mathbb{T}^m \times \mathbb{R}^n)$ (Definition 2.1, Proposition 2.1, Fourier inversion on $\mathbb{T}^m \times \mathbb{R}^n$).
   - The Schwartz space $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ and its rapid-decay characterizations via partial torus Fourier coefficients $\mathcal{F}_{\mathbb{T}^m}(f)(k, x)$, partial Euclidean Fourier transforms $\mathcal{F}_{\mathbb{R}^n}(f)(t, \xi)$, and mixed partial Fourier transforms $\widehat{\widehat{f}}(k, \xi)$ (Definition 2.2, Propositions 2.2 and 2.3, Corollary 2.1).
   - Tempered distributions $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$, distributional partial and mixed Fourier transforms, torus mode polynomial growth bounds, distributional torus Fourier series synthesis and inversion, polynomial-growth Euclidean and mixed distributional Fourier inversion, and distributional derivative/monomial identities (Definition 2.3, Propositions 2.4–2.6, Corollary 2.2).
2. **Schwartz Global Hypoellipticity — Constant-Coefficient Case (Section 3.1)**:
   - Definition of Schwartz global hypoellipticity (SGH) on $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$ and the non-SGH example $\partial_t + \partial_x$ (Definition 3.1).
   - Separable constant-coefficient operators $L = p(\partial_x) + q(\partial_t)$ on $\mathbb{T}^1 \times \mathbb{R}$, with the corrected Fourier symbol $p(i\xi) + q(ik)$ and axis-aligned uniform lower bound (Theorem 3.1).
   - First-order constant-coefficient operators $L = c_1 \partial_t + c_2 \partial_x + c_3$ and explicit arithmetic/Diophantine normal-form criteria for $\partial_t + (a + ib)\partial_x + q$ and $(a + ib)\partial_t + \partial_x + q$, plus integer-coefficient specialization (Corollaries 3.1 and 3.2, Example 3.1).
3. **Schwartz Global Hypoellipticity — Variable-Coefficient Real Case (Section 3.2)**:
   - Conjugation automorphisms $\Psi_a u = \mathcal{F}_{\mathbb{R}}^{-1}(e^{i\xi A(t)} \widehat{u}(t, \xi))$ and $\Psi_q u = e^{Q(t)} u$ on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ preserving $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$, intertwining $L = \partial_t + a(t)\partial_x + q(t)$ with $L_0 = \partial_t + a_0 \partial_x + q_0$ (Propositions 3.1–3.4, Corollary 3.3).
   - Application to $L_1 = \partial_t + a(\sin t + 1)\partial_x + q$ (Example 3.2).

Six statement discrepancies and adjustments in `arXiv:2306.15578` are documented in `## Formalization Notes` together with constructive counterexamples and adjusted formulations.

## Module Map

- `Papers/arxiv-2306.15578.lean`: Top-level umbrella module re-exporting all submodules below.
- `Papers/arxiv-2306.15578/PartialFourier.lean`: Torus and Euclidean partial/mixed Fourier transforms on $L^1(\mathbb{T}^m \times \mathbb{R}^n)$, Definition 2.1, Proposition 2.1, and $L^1$ counterexample.
- `Papers/arxiv-2306.15578/TorusEuclidSchwartz.lean`: Definition 2.2 of $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$, Fréchet seminorm topology, and torus Fourier coefficient characterization (Proposition 2.2).
- `Papers/arxiv-2306.15578/MixedSchwartzProps.lean`: Euclidean partial Fourier invariance and mixed partial Fourier characterization of $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$ (Proposition 2.3 and Corollary 2.1).
- `Papers/arxiv-2306.15578/PolynomialBounds.lean`: Uniform lower bounds and Leibniz derivative bounds for inverse polynomial and first-order Fourier symbols on $\mathbb{Z} \times \mathbb{R}$.
- `Papers/arxiv-2306.15578/SchwartzDecay.lean`: Graded seminorm equivalence, kernel estimates, and rapid-decay bounds for partial Fourier transforms on $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$.
- `Papers/arxiv-2306.15578/SchwartzOperators.lean`: Differential operators, polynomial-growth smooth multipliers, and integration-by-parts identities on $\mathcal{S}(\mathbb{T}^m \times \mathbb{R}^n)$.
- `Papers/arxiv-2306.15578/TorusPrimitives.lean`: Smooth zero-mean primitives $A(t)$ and $Q(t)$ on $\mathbb{T}^1$ and multiplication automorphisms $e^{i\xi A(t)}$ and $e^{Q(t)}$ on $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$.
- `Papers/arxiv-2306.15578/TemperedDistributions.lean`: Tempered distributions $\mathcal{S}'(\mathbb{T}^m \times \mathbb{R}^n)$, distributional partial/mixed Fourier transforms, mode decay, series synthesis/inversion, and polynomial-growth inversion (Definition 2.3, Propositions 2.4–2.6, Corollary 2.2).
- `Papers/arxiv-2306.15578/DistributionalFourierCalculus.lean`: Distributional multiplication and partial derivatives, Section 2 Fourier derivative/monomial identities, Section 3.2 automorphisms $\Psi_a$ and $\Psi_q$, symbol division regularity transfer, and Definition 3.1 (`IsSchwartzGloballyHypoelliptic`).
- `Papers/arxiv-2306.15578/ConstantCoeffHypoellipticity.lean`: Section 3.1 results — non-SGH example $\partial_t + \partial_x$, Theorem 3.1, Corollaries 3.1 and 3.2, and Example 3.1.
- `Papers/arxiv-2306.15578/VariableCoeffHypoellipticity.lean`: Section 3.2 results — Propositions 3.1–3.4, Corollary 3.3, and Example 3.2.
