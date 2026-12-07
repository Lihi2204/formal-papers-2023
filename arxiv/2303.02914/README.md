# Oscillation Criteria for Higher-Order Coupled Systems (`arXiv:2303.02914v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of B. V. K. Bharadwaj and Pallav Kumar Baruah, *Oscillation Criteria for Higher Order Coupled Systems* (`arXiv:2303.02914v1`).

## Formalization Notes

The following discrepancies were identified between the compiled preprint (`main.tex`, `arXiv:2303.02914v1`) and the formalized statements:

1. **Missing Same-Parity Condition `Even (n₁ + n₂)` on Differential Orders in Theorems 3.1 and 3.2 (`main.tex:123-154`, `main.tex:420-427`)**:
   - **Note**: Theorems 3.1 and 3.2 state oscillation of all proper solutions of system (1.4) for arbitrary positive differential orders $n_1, n_2$. However, in the proof of Theorem 3.1 (`main.tex:185-190`), the argument claims that $\mathrm{sign}(x_2^{(n_2 - 1)}(t) - x_2^{(n_2 - 1)}(t_0)) = \mathrm{sign}\, x_2^{(n_2 - 1)}(t_0)$ for $t \geq t_0$. When $n_1 + n_2$ is odd (for example, $n_1 = 2$ and $n_2 = 3$) and $x_2(t) > 0$ with $x_2^{(n_2)}(t) < 0$, Kiguradze's sign-monotonicity lemma implies $x_2^{(n_2 - 1)}(t) > 0$ while $x_2^{(n_2 - 1)}(t)$ is strictly decreasing toward $0$, so $x_2^{(n_2 - 1)}(t) - x_2^{(n_2 - 1)}(t_0) < 0$ has the opposite sign to $x_2^{(n_2 - 1)}(t_0) > 0$, allowing decaying non-oscillatory solutions.
   - **Counterexample**: Take $(n_1, n_2) = (2, 3)$, $\lambda_1 = \lambda_2 = 2$ ($\lambda_1 \lambda_2 = 4 > 1$), $a_1(t) = 2(t + 1)^{-1}$, $a_2(t) = 6(t + 1)^{-2}$, $f_1(t, y) = a_1(t)|y|^2 \mathrm{sign}(y)$, and $f_2(t, y) = -a_2(t)|y|^2 \mathrm{sign}(y)$. Then the $C^\infty$ pair $x_1(t) = (t + 1)^{-1}$, $x_2(t) = (t + 1)^{-1}$ is a bounded ($0 < x_i(t) \leq 1$), proper solution on $[0, \infty)$ satisfying all standing hypotheses of Theorems 3.1 and 3.2 (including Carathéodory conditions, two-sided sign-power bounds (3.14) with $M = 1$, and divergence of both moment integrals (3.2) and (3.3)), yet $x_1(t) > 0$ and $x_2(t) > 0$ for all $t \geq 0$. This counterexample is formalized and verified in `Papers.arxiv_2303_02914.erratum_theorem1_odd_order_counterexample` (`Papers/arxiv_2303_02914/Counterexamples.lean`).
   - **Formalization**: Assuming the sharp same-parity condition `Even (n₁ + n₂)` (covering both even-even orders such as Example 3.3 where $n_1 = n_2 = 2$, and odd-odd orders such as $n_1 = n_2 = 1$) ensures $(-1)^{n_1} = (-1)^{n_2}$, so at least one component satisfies $(-1)^{n_i} \sigma_i = -1$ and is therefore non-decreasing, restoring the full validity of Theorems 3.1 and 3.2.

2. **Explicit Boundedness Assumption on Proper Solutions (`main.tex:123-154`, `main.tex:292`, `main.tex:338`)**:
   - **Note**: Definition 2.1 (`main.tex:88-90`) defines solutions on $[t_0, \infty)$ as continuous real-valued functions without requiring global boundedness on $[t_0, \infty)$, whereas the proof of Theorem 3.1 (`main.tex:292` and `main.tex:338`: *"in view of the underlying bounded assumption on $x_i$"*) invokes boundedness of $x_1$ and $x_2$ on $[t_0, \infty)$. Without boundedness, Theorems 3.1 and 3.2 fail even for even orders $(n_1, n_2) = (2, 2)$ and $\lambda_1 \lambda_2 = 2 > 1$: Kiguradze's trichotomy admits unbounded growing solutions (where $x_i^{(n_i - 1)}$ does not tend to $0$) even when the nested moment integral (3.5) diverges.
   - **Counterexample**: For $(n_1, n_2) = (2, 2)$ and $(\lambda_1, \lambda_2) = (4, 1/2)$ ($\lambda_1 \lambda_2 = 2 > 1$), an explicit Carathéodory system with $M = 1$, $\int_0^\infty t a_1(t)\,dt = \infty$, $\int_0^\infty t a_2(t)\,dt < \infty$, and $\int_0^\infty t a_1(t) (J_1\lbrack a_2\rbrack(t))^4\,dt = \infty$ admits an unbounded proper non-oscillating solution $x_1(t), x_2(t) \geq 1$ on $[0, \infty)$. This counterexample is formalized and verified in `Papers.arxiv_2303_02914.erratum_theorem1_unbounded_counterexample` (`Papers/arxiv_2303_02914/Counterexamples.lean`).
   - **Formalization**: Boundedness of the proper solution on $[t_0, \infty)$ (`∃ B : ℝ, ∀ t ≥ t₀, |x₁ t| ≤ B ∧ |x₂ t| ≤ B`) is stated explicitly in `theorem1_k1`, `theorem1`, `theorem2`, and `theorem2_symmetric`. (Note also that under boundedness, Theorem 3.1 holds for all $\lambda_1, \lambda_2 > 0$, even without $\lambda_1 \lambda_2 > 1$, so `theorem1_k1` and `theorem1` omit the redundant $\lambda_1 \lambda_2 > 1$ hypothesis.)

3. **Logical Connective in Theorem 3.2 (`main.tex:426`)**:
   - **Note**: The statement of Theorem 3.2 (`main.tex:426`) writes that for all proper solutions to oscillate *"it is necessary and sufficient that conditions (3.4) and (3.5) be satisfied"*. Literally, the conjunction `(3.4) ∧ (3.5)` is not necessary whenever condition `(3.3)` holds (since `(3.3)` is the negation of `(3.4)` and already implies oscillation of all bounded proper solutions by Theorem 3.1, as in Example 3.3 Case 1). As reflected in the necessity proof (`main.tex:432-442`, which assumes `(3.4)` and the negation of `(3.5)`), the true necessary and sufficient condition is `(3.3) ∨ ((3.4) ∧ (3.5))`, equivalently the implication `(3.4) → (3.5)`.
   - **Formalization**: `theorem2` and `theorem2_symmetric` (`Papers/arxiv_2303_02914/MainResults.lean`) state the right-hand side of the equivalence as `ConvergesMomentIntegral n_{3-k} a_{3-k} → DivergesNestedMomentIntegral n_k n_{3-k} a_k a_{3-k} lam_k`.

4. **Typographical Exponents and Integration Limits in Proof Text (`main.tex:434, 439, 492, 604, 607, 613`)**:
   - In the proof of Theorem 3.2 (`main.tex:434` and `main.tex:439`), the integrands display $t^{n_2}$ and $t^{n_1}$ in place of $t^{n_2 - 1}$ and $t^{n_1 - 1}$ from the theorem statement (3.4)–(3.5), and line `492` writes $(r - t)^{n_2 - 1}$ in place of $(r - s)^{n_2 - 1}$ (used in lines `480` and `512`). Similarly, in Example 3.3 (`main.tex:604, 607, 613`), the text evaluates $\int_0^\infty t^2 a_i(t)\,dt$ rather than $\int_0^\infty t^{n_i - 1} a_i(t)\,dt = \int_0^\infty t a_i(t)\,dt$, and writes $(t + 1)e^{-t}$ in place of $\int_t^\infty (\tau - t)e^{-\tau}\,d\tau = e^{-t}$; both integrals diverge identically with the exact exponents $t^{n_i - 1}$.
   - Note also on Case 3 of Theorem 3.1 (`main.tex:341-392`): the preprint's direct $n_2$-fold integration from $t$ to $M$ on line `344` contains a sign discrepancy on the polynomial remainder $-\widehat{k}(t)\,\mathrm{sign}\,x_2(t)$ when $\mathrm{sign}\,\widehat{k}(t) = \mathrm{sign}\,x_2(t)$ (the term $-|\widehat{k}(t)|$ is negative, not positive); in our formalization (`Papers/arxiv_2303_02914/Sufficiency.lean`), this is proved rigorously via Kiguradze's asymptotic derivative theorem (`ODE.kiguradze_bounded_sign`), which establishes $u_2^{(j)}(t) \to 0$ as $t \to \infty$ for all $1 \leq j \leq n_2 - 1$ and yields the exact tail inequality $J_{n_2 - 1}\lbrack|g_2|\rbrack(t) \leq u_2(t)$ with zero polynomial remainder.

## Source & Attribution

- **Title**: *Oscillation criteria for higher order coupled systems*
- **Author(s)**: Bharadwaj B V K, Pallav Kumar Baruah
- **Copyright**: Copyright © 2023 Bharadwaj B V K, Pallav Kumar Baruah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02914 (`arXiv:2303.02914v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, main theorems, proofs, and concrete examples of `main.tex` (`arXiv:2303.02914v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Coupled Higher-Order System (1.4) and Domain $D$ (1.5)**:
  $$x_1^{(n_1)} = f_1(t, x_2), \qquad x_2^{(n_2)} = f_2(t, x_1), \qquad D = [0, \infty) \times \mathbb{R},$$
  formalized in the Carathéodory sense (`ODE.HasCaratheodoryDerivOn` on `[t₀, ∞)`) with Carathéodory conditions on finite parallelepipeds $[a, b] \times [-R, R]$ (`IsCaratheodoryOn`), properness (`IsProperSolution`, Definition 2.2), and oscillatory, non-oscillatory, and weakly oscillatory classifications (`IsOscillatingOn`, `IsNonOscillatingOn`, `IsWeaklyOscillatingOn`, Definition 2.3).
- **Theorem 3.1 (Sufficiency for Oscillation)**: proved in `Papers/arxiv_2303_02914/Sufficiency.lean` (`theorem1_k1`, `theorem1`) for bounded proper solutions under the sharp same-parity condition `Even (n₁ + n₂)` and all $\lambda_1, \lambda_2 > 0$ (see `## Formalization Notes` and `Papers/arxiv_2303_02914/Counterexamples.lean` regarding the same-parity and boundedness hypotheses).
- **Theorem 3.2 (Necessary and Sufficient Criterion)**: necessity proved in `Papers/arxiv_2303_02914/Necessity.lean` (`theorem2_necessity`) via Schauder's fixed-point theorem (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`) and Avramescu's compactness criterion on half-line bounded continuous function spaces (`BoundedContinuousFunction.isCompact_closure_of_isBounded_isEquiconvergentAtTop`), and combined with Theorem 3.1 in `Papers/arxiv_2303_02914/MainResults.lean` (`theorem2`, `theorem2_symmetric`).
- **Example 3.3 (Second-Order Coupled Examples)**: both concrete systems
  $$x_1'' = a_1(t)|x_2|^2 \mathrm{sign}(x_2), \qquad x_2'' = -a_2(t)|x_1|^3 \mathrm{sign}(x_1)$$
  with $(a_1(t), a_2(t)) = (t^2, t^4)$ and $(a_1(t), a_2(t)) = (t^2 e^{2t}, e^{-t})$ are verified in `Papers/arxiv_2303_02914/Example.lean` and shown to have exclusively oscillatory bounded proper solutions in `Papers/arxiv_2303_02914/MainResults.lean` (`example3_3_case1_oscillating`, `example3_3_case2_oscillating`).

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2303_02914/Defs.lean` | Domain $D$, Carathéodory conditions, solutions, proper solutions, oscillation predicates, sign-power bounds, moment integral conditions, and component-swapping symmetry. |
| `Papers/arxiv_2303_02914/Sufficiency.lean` | Proof of Theorem 3.1 (`weaklyOscillating_isOscillating_k1`, `not_isNonOscillatingOn_of_bounded_k1`, `theorem1_k1`, `theorem1`) under `Even (n₁ + n₂)` and solution boundedness. |
| `Papers/arxiv_2303_02914/Necessity.lean` | Proof of Theorem 3.2 necessity (`exists_bounded_properSolution_not_isOscillatingOn_k1`, `theorem2_necessity_k1`, `theorem2_necessity`) via Schauder fixed point and Avramescu compactness. |
| `Papers/arxiv_2303_02914/Example.lean` | Verification of sign-power and moment integral conditions for both cases of Example 3.3. |
| `Papers/arxiv_2303_02914/MainResults.lean` | Full biconditional Theorem 3.2 (`theorem2`, `theorem2_symmetric`) and Example 3.3 oscillation theorems. |
| `Papers/arxiv_2303_02914/Counterexamples.lean` | Compiling counterexamples for odd $n_1 + n_2$ (`erratum_theorem1_odd_order_counterexample`) and unbounded proper solutions (`erratum_theorem1_unbounded_counterexample`). |
