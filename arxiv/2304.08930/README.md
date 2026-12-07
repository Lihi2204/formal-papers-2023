# A Method for Solving quadratic Equations in Real Quaternion Algebra (`arXiv:2304.08930v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and worked examples from Geanina Zaharia and Diana-Rodica Munteanu, *A Method for Solving quadratic Equations in Real Quaternion Algebra by using Scilab software*.

## Formalization Notes

All references below are to the compiled TeX source `main.tex` (`arXiv:2304.08930v3`, updated 2023-07-17). All counterexamples below are formalized on the genuine quaternion algebra carriers `ℍ[ℝ]` and `ℍ[ℝ, α, β]` (`α < 0`, `β < 0`) satisfying the standing hypotheses of the paper.

### 1. Proposition 4.1 Coordinate Signs, Denominator `m`, and `b ∉ ℝ` Domain (Section 4, lines 351–430)

1. **Omitted leading minus sign on `x₂, x₃, x₄` (lines 371–373, 419–423)**:
   The printed formulas for the imaginary coordinates `x₂, x₃, x₄` omit the leading minus sign present in `x₁` (and present in `- (b' + W)⁻¹ (c' - Y)`). Under `α = -1 < 0`, `β = -1 < 0`, `b = e₁ ∉ ℝ`, `c = 1 + e₂`, and the valid Huang–So pair `(W, Y) = (0, 2)` with intended denominator `m = W² - α b₂² - β b₃² + α β b₄² = 1` (Example 5.1 of the paper), the printed formula yields `x = e₁ - e₃`, for which `x² + b x + c = -2 + 2e₂ ≠ 0`.
   - **Witness**: `Papers.arxiv_2304_08930.erratum_prop_4_1_printed_signs` in [`QuadraticFormulas.lean`](Papers/arxiv_2304_08930/QuadraticFormulas.lean).

2. **Sign of `b₄ c₁` in `x₄` (lines 373, 423)**:
   Expanding `-((W - b') (c' - Y))/m` yields `- b₄ c₁` inside the parentheses before the outer minus sign (i.e., `+ (c₁ - b₁²/4 + W b₁/2 - Y) b₄` in the numerator), whereas lines 373 and 423 print `+ b₄ c₁`. Even after restoring the outer minus signs on `x₂, x₃, x₄`, taking `α = -1`, `β = -1`, `b = e₃ ∉ ℝ`, `c = 1`, `W = 0`, `Y = (3 + √5)/2`, and `m = 1` produces a non-root `x` satisfying `x² + b x + c ≠ 0`.
   - **Witness**: `Papers.arxiv_2304_08930.erratum_prop_4_1_x4_b4c1_sign` in [`QuadraticFormulas.lean`](Papers/arxiv_2304_08930/QuadraticFormulas.lean).

3. **Printed formula for `m` (lines 375–377) and omitted `b ∉ ℝ` hypothesis**:
   Lines 375–377 copy the Case 3 radical formula `m = √((b² - 4 c₀ + √((b² - 4 c₀)² + 16(c₁² + c₂² + c₃²)))/2)` from Theorem 3.3 rather than `m = W² - α b₂² - β b₃² + α β b₄²` used in the proof (line 415, which also writes `|b' + W|` for `|b' + W|²` and `\alpha\beta_4^2` for `\alpha\beta b_4^2`). For `b = 2 + e₁`, `c = e₂`, `α = β = -1`, the Case 3 formula evaluates to `< 3`, whereas `m = W² + 1 > 5` for every valid `(W, Y)`. Combining the literal printed coordinate formulas (lines 370–373) with the literal printed radical `m` (lines 375–377) at `b = e₁`, `c = e₂`, `α = β = -1`, `(W, Y) = (1, 1)` gives `m = √2` and a non-root `x` with `x² + b x + c ≠ 0`. Moreover, Proposition 4.1 relies on the Case 4 condition `b ∉ ℝ`: when `b = c = 0`, `(W, Y) = (0, 0)` gives `m = 0`. (Minor notation slips in Sections 4–5 also index `b, c` from `0..3` in lines 353–354 vs. `1..4` in lines 370–423, write `b_2^3` for `b_3^2` in lines 404 and 406, and write `A ≥ 4B` for `A² ≥ 4B` in Table 1, line 456.)
   - **Witnesses**: `Papers.arxiv_2304_08930.erratum_prop_4_1_printed_m_and_real_b` and `Papers.arxiv_2304_08930.erratum_prop_4_1_literal_formula` in [`QuadraticFormulas.lean`](Papers/arxiv_2304_08930/QuadraticFormulas.lean).
   - **Formalized statement**: `Papers.arxiv_2304_08930.prop4_1_repaired_eq_case4_coords` and `Papers.arxiv_2304_08930.proposition_4_1_repaired` in [`QuadraticFormulas.lean`](Papers/arxiv_2304_08930/QuadraticFormulas.lean) prove the exact coordinate equivalence for all `α < 0`, `β < 0`, and `b ∉ ℝ`.

*(Note: in the proof of Lemma 3.2 at line 254, the prose writes `W = 0` for both cases 1 and 2, whereas the statement of Lemma 3.2(ii) at line 223 correctly gives `W = ± √(2√B - A)`; `Papers.arxiv_2304_08930.lemma_3_2_characterization` proves the statement as given in lines 206–230.)*

### 2. Multiplication-Order Typography in Examples 5.1–5.3 (Section 5, lines 477, 489, 501)

In Examples 5.1–5.3 (following `[HS;02]`, Examples 2.12–2.14), the equations are displayed as `x² + x e₁ + c = 0` while immediately setting `b = e₁` and applying Theorem 3.3 for the left-coefficient equation `x² + b x + c = 0`. In the non-commutative algebra `ℍ[ℝ]`, the reported roots satisfy `x² + e₁ x + c = 0` (`ex5_1_sols`, `ex5_2_sols`, `ex5_3_sols`), whereas `x² + x e₁ + c ≠ 0` (`2e₂`, `e₂ ± e₃`).
- **Witnesses**: `Papers.arxiv_2304_08930.erratum_ex_5_1_right_mul_order`, `Papers.arxiv_2304_08930.erratum_ex_5_2_right_mul_order`, and `Papers.arxiv_2304_08930.erratum_ex_5_3_right_mul_order` in [`ExactExamples.lean`](Papers/arxiv_2304_08930/ExactExamples.lean).

### 3. Coefficient Basis Typo in Example 5.6 (Section 5, lines 828, 830)

Example 5.6 prints `c = -1 + 0.56 e₁ - 2.35 e₂ - 4.56 e₂` (repeating `e₂` instead of `e₃`), whereas its computed invariants `(A, B, C) = (-2.16905, 23.819054, 7.20855)` and `(22.556700, 911.964612, 302.988862)` correspond to `c = -1 + 0.56 e₁ - 2.35 e₂ - 4.56 e₃`. Evaluating literally with `-6.91 e₂` produces `B = 47.417053515625` and `C = 3.74295 ≠ 7.20855` at `α = β = -1`.
- **Witness**: `Papers.arxiv_2304_08930.erratum_ex_5_6_c_unit_typo` in [`NumericalExamples.lean`](Papers/arxiv_2304_08930/NumericalExamples.lean); intended invariants and roots verified in `ex5_6a_params`, `ex5_6a_roots`, `ex5_6b_params`, `ex5_6b_roots`.

### 4. Coefficient Mismatch in Example 5.7b (Section 5, lines 882–888)

Example 5.7b solves the preceding equation `x² + (e₁ + e₂ + e₃) x + (-3e₁ - 4e₂ + 7e₃) = 0` for `α = -6`, `β = -9`. For these inputs, the exact invariants are `A = 69`, `B = 2844`, `C = 648`, whereas the paper prints `A = 528`, `B = 2844`, `C = 2088` (which correspond to `b' = e₁ + 2e₂ + 3e₃` rather than `b = e₁ + e₂ + e₃`).
- **Witness**: `Papers.arxiv_2304_08930.erratum_ex_5_7b_printed_params` in [`NumericalExamples.lean`](Papers/arxiv_2304_08930/NumericalExamples.lean); true `(α = -6, β = -9)` invariants and roots for `b = e₁ + e₂ + e₃` certified in `ex5_7b_params` and `ex5_7b_roots`.

### 5. Sign of `C` in Example 5.9d (Section 5, lines 973–974)

For `x² + F₅ x + F₁₀ = 0` (`F₅ = 5 + 8e₁ + 13e₂ + 21e₃`, `F₁₀ = 55 + 89e₁ + 144e₂ + 233e₃`) with `α = -6.3`, `β = -5.25`, line 974 prints `C = -272916.525000`, whereas the exact invariant `quadParamC F₅ F₁₀` is `+272916.525`.
- **Witness**: `Papers.arxiv_2304_08930.erratum_ex_5_9d_C_sign` in [`SequenceExamples.lean`](Papers/arxiv_2304_08930/SequenceExamples.lean); full invariants, cubic bounds, and certified roots verified in `ex_5_9d_fib5_fib10_frac_params`.

### 6. Pell Sequence Indexing in Example 5.10 (Section 5, lines 983–1007)

Line 983 defines the Pell sequence via `p₀ = 0, p₁ = 1, p_k = 2 p_{k-1} + p_{k-2}`, which yields `(p₃, p₄, p₅, p₆) = (5, 12, 29, 70)`. However, the explicitly listed quaternions `P₃ = 3 + 7e₁ + 17e₂ + 41e₃`, `P₁₂`, and `P₁₉` evaluate the shifted companion (half Pell–Lucas) sequence `V_{n-1}(2, -1) / 2` (`1, 1, 3, 7, 17, 41, ...`).
- **Witness**: `Papers.arxiv_2304_08930.erratum_ex_5_10_pell_sequence_mismatch` in [`SequenceExamples.lean`](Papers/arxiv_2304_08930/SequenceExamples.lean); equations with the explicitly listed `P₃, P₁₂, P₁₉` certified in `ex_5_10a_pell3_neg1_neg1` through `ex_5_10d_pell12_pell19_neg7_neg6`.

### 7. Parameter Mismatch in Example 5.11c (Section 5, lines 1051–1057)

Lines 1051–1057 state parameters `α = -1, β = -1` for `x² + L₁₁ x + L₁₄ = 0`, yet report `(A, B, C) = (24326817.5, 221017587902.5625, -4638388100)` and `W = ±190.527592`, which correspond to `α = -3, β = -10` (from Example 5.11b) rather than the exact `α = -1, β = -1` values `(1067659.5, 9935669015.0625, -206870210)` and `W ≈ ±190.521771`.
- **Witness**: `Papers.arxiv_2304_08930.erratum_ex_5_11c_parameters` in [`SequenceExamples.lean`](Papers/arxiv_2304_08930/SequenceExamples.lean); exact `α = -1, β = -1` invariants and roots certified in `ex_5_11c_lucas11_lucas14_neg1_neg1`.

### 8. Printed `e₂`-Coordinates (`x₃`) in Examples 5.4–5.11 (Section 5, lines 694–1065)

Across Examples 5.4–5.11, the numerical `x₁, x₂` outputs print a discrepant `e₂`-coordinate (`x₃`), giving non-negligible residuals in `x² + b x + c = 0`:
- In exact rational **Example 5.8a** (lines 920–921), the printed `x₁ = -0.333333 e₁ - 0.666667 e₂ - 0.333333 e₃` and `x₂ = -0.333333 e₂` correspond to `-2/3` and `-1/3` in `e₂`, whereas the exact solutions are `-(1/3)e₁ - (4/3)e₂ - (1/3)e₃` and `-e₂` (`ex5_8a_sols`). The printed rational values yield exact residuals `⟨2/3, -2/3, 0, 2/3⟩ ≠ 0` and `⟨2/9, -2/3, 0, 2/3⟩ ≠ 0`.
- In **Examples 5.4a–5.8b** and **Examples 5.9a–5.11d**, all 21 printed `x₁` approximations yield `normForm α 0 β (x₁² + b x₁ + c) > 0.1`. (In addition, double-precision rounding causes minor trailing-digit discrepancies in the printed `B` values of Examples 5.10c, 5.10d, and 5.11d compared to the exact rational `B`.)
- **Witnesses**: `Papers.arxiv_2304_08930.erratum_ex_5_8a_printed_output` ([`ExactExamples.lean`](Papers/arxiv_2304_08930/ExactExamples.lean)), `Papers.arxiv_2304_08930.erratum_ex_5_4_to_5_8b_printed_residuals` ([`NumericalExamples.lean`](Papers/arxiv_2304_08930/NumericalExamples.lean)), and `Papers.arxiv_2304_08930.erratum_ex_5_9_to_5_11_printed_residuals` ([`SequenceExamples.lean`](Papers/arxiv_2304_08930/SequenceExamples.lean)). Certified enclosures around the exact roots are established for all cases in [`NumericalExamples.lean`](Papers/arxiv_2304_08930/NumericalExamples.lean) and [`SequenceExamples.lean`](Papers/arxiv_2304_08930/SequenceExamples.lean).

## Source & Attribution

- **Title**: *A Method for Solving quadratic Equations in Real Quaternion Algebra by using Scilab software*
- **Authors**: Geanina Zaharia, Diana-Rodica Munteanu
- **Copyright**: Copyright © 2023 Geanina Zaharia and Diana-Rodica Munteanu (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2304.08930](https://arxiv.org/abs/2304.08930) (`arXiv:2304.08930v3`, submitted 2023-04-18, updated 2023-07-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  - License URL: https://creativecommons.org/licenses/by/4.0/
  - Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2304_08930/*.lean` and `README.md`) is an AI-generated adaptation in which the mathematical statements, proofs, and worked examples of the source preprint were translated and formalized in Lean 4 (with repaired statements and Lean counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage & Repairs**: Formalizes all compiled mathematical definitions, lemmas, theorems, corollaries, propositions, the Table 1 solution algorithm (`solveMonicQuadRoots`, with both soundness and finite-case completeness), Newton–Raphson iteration, and all worked examples (Examples 5.1–5.11) from `main.tex` inside `namespace Papers.arxiv_2304_08930`. Discrepancies in the source formulas (Proposition 4.1 coordinate signs, denominator `m`, and omitted `b ∉ ℝ` condition) and in certain printed example inputs/outputs are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`. (The Table 1 algorithm is formalized mathematically as `solveMonicQuadRoots`; Scilab software implementation code is outside formalization scope.)
- **Reusable Library Foundations**: General theory of negative-parameter division quaternion algebras, the Huang–So auxiliary cubic and coupled system, and the four-case classification of monic quadratic equations in `ℍ[ℝ, α, β]` and `ℍ[ℝ]` are imported from `PaperLib.Algebra.Quaternion.HuangSoSystem` and `PaperLib.Algebra.Quaternion.QuadraticEquation`, with linear-recurrence foundations from `PaperLib.Algebra.LinearRecurrence.Lucas`.

## Module Mapping

All declarations live in `namespace Papers.arxiv_2304_08930`.

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`PRELIMINARIES`, lines 80–167) | [`Preliminaries.lean`](Papers/arxiv_2304_08930/Preliminaries.lean) | `mul_table`, `star_coords`, `normForm_coords_eq`, `IsDivisionQuat`, `IsSplitQuat`, `isDivisionQuat_of_neg`, `isSplitQuat_of_pos_left`, `isSplitQuat_of_pos_right`, `exists_noncomm_of_neZero_two`, `quatTrace`, `inv_formula_of_normForm_ne_zero`, `quatDot` |
| Section 3 (`KNOWN RESULTS`, lines 170–343), Section 4 (`Proposition 4.1`, lines 344–430) & Table 1 (lines 446–473) | [`QuadraticFormulas.lean`](Papers/arxiv_2304_08930/QuadraticFormulas.lean) | `newtonStep`, `newtonIter`, `polyNewtonStep`, `polyNewtonIter`, `newton_step_residual_eq`, `lemma_3_1`, `lemma_3_2_characterization`, `lemma_3_2_ncard_le_two`, `theorem_3_3`, `corollary_3_4`–`corollary_3_8`, `prop41RepairedX1`–`prop41RepairedX4`, `proposition_4_1_repaired`, `solveMonicQuadRoots`, `solveMonicQuadRoots_sound`, `solveMonicQuadRoots_complete`, `witness_quadratic_formulas_nonvacuous`, `erratum_prop_4_1_*` |
| Section 5, Examples 5.1–5.3 & 5.8a (lines 477–509, 891–921) | [`ExactExamples.lean`](Papers/arxiv_2304_08930/ExactExamples.lean) | `ex5_1_params`, `ex5_1_sols`, `ex5_2_params`, `ex5_2_sols`, `ex5_3_params`, `ex5_3_sols`, `ex5_8a_params`, `ex5_8a_sols`, `erratum_ex_5_1_right_mul_order`–`erratum_ex_5_3_right_mul_order`, `erratum_ex_5_8a_printed_output` |
| Section 5, Examples 5.4–5.8b (lines 649–929) | [`NumericalExamples.lean`](Papers/arxiv_2304_08930/NumericalExamples.lean) | `ex54aPoly`, `ex54aNewtonIter`, `ex54aNewtonIter_eq_polyNewtonIter`, `ex5_4a_newton_iterates`, `ex5_4a_newton_z4_approx`, `ex5_5a_system_iff`, `ex5_4a_params`–`ex5_8b_params`, `ex5_4a_roots`–`ex5_8b_roots`, `erratum_ex_5_6_c_unit_typo`, `erratum_ex_5_7b_printed_params`, `erratum_ex_5_4_to_5_8b_printed_residuals` |
| Section 5, Examples 5.9–5.11 (lines 932–1065) | [`SequenceExamples.lean`](Papers/arxiv_2304_08930/SequenceExamples.lean) | `pellSeq`, `lucasSeq`, `pellCompanionSeq`, `fibonacciQuat`, `pellQuat`, `lucasQuat`, `ex_5_9a_fib3_neg1_neg1`–`ex_5_11d_lucas11_lucas14_dec_params`, `erratum_ex_5_9d_C_sign`, `erratum_ex_5_10_pell_sequence_mismatch`, `erratum_ex_5_11c_parameters`, `erratum_ex_5_9_to_5_11_printed_residuals` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms
lake exe module-system \
  Papers.arxiv_2304_08930.Preliminaries \
  Papers.arxiv_2304_08930.QuadraticFormulas \
  Papers.arxiv_2304_08930.ExactExamples \
  Papers.arxiv_2304_08930.NumericalExamples \
  Papers.arxiv_2304_08930.SequenceExamples
```
