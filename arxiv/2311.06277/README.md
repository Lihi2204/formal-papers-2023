# Formalization of *On a special class of Schwartz functions* (`arXiv:2311.06277`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Milutin Obradović and Nikola Tuneski,
*On a special class of Schwartz functions*.

## Formalization Notes

The notes below record compiled-source discrepancies identified while formalizing
`main.tex` (`arXiv:2311.06277v1`, submission date `2023-10-26` per
`SOURCE_LICENSE.txt`). Counterexamples on functions satisfying all
standing and local hypotheses of the paper are proved in `Papers/arxiv_2311_06277/Errata.lean`.

### 1. Reversed class inclusion before Lemma 2 (`main.tex:214`, Section 1)

- **Printed statement (`main.tex:214`)**: The text reads *"when $\omega$ given by (1) is in $\mathcal{B}_0$, then $z \omega'(z)$ is in $\mathcal{B}'_0$."*
- **Note**: This swaps $\mathcal{B}_0$ and $\mathcal{B}'_0$ relative to `main.tex:190–193`, which actually shows the valid converse $\omega \in \mathcal{B}'_0 \implies z\omega'(z) \in \mathcal{B}_0$. For $\omega(z) = z^2 \in \mathcal{B}_0$, one has $(z\omega'(z))' = 4z$, whose modulus at $z = 1/2 \in \mathbb{D}$ is $2 > 1$.
- **Lean witness & valid form**:
  - Counterexample: `Papers.arxiv_2311_06277.not_isSchwarzDerivMap_id_mul_deriv_z_sq` and `Papers.arxiv_2311_06277.not_forall_isSchwarzMap_isSchwarzDerivMap_id_mul_deriv` (`Errata.lean`).
  - Valid statement (`main.tex:190–193`): `Papers.arxiv_2311_06277.IsSchwarzDerivMap.isSchwarzMap_mul_deriv` (`Basic.lean`).

### 2. Misprinted intermediate coefficient in the proof of Theorem 1 (`main.tex:252`, Section 2)

- **Printed display (`main.tex:252`)**: The upper bound writes
  $\frac{1}{3}\bigl(1 - |c_1|^2 - \frac{4|c_2|^2}{1 + |c_1|}\bigr) + |c_2||c_2|$
  instead of $+ |c_1||c_2|$; the next line (`main.tex:253`) immediately restores $+ |c_1||c_2|$.
- **Note**: For the extremal function
  $\omega_2(4/5; z) = \int_0^z \frac{4/5 + t}{1 + 4t/5}\,dt \in \mathcal{B}'_0$, we have $|c_1| = 4/5$, $c_2 = 9/50$, and $c_3 = -12/125$, giving $|c_3 - c_1 c_2| = |c_3| + |c_1||c_2| = 6/25 = 0.24$, whereas the misprinted expression evaluates to $321/2500 = 0.1284 < 0.24$.
- **Lean witness & valid form**:
  - Counterexample: `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv_four_fifths_theorem1_misprint` and `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem1_misprint` (`Errata.lean`).
  - Theorem 1 itself (`main.tex:234–246`) is unaffected and proved in `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_le` (`Estimates.lean`).

### 3. Printed numerical constants in Theorem 3 and its proof (`main.tex:321, 333`, Section 2)

- **Printed statement (`main.tex:321`, Eq. (7))**: Prints
  $|c_1 c_3 - c_2^2| \le \frac{1}{42}(1 - |c_1|^2)(3 + |c_1|^2)$,
  and the concluding equality of the proof (`main.tex:333`) prints
  $\frac{1}{12}(1 - |c_1|^2)(2 + |c_1|^2)$.
- **Note**: Simplifying the preceding display (`main.tex:332`) yields
  $$\frac{1}{3}|c_1|(1 - |c_1|^2) + \frac{3 - |c_1|}{3(1 + |c_1|)}\cdot \frac{1}{4}(1 - |c_1|^2)^2 = \frac{1}{12}(1 - |c_1|^2)(3 + |c_1|^2),$$
  which also matches Remark 2 (`main.tex:344`) and Theorem 4 at $\mu = 1$ (`main.tex:372`). Testing $\omega(z) = z^2 / 2 \in \mathcal{B}'_0$ (`c_1 = 0`, `c_2 = 1/2`, `c_3 = 0`) gives $|c_1 c_3 - c_2^2| = 1/4$, exceeding both $3/42 = 1/14$ and $2/12 = 1/6$.
- **Lean witness & amended theorem**:
  - Counterexamples: `Papers.arxiv_2311_06277.half_sq_refutes_theorem3_printed_eq7`, `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem3_printed_eq7`, `Papers.arxiv_2311_06277.half_sq_refutes_theorem3_printed_proof`, and `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem3_printed_proof` (`Errata.lean`).
  - Amended bound & sharpness: `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le` and `Papers.arxiv_2311_06277.norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv` (`Estimates.lean`).

### 4. Degree and coefficient in the Theorem 5 extremal expansion (`main.tex:390`, Section 2)

- **Printed display (`main.tex:390`)**: The power series of
  $\omega_3(|c_1|; z) = \int_0^z \frac{|c_1| + t^3}{1 + |c_1| t^3}\,dt$
  prints $-\frac{1}{6}|c_1|(1 - |c_1|^2) z^6$ as its third nonzero term.
- **Note**: Expanding the integrand $\frac{|c_1| + t^3}{1 + |c_1| t^3} = |c_1| + (1 - |c_1|^2) t^3 - |c_1|(1 - |c_1|^2) t^6 + \cdots$ and integrating termwise yields $c_6 = 0$ and the third nonzero term $-\frac{1}{7}|c_1|(1 - |c_1|^2) z^7$. At $|c_1| = 1/2$, $c_6 = 0 \neq -1/16$ and $c_7 = -3/56$.
- **Lean witness & exact coefficients**:
  - Counterexample: `Papers.arxiv_2311_06277.schwarzExtremalThreeDeriv_half_refutes_sixth_coeff` and `Papers.arxiv_2311_06277.not_forall_unit_interval_schwarzExtremalThreeDeriv_sixth_coeff` (`Errata.lean`).
  - Exact Taylor coefficients: `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalThreeDeriv_six` and `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalThreeDeriv_seven` (`Basic.lean`).
- **Note on duplicate equation label (`main.tex:367`)**: Theorem 4's display compiles as Eq. (9) while reusing the TeX label `e6` from Theorem 2 (`main.tex:281`, Eq. (6)); this is a source label clash only and does not affect the theorem statement.

## Source & Attribution

- **Title**: *On a special class of Schwartz functions*
- **Authors**: Milutin Obradović and Nikola Tuneski
- **Source**: [https://arxiv.org/abs/2311.06277v1](https://arxiv.org/abs/2311.06277v1) (`arXiv:2311.06277v1`, submitted `2023-10-26`)
- **Copyright**: Copyright © 2023 Milutin Obradović and Nikola Tuneski (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorems, and proofs into Lean 4 (with repaired statements for the printed discrepancies documented in `## Formalization Notes`).
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `main.tex` are formalized without `sorry` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No unproved external hypotheses or additional axioms are used: Carlson's fourth-order coefficient bounds (1940), the Schwarz-class estimate $|c_3 - c_1 c_2| \le 1$ (Zaprawa, 2023), and the class $\mathcal{U}$ representation `z / f z = 1 - a_2 z - z ω(z)` with $\omega \in \mathcal{B}'_0$ (Obradović–Tuneski, 2019) are all proved directly from complex analysis foundations.

## Source-to-Module Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1) (`lines 177–181`) | Schwarz class $\mathcal{B}_0$ and Taylor expansion | `Basic.lean`: `Complex.IsSchwarzMap`, `Papers.arxiv_2311_06277.hasSum_taylorCoeffZero_isSchwarzMap` |
| Sec. 1, Eq. (2) (`lines 189–193`) | Class $\mathcal{B}'_0$, $z\omega'(z) \in \mathcal{B}_0$, $\mathcal{B}'_0 \subseteq \mathcal{B}_0$ | `Basic.lean`: `Papers.arxiv_2311_06277.IsSchwarzDerivMap`, `.isSchwarzMap_mul_deriv`, `.isSchwarzMap` |
| Sec. 1, Lemma 1 | Carlson's bounds on `|c_1|, ..., |c_4|` in $\mathcal{B}_0$ | `Carlson.lean`: `Papers.arxiv_2311_06277.IsSchwarzMap.exists_coeff_one_to_four_repr`, `.carlson_inequalities` |
| Sec. 1, Lemma 2 | Coefficient bounds on `|c_1|, ..., |c_4|` in $\mathcal{B}'_0$ | `Carlson.lean`: `Papers.arxiv_2311_06277.IsSchwarzDerivMap.coeff_bounds` |
| Sec. 2, Theorem 1 | Piecewise bound on `|c_3 - c_1 c_2|` and sharpness | `Estimates.lean`: `.norm_taylorCoeffZero_three_sub_mul_le`, `Papers.arxiv_2311_06277.schwarzExtremalCube`, `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv` |
| Sec. 2, Remark 1 (`lines 267–273`) | Global bounds `|c_3 - c_1 c_2| ≤ 1/3` ($\mathcal{B}'_0$) and `≤ 1` ($\mathcal{B}_0$) | `Estimates.lean`: `.norm_taylorCoeffZero_three_sub_mul_le_one_third`, `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_three_sub_mul_le_one` |
| Sec. 2, Theorem 2 | Piecewise bound on `|c_3 - μ c_1 c_2|` and sharpness | `Estimates.lean`: `.norm_taylorCoeffZero_three_sub_mul_const_le` |
| Sec. 2, Corollary 1 | Specialization at `μ = 2` for `|c_3 - 2 c_1 c_2|` | `Estimates.lean`: `.norm_taylorCoeffZero_three_sub_two_mul_le` |
| Sec. 2, Theorem 3 (Eq. (7)) | Repaired sharp bound `|c_1 c_3 - c_2^2| ≤ (1 - |c_1|^2)(3 + |c_1|^2)/12` | `Estimates.lean`: `.norm_taylorCoeffZero_one_mul_three_sub_sq_le`, `norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv` |
| Sec. 2, Remark 2 (`lines 342–345`) | Global sharp bound `|c_1 c_3 - c_2^2| ≤ 1/4` | `Estimates.lean`: `.norm_taylorCoeffZero_one_mul_three_sub_sq_le_quarter` |
| Sec. 2, Remark 3 (Eq. (8), `lines 349–359`) | Class $\mathcal{U}$ representation and sharp bound `|H_3(1)(f)| ≤ 1/4` | `ClassU.lean`: `Papers.arxiv_2311_06277.IsClassU`, `Papers.arxiv_2311_06277.hankelDetThree`, `.exists_schwarzDerivMap_repr`, `.norm_hankelDetThree_le`, `Papers.arxiv_2311_06277.hankelExtremalU` |
| Sec. 2, Theorem 4 (Eq. (9)) | Piecewise bound on `|c_1 c_3 - μ c_2^2|` | `Estimates.lean`: `.norm_taylorCoeffZero_one_mul_three_sub_mul_sq_le` |
| Sec. 2, Theorem 5 | Sharp bound `|c_4 - c_2^2| ≤ (1 - |c_1|^2)/4` via $\omega_3$ | `Estimates.lean`: `.norm_taylorCoeffZero_four_sub_sq_le`, `norm_taylorCoeffZero_four_sub_sq_schwarzExtremalThreeDeriv` |
| Compiled-source discrepancies | Counterexamples for `lines 214`, `252`, `321`/`333`, `390` | `Errata.lean` and `## Formalization Notes` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2311_06277'
```
