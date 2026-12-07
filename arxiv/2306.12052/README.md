# Some invariants of $U(1,1;\mathbb{H})$ and diagonalization (`arXiv:2306.12052v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Cailing Yao, Bingzhe Hou, and Xiaoqi Feng**, *"Some invariants of $U(1,1;\mathbb{H})$ and diagonalization"*, `arXiv:2306.12052v1` (2023-06-21).

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing Cailing Yao, Bingzhe Hou, and Xiaoqi Feng, *"Some invariants of $U(1,1;\mathbb{H})$ and diagonalization"* (`arXiv:2306.12052v1`, 2023-06-21), together with their compiling Lean 4 counterexamples and amended formulations.

---

### 1. Complex $U(1,1;\mathbb{C})$ satisfying Equation (1.1) vs. $\mathrm{SU}(1,1)$ (`arXiv:2306.12052v1`, Section 1, lines 154–160)

- **Source statement (`main.tex`, lines 154–160, `arXiv:2306.12052v1`)**:
  After stating Equation (1.1) characterizing $U(1,1;\mathbb{H})$, Section 1 defines $U(1,1;\mathbb{C})$ as the set of $2 \times 2$ complex matrices satisfying Equation (1.1) and states that this set is equivalent to
  $$
  \left\{ A = \begin{bmatrix} a & b \\ c & d \end{bmatrix} \in M_2(\mathbb{C}) \;\middle|\; b = \bar{c},\; d = \bar{a},\; |a|^2 - |c|^2 = 1 \right\}.
  $$
- **Note**:
  A matrix $A \in M_2(\mathbb{C})$ satisfies Equation (1.1) if and only if $A^* J A = J$ (`satisfiesComplexEq11_iff_jUnitary`), where $|\det A| = 1$ ranges over the entire unit circle in $\mathbb{C}$. By contrast, the displayed three-condition set imposes $\det A = |a|^2 - |c|^2 = 1$ and therefore describes the special indefinite unitary subgroup $\mathrm{SU}(1,1) = \{A \in U(1,1;\mathbb{C}) \mid \det A = 1\}$. For example, $A = \mathrm{diag}(i, i) \in M_2(\mathbb{C})$ satisfies Equation (1.1) and $A^* J A = J$ with $\det A = -1$, whereas $d = i \neq -i = \bar{a}$.
- **Lean counterexample & repaired characterization (`Papers/arxiv_2306_12052/IndefiniteUnitary.lean`)**:
  - Counterexample: `Papers.arxiv_2306_12052.exists_satisfiesComplexEq11_not_u11CDisplayed`.
  - Exact characterization: `Papers.arxiv_2306_12052.satisfiesComplexEq11_iff_jUnitary` and `Papers.arxiv_2306_12052.u11CDisplayed_iff_jUnitary_and_det_eq_one`.

---

### 2. Sign correlation with $a_0 + d_0$ in the right-spectrum formulas (`arXiv:2306.12052v1`, Section 2.2, Case (III.3) lines 600–603 and Theorem 2.12 lines 608–627)

- **Source statement (`main.tex`, lines 600–603 and 608–627, `arXiv:2306.12052v1`)**:
  In Section 2.2, Case (III.3) ($b \neq \overline{c} \neq 0$, $\triangle > 0$, lines 600–603) pairs
  $$
  s_0 = \frac{1}{2}\bigl(\mathrm{Re}(\overline{c}^{-1} b \overline{d} + d) + \sqrt{2X - 2 - \triangle}\bigr) \quad \text{with} \quad |s|^2 = X + \sqrt{X^2 - 1}
  $$
  and the corresponding minus branch with $|s|^2 = X - \sqrt{X^2 - 1}$; similarly, Theorem 2.12 (lines 608–627) states for general $T \in U(1,1;\mathbb{H})$ that
  $$
  \sigma_R(T) = \left\{ s \in \mathbb{H} \;\middle|\; s_0 = \frac{1}{2}\bigl((a_0 + d_0) \pm \sqrt{2X' - 2 - \triangle(T)}\bigr) \;\text{ and }\; |s|^2 = X' \pm \sqrt{(X')^2 - 1} \right\}.
  $$
- **Note**:
  On $U(1,1;\mathbb{H})$ (with $\mathrm{Re}(\overline{c}^{-1} b \overline{d} + d) = a_0 + d_0$ whenever $c \neq 0$), a quaternion $s \in \mathbb{H}$ belongs to $\sigma_R(T)$ if and only if its upper-half-plane complex representative $z = r e^{i\theta} \in \mathbb{C}^\times$ satisfies the Joukowsky quadratic $(z + z^{-1} - (a_0 + d_0))^2 + \triangle(T) = 0$ (`mem_rightEigenvalues_iff_root_palindromic_u11h`). Whenever $X' > 1$ (so $r^2 = X' \pm \sqrt{(X')^2 - 1} \neq 1$), taking real parts of $z + z^{-1}$ and comparing with $2 s_0 = (r + r^{-1})\cos\theta + (r - r^{-1})\cos\theta$ shows that the sign of $s_0 - \frac{1}{2}(a_0 + d_0) = \frac{1}{2}(r - r^{-1})\cos\theta$ equals the product of the sign of $r - r^{-1}$ and the sign of $a_0 + d_0 = (r + r^{-1})\cos\theta$. When $a_0 + d_0 < 0$ and $X' > 1$, we have $\cos\theta < 0$, so the larger squared norm $|s|^2 = X' + \sqrt{(X')^2 - 1}$ ($r > 1$) pairs with $s_0 = \frac{1}{2}((a_0 + d_0) - \sqrt{2X' - 2 - \triangle(T)})$, while $|s|^2 = X' - \sqrt{(X')^2 - 1}$ ($r < 1$) pairs with $s_0 = \frac{1}{2}((a_0 + d_0) + \sqrt{2X' - 2 - \triangle(T)})$ (thus neither correlated `(+, +)`/`(-, -)` nor uncorrelated four-way `±` signs agree with $\sigma_R(T)$).
  Specifically:
  1. For $T = \begin{bmatrix} -2\mathbf{i} & \sqrt{3} \\ \sqrt{3}\mathbf{i} & -2 \end{bmatrix} \in U(1,1;\mathbb{H})$ (Case III.3: $b \neq \overline{c} \neq 0$, $a_0 + d_0 = -2$, $\triangle(T) = 2 > 0$, $X'(T) = 3$), the `(+, +)` quaternion with $s_0 = -1 + \frac{\sqrt{2}}{2}$ and $|s|^2 = 3 + 2\sqrt{2}$ does not lie in $\sigma_R(T)$.
  2. For $T = \begin{bmatrix} -\sqrt{2} & 1 \\ 1 & -\sqrt{2} \end{bmatrix} \in U(1,1;\mathbb{H})$ (Case II.2: $b = \overline{c} = 1 \neq 0$, $a_0 + d_0 = -2\sqrt{2}$, $\triangle(T) = 0$, $X'(T) = 3$), we have $\sigma_R(T) = \{-\sqrt{2} + 1,\; -\sqrt{2} - 1\}$, where $-\sqrt{2} + 1$ has squared norm $3 - 2\sqrt{2} = X' - \sqrt{(X')^2 - 1}$ rather than $3 + 2\sqrt{2}$.
- **Lean counterexamples & amended theorems (`Papers/arxiv_2306_12052/Spectra.lean`)**:
  - Counterexamples on $U(1,1;\mathbb{H})$: `Papers.arxiv_2306_12052.u11h_unified_sign_erratum_witness` and `Papers.arxiv_2306_12052.u11h_unified_caseII_sign_erratum_witness`.
  - Sharp amended statements (with $\sigma = 1$ for $a_0 + d_0 \ge 0$ and $\sigma = -1$ for $a_0 + d_0 < 0$ correlating $s_0 = \frac{1}{2}((a_0 + d_0) \pm \sigma\sqrt{2X' - 2 - \triangle(T)})$ with $|s|^2 = X' \pm \sqrt{(X')^2 - 1}$): `Papers.arxiv_2306_12052.rightEigenvalues_u11h_branch_III` and `Papers.arxiv_2306_12052.rightEigenvalues_u11h_unified`.

## Source & Attribution

- **Title**: *Some invariants of $U(1,1;\mathbb{H})$ and diagonalization*
- **Author(s)**: Cailing Yao, Bingzhe Hou, Xiaoqi Feng
- **Copyright**: Copyright © 2023 Cailing Yao, Bingzhe Hou, Xiaoqi Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12052 (`arXiv:2306.12052`, formalized version `arXiv:2306.12052v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in Sections 1–3 of `arXiv:2306.12052v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2306_12052`, with zero external axiom assumptions.

Note on Corollary 2.11: the spectral mapping identity $\sigma_R(T^n) = \sigma_S(T^n) = \{s^n \mid s \in \sigma_S(T)\}$ is formalized for arbitrary square matrices for natural powers `n : ℕ` (`sSpectrum_pow_nat`, `rightEigenvalues_pow_nat`) and for invertible matrices `U : (Matrix m m ℍ[ℝ])ˣ` for integer powers `n : ℤ` (`sSpectrum_zpow_units`, `rightEigenvalues_zpow_units`).

Reusable general quaternionic linear-algebra pillars cited in Section 2.2 — including Brenner's unitary upper-triangularization theorem, Wiegmann's quaternionic Jordan normal form theorem, the coincidence $\sigma_S(A) = \sigma_R(A)$ on $M_n(\mathbb{H})$, and the polynomial/power spectral mapping theorems for matrix $S$-spectra — are proved under standard Lean axioms in `PaperLib.LinearAlgebra.Quaternion.{BrennerSchur,JordanChain,JordanForm}`.

## Section-to-Module Mapping

| Source section (`arXiv:2306.12052v1`) | Lean module | Key declarations (`Papers.arxiv_2306_12052`) |
|:--- |:--- |:--- |
| **Section 1** (lines 60–133, 217–220): $\mathrm{Sp}_n(\mathbb{H})$, $\mathfrak{G}$-similarity, quaternion conjugacy, real trace $\mathrm{Tr}$, Definitions 1.1–1.3, finite-dimensional point-spectrum coincidences | `Papers/arxiv_2306_12052/Defs.lean` | `IsQuatUnitary`, `quatUnitaryGroup`, `IsGroupSimilar`, `IsGLSimilar`, `IsSpSimilar`, `exists_ne_zero_conj_eq_iff`, `quatRealTrace`, `IsGroupSimilar.quatRealTrace_eq`, `exists_isGLSimilar_trace_ne`, `opRightPointSpectrum`, `opRightSpectrum`, `opLeftPointSpectrum`, `opLeftSpectrum`, `opSSpectrum`, `opSPointSpectrum`, `opRightPointSpectrum_eq_opRightSpectrum`, `opLeftPointSpectrum_eq_opLeftSpectrum`, `opSPointSpectrum_eq_opSSpectrum`, `matrixBoundedRightAlgEquiv` |
| **Section 1** (lines 139–204): $\mathbb{H}^{1,1}$, $U(1,1;\mathbb{H})$ & Equation (1.1), $U(1,1;\mathbb{C})$ vs. $\mathrm{SU}(1,1)$, quaternionic Möbius action $g_T$ on $\mathbb{B}$, Equation (1.2), Cao–Parker–Wang classification | `Papers/arxiv_2306_12052/IndefiniteUnitary.lean` | `indefiniteJ`, `quatHyperbolicForm`, `IsJUnitaryQuat`, `U11H`, `IsU11HSimilar`, `isJUnitaryQuat_iff_form_preserved`, `isJUnitaryQuat_iff_entry_conditions`, `SatisfiesComplexEq11`, `U11CDisplayed`, `u11CDisplayed_iff_jUnitary_and_det_eq_one`, `exists_satisfiesComplexEq11_not_u11CDisplayed`, `quatUnitBall`, `quatMobiusPerm`, `mem_ker_quatMobiusPerm_iff`, `cpwDelta`, `IsEllipticCPW`, `IsParabolicCPW`, `IsLoxodromicCPW`, `cpw_sixfold_disjoint`, `cpw_sixfold_exhaustion`, `exists_u11H_witnesses_all_six_cpw_classes` |
| **Section 2.1** (lines 215–477): Extended discriminant $\triangle(T)$, Lemma 2.1, Theorem 2.2, Proposition 2.3, Corollaries 2.4–2.5, Proposition 2.6, Corollary 2.7 | `Papers/arxiv_2306_12052/Invariants.lean` | `deltaExt`, `deltaExt_eq_cpwDelta`, `deltaExt_four_cases`, `deltaExt_eq_trace_formula`, `IsGLSimilar.deltaExt_eq`, `IsU11HSimilar.deltaExt_eq`, `deltaExt_sq`, `sq_isSimpleMobiusCPW_of_trace_zero`, `quatRealTrace_sq_le_four_of_trace_zero`, `quatRealTrace_sq_eq_four_iff_of_trace_zero`, `deltaExt_cube`, `deltaExt_pow_six` |
| **Section 2.2** (lines 479–584): Theorem 2.8, Proposition 2.9, Proposition 2.10, Corollary 2.11, Cao–Parker–Wang right-spectrum Case I | `Papers/arxiv_2306_12052/SpectraInvariance.lean` | `wiegmann_jordan_decomposition`, `sSpectrum_conj_mem_quat`, `rightEigenvalues_conj_mem_quat`, `sSpectrum_eq_rightEigenvalues_matrix`, `sSpectrum_similar_eq`, `rightEigenvalues_similar_eq`, `leftSpectrum_not_similar_invariant_witness`, `sSpectrum_pow_nat`, `rightEigenvalues_pow_nat`, `sSpectrum_zpow_units`, `rightEigenvalues_zpow_units`, `leftSpectrum_sq_not_image_witness`, `rightEigenvalues_u11h_branch_I` |
| **Section 2.2** (lines 574–627): Palindromic quartic characteristic polynomial of $T^{\mathbb{C}}$ and Joukowsky root reductions on $U(1,1;\mathbb{H})$ | `Papers/arxiv_2306_12052/SpectraPalindromic.lean` | `det_quatToComplex_u11h`, `charpoly_quatToComplex_u11h`, `mem_rightEigenvalues_iff_root_palindromic_u11h`, `deltaExt_u11h_real_bounds`, `complex_inv_add_self_eq_real_iff`, `complex_inv_add_self_sq_add_pos_iff` |
| **Section 2.2** (lines 586–628): Cao–Parker–Wang right-spectrum Cases II–III and unified right-spectrum formula (Theorem 2.12) | `Papers/arxiv_2306_12052/Spectra.lean` | `u11hSpecX`, `rightEigenvalues_u11h_branch_II`, `rightEigenvalues_u11h_branch_III`, `rightEigenvalues_u11h_unified`, `u11h_unified_sign_erratum_witness`, `u11h_unified_caseII_sign_erratum_witness` |
| **Section 3** (lines 630–994): Theorem 3.1, Example 3.2, Remark 3.3 | `Papers/arxiv_2306_12052/Diagonalization.lean` | `ellipticRepPlus`, `ellipticRepMinus`, `exists_u11h_conj_diagonal_case1`, `exists_u11h_conj_diagonal_case2`, `exists_u11h_conj_diagonal_case3`, `exists_u11h_conj_diagonal_of_isEllipticCPW`, `isU11HSimilar_diagonal_of_isEllipticCPW`, `example_3_2_u11h_diagonalization`, `eq_zero_of_mul_eq_mul_of_re_ne`, `not_isU11HSimilar_diagonal_swap_of_re_ne`, `isSpSimilar_diagonal_swap`, `u11h_diagonal_swap_spSimilar_not_u11hSimilar` |
