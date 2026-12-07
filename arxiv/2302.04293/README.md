# Matrix Monotonicity and Concavity of the Principal Pivot Transform (`arXiv:2302.04293v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of Kenneth Beard and Aaron Welters,
*Matrix monotonicity and concavity of the principal pivot transform*
(`main.tex`, `arXiv:2302.04293v2`, published in
*Linear Algebra and its Applications* 682 (2024), 116–142,
DOI `https://doi.org/10.1016/j.laa.2023.11.016`).

## Source & Attribution

- **Title**: *Matrix monotonicity and concavity of the principal pivot transform*
- **Author(s)**: Kenneth Beard, Aaron Welters
- **Copyright**: Copyright © 2023 Kenneth Beard, Aaron Welters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04293 (`arXiv:2302.04293v2`, published DOI: https://doi.org/10.1016/j.laa.2023.11.016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture Overview

### `PaperLib/` Reusable Infrastructure
- `PaperLib.Analysis.Matrix.PseudoinverseOrder`:
  spectral, kernel–inertia, and constant-rank characterizations of Moore–Penrose pseudoinverse
  Loewner monotonicity (`Matrix.IsHermitian.tfae_pinv_le_pinv`), totalized-inverse invertibility
  guards (`Matrix.isUnit_of_inv_le_inv`), Hermitian inertia calculus for pseudoinverses and block
  Schur complements (`posInertia_pinv`, `negInertia_pinv`, `posInertia_fromBlocks_isUnit₂₂`,
  `Interlaces.posInertia_le`), and standard Lean axioms `Fin 2` positive and sharpness witnesses.
- `PaperLib.Analysis.Matrix.PrincipalPivot` (`Basic`, `Variational`, `Monotonicity`):
  generalized Schur complement (`Matrix.schurComplement₂₂`), principal pivot and signed principal
  pivot transforms (`Matrix.principalPivot`, `Matrix.signedPrincipalPivot`), EP matrices
  (`Matrix.IsEP`), lifted Schur-complement realization (`Matrix.principalPivotLift`), imaginary-part
  congruence and passivity preservation (`Matrix.imagPart`), generalized Aitken block
  diagonalization, difference Schur-complement identity, quadratic variational minimization
  principles, block-swapped linear system characterization, fixed-kernel PSD Loewner concavity and
  monotonicity, Albert's block nonnegativity criterion, and the three-way Loewner monotonicity
  equivalence (`Matrix.IsHermitian.tfae_signedPrincipalPivot_le`).

### `Papers/arxiv_2302_04293/` Paper Formalization (`namespace Papers.arxiv_2302_04293`)
- `Papers.arxiv_2302_04293.Defs`: Section 1 notations/identities and Section 2 lifted
  Schur-complement & passivity results (Proposition 3, Lemma 4, and Corollary 5).
- `Papers.arxiv_2302_04293.Variational`: Section 2 variational minimization principles, repaired
  block-swapped linear system + compiling counterexample, and fixed-kernel PSD Loewner
  concavity/monotonicity (Lemma 6, Proposition 8, Theorem 9, Theorem 10, Corollaries 11–12,
  Remark 13).
- `Papers.arxiv_2302_04293.Monotonicity`: Main monotonicity theorem
  (Theorem 1, Eq. (7)) and complete Section 3 proof chain (Lemma 14, Corollary 16, Lemma 17,
  Lemma 18, Proposition 19, Lemma 21).
- `Papers.arxiv_2302_04293.Examples`: Worked examples from `main.tex` (Example 2, L139–176 and
  Example 20, L933–988) plus joint intended-domain non-vacuity witnesses on strictly indefinite
  singular matrices, singular PSD matrices with nontrivial kernel and active off-diagonal coupling,
  and non-Hermitian dissipative complex matrices.

## Item-by-Item Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Eq. (1), Eqs. (2)–(5), L117 (`L76–117`) | `Papers.arxiv_2302_04293.schurComplement_eq_sub`, `ppt_eq_fromBlocks`, `signedPrincipalPivot_eq_blockSignature_mul`, `signedPrincipalPivot_eq_fromBlocks`, `isHermitian_block_rels`, `toBlocks₂₂_le_of_le` (`Defs.lean`) | Formalized |
| Theorem 1 & Eq. (7) (`L119–134`) | `Papers.arxiv_2302_04293.thm_mono_signedPrincipalPivot`, `thm_mono_signedPrincipalPivot_iff_pinv_le`, `thm_mono_signedPrincipalPivot_iff_rank_const`, `thm_mono_schurComplement₂₂_le_of_*` (`Monotonicity.lean`) | Formalized |
| Example 2 (`L139–176`) | `Papers.arxiv_2302_04293.example_rankDrop_fin_one_one` (`Examples.lean`) | Formalized |
| Proposition 3 (`L179–196`) | `Papers.arxiv_2302_04293.principalPivotLift_eq_fromBlocks`, `prop_gppt_is_schurComplement` (`Defs.lean`) | Formalized |
| Lemma 4 (`L221–244`) | `Papers.arxiv_2302_04293.imagPart_eq_smul_sub`, `lem_imPart_schurComplement_of_isEP`, `lem_imPart_schurComplement_nonneg` (`Defs.lean`) | Formalized |
| Corollary 5 (`L268–290`) | `Papers.arxiv_2302_04293.cor_imPart_signedPrincipalPivot_of_isEP`, `cor_imPart_signedPrincipalPivot_nonneg` (`Defs.lean`) | Formalized |
| Lemma 6 (`L314–323`) | `Papers.arxiv_2302_04293.lem_schurCompMinPrinc` (`Variational.lean`) | Formalized |
| Problem 7 & Proposition 8 (`L343–361`) | `Papers.arxiv_2302_04293.erratum_prop_solnOfLinearEqsProbForA_counterexample`, `prop_solnOfLinearEqsProbForA_repaired` (`Variational.lean`) | Statement discrepancy disproved & repaired (`## Formalization Notes`) |
| Theorem 9 (`L384–393`) | `Papers.arxiv_2302_04293.thm_pptMinVarPrinc` (`Variational.lean`) | Formalized |
| Theorem 10 (`L418–423`) | `Papers.arxiv_2302_04293.thm_jppt_concave_psd_same_ker` (`Variational.lean`) | Formalized (`GENERALIZES`: `0 ≤ A` implies `A.IsHermitian`) |
| Corollary 11 (`L453–458`) | `Papers.arxiv_2302_04293.cor_schurComplement_concave_of_ker_eq` (`Variational.lean`) | Formalized (`GENERALIZES`: `0 ≤ A` implies `A.IsHermitian`) |
| Corollary 12 (`L467–472`) | `Papers.arxiv_2302_04293.cor_pinv_convex_of_ker_eq` (`Variational.lean`) | Formalized (`GENERALIZES`: `0 ≤ C` implies `C.IsHermitian`) |
| Remark 13 (`L481–483`) | `Papers.arxiv_2302_04293.rem_signedPrincipalPivot_mono_of_ker_eq` (`Variational.lean`) | Formalized |
| Eqs. (30)–(31) (`L507–514`) | `Papers.arxiv_2302_04293.formula_diffPPT_eq_fromBlocks`, `formula_schurComplDiffPPT` (`Monotonicity.lean`) | Formalized |
| Lemma 14 (`L517–522`) | `Papers.arxiv_2302_04293.lem_albert_posSemidef_iff` (`Monotonicity.lean`) | Formalized |
| Remark 15 (`L523–525`) | `Papers.arxiv_2302_04293.rem_ker_range_block_duality` (`Monotonicity.lean`) | Formalized |
| Corollary 16 (`L528–538`) | `Papers.arxiv_2302_04293.cor_signedPrincipalPivot_le_iff` (`Monotonicity.lean`) | Formalized |
| Lemma 17 (`L544–550`) | `Papers.arxiv_2302_04293.lem_monotMoorePenrosePseudoInv`, `lem_monotMoorePenrosePseudoInv_psd` (`Monotonicity.lean`) | Formalized |
| Lemma 18 (`L553–576`) | `Papers.arxiv_2302_04293.lem_genAitken_blockDiag`, `lem_genAitken_unique` (`Monotonicity.lean`) | Formalized |
| Proposition 19 (`L665–681`) | `Papers.arxiv_2302_04293.prop_kerRan_diff_schurComplement` (`Monotonicity.lean`) | Formalized |
| Example 20 (`L933–988`) | `Papers.arxiv_2302_04293.example_degenerate_kernel_mismatch_fin_two` (`Examples.lean`) | Formalized |
| Lemma 21 (`L992–1001`) | `Papers.arxiv_2302_04293.lem_monotMPInv_det_iff_disjoint_spectrum`, `lem_monotMPInv_spectral_of_le` (`Monotonicity.lean`) | Formalized (`GENERALIZES`: omits redundant `IsHermitian` hyps) |

## Formalization Notes

### 1. Missing Solvability Condition $y_2 \in \mathrm{ran}(A_{22})$ in Proposition 8 (`main.tex:349`, `arXiv:2302.04293v2`)

- **Source statement** (`main.tex:349–361`, referencing Problem 7 at `main.tex:343–348`): For $A = [A_{ij}]_{i,j=1,2} \in M_n(\mathbb{F})$ with $\mathrm{ran}(A_{21}) \subseteq \mathrm{ran}(A_{22})$ and $\ker(A_{22}) \subseteq \ker(A_{12})$, the proposition asserts that for every $(x_1, y_2) \in \mathbb{F}^{n_1} \times \mathbb{F}^{n_2}$ and $(y_1, x_2) \in \mathbb{F}^{n_1} \times \mathbb{F}^{n_2}$,
  $$A \begin{bmatrix} x_1 \\ x_2 \end{bmatrix} = \begin{bmatrix} y_1 \\ y_2 \end{bmatrix} \iff \begin{cases} x_2 \in \{-A_{22}^+ A_{21} x_1 + A_{22}^+ y_2\} + \ker A_{22}, \\ y_1 = (A / A_{22})\, x_1 + A_{12} A_{22}^+ y_2. \end{cases}$$
- **Mathematical diagnosis**: When $A_{22}$ is singular and $y_2 \notin \mathrm{ran}(A_{22})$, the lower block equation $A_{21} x_1 + A_{22} x_2 = y_2$ has no solution $(y_1, x_2)$ because $\mathrm{ran}(A_{21}) \subseteq \mathrm{ran}(A_{22})$ forces $A_{21} x_1 + A_{22} x_2 \in \mathrm{ran}(A_{22})$, whereas the right-hand conditions are satisfied by $y_1 = (A / A_{22}) x_1 + A_{12} A_{22}^+ y_2$ and $x_2 = -A_{22}^+ A_{21} x_1 + A_{22}^+ y_2$. Specifically, in `main.tex:370`, the step
  $$A_{21} x_1 + A_{22} x_2 = y_2 \iff A_{22}^+ A_{21} x_1 + A_{22}^+ A_{22} x_2 = A_{22}^+ y_2$$
  only holds when $A_{22} A_{22}^+ y_2 = y_2$, i.e., $y_2 \in \mathrm{ran}(A_{22})$.
- **Concrete counterexample and Lean disproof**: On $M_{1+1}(\mathbb{F})$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$), take $A = 0$, $x_1 = 0$, $y_2 = 1$, $y_1 = 0$, and $x_2 = 0$. All stated hypotheses hold ($\mathrm{ran}(A_{21}) = \{0\} = \mathrm{ran}(A_{22})$ and $\ker(A_{22}) = \mathbb{F} = \ker(A_{12})$), and the right-hand conditions hold ($0 - 0 \in \ker(0)$ and $0 = 0$), while $A \begin{bmatrix} 0 \\ 0 \end{bmatrix} = \begin{bmatrix} 0 \\ 0 \end{bmatrix} \neq \begin{bmatrix} 0 \\ 1 \end{bmatrix}$. Formalized under standard Lean axioms in `Papers.arxiv_2302_04293.erratum_prop_solnOfLinearEqsProbForA_counterexample` (`Variational.lean`).
- **Sharp repair**: Adding the consistency condition $y_2 \in \mathrm{ran}(A_{22})$ (`hy₂ : y₂ ∈ LinearMap.range A.toBlocks₂₂.mulVecLin`) restores both the full characterization of solutions $(y_1, x_2)$ and the particular solution produced by $J\,\mathrm{ppt}(A)$. Formalized in `Papers.arxiv_2302_04293.prop_solnOfLinearEqsProbForA_repaired` (`Variational.lean`). Note that Theorem 9 (`main.tex:384–393`) does not depend on the unguarded claim and holds as stated.

### 2. Minor Non-Statement Typographical Notes in `main.tex` (No Theorem Repair Required)

1. **`main.tex:63` (Abstract)**: Describes $\operatorname{PPT}(\cdot) = J\operatorname{ppt}(\cdot)$ as a "matrix convex function on positive semi-definite matrices that have the same kernel", whereas Theorem 10 (`main.tex:418–423`) states and proves matrix concavity (`(1 - t) J ppt A + t J ppt B ≤ J ppt[(1 - t) A + t B]`). Formalized faithfully as matrix concavity in `Papers.arxiv_2302_04293.thm_jppt_concave_psd_same_ker`.
2. **`main.tex:148–151` (Example 2)**: Prints symbolic block labels $A_{ij}$ inside the display of $B$ before the numeric entries $\mathrm{diag}(0, 1)$. Formalized using the unambiguous numeric matrix $B = \mathrm{fromBlocks}\;0\;0\;0\;1$.
3. **`main.tex:595, 620` (Proof of Lemma 18)**: Prints $A / A_{11}$ for $A / A_{22}$ in the intermediate display of the proof text; the lemma statement (`main.tex:574`) writes $W = A / A_{22}$ accurately.
4. **`main.tex:687` (Proof of Proposition 19)**: Prints $A_{22}^+ A_{22} A_{22}^+ = A_{22}$ for $A_{22}^+ A_{22} A_{22}^+ = A_{22}^+$.
5. **`main.tex:1008` (Proof of Theorem 1)**: Writes $\mathbb{C}^+ = \{t \in \mathbb{C} : \operatorname{Im} z > 0\}$ with $z$ in place of $t$.

## Verification

- Built cleanly with `lake build` (`0` errors, `0` warnings, `0` `sorry`s).
- Verified via `#print axioms` that all declarations depend solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
