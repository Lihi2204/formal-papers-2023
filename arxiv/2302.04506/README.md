# Two Classes of Operators Related to the Perturbation Classes Problem (`arXiv:2302.04506v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two classes of operators related to the perturbation classes problem*
- **Author(s)**: Manuel González, Margot Salas-Brown
- **Copyright**: Copyright © 2023 Manuel González, Margot Salas-Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04506 (`arXiv:2302.04506v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This formalization covers all definitions, propositions, theorems, and corollaries in Manuel González and Margot Salas-Brown, *"Two classes of operators related to the perturbation classes problem"* (`arXiv:2302.04506v1`, `main.tex`), proved in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) over real or complex Banach spaces (`[RCLike 𝕜]`).

### Scope & Conventions

- **Totalized operator classes**: Following standard Lean conventions, `perturbationClass`, `pPhiPos`, `pPhiNeg`, `phiSingular` ($\Phi\mathcal{S}$), and `phiCosingular` ($\Phi\mathcal{C}$) are defined unconditionally on bounded linear operators `(X →L[𝕜] Y)`. Consequently, `proposition_3_2`, `theorem_3_4`, `theorem_3_6`, `proposition_4_2`, `theorem_4_4`, and `theorem_4_6` hold without requiring an explicit nonemptiness assumption on $\Phi_+(X, Y)$ or $\Phi_-(X, Y)$ (strictly generalizing the source statements), while `corollary_3_5` and `corollary_4_5` retain the nonemptiness hypothesis where the proof uses an explicit operator in $\Phi_\pm(X, Y)$.
- **Source discrepancies**: Two statement discrepancies in `arXiv:2302.04506v1`—the omitted perturbation-class operator $P$ in Corollary 3.7, and both the omitted $P$ and reversed surjection arrow $X \times X \to X$ vs. $X \to X \times X$ in Theorem 4.6 and Corollary 4.7—are refuted by compiling Lean counterexamples on $C([0, 1], \mathbb{R})$ and $\ell^1(\mathbb{N}, \mathbb{R})$ and proved in repaired form. See [Formalization Notes](#formalization-notes) for details. Open questions raised in the paper (`Question` environments, which use a separate LaTeX counter) are non-assertions and are not formalized.

---

## Module Architecture & Source Correspondence

### Supporting Reusable Infrastructure

- [PaperLib/Analysis/Fredholm/StrictlyCosingular.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fredholm/StrictlyCosingular.lean): strictly cosingular operators `ContinuousLinearMap.IsStrictlyCosingular`, operator ideal properties, operator-norm closedness, Whitley's duality criterion, Banach-space transpose duality (`isUpperSemiFredholm_precomp_iff`, `hasClosedFiniteCoker_precomp_iff`), superprojective Banach spaces (`NormedSpace.IsSuperprojective`), Hilbert-space witnesses on $\ell^2(\mathbb{N}, \mathbb{K})$, and non-strict-singularity/cosingularity of identity operators on $\ell^1(\mathbb{N}, \mathbb{K})$ and $C([0, 1], \mathbb{K})$.
- [PaperLib/Analysis/BanachUniversality/SeparableUniversal.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachUniversality/SeparableUniversal.lean): Banach–Mazur universality theorems for separable Banach spaces over $\mathbb{R}$ or $\mathbb{C}$—quotients of $\ell^1(\mathbb{N}, \mathbb{K})$ (`lp.exists_surjective_continuousLinearMap_of_separableSpace`) and closed isometric embeddings into $C([0, 1], \mathbb{K})$ (`ContinuousLinearMap.exists_isClosedEmbedding_Icc_of_separableSpace`).

### Paper Modules (`Papers.arxiv_2302_04506`)

| Paper Section & Result | TeX Label / Line (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Section 2, Perturbation classes | Def. 2.1 (L164) | `perturbationClass`, `phiPosSet`, `phiNegSet`, `phiSet`, `pPhiPos`, `pPhiNeg`, `pPhi` | [Defs.lean](Papers/arxiv_2302_04506/Defs.lean) |
| Section 2, Endomorphism ideal property | Prop. 2.2  (L175) | `proposition_2_2` | [Defs.lean](Papers/arxiv_2302_04506/Defs.lean) |
| Section 3, Pair operator $(S, K)$ | L186 | `pairOp`, `norm_pairOp_apply` | [Defs.lean](Papers/arxiv_2302_04506/Defs.lean) |
| Section 3, $\Phi$-singular operators | Def. 3.1 (L190) | `phiSingular` | [Defs.lean](Papers/arxiv_2302_04506/Defs.lean) |
| Section 3, Basic inclusions | Prop. 3.2  (L198) | `isStrictlySingular_subset_phiSingular`, `phiSingular_subset_pPhiPos`, `proposition_3_2` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) |
| Section 3, Norm-closedness of $\Phi\mathcal{S}$ | Prop. 3.3 (L207) | `proposition_3_3` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) |
| Section 3, Equality criteria | Thm. 3.4  (L242) | `theorem_3_4_part1`, `theorem_3_4_part2`, `theorem_3_4` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) |
| Section 3, Subprojective domain | Cor. 3.5 (L279) | `corollary_3_5` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) |
| Section 3, Combined $P\Phi_+ = \mathcal{SS}$ criterion | Thm. 3.6  (L288) | `theorem_3_6` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) |
| Section 3, Separable domain criterion | Cor. 3.7 (L299) | `corollary_3_7_counterexample`, `corollary_3_7_repaired` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) |
| Section 3, Left-injectivity of $\Phi\mathcal{S}$ | Prop. 3.8 (L308) | `proposition_3_8` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) |
| Section 4, Copair operator $[S, K]$ | L319 | `copairOp`, `range_copairOp` | [Defs.lean](Papers/arxiv_2302_04506/Defs.lean) |
| Section 4, $\Phi$-cosingular operators | Def. 4.1 (L321) | `phiCosingular` | [Defs.lean](Papers/arxiv_2302_04506/Defs.lean) |
| Section 4, Basic inclusions | Prop. 4.2  (L327) | `isStrictlyCosingular_subset_phiCosingular`, `phiCosingular_subset_pPhiNeg`, `proposition_4_2` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Section 4, Norm-closedness of $\Phi\mathcal{C}$ | Prop. 4.3 (L336) | `proposition_4_3` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Section 4, Equality criteria | Thm. 4.4  (L365) | `theorem_4_4_part1`, `theorem_4_4_part2`, `theorem_4_4` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Section 4, Superprojective codomain | Cor. 4.5 (L396) | `corollary_4_5` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Section 4, Combined $P\Phi_- = \mathcal{SC}$ criterion | Thm. 4.6  (L406) | `theorem_4_6` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Section 4, Separable codomain criterion | Cor. 4.7 (L417) | `corollary_4_7_counterexample`, `corollary_4_7_repaired` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Section 4, Right-surjectivity of $\Phi\mathcal{C}$ | Prop. 4.8 (L426) | `proposition_4_8` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Section 4, Transpose duality | Prop. 4.9 (L443) | `proposition_4_9_part1`, `proposition_4_9_part2`, `proposition_4_9` | [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |
| Non-vacuity witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ | — | `nonvacuity_phiSingular_lp_two`, `nonvacuity_phiCosingular_lp_two` | [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean), [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) |

## Formalization Notes

This document records verified mathematical discrepancies in the compiled source preprint Manuel González and Margot Salas-Brown, *"Two classes of operators related to the perturbation classes problem"* (`arXiv:2302.04506v1`, `main.tex`), together with compiling Lean 4 counterexamples on genuine Banach spaces and proofs of the repaired statements.

---

### 1. Omitted Perturbation-Class Operator $P$ in Corollary 3.7

- **Source location**: Section 3, second unlabelled Corollary (`arXiv:2302.04506v1`, `main.tex`, lines 299–304).
- **Printed statement**:
  > If $X$ is separable, $Y \times Y$ embeds in $Y$, and $Y$ contains a copy of $C[0, 1]$ then $\mathcal{SS}(X, Y) = \Phi_+(X, Y)$.
- **Mathematical discrepancy**:
  The printed conclusion omits the perturbation-class operator $P$ and asserts $\mathcal{SS}(X, Y) = \Phi_+(X, Y)$ rather than $P\Phi_+(X, Y) = \mathcal{SS}(X, Y)$ (which follows from Theorem 3.6, , because every closed subspace $M$ of a separable Banach space $X$ has separable quotient $X/M$, and every separable Banach space embeds isometrically into $C([0, 1])$). On any infinite-dimensional Banach space $X$, $\mathrm{id}_X \in \Phi_+(X, X)$ while $\mathrm{id}_X \notin \mathcal{SS}(X, X)$, so $\mathcal{SS}(X, X) \neq \Phi_+(X, X)$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2302_04506.corollary_3_7_counterexample` in [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) takes $X = Y = C([0, 1], \mathbb{R})$ (`C(Set.Icc (0 : ℝ) 1, ℝ)`), proves that $X$ is separable, constructs an explicit topological embedding $(X \times X) \to_L X$ (`c01ProdEmbed`) and $C([0, 1], \mathbb{R}) \to_L X$ ($\mathrm{id}_X$), and shows $\mathrm{id}_X \in \Phi_+(X, X) \setminus \mathcal{SS}(X, X)$, refuting $\{K \mid K.\mathrm{IsStrictlySingular}\} = \Phi_+(X, X)$.
- **Repaired statement**:
  `Papers.arxiv_2302_04506.corollary_3_7_repaired` in [PhiSingular.lean](Papers/arxiv_2302_04506/PhiSingular.lean) proves $P\Phi_+(X, Y) = \mathcal{SS}(X, Y)$ under the stated hypotheses.

---

### 2. Omitted $P$ and Reversed Surjection Direction in Corollary 4.7 (and Theorem 4.6)

- **Source location**: Section 4, Theorem 4.6 and second unlabelled Corollary (`arXiv:2302.04506v1`, `main.tex`, lines 406–422).
- **Printed statements**:
  - Theorem 4.6 (`main.tex`, lines 406–408) assumes *"there exists a surjection from $X \times X$ onto $X$"* to conclude $P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$.
  - Corollary 4.7 (`main.tex`, lines 417–419) states:
    > If $Y$ is separable, there exists a surjection from $X \times X$ onto $X$, and $X$ has a quotient isomorphic to $\ell_1$ then $\mathcal{SC}(X, Y) = \Phi_-(X, Y)$.
- **Mathematical discrepancy**:
  1. As in Corollary 3.7, the printed conclusion of Corollary 4.7 omits the perturbation-class operator $P$ and asserts $\mathcal{SC}(X, Y) = \Phi_-(X, Y)$ instead of $P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$ (which follows from Theorem 4.6 because every separable Banach space is isomorphic to a quotient of $\ell^1(\mathbb{N})$).
  2. In both Theorem 4.6 (`main.tex`, line 407) and Corollary 4.7 (`main.tex`, line 418), the surjection hypothesis is printed with domain and codomain reversed as *"there exists a surjection from $X \times X$ onto $X$"* (which holds identically for every Banach space $X$ via the coordinate projection $(x_1, x_2) \mapsto x_1$). In the proof of Theorem 4.6 (`main.tex`, line 412: *"Let $V : X \to X \times X$ be a surjection and let $V_1, V_2 \in \mathcal{L}(X)$ such that $V(x) = (V_1 x, V_2 x)$ for each $x \in X$"*), the argument requires a continuous linear surjection in the direction $X \to X \times X$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2302_04506.corollary_4_7_counterexample` in [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) takes $X = Y = \ell^1(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 1`), proves separability, constructs bounded linear surjections in both directions $X \to_L (X \times X)$ and $(X \times X) \to_L X$ via even/odd index splitting (`lpEquivProdLp`), exhibits the quotient isomorphism $X / \{0\} \simeq_L \ell^1(\mathbb{N}, \mathbb{R})$, and proves $\mathrm{id}_X \in \Phi_-(X, X) \setminus \mathcal{SC}(X, X)$, refuting $\{K \mid K.\mathrm{IsStrictlyCosingular}\} = \Phi_-(X, X)$.
- **Repaired statements**:
  `Papers.arxiv_2302_04506.theorem_4_6` and `Papers.arxiv_2302_04506.corollary_4_7_repaired` in [PhiCosingular.lean](Papers/arxiv_2302_04506/PhiCosingular.lean) assume a continuous linear surjection `U : X →L[𝕜] (X × X)` (matching the proof of Theorem 4.6) and prove $P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$.
