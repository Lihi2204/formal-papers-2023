# Some Remarks on Selectively Star-CCC Spaces (`arXiv:2312.01626v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuan Sun, *"Some remarks on selectively star-ccc spaces"* (`arXiv:2312.01626v1`, submitted `2023-12-04`). All definitions, theorems, propositions, corollaries, and Section 4 counterexamples are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and proof-level gaps identified while formalizing Yuan Sun, *"Some remarks on selectively star-ccc spaces"* (`main.tex`, `arXiv:2312.01626v1`, submitted `2023-12-04`).

### 1. Section 4 Counterexample Claims (`main.tex`, lines 246–274)

In Section 4, the paper analyzes the Xuan–Song Tychonoff DCCC space
$$X = \bigl([0, \omega_1] \times [0, \omega_1)\bigr) \cup \bigl(I(\omega_1) \times \{\omega_1\}\bigr),$$
where $I(\omega_1)$ denotes the isolated ordinals in $[0, \omega_1]$, equipped with the subspace topology inherited from $[0, \omega_1] \times [0, \omega_1]$ (`Papers.arxiv_2312_01626.XuanSongExample`). Using the open cover
$$\mathcal{U} = \bigl\{[0, \omega_1] \times [0, \alpha] : \alpha < \omega_1\bigr\} \cup \bigl\{\{\gamma\} \times (\gamma, \omega_1] : \gamma \in I(\omega_1)\bigr\},$$
the paper states three claims (with the second mislabeled `Claim 1`):

1. **Claim 1 (`main.tex`, lines 246–256)**: States that $X$ is selectively $3$-star-ccc but *not* selectively $2$-star-ccc, asserting that for every sequence $(A_n \in \mathcal{A}_n : n \in \omega)$ of choices from maximal cellular families there exists $\gamma_0 \in I(\omega_1)$ with $\mathrm{St}(\bigcup_{n \in \omega} A_n, \mathcal{U}) \subseteq X \setminus [\gamma_0, \omega_1]^2$.
   - *Discrepancy*: The claimed exclusion fails because horizontal slabs $[0, \omega_1] \times [0, \alpha] \in \mathcal{U}$ intersecting $\bigcup_{n \in \omega} A_n$ cover points with first coordinate arbitrarily large in $[0, \omega_1]$ (and hence intersect $\{\gamma_0\} \times (\gamma_0, \omega_1]$ whenever $\gamma_0 < \alpha$). In fact, $X$ *is* selectively $2$-star-ccc (`Papers.arxiv_2312_01626.isSelectivelyNStarCccSpace_two_xuanSongExample`), proved via countable compactness of $D = [0, \omega_1] \times [0, \omega_1)$ and Fodor's pressing-down lemma on stationary limit ordinals in $\omega_1$.
   - *Sharp separation*: $X$ is selectively $2$-star-ccc (and hence selectively $3$-star-ccc) without being selectively $1$-star-ccc (`Papers.arxiv_2312_01626.not_isSelectivelyStarCccSpace_xuanSongExample`).

2. **Second `Claim 1` / Claim 2 (`main.tex`, lines 258–262)**: States that $X$ is weakly star-Lindelöf but *not* weakly strongly star-Lindelöf, deduced from Claim 3 below.
   - *Discrepancy*: Because $D = [0, \omega_1] \times [0, \omega_1)$ is a dense countably compact Hausdorff subspace of $X$, Fleischman's theorem yields a finite subset $F_0 \subseteq D$ with $\mathrm{St}(F_0, \mathcal{U}|_D) = D$, so $\overline{\mathrm{St}(F_0, \mathcal{U})} = X$. Thus $X$ *is* weakly strongly star-Lindelöf (`Papers.arxiv_2312_01626.isWeaklyStronglyStarLindelofSpace_xuanSongExample`).

3. **Claim 3 (`main.tex`, lines 264–271)**: States that $X$ is $2$-star-Lindelöf but *not* strongly $2$-star-Lindelöf, asserting that for every countable $B \subseteq X$ there exists $\gamma_0 \in I(\omega_1)$ with $\{\gamma_0\} \times (\gamma_0, \omega_1] \cap \mathrm{St}(B, \mathcal{U}) = \emptyset$.
   - *Discrepancy*: Again, any point of $B$ in $[0, \omega_1] \times [0, \alpha]$ lies in the open set $[0, \omega_1] \times [0, \alpha] \in \mathcal{U}$, which meets $\{\gamma_0\} \times (\gamma_0, \omega_1]$ for every isolated $\gamma_0 < \alpha$. Taking one further star from the finite set $F_0$ above shows $\mathrm{St}^2(F_0, \mathcal{U}) = X$, so $X$ *is* strongly $2$-star-Lindelöf (`Papers.arxiv_2312_01626.isStronglyNStarLindelofSpace_two_xuanSongExample`).
   - *Sharp separation*: $X$ is weakly strongly $1$-star-Lindelöf and strongly $2$-star-Lindelöf without being $1$-star-Lindelöf (`Papers.arxiv_2312_01626.not_isStarLindelofSpace_xuanSongExample`).

### 2. Formalization Notes on Section 3 Proofs and Standing Conventions

- **Theorem 10 (referred to as Theorem 1 in Section 4; `main.tex`, lines 156–167)**: The printed transfinite recursion forms $\mathrm{St}(\bigcup \{U_\alpha : \alpha < \beta\}, \mathcal{U})$ before $U_\beta \in \mathcal{U}$ is selected. Selecting $x_\beta \notin \overline{\mathrm{St}(\bigcup_{\alpha < \beta} U_\alpha, \mathcal{U})}$ and then $U_\beta \in \mathcal{U}$ with $x_\beta \in U_\beta$ at each stage $\beta < \omega_1$ makes the induction well-defined (`Papers.arxiv_2312_01626.isWeaklyStarLindelofSpace_of_isDcccSpace`).
- **Theorem 15 (`main.tex`, lines 209–213)**: The printed cover $\mathcal{V} = \{U_\alpha : \alpha \in S\} \cup \{X - \overline{V_\alpha}\}$ uses single regular shrinking and omits the union over $\alpha \in S$ in the complement. Double regular shrinking $x_\alpha \in W_\alpha \subseteq \overline{W_\alpha} \subseteq V_\alpha \subseteq \overline{V_\alpha} \subseteq U_\alpha$ with cover $\{V_\alpha : \alpha \in S\} \cup \{U_\alpha \setminus \overline{W_\alpha} : \alpha \in S\} \cup \{X \setminus \bigcup_{\alpha \in S} \overline{V_\alpha}\}$ repairs the proof (`Papers.arxiv_2312_01626.isDcccSpace_of_regularSpace_isWeaklyStarLindelofSpace`).
- **Standing nonemptiness and regularity hypotheses (`main.tex`, lines 175–231)**: Consistent with Section 4's $\mathcal{A}_n = \{\{x\} : x \in I(\omega_1) \times I(\omega_1)\}$, a maximal cellular family excludes $\emptyset$, so the empty space is not selectively ccc, selectively $k$-star-ccc for any $k \in \mathbb{N}$, or selectively $\omega$-star-ccc (`not_isSelectivelyCccSpace_empty`, `not_isSelectivelyNStarCccSpace_empty`, `not_isSelectivelyOmegaStarCccSpace_empty`), while `Empty` is Lindelöf, CCC, DCCC, and perfectly normal. Consequently, Theorem 12 and Corollaries 13, 14, 16, 17, and 18 require `[Nonempty X]`, whereas Question 4.10's negative existential (`not_exists_normalRegular_selThreeStarCcc_not_weaklyStarLindelof`) holds without `Nonempty X`. Similarly, van Douwen's normality theorem and Corollary 17 pair `[NormalSpace X]` with `[RegularSpace X]` (and provide `[T4Space X]` specializations) because Mathlib's `NormalSpace` does not include $T_1$ or regularity.

## Source & Attribution

- **Title**: *Some remarks on selectively star-ccc spaces*
- **Author(s)**: Yuan Sun
- **Copyright**: Copyright © 2023 Yuan Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01626 (`arXiv:2312.01626v1`); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

- **Section 2 (`Defs.lean`)**: Formalizes chain conditions (`TopologicalSpace.HasSuslinProperty` and `IsDcccSpace`), weakly (strongly) $k$-star-Lindelöf and $\omega$-star-Lindelöf spaces, maximal cellular families (`IsMaximalCellularFamily`), and selectively (iterated / $\omega$-) star-ccc spaces (`IsSelectivelyCccSpace`, `IsSelectivelyNStarCccSpace`, `IsSelectivelyStarCccSpace`, `IsSelectivelyOmegaStarCccSpace`), together with the inline hierarchy and $\omega$-star equivalences.
- **Section 3 (`Implications.lean` & `RegularNormal.lean`)**:
  - Proves the Zorn maximal cellular refinement bridges (`exists_isMaximalCellularFamily_refining`, `isNStarLindelofSpace_of_isSelectivelyNStarCccSpace`, `isWeaklyLindelofSpace_of_hasSuslinProperty`), **Theorem 10** (`isWeaklyStarLindelofSpace_of_isDcccSpace`), **Proposition 11** (`IsWeaklyStronglyNStarLindelofSpace.isStronglyNStarLindelofSpace_succ`, `IsWeaklyNStarLindelofSpace.isNStarLindelofSpace_succ`), **Theorem 12** (`IsNStarLindelofSpace.isSelectivelyNStarCccSpace_succ`, `isSelectivelyStarCccSpace_of_lindelofSpace`), **Corollary 13** (`isSelectivelyNStarCccSpace_two_of_hasSuslinProperty`), and **Corollary 14** (`isSelectivelyNStarCccSpace_three_of_isDcccSpace`).
  - Proves **Theorem 15** (`isDcccSpace_of_regularSpace_isWeaklyStarLindelofSpace` and its $\omega$-star generalization `isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace`), van Douwen's normality theorem (`isWeaklyStronglyStarLindelofSpace_of_normalRegular_isDcccSpace`), **Corollary 16** (`regularSpace_starCovering_tfae` and `regularSpace_starCovering_indexed_iff`), **Corollary 17** (`normalSpace_regularSpace_starCovering_tfae`, `normalSpace_regularSpace_starCovering_indexed_iff`, and `t4Space_starCovering_tfae`, yielding the negative answer `not_exists_normalRegular_selThreeStarCcc_not_weaklyStarLindelof` to Xuan and Song's Question 4.10), and **Corollary 18** (`perfectlyNormalSpace_starCovering_tfae`, `perfectlyNormalSpace_starCovering_indexed_iff`).
- **Section 4 (`Counterexample.lean`)**: Formalizes the Xuan–Song Tychonoff DCCC space $X = ([0, \omega_1] \times [0, \omega_1)) \cup (I(\omega_1) \times \{\omega_1\})$ (`XuanSongExample`), proves its positive properties (weakly strongly star-Lindelöf, strongly $2$-star-Lindelöf, and selectively $2$-star-ccc via Fodor's pressing-down lemma) and sharp negative bounds (not star-Lindelöf and not selectively star-ccc), and provides compiling counterexamples refuting the paper's false Section 4 Claims 1–3.

## Module Map

| File | Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2312_01626/Defs.lean` | Section 2 (`main.tex:78–146`) | `IsDcccSpace`, `IsWeaklyLindelofSpace`, `IsWeaklyNStarLindelofSpace`, `IsWeaklyStronglyNStarLindelofSpace`, `IsOmegaStarLindelofSpace`, `IsStronglyOmegaStarLindelofSpace`, `IsWeaklyOmegaStarLindelofSpace`, `IsWeaklyStronglyOmegaStarLindelofSpace`, `IsMaximalCellularFamily`, `IsSelectivelyCccSpace`, `IsSelectivelyNStarCccSpace`, `IsSelectivelyOmegaStarCccSpace` |
| `Papers/arxiv_2312_01626/Implications.lean` | Section 3, Part I (`main.tex:148–202`) | `exists_isMaximalCellularFamily_refining`, `isWeaklyStarLindelofSpace_of_isDcccSpace`, `IsWeaklyNStarLindelofSpace.isNStarLindelofSpace_succ`, `IsNStarLindelofSpace.isSelectivelyNStarCccSpace_succ`, `isSelectivelyNStarCccSpace_two_of_hasSuslinProperty`, `isSelectivelyNStarCccSpace_three_of_isDcccSpace` |
| `Papers/arxiv_2312_01626/RegularNormal.lean` | Section 3, Part II (`main.tex:203–233`) | `isDcccSpace_of_regularSpace_isWeaklyStarLindelofSpace`, `isWeaklyStronglyStarLindelofSpace_of_normalRegular_isDcccSpace`, `regularSpace_starCovering_tfae`, `normalSpace_regularSpace_starCovering_tfae`, `t4Space_starCovering_tfae`, `not_exists_normalRegular_selThreeStarCcc_not_weaklyStarLindelof`, `perfectlyNormalSpace_starCovering_tfae` |
| `Papers/arxiv_2312_01626/Counterexample.lean` | Section 4 (`main.tex:234–274`) | `XuanSongExample`, `t35Space_xuanSongExample`, `isDcccSpace_xuanSongExample`, `isWeaklyStronglyStarLindelofSpace_xuanSongExample`, `isStronglyNStarLindelofSpace_two_xuanSongExample`, `isSelectivelyNStarCccSpace_two_xuanSongExample`, `not_isStarLindelofSpace_xuanSongExample`, `not_isSelectivelyStarCccSpace_xuanSongExample` |

## Building

```bash
lake build
```
