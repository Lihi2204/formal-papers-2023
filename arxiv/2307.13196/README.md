# An Infinite Family of Connected 1-Factorisations of Complete 3-Uniform Hypergraphs (`arXiv:2307.13196`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Barbara Maenhaut, Jeremy Mitchell, and Anna Puskás, *An Infinite Family of Connected 1-Factorisations of Complete 3-Uniform Hypergraphs* (`arXiv:2307.13196`).

All formal theorems and lemmas in this development are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. In Section 5, we prove all necessary conditions for $\mathcal{F}_q$ to be a Hamilton–Berge $1$-factorisation (so `HB1F → C1F`), prove the base cases $q = 2$ and $q = 5$ (and every $1$-factorisation of $K_6^3$), and formalize the open Section 5 conjecture (`ChenLuHamiltonBergeConjecture`) together with its reduction to $q = 11$ and $q = 2^p$ ($p \ge 3$ odd prime); the cited literature and computational HB1F checks for $q \in \{8, 11, 32, 128\}$ mentioned in Section 5 prose serve as external motivation for the conjecture and are not asserted as formal theorems.

## Formalization Notes

All compiled statements in `main.tex` (`arXiv:2307.13196`) were checked against standard mathematical definitions. One compiled statement discrepancy was identified and repaired, with an accompanying counterexample verified in Lean.

### 1. Missing distinctness guard in Lemma 3.1

- **Source location**: `main.tex` (`arXiv:2307.13196`), Section 3, Lemma 3.1 (`\label{lem:C1F_iff_gensgstransitive}`, lines 140–142).
- **Note**: Lemma 3.1 states:
  > The 1-factorisation $\mathcal{F}_q$ is a connected 1-factorisation if and only if the subgroup $H_{\alpha, \beta} = \langle f, m_{\alpha,\beta} \rangle$ acts transitively on $\mathrm{PG}(1, q)$ for each $(\alpha, \beta) \in \mathbb{F}_q^* \times \mathbb{F}_q$. Such a subgroup $H_{\alpha, \beta}$ has at least four elements of order $3$.

  As written, this omits the condition $F_{\alpha,\beta} \neq F_{1,0}$ (equivalently $(\alpha, \beta) \notin \{(1, 0), (-1, 1)\}$). When $F_{\alpha,\beta} = F_{1,0}$, we have $m_{\alpha,\beta} \in \{f, f^{-1}\}$ and therefore $H_{\alpha,\beta} = \langle f \rangle \cong C_3$, which has order $3$ and only $2$ elements of order $3$ (namely $f$ and $f^{-1}$). For any $q \ge 5$, $\mathrm{PG}(1, q)$ has $q + 1 \ge 6$ vertices, so $\langle f \rangle$ cannot act transitively on $\mathrm{PG}(1, q)$ even when $\mathcal{F}_q$ is a connected $1$-factorisation. (The proof of Lemma 3.1 on line 146 explicitly assumes $F_{\alpha,\beta} \neq F_{1,0}$ in the second sentence, and Corollary 3.3 and Lemma 3.7 apply Lemma 3.1 with $F_{\alpha,\beta} \neq F_{1,0}$.)
- **Formal counterexample**: Verified in `Papers/arxiv_2307_13196/Defs.lean` as `Papers.arxiv_2307_13196.lemma3_1_counterexample_zmod5` on the genuine carrier `F := ZMod 5` ($q = 5 \equiv 2 \pmod{3}$):
  1. $\mathcal{F}_5$ is a connected $1$-factorisation of $K_6^3$ on $\mathrm{OnePoint}\ (\mathrm{ZMod}\ 5)$;
  2. $H_{1,0} = \langle f \rangle$ does not act pretransitively on $\mathrm{OnePoint}\ (\mathrm{ZMod}\ 5)$;
  3. $|\{g \in H_{1,0} \mid \mathrm{orderOf}\ g = 3\}| = 2 < 4$.
- **Amended formalization**:
  - `Papers.arxiv_2307_13196.isConnectedOneFactorization_iff_forall_isPretransitive` in `Papers/arxiv_2307_13196/Defs.lean` restricts the quantification to pairs $(\alpha, \beta) \in \mathbb{F}^\times \times \mathbb{F}$ satisfying `chenLuFactor hq α β ≠ chenLuFactor hq 1 0`.
  - `Papers.arxiv_2307_13196.exists_finset_card_four_orderOf_eq_three_chenLuSubgroup` and `Papers.arxiv_2307_13196.four_le_card_orderOf_eq_three_chenLuSubgroup` in `Papers/arxiv_2307_13196/Defs.lean` state the four-element order-$3$ conclusion under `chenLuFactor hq α β ≠ chenLuFactor hq 1 0`.

## Source & Attribution

- **Title**: *An Infinite Family of Connected 1-Factorisations of Complete 3-Uniform Hypergraphs*
- **Author(s)**: Barbara Maenhaut, Jeremy Mitchell, Anna Puskás
- **Copyright**: Copyright © 2024 Barbara Maenhaut, Jeremy Mitchell, Anna Puskás (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.13196 (`arXiv:2307.13196v1`); DOI: https://doi.org/10.37236/12283; The Electronic Journal of Combinatorics (Rank #100)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Correspondence

The formalization builds directly on canonical `TauCeti` hypergraph and projective-line types (`TauCeti.UniformHypergraph`, `OnePoint F`, `PSL(2, F)`, `PGL(2, F)`) together with reusable supporting modules in `PaperLib/`:

- `PaperLib/Combinatorics/Hypergraph/Factorization.lean` (`IsOneFactor`, `IsOneFactorization`, `IsConnectedOneFactorization`, `IsUniformOneFactorization`, `IsUniformConnectedOneFactorization`, `IsHamiltonBergeOneFactorization`, `HasHamiltonBergeCycle`, `finsetUnion`)
- `PaperLib/Combinatorics/Hypergraph/PairOverlap.lean` (`repeatedPairs`, `pairOverlapNum`, `pairOverlapNum_eq_two_of_isUniformOneFactorization`, `isUniformConnectedOneFactorization_of_card_eq_six`, `isUniformConnectedOneFactorization_of_card_eq_nine`)
- `PaperLib/GroupTheory/SpecialLinearTwo/SuzukiSubgroups.lean` (`Matrix.ProjectiveSpecialLinearGroup.subgroup_classification`, supported by `DihedralSubgroups`, `SemisimpleSubgroups`, `PlatonicSubgroups`, `BorelSubgroups`, `SubfieldSubgroups`)
- `PaperLib/GroupTheory/SpecialLinearTwo/CharTwoSubgroups.lean` (Serre's $A_4/S_4/A_5$ criteria in characteristic $2$)
- `PaperLib/GroupTheory/SpecialLinearTwo/KleinFourCount.lean` and `TetrahedralCount.lean` (Cameron–Maimani–Omidi–Tayfeh-Rezaie counts of $V_4$, $A_4$, $C_3$, and $C_3 \le A_4$ incidences in $\mathrm{PSL}(2, q)$)

Inside `Papers/arxiv_2307_13196/` (`namespace Papers.arxiv_2307_13196`):

| Paper item | Lean module | Primary declaration(s) |
|:--- |:--- |:--- |
| §2.1–2.2 Construction of $\mathcal{F}_q$ & Chen–Lu Lemma 5.2 | `Defs.lean` | `chenLuF`, `affinePGL`, `chenLuM`, `chenLuFactor`, `chenLuFactorization`, `isOneFactorization_chenLuFactorization`, `card_chenLuFactorization` |
| Remark 2.1 (`rmk:quadwithnosol`) | `Defs.lean` | `sq_sub_add_one_ne_zero_of_card_mod_three_eq_two`, `not_exists_sq_sub_add_one_eq_zero_of_no_fixed_point` |
| Remark 2.2 (`rmk:relabeling`) | `Defs.lean` | `relabeling_iso_union` |
| Lemma 3.1 (repaired + counterexample) | `Defs.lean` | `isConnected_union_iff_isPretransitive`, `isConnectedOneFactorization_iff_forall_isPretransitive`, `four_le_card_orderOf_eq_three_chenLuSubgroup`, `lemma3_1_counterexample_zmod5` |
| Theorem 3.2 (Suzuki Thm 6.25) & Corollary 3.3 | `Connected.lean` | `psl2_subgroup_classification`, `chenLuSubgroup_classification_of_prime`, `chenLuSubgroup_classification_of_two_pow_prime` |
| Lemma 3.4 (`c1f:primepowercomb`) | `Connected.lean` | `not_isConnectedOneFactorization_of_prime_pow_ge_five_ge_two`, `not_isConnectedOneFactorization_of_two_pow_odd_composite` |
| Lemma 3.5 (`c1f:oddprimec1f`) | `Connected.lean` | `exists_alternating_fin_four_containing_three_chenLuFactors`, `not_isConnectedOneFactorization_of_prime_gt_eleven` |
| Lemma 3.6 (Serre) & Lemma 3.7 (`c1f:2primepowerc1f`) | `Connected.lean` | `serre_charTwo_a4_s4_a5`, `isConnectedOneFactorization_of_two_pow_prime` |
| Base cases ($q = 2, 5, 11$) & Theorem 1.1 (`firstmain`) | `Connected.lean` | `isConnectedOneFactorization_of_card_eq_two`, `isConnectedOneFactorization_of_card_eq_five`, `isConnectedOneFactorization_of_card_eq_eleven`, `isConnectedOneFactorization_chenLuFactorization_iff`, `theorem_firstmain` |
| §4 Pair-overlap formula & 4-row solution tables | `Uniform.lean` | `pairOverlapNum_chenLuFactor_one_zero`, `filter_chenLuF_eq_chenLuM_*`, `chenLuF_smul_eq_chenLuM_smul_iff`, `filter_chenLuF_inv_eq_chenLuM_*`, `chenLuF_inv_smul_eq_chenLuM_smul_iff` |
| Lemmas 4.1–4.2 (odd characteristic) | `Uniform.lean` | `not_isUniformOneFactorization_of_prime_gt_five`, `not_isUniformOneFactorization_of_five_pow` |
| Lemmas 4.3–4.6 & Corollary 4.7 ($\mathrm{char}=2$) | `Uniform.lean` | `charTwoTrace`, `exists_sq_add_self_iff_charTwoTrace_eq_zero`, `card_roots_quadratic_charTwo`, `not_isUniformOneFactorization_of_exists_trace_zero`, `charTwoTrace_add_inv_eq_one_of_forall_ne_zero`, `exists_charTwoTrace_add_inv_ne_one`, `not_isUniformOneFactorization_of_two_pow_gt_three` |
| Base cases ($q = 2, 5, 8$) & Theorem 1.2 (`secondmain`) | `Uniform.lean` | `isUniformConnectedOneFactorization_of_card_eq_two`, `isUniformConnectedOneFactorization_of_card_eq_five`, `isUniformConnectedOneFactorization_of_card_eq_eight`, `isUniformOneFactorization_chenLuFactorization_iff`, `theorem_secondmain` |
| §5 HB1F necessary conditions & `HB1F → C1F` | `HamiltonBerge.lean` | `isConnected_finsetUnion_of_isHamiltonBergeOneFactorization`, `not_isHamiltonBergeOneFactorization_of_prime_pow_ge_five_ge_two`, `not_isHamiltonBergeOneFactorization_of_two_pow_odd_composite`, `not_isHamiltonBergeOneFactorization_of_prime_gt_eleven`, `isConnected_finsetUnion_three_of_two_pow_prime`, `card_eq_of_isHamiltonBergeOneFactorization`, `isConnectedOneFactorization_of_isHamiltonBergeOneFactorization` |
| §5 HB1F base cases ($q = 2, 5$) & Conjecture | `HamiltonBerge.lean` | `isHamiltonBergeOneFactorization_of_card_eq_two`, `isHamiltonBergeOneFactorization_of_card_eq_six`, `isHamiltonBergeOneFactorization_of_card_eq_five`, `ChenLuHamiltonBergeConjecture`, `chenLuHamiltonBergeConjecture_iff_imp`, `chenLuHamiltonBergeConjecture_iff_card` |

See `## Formalization Notes` for the statement discrepancy in Lemma 3.1.

## Building

```bash
lake build
```
