# A Remark on Ado's Theorem for Principal Ideal Domains (`arXiv:2310.09867`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Andoni Zozaya's *"A remark on Ado's Theorem for principal ideal domains"* (`arXiv:2310.09867`).

## Source & Attribution

- **Title**: *A remark on Ado's Theorem for principal ideal domains*
- **Author(s)**: Andoni Zozaya
- **Copyright**: Copyright © 2023 Andoni Zozaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.09867 (`arXiv:2310.09867v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes every definition, lemma, proposition, theorem, and remark in the paper under its standing characteristic-zero principal ideal domain setting (`main.tex` line 200): representation degree $\deg \mathfrak{L}$ and converse freeness from matricial representations, isolated submodules, adjoint and regular representations, the Poincaré–Birkhoff–Witt basis and isolated-ideal criterion, Burde's constant $\eta = \sqrt{2/\pi}\prod_{l=1}^\infty 2^l/(2^l-1)$ with $2.762 < \eta < 2.763$ and the weighted PBW monomial bound, nilpotent Lie lattice bounds and derivation stability of $\mathfrak{U}^m(\mathfrak{L})$, Zassenhaus's extension representation for splittable Lie lattices, Neretin's embedding theorem over characteristic-zero fields, Zozaya's splittable lattice embedding theorem over characteristic-zero PIDs, and Ado's quantitative representation degree bound $\deg \mathfrak{L} \le \mathrm{rk}_R \mathfrak{L} + \eta \cdot 2^{\mathrm{rk}_R \mathfrak{L}} / \sqrt{\mathrm{rk}_R \mathfrak{L}}$ together with the nil-representation property on $R_n(\mathfrak{L})$.
- **Boundary note**: The brief historical remark in Section 1 (`main.tex` lines 194–196) recalling Iwasawa's positive-characteristic bound $\deg \mathfrak{L} \le (\operatorname{char} R)^{(\operatorname{rk} \mathfrak{L})^3}$ without proof lies outside the characteristic-zero PID scope of the paper and is not included.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2310_09867.Preliminaries` | Faithful representation degree (`HasFaithfulRepOfDegree`, `lieDegree`), converse freeness over PIDs, isolated submodules (`IsIsolatedSubmodule`), adjoint and regular representations, PBW theorem, isolated-ideal criterion, and fraction-field radical base-change invariance. |
| `Papers.arxiv_2310_09867.BurdeBound` | Burde's constant `burdeEta`, unconditional convergence, equality with the partition generating series at $1/2$, numerical bounds $2.762 < \eta < 2.763$, monotonicity of `burdeBound`, and the weighted PBW monomial count inequality (`card_finsupp_weight_le_burdeBound`). |
| `Papers.arxiv_2310_09867.Nilpotent` | Nilpotency class invariance under fraction-field extension, saturated lower central ideals `saturatedLCS`, adapted ordered bases, PBW weight `pbwWeight` and ideals `weightedEnvelopingIdeal`, Burde's nilpotent degree bound (`lieDegree_nilpotent_le_burdeBound`), and derivation stability (`envelopingDerivation_mem_stableDerivations_weightedPBWIdeal`). |
| `Papers.arxiv_2310_09867.Neretin` | Splittable Lie algebras (`IsSplittable`), unique Jordan–Chevalley decomposition of derivations in characteristic zero and algebraic-closure base change, elementary expansions, and Neretin's embedding theorem (`neretin_embedding`, `neretin_embedding_structured`). |
| `Papers.arxiv_2310_09867.Embedding` | Zozaya's splittable Lie lattice embedding theorem over characteristic-zero principal ideal domains (`pid_embedding_splittable`, `pid_embedding_semiDirect`). |
| `Papers.arxiv_2310_09867.AdoTheorem` | Zassenhaus's extension representation (`zassenhaus_extension`), Ado's quantitative nil-representation theorem (`exists_faithful_nil_rep_of_pid`) and degree bound (`ado_theorem_pid`), and specialization to the rank-3 Heisenberg $\mathbb{Z}$-Lie lattice (`heisenberg_int_ado_bound`). |

## Main Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2310_09867`) |
|:--- |:--- |
| Eq. `(1.1)` | `HasFaithfulRepOfDegree`, `lieDegree` |
| Section 1 converse (line 170) | `free_and_finite_of_injective_matrix`, `free_and_finite_of_hasFaithfulRepOfDegree` |
| Section 1 isolated submodules (lines 202–203) | `IsIsolatedSubmodule`, `isIsolatedSubmodule_iff_isTorsionFree_quotient`, `free_quotient_of_isIsolatedSubmodule` |
| Section 2 adjoint & $\mathrm{Ad} \oplus \Phi$ (lines 208–212) | `ker_ad_eq_center`, `lieDegree_le_finrank_of_no_abelian_ideals`, `lieRepProd`, `lieRepProd_ad_injective` |
| Theorem 2.1 | `envelopingIota_injective`, `pbw_monomial_basis`, `exists_hasFaithfulRepOfDegree_iff_isolated_ideal` |
| Eq. `(3.1)` | `pbwWeight_add_le_mul` |
| Eq. `(3.2)` | `card_finsupp_weight_le_burdeBound`, `finrank_quotient_weightedPBWIdeal_le_burdeBound`, `lieDegree_nilpotent_le_burdeBound` |
| Lemma 3.1 | `envelopingDerivation_mem_stableDerivations_weightedEnvelopingIdeal`, `lt_pbwWeight_envelopingDerivation_of_lt` |
| Proposition 3.2 | `zassenhaus_extension` |
| Theorem 3.3 | `neretin_embedding`, `neretin_embedding_structured` |
| Remark 3.4 | `exists_lieDerivation_jordanDecomposition`, `lieDerivation_jordanDecomposition_baseChange_algebraicClosure` |
| Eq. `(3.3)` | `neretin_embedding_structured` |
| Theorem 3.5 & Theorem 1.2 | `pid_embedding_splittable`, `pid_embedding_semiDirect` |
| Theorem 1.1 & Remark 3.6 (nil-representation) | `exists_faithful_nil_rep_of_pid`, `exists_hasFaithfulRepOfDegree_le_finrank_add_burdeBound`, `ado_theorem_pid` |
