# Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$ (`arXiv:2311.09399v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Dmitry Krachun, Fedor Petrov
- **Preprint**: `arXiv:2311.09399v1` (submitted 2023-11-15, [https://arxiv.org/abs/2311.09399](https://arxiv.org/abs/2311.09399))
- **Formalization Scope**: Complete formalization of all definitions, lemmas, propositions, theorems, and proofs in `main.tex`, including all upstream additive-combinatorics (Freiman's theorem, Ruzsa modeling, Bohr progressions, Tao–Vu proper progression embeddings) and continuous geometric/spectral prerequisites (`PaperLib/`), with two minor upstream hypothesis omissions in Section 3 (Lemmas 3.2 and 3.5) disproved via counterexamples and proved in sharp repaired form (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*
- **Author(s)**: D. Krachun, F. Petrov
- **Copyright**: Copyright © 2023 D. Krachun, F. Petrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09399 (`arXiv:2311.09399v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Paper Modules (`Papers/arxiv_2311_09399/`)

| Module | Source Coverage | Key Public Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2311_09399` | Umbrella re-export | Imports all 11 paper modules below |
| `LinearReductions` | §2 (ll. 233–238), Lem. 3.4, Lem. 3.6, Lem. 4.2 | `real_to_int_sumDilate_reduction`, `complex_to_intBasis_sumDilate_reduction`, `exists_int_linear_combination_bounded`, `structural_dense_cube` |
| `DenseBox` | §4, Lem. 4.1 (`lem:density-functions-inequality`), Lem. 4.3 (`lem:dense-subset`) | `intEndToReal`, `lemma_density_functions_inequality`, `lemma_dense_subset`, `lemma_dense_shifted_cube` |
| `Preliminary` | Rem. 1.1, Prop. 1 (`prop:h-h-0-relation`), Rem. 2.1, Thm. 2 $\Leftarrow$ Thm. 1, Rem. 4.2 | `proposition_h_circ_eq_iInf`, `remark_smallest_invariant_subspace`, `theorem_main_number_of_main_operator`, `card_latticeDilateFinset_sandwich` |
| `FreimanReduction` | §3.1 Lem. 3.2 (`lem:Freiman`), Lem. 3.3 (`lem:Freiman-strong`), Lem. 3.5 (`lem:shift-in-centred-GAP`) | `lemma_freiman_false_without_torsionFree`, `lemma_freiman_torsionFree`, `lemma_freiman_strong`, `lemma_shift_in_centered_GAP_false_of_zero`, `lemma_shift_in_centered_GAP` |
| `GapKrylov` | §3.2 Case 2, Steps 1–2 (ll. 629–647) | `step1_krylov_mem_dilate`, `step2_coord_bounds`, `step2_abs_coord_le` |
| `GapCoset` | §3.2 Case 2, Step 3 (ll. 659–673) | `exists_int_poly_inv_one_add`, `step3KOf`, `step3_cosets_sumDilate_disjoint` |
| `GapCompanion` | §3.2 Case 2, Step 4 (ll. 674–685) | `step4_card_cosets_le`, `companionIntEnd`, `step4_companion_embedding` |
| `IndependentReduction` | §3.2 Case 2 full assembly (ll. 627–686) | `case2_independent_krylov_lower_bound` |
| `DependentReduction` | §3.2 $\det(I + \mathcal{T}) = 0$ & Case 1 dependent Krylov orbit (ll. 605–620) | `lower_bound_of_det_one_add_eq_zero`, `companionPolyEnd`, `case1_dependent_krylov_lower_bound` |
| `UpperBound` | §2 upper bound in Thm. 1 (ll. 250–260) | `exists_saturated_sublattice_restriction`, `theorem_main_operator_upper_bound` |
| `MainResults` | Thm. 1 (`thm:main-operator`), Thm. 2 (`thm:main-number`), non-vacuity witnesses | `theorem_main_operator`, `theorem_main_operator_conjecture`, `theorem_main_number`, `theorem_main_number_I`, `theorem_main_number_sqrt_two`, `theorem_main_operator_rot90` |

### Reusable Library Modules (`PaperLib/`)

- `PaperLib.Analysis.Matrix.RealBlockSchur`: Real block Schur upper-triangular form for real matrices with $1\times 1$ and $2\times 2$ conformal diagonal blocks.
- `PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic`: Generalized arithmetic progressions (GAPs) and centered GAPs, dilations, properness, and $k$-properness.
- `PaperLib.Combinatorics.Additive.GeneralizedProgression.RuzsaModel`: Ruzsa quotient modeling of sets with small doubling into cyclic groups.
- `PaperLib.Combinatorics.Additive.GeneralizedProgression.BohrProgression`: Bohr sets and proper GAPs inside Bohr neighborhoods.
- `PaperLib.Combinatorics.Additive.GeneralizedProgression.ProperEmbedding`: Freiman's theorem on cyclic groups and Tao–Vu proper progression embeddings in torsion-free abelian groups.
- `PaperLib.Combinatorics.Additive.GeneralizedProgression.Freiman`: General torsion-free Freiman theorem and iterated dimension-drop embedding for non-proper progressions.
- `PaperLib.Combinatorics.Additive.SumOfDilates.ExpansionFactor`: Expansion factors $H(f)$, $H^\circ(\mathcal{T})$, and $H(\mathcal{T})$ for polynomials and linear operators.
- `PaperLib.Combinatorics.Additive.SumOfDilates.ContinuousVolume`: Continuous lower bound $\mu(K + \mathcal{T} K) \ge H(\mathcal{T})\,\mu(K)$ and its functional integral version.
- `PaperLib.Combinatorics.Additive.SumOfDilates.ContinuousSharpness`: Sharpness of the continuous lower bound via compact convex bodies.
- `PaperLib.Combinatorics.Additive.SumOfDilates.Conjectures`: Asymptotic dilation ratio and formal statements of `LinearMap.SumDilateOperatorConjecture` and `Complex.SumDilateAlgebraicConjecture`.

## Formalization Notes

1. **Torsion-free hypothesis in Freiman's theorem (`main.tex:437–440`, Lemma 3.2)**:
   Lemma 3.2 in `arXiv:2311.09399v1` is stated for an arbitrary abelian group $G$ without assuming $G$ is torsion-free. As stated without torsion-freeness, the bound $P.\mathrm{dim} \le d(K)$ fails even at doubling constant $K = 1$, because finite elementary $2$-groups $G = (\mathbb{Z}/2\mathbb{Z})^{d+1}$ satisfy $|G + G| = |G|$ while any proper GAP of dimension $\le d$ in $G$ has cardinality at most $2^d < |G|$. This counterexample is formalized in `Papers.arxiv_2311_09399.lemma_freiman_false_without_torsionFree`, and the sharp repaired statement assuming `[IsAddTorsionFree G]` (which suffices for all applications in the paper, where $G = \mathbb{Z}^d$ or $\mathbb{Q}^d$) is proved in `Papers.arxiv_2311_09399.lemma_freiman_torsionFree` (re-exporting `AddCommGroup.exists_proper_generalizedProgression_of_doubling`).

2. **Injectivity hypothesis in the centered-GAP embedding lemma (`main.tex:538–545`, Lemma 3.5)**:
   Lemma 3.5 in `arXiv:2311.09399v1` is stated for an arbitrary endomorphism $\mathcal{T} \in \mathrm{End}(\mathbb{Z}^d)$ without assuming $\mathcal{T}$ is injective ($\det \mathcal{T} \neq 0$). When $\mathcal{T} = 0$ on $\mathbb{Z}^1$ and $K = 1$, a lacunary geometric progression $A_m = \{1, 2, 4, \dots, 2^{m-1}\}$ satisfies $|A_m + 0 \cdot A_m| = |A_m| = m$, whereas any centered GAP $P$ containing $A_m - x$ satisfies $|A_m - A_m| \le |P - P| \le 2^{\dim P}|P|$, forcing $|P| \ge 2^{-\dim P} m(m-1)/2$, which grows quadratically in $m$ and contradicts $|P| \le F \cdot m$. This counterexample is formalized in `Papers.arxiv_2311_09399.lemma_shift_in_centered_GAP_false_of_zero`, and the sharp repaired statement assuming `Function.Injective T_ℤ` is proved in `Papers.arxiv_2311_09399.lemma_shift_in_centered_GAP`. In `theorem_main_operator_lower_bound_int`, the singular case $\det \mathcal{T} = 0$ is handled directly via $H^\circ(\mathcal{T}) = 1$ and $|A + \mathcal{T} A| \ge |A|$.
