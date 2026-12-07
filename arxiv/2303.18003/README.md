# Formalization of *Near Optimal Colourability on Hereditary Graph Families* (`arXiv:2303.18003`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Near Optimal Colourability on Hereditary Graph Families*
- **Author(s)**: Yiao Ju, Shenwei Huang
- **Copyright**: Copyright © 2024 Yiao Ju, Shenwei Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.18003 (`arXiv:2303.18003v2`); DOI: https://doi.org/10.1016/j.tcs.2024.114465; Theoretical Computer Science
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All combinatorial definitions, intermediate claims, lemmas, and main structural theorems of `main.tex` (`arXiv:2303.18003v2`) are formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` `SimpleGraph` carriers inside `namespace Papers.arxiv_2303_18003`:

- **Dichotomy for `(H₁, H₂)`-free graphs (Theorem 2)**: Complete formalization of the `(H₁, H₂)`-free near-optimal colourability dichotomy, together with the Section 1 single-graph linear `χ`-boundedness characterization, Lemma 1, Lemma 2, the Section 5 paw-free reduction (`Ol88`), and the equivalence of the `(H₁, Kₙ)`-free case with the Gyárfás–Sumner conjecture (`SimpleGraph.GyarfasSumnerConjecture`).
- **Near-optimal colourability of `(2K₂, P₄ ∨ Kₙ)`-free graphs (Theorem 7)**: Complete inductive proof via the large-antihole clique and chromatic bounds (Lemma 3), Brause–Randerath–Schiermeyer–Vumar's `n = 1` `(2K₂, gem)`-free bound (Theorem 6), and the induced `C₅` structural decomposition (Theorem 8, Claims 1–20).
- **Non-vacuity and sharpness**: Concrete finite graph witnesses (`cycleGraph 5`, `(cycleGraph 6)ᶜ`, `Xₙ = C₅ ∨ Kₙ`, `Yₙ`) verifying joint consistency and boundary sharpness.
- **Algorithmic complexity corollaries and open problems**: This formalization covers the combinatorial and structural theorems of the paper. The two polynomial-time computational-complexity corollaries (Theorem 1 and Theorem 3, relying on ellipsoid-method computation of the Lovász `ϑ`-function and polynomial-time fixed-`k`-colouring algorithms) are outside the combinatorial scope formalized here; the underlying combinatorial Lovász `ϑ`-function ceiling identity (`SimpleGraph.chromaticNumber_eq_natCeil_lovaszTheta_compl_of_max_bound`) is formalized in `PaperLib.Combinatorics.HereditaryGraph.NearOptimal`, and Theorem 7 establishes the near-optimal colourability input to Theorem 3. Problem 1 is an open problem.

## Formalization Notes

- **Claim 14 (`clm_case2_diffnonneighbour` in `Papers/arxiv_2303_18003/C5Case2.lean`)**: The statement of Claim 14 in `main.tex` (Section 4, lines 512–514) leaves the distinctness condition `b₁ ≠ b₂` implicit, as the proof uses two distinct vertices `b₁, b₂ ∈ K` to construct the induced `P₄` and the `n`-clique `K \ {b₁, b₂}`, and Claim 15 applies Claim 14 only to distinct vertices of `K`. In Lean, `clm_case2_diffnonneighbour` includes the explicit hypothesis `(hb : b₁ ≠ b₂)`. Without `b₁ ≠ b₂`, setting `a₁ = a₂` and `b₁ = b₂` with `¬ G.Adj a₁ b₁` (e.g., on a finite `(2K₂, P₄ ∨ K₂)`-free graph containing an induced `C₅`, a `4`-clique `K ⊆ B₁`, and a vertex in `F` missing a single vertex of `K`) makes the conclusion `G.Adj a₁ a₁` false by irreflexivity. Adding `(hb : b₁ ≠ b₂)` preserves the intended application in Claim 15 and all downstream results.

## Axioms

This formalization uses only the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one `PaperLib` `@[megatheorem]`:

- `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` (`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph`): the Strong Perfect Graph Theorem of Chudnovsky, Robertson, Seymour, and Thomas (2006), cited in `main.tex` as Theorem 4.

The modules `Antihole.lean`, `GraphFamilies.lean`, `TwoK2GemAntihole.lean`, `C5Case2.lean`, and `C5Case2Cliques.lean` depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Module (`Papers.arxiv_2303_18003.*`) | Contents |
|:--- |:--- |
| `Antihole.lean` | Induced holes and antiholes (`HasHole`, `HasAntihole`, `HasAntiholeGe`), join `P₄ ∨ Kₙ` (`p4JoinClique`), and the large-antihole clique bound underlying Lemma 3. |
| `GraphFamilies.lean` | `Kₙ - e` (`completeGraphMinusEdge`), `HVN` (`hvnGraph`), `Xₙ = C₅ ∨ Kₙ` (`c5JoinClique`), `Yₙ` (`blowupC5TwoNonadj`), Lemma 1, and classification of `C₄`-free complements of linear forests. |
| `C5Decomposition.lean` | Induced `C₅` decomposition (`partA`, `partB`, `partD`, `partF`, `partZ`, `partS`) with `ZMod 5` dihedral symmetry, Claims 1–12, and Case 1 of Theorem 8 (`chromaticNumber_eq_cliqueNum_case1`). |
| `TwoK2GemAntihole.lean` | Structural decomposition and `max(3, ω(G))`-colourability for `(2K₂, gem)`-free graphs containing an induced `6`-antihole (`colorable_of_compl_cycleSix`). |
| `TwoK2Gem.lean` | Complete proof of Theorem 6 (Brause–Randerath–Schiermeyer–Vumar 2019, `chromaticNumber_le_max_three_cliqueNum_of_twoK2_gem_free`). |
| `C5Case2.lean` | Case 2 structural setup (`case2H`), `Z`-neighborhood clique bound (Claim 13), and Claims 14–16. |
| `C5Case2Cliques.lean` | Case 2 overlap-clique matching (Claims 17–18), maximal core (`case2X0`, Claims 19–20), and Case 2 of Theorem 8 (`chromaticNumber_eq_cliqueNum_case2`). |
| `MainTheorems.lean` | Lemma 3, Theorem 8, Theorem 7, Section 1 single-graph characterization, Theorem 2, Section 5 paw-free reduction and Gyárfás–Sumner conjecture equivalence, and non-vacuity / sharpness witnesses. |

## Source Correspondence Table

All references below correspond to `main.tex` (`arXiv:2303.18003v2`).

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2303_18003.*`) | Notes |
|:--- |:--- |:--- |
| Section 1, Definition 1 (`lines 120–122`) | `SimpleGraph.IsNearOptimalColorable` (`PaperLib`) | Definition of near-optimal colourable graph family. |
| Section 1 prose, single-graph characterization (`lines 135–136`) | `isChiBoundedForWith_id_of_isIndContained_pathGraph_four`, `not_exists_linear_chiBound_of_not_isIndContained_pathGraph_four`, `isNearOptimalColorableFor_iff_isIndContained_pathGraph_four` | Linear `χ`-binding and near-optimal colourability characterization for `Free(H)`. |
| Sections 1 & 3, Theorem 2 (`lines 166–191, 314–326`) | `thm_dividing_one`, `thm_dividing_two`, `thm_dividing_three`, `thm_dividing_four_one`, `thm_dividing_four_two`, `thm_dividing` | Dichotomy for near-optimal colourability of `(H₁, H₂)`-free graphs. |
| Section 2, Theorem 4 (`lines 227–229`) | `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` (`PaperLib`) | Strong Perfect Graph Theorem (`@[megatheorem]`). |
| Section 2, Theorem 5 (`lines 231–233`) | `SimpleGraph.isChiBoundedForWith_twoK2Graph` (`PaperLib`) | Wagon's `χ(G) ≤ C(ω(G) + 1, 2)` bound for `2K₂`-free graphs. |
| Section 2, Theorem 6 (`lines 235–237`) | `chromaticNumber_le_max_three_cliqueNum_of_twoK2_gem_free` | Brause–Randerath–Schiermeyer–Vumar `(2K₂, gem)`-free bound (`n = 1` base case). |
| Section 3, Lemma 1 (`lines 247–254`) | `isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free`, `isIndContained_pathGraph_four_of_isAcyclic_of_compl_isAcyclic` | `3K₁`-free forests are `2K₂` or induced in `P₄`; forests whose complement is a forest are induced in `P₄`. |
| Section 3, Lemma 2 (`lines 257–259`) | `SimpleGraph.isNearOptimalColorable_iff_exists_forall_cliqueNum_ge` (`PaperLib`) | Large-clique `χ(G) = ω(G)` characterization for `χ`-bounded classes. |
| Section 3, Figure 1, `Xₙ` and `Yₙ` (`lines 271–304`) | `c5JoinClique`, `blowupC5TwoNonadj`, `c5JoinClique_forbidden_free`, `blowupC5TwoNonadj_forbidden_free` | Constructions and `χ`/`ω` formulas for `Xₙ = C₅ ∨ Kₙ` and blown-up `C₅` graphs `Yₙ`. |
| Section 3, Theorem 7 (`lines 308–310`) | `isNearOptimalColorable_twoK2_p4JoinClique` | Near-optimal colourability of `(2K₂, P₄ ∨ Kₙ)`-free graphs for every `n ≥ 1`. |
| Section 4, Lemma 3 (`lines 336–350`) | `bigAntiholeCliqueBound`, `cliqueNum_le_bigAntiholeCliqueBound`, `exists_cliqueNum_bound_of_hasAntiholeGe_six`, `exists_chromaticNumber_bound_of_hasAntiholeGe_six` | Uniform clique bound `2^{2n + 4} n + n + 2` and chromatic bound when `G` contains an antihole of size `≥ 6`. |
| Section 4, Theorem 8 (`lines 354–596`) | `c5Threshold`, `chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six`, `exists_threshold_chromaticNumber_eq_cliqueNum_of_no_antiholeGe_six`, `isNearOptimalColorable_twoK2_p4JoinClique_no_antiholeGe_six` | Inductive `χ(G) = ω(G)` theorem and near-optimal colourability for `(2K₂, P₄ ∨ Kₙ)`-free graphs without `≥ 6`-antiholes. |
| Section 4, Claims 1–7 (`lines 388–435`) | `clm_whole`, `clm_astable`, `clm_dfomega`, `clm_bb_succ`, `clm_nonneighbourhoodstable`, `clm_2b2dempty`, `clm_neighbourhoodclique` | Vertex partition and neighborhood structure around an induced `C₅`. |
| Section 4, Claims 8–12 (`lines 443–487`) | `clm_case1_bd`, `clm_case1_dd`, `clm_case1_bdssomega`, `clm_case1_homega`, `clm_case1_partsc5free`, `chromaticNumber_eq_cliqueNum_case1` | Case 1 (`ω(B₁), ω(B₂) ≥ n + 1`) 3-part partition into `C₅`-free induced subgraphs. |
| Section 4, Claims 13–20 (`lines 503–593`) | `clm_case2_zneighbourhoodclique`, `clm_case2_diffnonneighbour`, `clm_case2_omegaofcomplete`, `clm_case2_htog`, `clm_case2_3p_add_3`, `clm_case2_4p_add_2`, `clm_case2_1diff`, `clm_case2_klcomplete`, `chromaticNumber_eq_cliqueNum_case2` | Case 2 (`ω(B₂), ω(B₅) ≤ n`) overlap-clique matching and `P₄`-free complement decomposition. |
| Section 5, Conclusions (`line 600`) | `case3_paw_reduces_to_case1_cliqueThree`, `gyarfasSumnerConjecture_iff_forall_case1_isNearOptimalColorable` | Paw-free reduction to `K₃` and equivalence of `(H₁, Kₙ)`-free near-optimal colourability with `GyarfasSumnerConjecture`. |
