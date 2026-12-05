# A SAT Solver and Computer Algebra Attack on the Minimum Kochen–Specker Problem (`arXiv:2306.13319v1`)

Lean 4 formalization of the mathematical definitions, encodings, symmetry-breaking criteria, embeddability reductions, explicit graph/vector-system constructions, and SAT+CAS certificate-verification soundness theorems from:

> Zhengyu Li, Curtis Bright, Vijay Ganesh, *A SAT Solver and Computer Algebra Attack on the Minimum Kochen–Specker Problem*, `arXiv:2306.13319v1` (`arxiv-new.tex`), DOI `10.24963/ijcai.2024/210`.

## Source & Attribution

- **Title**: *A SAT Solver and Computer Algebra Attack on the Minimum Kochen-Specker Problem*
- **Author(s)**: Zhengyu Li, Curtis Bright, Vijay Ganesh
- **Copyright**: Copyright © 2023 Zhengyu Li, Curtis Bright, Vijay Ganesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13319 (`arXiv:2306.13319v1`); DOI: https://doi.org/10.24963/ijcai.2024/210; arXiv quant-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_2306_13319` and the supporting `PaperLib` modules are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

Specifically:

- **Unconditionally proved in Lean under standard Lean axioms**:
  - Original vs. extended 3D KS vector system definitions (`IsKSVectorSystem`, `IsExtendedKSVectorSystem`), `010`-colorability, orthogonal embeddability in `EuclideanSpace 𝕜 (Fin 3)` (`[RCLike 𝕜]`, covering both `ℝ` and `ℂ`), the vector-system/graph equivalence (`exists_ksVectorSystem_iff_exists_ksGraph`), the unconditional `8`-vertex lower bound (`eight_le_card_of_ksVectorSystem`), separation between original and extended systems (`not_isExtendedKSVectorSystem_conwayKochenVectors`), and the `55`-vector extended witness (`ck55Vectors`, `isExtendedKSVectorSystem_ck55Vectors`, `exists_isExtendedKSVectorSystem_card_55`).
  - Minimal KS graph reductions and Arends–Ouaknine–Wampler (2011) properties (`minimalKSGraph_satisfies_AOW`, `exists_ksGraph_le_iff_exists_minimalKSGraph_le`, `minimum_ks_lower_bound_of_no_candidates`).
  - Full and relaxed SAT CNF encodings (`triangleDefClauses`, `squarefreeClauses`, `minDegThreeClauses`, `triangleContainmentClauses`, `nonColorableClauses`, `boundedNonColorableClauses` with `halfNonColorBound`, `ksSATFormula`, `ksSATFormulaRelaxed`), exact clause-count formulas, Knuth lexicographic CNF encoding, and Codish static symmetry-breaking soundness/completeness.
  - Read–Faradžev orderly generation (`IsCanonicalOrderly`, `existsUnique_iso_isCanonicalOrderly`, `IsCanonicalOrderly.prefixSubgraph`, `IsCanonicalOrderly.isCodishSymBroken`, `isCanonicalOrderly_comap_castLE`) and prefix blocking-clause soundness (`nonCanonicalPrefixClause`).
  - Uijlen–Westerbaan `VectorAssignment` embeddability system soundness and completeness (`SatisfiesEmbeddabilitySystem`), basis-fixing symmetry reduction, minimal unembeddable characterization (`C_4` or squarefree min-degree `≥ 2`), minimal unembeddable subgraph blocking (`subgraphBlockingClause`), and full proofs that `cycleGraph 4`, `graph10_1`, and `graph10_2` (Figure 3) are minimal unembeddable over both `ℝ` and `ℂ`.
  - Complete `31`-vector Conway–Kochen KS system (`ck31Raw`, `ck31Cube`, `ck31Vec`, `conwayKochenVectors`, Figure 2), proving `kochen_specker_theorem_3d` over `[RCLike 𝕜]` (`ℝ` and `ℂ`), and its `55`-vector orthogonal-pair closure `ck55Vectors` witnessing `IsExtendedKSVectorSystem`.
  - Cube-and-Conquer (`ksSATFormulaNoNonColor`, `IsCubeCover`, binary and iterative splitting, subformula cover transfer) and DRUP-T / initial-trusted DRAT-T exhaustive enumeration soundness (`no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT`, `no_canonical_embeddable_ksCandidate_of_cnc_validDRATT_initial`).
- **Computational search boundary (`8 ≤ m ≤ 23`)**:
  - The large-scale external SAT+CAS/Z3 computations reported in the paper—including the Table 3 minimal unembeddable census (`164`–`23,699` graphs in orders `4..12`) and the `6.1 TiB` (order 22) and `40.3 TiB` (order 23) DRAT-T proof certificates—are not re-executed inside Lean's kernel. Instead, `twentyFour_le_card_of_ksVectorSystem` (`twentyFour_le_card_of_ksVectorSystem_real`, `twentyFour_le_card_of_ksVectorSystem_complex`) proves the `≥ 24` lower bound rigorously under standard Lean axioms conditional on explicit `IsCubeCover` and `ValidDRUPT` / initial-trusted `ValidDRAT` certificate hypotheses for `8 ≤ m ≤ 23` using `IsKSTrustedBlockingClause`.
- **Non-theorem empirical content**: Experimental timing and cube-count tables (Tables 4–5), hardware/compiler configurations (Section 8.1), and empirical/system diagrams (Figures 1, 4–5) carry no mathematical proof claims.

## Module Architecture

### Paper Modules (`Papers/arxiv_2306_13319/`)

- [Papers/arxiv_2306_13319.lean](Papers/arxiv_2306_13319/): Umbrella re-export module for all paper components.
- [Defs.lean](Papers/arxiv_2306_13319/Defs.lean): KS vector systems, `010`-colorability, orthogonal embeddability, minimal KS reductions, SAT variable layout (`totalKSVars`, `edgeVar`, `triVar`, `lexAuxVar`, `graphOfAssignment`, `assignmentOfGraph`), and `VectorAssignment` (Sections 2, 4, 6).
- [Encoding.lean](Papers/arxiv_2306_13319/Encoding.lean): Tseitin triangle clauses, squarefree clauses, minimum degree `3` clauses, triangle containment clauses, full and half-bound non-colorability clauses (Section 4.1–4.4).
- [SymmetryBreaking.lean](Papers/arxiv_2306_13319/SymmetryBreaking.lean): Knuth lexicographic encoding, Codish static row symmetry-breaking clauses, and soundness/completeness of `ksSATFormula` and `ksSATFormulaRelaxed` (Section 4.5).
- [Embeddability.lean](Papers/arxiv_2306_13319/Embeddability.lean): `SatisfiesEmbeddabilitySystem` soundness/completeness, basis-fixing reduction, minimal unembeddable characterization, and explicit proofs of minimal unembeddability of `graph10_1` and `graph10_2` (Section 6, Figure 3).
- [ConwayKochen.lean](Papers/arxiv_2306_13319/ConwayKochen.lean): The `31`-vector Conway–Kochen system on `[-2, 2]^3` and unit sphere, proving the 3D Kochen–Specker theorem over `ℝ` and `ℂ` (Section 2.1, Section 3, Figure 2, Tables 1–2).
- [Pipeline.lean](Papers/arxiv_2306_13319/Pipeline.lean): Original vs. extended KS systems and the `55`-vector `ck55Vectors` witness (Section 1.1), orderly prefix blocking (`nonCanonicalPrefixClause`, Section 5), unembeddable subgraph blocking (`subgraphBlockingClause`, Section 6), Cube-and-Conquer splitting (`ksSATFormulaNoNonColor`, `IsCubeCover`, Section 2.3 & Section 7), DRUP-T / initial-DRAT-T exhaustive search soundness, `twentyFour_le_card_of_ksVectorSystem`, and joint non-vacuity checks (Sections 8.2–9).
- [Formalization Notes](#formalization-notes): Scope boundaries and minor formalization choices.

### Shared Library Foundations (`PaperLib/`)

- `PaperLib.Combinatorics.SimpleGraph.KochenSpecker`: General `[RCLike 𝕜]` / arbitrary dimension `d` Kochen–Specker vector systems, `010`-colorability, orthogonal embeddability, minimal KS and minimal unembeddable graphs, `C_4` unembeddability, and the unconditional `8`-vertex lower bound.
- `PaperLib.Combinatorics.SimpleGraph.OrderlyGeneration`: Column-major upper-triangular graph representation, `ColLexLT` / `ColLexLE`, Read–Faradžev orderly canonicity (`IsCanonicalOrderly`, unique canonical representatives, prefix inheritance), and Codish static symmetry breaking (`IsCodishSymBroken`).
- `PaperLib.Logic.Propositional.DRAT` and `PaperLib.Combinatorics.BooleanFunction.CNFFormula`: CNF clause semantics, unit propagation / RUP / RAT soundness, `ValidDRAT`, `ValidDRUPT`, `ValidDRATT`, and exhaustive enumeration theorems.

## Source Correspondence Summary

| Source Section / Figure | Main Formalized Declarations |
| :--- | :--- |
| §1.1, Table 1 (`123–163, 352`) | `IsExtendedKSVectorSystem`, `not_isExtendedKSVectorSystem_conwayKochenVectors`, `ck55Vectors`, `isExtendedKSVectorSystem_ck55Vectors`, `exists_isExtendedKSVectorSystem_card_55` |
| §2.1, Fig. 2 (`244–328`) | `IsVectorSystem`, `orthogonalityGraph`, `IsKSVectorSystem`, `IsKSGraph`, `exists_ksVectorSystem_iff_exists_ksGraph`, `kochen_specker_theorem_3d` |
| §2.2, §3 (`330–355`, Table 2) | `minimum_ks_lower_bound_of_no_ksGraph_upto`, `eight_le_card_of_ksVectorSystem` |
| §4.1–4.4 (`374–430`) | `minimalKSGraph_satisfies_AOW`, `triangleDefClauses`, `squarefreeClauses`, `minDegThreeClauses`, `triangleContainmentClauses`, `nonColorableClauses`, `boundedNonColorableClauses`, `halfNonColorBound` |
| §4.5 (`431–443`) | `knuthLexClauses`, `codishStaticClauses`, `ksSATFormula`, `ksSATFormulaRelaxed`, `ksSATFormula_sound`, `ksSATFormula_complete` |
| §5 (`444–488`) | `isCanonicalOrderly_comap_castLE`, `nonCanonicalPrefixClause`, `evalClause_nonCanonicalPrefixClause_of_colLexLT`, `existsUnique_canonical_ksSATFormulaRelaxed` |
| §6, Fig. 3 (`489–558`) | `VectorAssignment`, `SatisfiesEmbeddabilitySystem`, `embeddabilitySystem_sound`, `embeddabilitySystem_complete`, `isEmbeddableGraph_iff_exists_fixed_basis`, `isMinimalUnembeddable_iso_cycleGraph_four_or_squarefree_two_le_degree`, `graph10_1`, `graph10_2`, `isMinimalUnembeddable_graph10_1`, `isMinimalUnembeddable_graph10_2`, `subgraphBlockingClause` |
| §2.3, §7 (`334–340, 561–569`) | `ksSATFormulaNoNonColor`, `cubeUnitClauses`, `SatisfiesCube`, `IsCubeCover`, `isCubeCover_binarySplit`, `isCubeCover_flatMap_split`, `isCubeCover_ksSATFormulaRelaxed_of_noNonColor`, `isCNFUnsatisfiable_of_cubeCover` |
| §8.2–9, §1 (`109, 647–648, 658–695`) | `candidateGraphClause`, `IsKSTrustedBlockingClause`, `no_canonical_embeddable_ksCandidate_of_validDRUPT`, `no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT`, `no_canonical_embeddable_ksCandidate_of_cnc_validDRATT_initial`, `twentyFour_le_card_of_ksVectorSystem`, `twentyFour_le_card_of_ksVectorSystem_real`, `twentyFour_le_card_of_ksVectorSystem_complex`, `pipeline_nonvacuity_cnc_order_three` |

## Formalization Notes

- **External SAT+CAS/CnC certificate boundary (`twentyFour_le_card_of_ksVectorSystem`, orders `8 ≤ m ≤ 23`)**: While `eight_le_card_of_ksVectorSystem` establishes the `8`-vector lower bound unconditionally under standard Lean axioms, `twentyFour_le_card_of_ksVectorSystem` (along with `_real` and `_complex`) proves `24 ≤ S.card` conditionally on an explicit certificate hypothesis `hcerts` supplying `IsCubeCover` and `ValidDRUPT` / initial-trusted `ValidDRAT` refutations with `IsKSTrustedBlockingClause` across orders `8 ≤ m ≤ 23`, since replaying the `6.1 TiB` (order `22`) and `40.3 TiB` (order `23`) external proof certificates inside Lean's kernel is infeasible. In the `ValidDRAT` disjunct of `hcerts`, trusted `t`-clauses are restricted to an initial prefix `T.map .trusted ++ P'` preceding RAT steps (`ValidDRATT.exhaustive_enumeration_of_initial`), whereas arbitrary interleaved `.trusted` steps are permitted in the `ValidDRUPT` disjunct (`ValidDRUPT.exhaustive_enumeration`); allowing `.trusted` clauses after general RAT additions is unsound for exhaustive model enumeration (`PropositionalLogic.validDRATT_sharpness_trusted_after_rat_finOne`).
- **`IsExtendedKSVectorSystem` orthogonal-pair closure vs. Table 1 (`Pipeline.lean`)**: Formalizing the intended extended KS system definition described in Section 1.1 (`arxiv-new.tex:132`, which informally omits the word "orthogonal") and Section 3 (`arxiv-new.tex:352`), `IsExtendedKSVectorSystem` requires both that every vector lies in a mutually orthogonal triad and that every pair of distinct orthogonal vectors in `S` extends to a mutually orthogonal triad in `S`. Completing only the orthogonal pairs of `conwayKochenVectors` in one step adds `20` vectors to yield the `51`-vector system listed in Table 1, which still leaves `4` uncompleted orthogonal cross-pairs between original `ck31Raw` vectors and newly added vectors (`(13, 48)`, `(17, 49)`, `(25, 44)`, `(29, 45)` in `ck55Vectors`); iterating completion to full closure yields the `55`-vector system `ck55Vectors` (matching Pavičić–Megill's `55`-vector extended KS system noted in Table 1's caption), verified in `isExtendedKSVectorSystem_ck55Vectors` and `exists_isExtendedKSVectorSystem_card_55`.
- **Exact Codish static symmetry-breaking clause count (`arxiv-new.tex:441` vs. `SymmetryBreaking.lean`)**: Section 4.5 (`arxiv-new.tex:441`) states `3n - 2` clauses for encoding `A_{i,j} ≤_lex A_{j,i}` on length-`n` vectors. Because each row `A_{i,j}` omits columns `i` and `j`, its actual length is `n - 2` (`n ≥ 3`), yielding `3 * (n - 2) - 2` clauses and `n - 3` auxiliary variables per pair `{i, j}` (`codishStaticClauses_length`: `n.choose 2 * (3 * (n - 2) - 2)` clauses and `n.choose 2 * (n - 3)` `LexAuxPair` variables in `totalKSVars`).
- **Hermitian `star`-cross-product over `[RCLike 𝕜]` (`Embeddability.lean`)**: Section 6 (`arxiv-new.tex:531`) writes the cross-product equation `V_i = V_j × V_k` over `ℝ³`. To generalize uniformly across `ℝ³` and `ℂ³` (`[RCLike 𝕜]`, Section 8.2), `SatisfiesEmbeddabilitySystem` uses `vec t.1 = star (crossProduct (vec t.2.1) (vec t.2.2))`, which ensures `⟪WithLp.toLp 2 (vec t.1), WithLp.toLp 2 (vec t.2.1)⟫_𝕜 = 0` under Lean's Hermitian inner product and reduces to `crossProduct` over `ℝ` (`satisfiesEmbeddabilitySystem_real_iff`).
- **`|V| ≥ 2` soundness guard on `SatisfiesEmbeddabilitySystem` (`Embeddability.lean`)**: `embeddabilitySystem_sound` assumes `[Nontrivial V]` (`2 ≤ Fintype.card V` in `embeddabilitySystem_sound_of_two_le_card`), because on graphs with `|V| ≤ 1` the distinct-pair non-collinearity condition holds vacuously even for `vec _ = 0`; subsingleton graphs are embedded unconditionally by `isEmbeddableGraph_of_subsingleton`.
- **Explicit DAG hypotheses in `embeddabilitySystem_complete` (`Embeddability.lean`)**: Section 6 constructs cross-product vector assignments using Uijlen–Westerbaan's algorithm, where each non-free vertex is defined by a single cross-product relation and the dependency relation is acyclic. In Lean, `embeddabilitySystem_complete` makes these implicit structural hypotheses explicit via `C.IsSingleCenter` and `C.IsWellFounded`.
