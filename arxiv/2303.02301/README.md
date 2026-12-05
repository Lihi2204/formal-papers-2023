# Locally Universal C\*-Algebras with Computable Presentations

Lean 4 formalization of Alec Fox, Isaac Goldbring, and Bradd Hart, *Locally universal
C\*-algebras with computable presentations* (`arXiv:2303.02301`), under standard Lean axioms.

## Source & Attribution

- **Title**: *Locally universal C*-algebras with computable presentations*
- **Author(s)**: Alec Fox, Isaac Goldbring, Bradd Hart
- **Copyright**: Copyright © 2023 Alec Fox, Isaac Goldbring, Bradd Hart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02301 (`arXiv:2303.02301`); DOI: https://doi.org/10.1016/j.jfa.2024.110652
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies computable presentations of unital separable C\*-algebras and their applications
to the Kirchberg Embedding Problem (KEP, asking whether every unital separable C\*-algebra embeds
into an ultrapower of the Cuntz algebra `𝒪₂`) and to quantum interactive proof complexity.

1. **Simple C\*-algebras and c.e. presentations (Section 1)**: Every c.e. presentation of a simple
   unital separable C\*-algebra is computable (`isComputablePresentation_of_isSimpleCStarAlgebra`,
   Fact 1); in particular, the standard presentation of `𝒪₂` is computable
   (`isComputablePresentation_cuntzAlgebra_two`).
2. **Weak stability and computable weak stability (Section 2)**: If KEP holds, every simple weakly
   stable finitely presented C\*-algebra is exact
   (`isExactCStarAlgebra_of_kep_of_simple_weaklyStable`, Proposition 4). Computable weak stability
   of finitely c.e. presentations is invariant under computable `⋆`-isomorphism
   (`isComputablyWeaklyStable_of_computableIso`, Lemma 6), closed under finite direct sums
   (`isComputablyWeaklyStable_directSum`, Corollary 9) and matrix algebras
   (`isComputablyWeaklyStable_matrix`, Corollary 11), and holds for standard presentations of
   `C*(𝔽_n)`, `ℂ` and free-projection C\*-algebras, `M_n(ℂ)` and finite-dimensional C\*-algebras,
   `𝒪_n`, and the Toeplitz algebra `𝒯` (Examples 12). Whenever a locally universal C\*-algebra
   admits a computable presentation (in particular, if KEP holds), every computably weakly stable
   finitely c.e. presentation is computable
   (`isComputablePresentation_of_locallyUniversal_of_computablyWeaklyStable`, Theorem 13;
   `isComputablePresentation_of_simple_ce_locallyUniversal` and
   `isComputablePresentation_of_kep`, Corollary 14).
3. **Quantum complexity of almost-commuting strategies (Section 3)**: Using Ozawa's symmetric
   product `A • B = (A^{1/2} B A^{1/2} + B^{1/2} A B^{1/2}) / 2` and quantitative perturbation of
   almost-POVMs (`lemma_definable`, Lemma 15), if there is a locally universal C\*-algebra with a
   computable presentation (in particular, if KEP holds), then for every computable function
   `δ : ℕ → [0, 1]`, every language in `MIP^{co}_{δ, op}` is recursively enumerable
   (`rePred_of_mem_MIP_co_delta_op_of_locallyUniversal` and
   `rePred_of_mem_MIP_co_delta_op_of_kep`, Theorem 18).

## Module Structure & Main Results

All paper-specific declarations live in `namespace Papers.arxiv_2303_02301` and are re-exported
by `Papers/arxiv_2303_02301.lean`:

- `Papers/arxiv_2303_02301/Defs.lean`: `RatCode`, `GaussianRat`, `DyadicRat`, `RatStarPoly`,
  `Presentation`, `IsComputablePresentation`, `IsComputableMap`, `IsComputableIso`,
  `CEPresentation`, `FinitePresentation`, `IsWeaklyStable` (Definition 2), `FiniteCEPresentation`,
  and `IsComputablyWeaklyStable` (Definition 5) (importing `IsNonprincipalUltrafilter`,
  `IsLocallyUniversal`, and `KirchbergEmbeddingConjecture` from
  `PaperLib.Analysis.CStarAlgebra.LocalUniversality`).
- `Papers/arxiv_2303_02301/ComputablePoly.lean`, `FoxQuadCone.lean`, `FoxUpperNorm.lean`:
  computable `⋆`-polynomial operations and `rePred_norm_lt_of_cePresentation` (upper-c.e. operator
  norms for c.e. presentations).
- `Papers/arxiv_2303_02301/SimpleComputable.lean`: Fact 1
  (`isComputablePresentation_of_isSimpleCStarAlgebra`), `cuntzFiniteCEPresentation`,
  `equivCuntzAlgebra`, `cuntzStandardPresentation`, and `isComputablePresentation_cuntzAlgebra_two`.
- `Papers/arxiv_2303_02301/WeakStabilityBase.lean`, `WeakStabilityRobust.lean`,
  `WeakStability.lean`: Proposition 4 (`isExactCStarAlgebra_of_kep_of_simple_weaklyStable`),
  Lemma 6 (`isComputablyWeaklyStable_of_computableIso`), Lemmas 7, 8, and 10 (`lemma_aunu`,
  `lemma_apnp`, `lemma_apinpi`), Theorem 13
  (`isComputablePresentation_of_locallyUniversal_of_computablyWeaklyStable`), Corollary 14
  (`isComputablePresentation_of_simple_ce_locallyUniversal`, `isComputablePresentation_of_kep`),
  `exists_orthogonal_projections_sum_one_near`, and `exists_isometry_near_of_almost_isometry`.
- `Papers/arxiv_2303_02301/DirectSumStability.lean`, `MatrixStability.lean`,
  `WeakStabilityExamples.lean`: Corollary 9 (`isComputablyWeaklyStable_directSum`), Corollary 11
  (`isComputablyWeaklyStable_matrix`), computable weak stability of all five benchmark families
  in Examples 12 (`isComputablyWeaklyStable_freeGroup`,
  `isComputablyWeaklyStable_freeProjections`, `isComputablyWeaklyStable_finiteDim`,
  `isComputablyWeaklyStable_cuntz`, `isComputablyWeaklyStable_toeplitz`), and
  `section2_joint_nonvacuity_witness`.
- `Papers/arxiv_2303_02301/QuantumGames.lean`, `QuantumGamePoly.lean`,
  `QuantumComplexityDefs.lean`, `QuantumComplexity.lean`:
  `NonlocalGame`, Lemma 15 (`lemma_definable`), `ozawaBullet`, `GameMeasurement`, `GameStrategy`,
  `gameOperator`, `strategyValue`, `IsCommutingStrategy`, `IsDeltaOpAlmostCommutingPair`,
  `IsDeltaOpAlmostCommuting`, `commutingValue`, `deltaOpCommutingValue`, `EncodedNonlocalGame`,
  Definition 16 (`MIP_co`), Definition 17 (`MIP_co_delta_op`), Theorem 18
  (`rePred_of_mem_MIP_co_delta_op_of_locallyUniversal`, `rePred_of_mem_MIP_co_delta_op_of_kep`),
  and `section3_joint_nonvacuity_witness`.

Shared reusable C\*-algebra theory developed in `PaperLib/Analysis/CStarAlgebra/` (`namespace
PaperLib.CStarAlgebra`) covers corner C\*-algebras and perturbation of unitaries, projections,
partial isometries, and POVMs (`Perturbation.lean`), C\*-algebra ultraproducts and ultrapowers
(`Ultraproduct.lean`), universal unital C\*-algebras (`Universal.lean`), Cuntz algebras `𝒪_n` and
their simplicity (`Cuntz.lean`, `CuntzSimplicity.lean`), nuclearity and Kirchberg--Wassermann
exactness of `𝒪_n` (`Exactness.lean`), and local universality, separable Gelfand--Naimark
embeddings into `B(ℓ²(ℕ))`, and the Kirchberg Embedding Conjecture (`LocalUniversality.lean`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `PaperLib.CStarAlgebra.KirchbergEmbeddingConjecture` (the Kirchberg Embedding Problem asking
  whether `CuntzAlgebra 2` is locally universal) is passed as an explicit `Prop` hypothesis binder
  in `isExactCStarAlgebra_of_kep_of_simple_weaklyStable`, `isComputablePresentation_of_kep`, and
  `rePred_of_mem_MIP_co_delta_op_of_kep`.
