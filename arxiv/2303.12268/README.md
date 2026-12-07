# Formalization of `arXiv:2303.12268`: *Rationality of holomorphic vertex operator algebras*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Rationality of holomorphic vertex operator algebras*
- **Author(s)**: Masahiko Miyamoto
- **Copyright**: Copyright © 2024 Masahiko Miyamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.12268 (`arXiv:2303.12268v3`); DOI: https://doi.org/10.1016/j.jalgebra.2024.06.036; Journal of Algebra (Rank #77)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems in
`main.tex` (`arXiv:2303.12268`, Sections 1–3) **unconditionally under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom
axioms, and zero imported `megatheorem`s.

All definitions and theorems are stated on canonical formal vertex operator algebra carriers
(`TauCeti.FormalVertexAxioms`, `TauCeti.FormalVertexModule`, `IsConformalVector`,
`IsGradingRestricted`, `IsCftType`, `IsHolomorphic`, `IsRational`, `IsUnitary`,
`ZhuAlgebra`, `inducedModule`, and `simpleInducedModule`), and Theorem 1 is instantiated on a
concrete unitary holomorphic CFT-type vertex algebra witness `(ℂ, 0)`.

## Section-to-Module Mapping

| Source section & item | Module | Key declarations |
|:--- |:--- |:--- |
| §2 Definition 1 & bilinear-to-Hermitian criterion | `Papers/arxiv_2303_12268/UnitaryExtension.lean` | `sesquilinearOfBilin`, `isUnitary_sesquilinearOfBilin_iff` |
| §2 Definition 2 (vacuum-like vectors & splitting) | `Papers/arxiv_2303_12268/UnitaryExtension.lean` | `exists_section_iff_exists_isCompl_ker`, `exists_genEigenspace_preimage_vacuum` |
| §2 Proposition 1 (nilpotency of $u_{(0)}$) | `Papers/arxiv_2303_12268/UnitaryExtension.lean` | `extensionVector`, `extensionVector_ne_zero`, `extensionVector_mem_weight_one`, `extensionVector_locallyNilpotent`, `nonSplit_extension_weight_one_nilpotent` |
| §2 Heisenberg vector & Proposition 2 (non-holomorphicity) | `Papers/arxiv_2303_12268/UnitaryExtension.lean` | `extensionVector_mem_center_weight_one`, `exists_heisenbergVector_of_nonSplit_extension`, `unitary_heisenberg_decomposition_of_nilpotent`, `unitary_nonSplit_extension_heisenberg_decomposition`, `not_isHolomorphic_of_nonSplit_extension` |
| §2 Lemma 1 & §3 Lemma 3 (Jacobson complement) | `Papers/arxiv_2303_12268/JacobsonSemisimple.lean` | `isUnit_one_sub_of_mem_jacobson`, `not_exists_mem_jacobson_smul_eq`, `eq_jacobson_of_isCompl_quotient` |
| §3 Lemma 2 (core: $\ker(\mathrm{zhuVacuumEval}) = 0$) | `Papers/arxiv_2303_12268/JacobsonSemisimple.lean` | `zhuVacuumEval`, `ker_zhuVacuumEval_eq_bot_of_isSemisimpleRing`, `isDirectSumOfCopies_of_ker_zhuVacuumEval_eq_bot`, `isCompletelyReducible_of_ker_zhuVacuumEval_eq_bot`, `isRationalIn_of_ker_zhuVacuumEval_eq_bot` |
| §2–§3 Holomorphic Zhu kernel & unconditional Lemma 2 | `Papers/arxiv_2303_12268/HolomorphicZhu.lean` | `ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic`, `isDirectSumOfCopies_of_isSemisimpleRing_of_isHolomorphic`, `isRational_of_isSemisimpleRing_of_isHolomorphic`, `jacobson_ne_bot_of_isHolomorphic_not_isRational` |
| §3 Proposition 3 setup ($\Phi_\omega$, indecomposability, Dixmier) | `Papers/arxiv_2303_12268/HolomorphicZhu.lean` | `IsIndecomposable`, `isIndecomposable_of_nonSplit_extension`, `vacuumEvalLift`, `conformalEndoLift`, `ncoeff_one_conformal_inducedModuleGrad_eq`, `conformalEndoLift_mem_generatedJacobson`, `exists_scalar_of_hom_irreducible_of_rank_le_aleph0` |
| §3 Proposition 3 (`u \in V \cdot J(A(V))` case) | `Papers/arxiv_2303_12268/PropositionThree.lean` | `isSubmodule_sSup`, `mem_sSup_of_nonempty_chain`, `mem_grad_zero_of_ncoeff_one_mem_grad_zero`, `nonSplit_extension_case_mem` |
| §3 Proposition 3 | `Papers/arxiv_2303_12268/Rationality.lean` | `exists_nonSplit_selfExtension_of_jacobson_ne_bot`, `nonsplit_extension_of_isHolomorphic_not_isRationalIn`, `nonsplit_extension_of_isHolomorphic_not_isRational` |
| §1 & §3 Theorem 1 & witness | `Papers/arxiv_2303_12268/Rationality.lean` | `jacobson_eq_bot_of_isUnitarilyHolomorphic`, `isRationalIn_of_isUnitarilyHolomorphic`, `isRational_of_isUnitarilyHolomorphic`, `isDirectSumOfCopies_of_isUnitarilyHolomorphic`, `unitary_holomorphic_rational_zero_derivation_complex_witness` |
