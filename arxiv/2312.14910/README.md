# Versal Deformations: A Tool of Linear Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Andrii Dmytryshyn**, *"Versal deformations: A tool of linear algebra"*
(`arXiv:2312.14910v1`).

## Source & Attribution

- **Title**: *Versal deformations: A tool of linear algebra*
- **Author(s)**: Andrii Dmytryshyn
- **Copyright**: Copyright © 2023 Andrii Dmytryshyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.14910 (`arXiv:2312.14910v1`); arXiv math.RT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, examples, and algorithmic convergence results across Sections
1–5 of `arXiv:2312.14910v1` are formalized in Lean 4 inside `namespace Papers.arxiv_2312_14910`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without external
megatheorems or conditional hypotheses. Remarks 2.8 (lines 802–815), 3.3, and
4.3, which survey external literature and software tools for matrices, matrix
pencils, and bilinear/sesquilinear forms without stating new claims, are prose commentary only.

## Module Mapping

### Shared Jordan-Form Prerequisites (`PaperLib/LinearAlgebra/JordanNormalForm/`)

- `PaperLib/LinearAlgebra/JordanNormalForm/CanonicalData.lean`: upper-block matrix calculus on
  `Matrix.upperJordanBlock`, canonical Jordan form carrier `Matrix.JordanForm`, existence and
  rank-power uniqueness of the Jordan canonical form for split-spectrum and algebraically closed
  fields.
- `PaperLib/LinearAlgebra/JordanNormalForm/SegreBundle.lean`: distinct eigenvalues
  `Matrix.distinctEigenvalues`, block-size partitions `Matrix.eigenvalueBlockSizes`, Segre
  characteristics `Matrix.segreCharacteristic`, Jordan bundles `Matrix.jordanBundle`, and orbit
  decompositions.
- `PaperLib/LinearAlgebra/JordanNormalForm/Centralizer.lean`: rectangular Jordan–Sylvester
  equation `J_p(μ₁) X - X J_q(μ₂) = Y`, sparse zero-left/zero-down and upper/lower Toeplitz
  complements, and Arnold's sparse (`Matrix.JordanForm.arnoldSubmodule`) and Toeplitz
  (`Matrix.JordanForm.arnoldToeplitzSubmodule`) direct-sum complements to the commutator range
  `[J, ·]` together with the dimension identity `∑ min(k_p, k_q) = ∑ (2j - 1) k_j` (written
  `∑ (2j + 1) k_j` in zero-based `Fin` indexing).

### Paper Formalization (`Papers/arxiv_2312_14910/`)

- `Papers/arxiv_2312_14910/Deformation.lean` (**Section 2, Definitions 2.1–2.3; Section 3,
  Lemma 3.1**): holomorphic matrix deformations characterized by convergent multivariate monomial
  power series (`exists_hasSum_monomial_iff_analyticAt`, `Deformation`), equivalence and analytic
  pullback (`Deformation.Equivalent`, `Deformation.pullback`), versality and miniversality
  (`Deformation.IsVersal`, `Deformation.IsMiniversal`), similarity orbits, commutator tangent
  spaces, and commutants (`similarityOrbit`, `orbitTangentSpace`, `commutantSubmodule`), Neumann
  conjugation (`conj_one_sub_smul_eq`), Arnold's transversality criterion via the holomorphic
  inverse function theorem (`Deformation.isVersal_iff_orbitTangentSpace_sup_range_fderiv_eq_top`),
  and miniversal parameter count equal to orbit codimension (`Deformation.isMiniversal_iff`).
- `Papers/arxiv_2312_14910/JordanVersal.lean` (**Section 1, Equation (1.1), Examples 1.1–1.2;
  Section 2, Equation (2.1), Theorem 2.4, Examples 2.5–2.7**): Jordan canonical form over `ℂ`,
  perturbation discontinuity of the Jordan canonical form (`example1_discontinuous_jcf`) and
  escape from the Jordan bundle of `J_3(λ)` (`example2Matrix_notMem_jordanBundle_upperJordanBlock`),
  miniversality and local analytic similarity reductions for Arnold's sparse deformation
  (`isMiniversal_arnoldDeformation`, `exists_analytic_arnoldReduction`) and the Toeplitz
  miniversal deformation (`isMiniversal_arnoldToeplitzDeformation`,
  `exists_analytic_arnoldToeplitzReduction`), the `8 × 8` parameter-count verification of
  Example 2.5 (`finrank_arnoldSubmodule_example25JordanForm`), and explicit radical-free analytic
  similarity reductions for `J_2(0)` and `J_3(0)` (`example26_reduction`, `example27_reduction`).
- `Papers/arxiv_2312_14910/BundleCodim.lean` (**Section 3, Equation (3.1), Example 3.2**): orbit
  and bundle codimension (`orbitCodim`, `bundleCodim`), non-truncating bounds
  (`card_distinctEigenvalues_le_orbitCodim`), miniversal parameter formula
  (`bundleCodim_eq_miniversal_params_sub`), closed Jordan block-size formula
  (`bundleCodim_toMatrix_eq`), vanishing contribution of simple eigenvalues
  (`bundleCodim_summand_eq_zero_of_algMult_one`), and the family
  `A_q = J_3(λ₁) ⊕ J_1(λ₂) ⊕ ⋯ ⊕ J_1(λ_q)` of constant bundle codimension `2` and strictly
  increasing bundle dimension `(q + 2)^2 - 2` (`example32_bundle_codim_and_dim`).
- `Papers/arxiv_2312_14910/BundleClosure.lean` (**Section 4, Theorem 4.1 & codimension
  monotonicity**): Frobenius-norm closure characterizations of orbits and bundles
  (`mem_closure_similarityOrbit_iff`, `mem_closure_jordanBundle_iff`), invariance of
  `arnoldSubmodule` under injective eigenvalue replacement (`arnoldSubmodule_replaceEigenval`),
  bundle-closure invariance (`mem_closure_jordanBundle_of_mem_jordanBundle`,
  `jordanBundle_subset_closure_iff`), codimension monotonicity under orbit and bundle closures
  (`orbitCodim_le_of_mem_closure_similarityOrbit`,
  `bundleCodim_le_of_mem_closure_jordanBundle`), and a `7 × 7` counterexample showing strict
  codimension inequality is not sufficient for orbit or bundle closure
  (`exists_strict_codim_not_mem_closure`).
- `Papers/arxiv_2312_14910/BundleClosureExamples.lean` (**Section 4, Example 4.2, Figure 1**):
  `9`-parameter Arnold miniversal deformation of `J_3(λ) ⊕ J_2(λ)`
  (`isMiniversal_example42Deformation`) and explicit similarity conjugations and closure
  derivations for the three single-parameter specialization branches `J_5(λ)`,
  `J_4(λ) ⊕ J_1(λ)`, and `J_1(λ₁) ⊕ J_1(λ₂) ⊕ J_1(λ₃) ⊕ J_2(λ)` (`example42_case_delta4`,
  `example42_case_delta5`, `example42_case_delta1`).
- `Papers/arxiv_2312_14910/CompanionLinearization.lean` (**Section 5, Equation (5.1) & structured
  versality**): block companion linearization `companionLinearization` of a monic matrix polynomial
  `evalMonicMatrixPoly`, eigenvalue equivalence (`mem_distinctEigenvalues_companionLinearization_iff`),
  structured/unstructured block-row split (`structuredPart`, `unstructuredPart`), minimum
  Frobenius-norm least-squares Sylvester solver (`sylvesterMinNormSolve`), versality of the
  `d n^2`-parameter structured polynomial perturbation (`isVersal_companionStructuredDeformation`),
  non-miniversality when `d ≥ 1` and `n ≥ 2`
  (`exists_not_isMiniversal_companionStructuredDeformation`), and local analytic similarity
  reduction (`exists_analytic_companionStructuredReduction`).
- `Papers/arxiv_2312_14910/StructuredPerturbation.lean` (**Section 5, Algorithm 5.1**): iterative
  similarity step and sequence (`algStep`, `algIter`) using `sylvesterMinNormSolve`, exact step and
  similarity equations (`algStep_equation`, `algIter_similarity`), quadratic residual identity and
  contraction (`unstructuredPart_algStep_eq`, `norm_unstructuredPart_algStep_le`), and finite
  termination with `‖E_k^u‖_F < tol` for arbitrary `tol > 0` (`algIter_terminates`).
