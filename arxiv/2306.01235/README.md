# Pseudocovering and digital covering spaces (`arXiv:2306.01235v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sang-Eon Han**, *"Pseudocovering and digital covering spaces"* (`arXiv:2306.01235v1`, math.GN, submitted 2023-06-01).

## Source & Attribution

- **Title**: *Pseudocovering and digital covering spaces*
- **Author(s)**: Sang-Eon Han
- **Copyright**: Copyright © 2023 Sang-Eon Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.01235 (`arXiv:2306.01235v1`); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, numbered equations, propositions, remarks, theorems, and corollaries in the compiled TeX manuscript (`main.tex`, Sections 1–4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorem axioms or open-conjecture assumptions. Digital images `(X, k(t, n))` are modeled on concrete lattice subsets $X \subseteq \mathbb{Z}^n$ (`0 < n`, `1 ≤ t ≤ n`) via `DigitalTopology.DigitalImage`.

## Module Architecture & Section Mapping

- `Papers.arxiv_2306_01235.Preliminaries` (Sections 1 & 2):
  - Eq. `(2.1)` & low-dimensional $k(t, n)$-adjacency values: `digitalAdjacencyNum_eq_sum_factorial`, `digitalImage_adj_iff_coords`, `lowDim_digitalAdjacencyNum_values`, `fullLatticeImage`, `fullLatticeImage_two_two_vs_one_four`.
  - Simple closed $k$-curves $SC_k^{n, l}$ ($n \ge 2$, $l \ge 4$): `scCurveImage`, `cycleGraph_adj_iff_int_mod`, `scCurveImage_connected`, `scFourCycleImage`, `scFiveCycle3DImage`, `scSixCycle2DImage`.
  - Unit digital $k$-neighborhoods $N_k(x, 1)$ (Eq. `(2.2)`): `digitalNbhd`, `digitalNbhd_def`, `mem_digitalNbhd_iff`, `digitalNbhd_eq_insert`.
  - Section 2 Proposition & Definition 1: `IsDigitalContinuous`, `isDigitalContinuous_iff_image_digitalNbhd`, `isDigitalContinuous_iff_image_isDigitalConnected`, `IsDigitalIso`, `IsSelfDigitalIso`.
- `Papers.arxiv_2306_01235.WeaklyLocalIso` (Section 3, Definitions 2–3 & Proposition 3.4 `(3.9)`):
  - Definition 2 (local $(k_0, k_1)$-isomorphisms and local $k_0$-isomorphisms): `IsLocalDigitalIso`, `isLocalDigitalIso_iff`, `isLocalDigitalIso_iff_induce`, `IsSelfLocalDigitalIso`.
  - Definition 3 (weakly local $(k_0, k_1)$-isomorphisms and $WL$-$k_0$-isomorphisms): `IsGraphWeaklyLocalDigitalIso`, `IsWeaklyLocalDigitalIso`, `isWeaklyLocalDigitalIso_iff`, `isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff`, `IsLocalDigitalIso.isWeaklyLocalDigitalIso`, `IsWeaklyLocalDigitalIso.isDigitalContinuous`, `IsWeaklyLocalDigitalIso.disjoint_digitalNbhd`, `IsSelfWeaklyLocalDigitalIso`.
  - Proposition 3.4 `(3.9)`: `iUnion_digitalNbhd_subset_preimage`, `biUnion_fibre_digitalNbhd_subset_preimage`.
- `Papers.arxiv_2306_01235.CoveringSpaces` (Sections 1, 3, and 4):
  - Definitions 4 & 5 and the revised pseudo-covering definition: `IsPseudoCovering`, `IsDigitalCovering`, `IsRevisedPseudoCovering`, `isRevisedPseudoCovering_iff_fibre`, `isPseudoCovering_iff_isDigitalCovering`.
  - Theorem 3.2: `IsDigitalCovering.isLocalDigitalIso`, `IsLocalDigitalIso.isDigitalCovering_of_surjective`, `isDigitalImage_connected_iff`, `isDigitalCovering_iff_isLocalDigitalIso`.
  - Equation `(1.1)` & Remark 3.1: `posIntLine`, `posIntLine_connected`, `posCycleWrapMap`, `posCycleWrapMap_surjective`, `isWeaklyLocalDigitalIso_posCycleWrapMap`, `not_isLocalDigitalIso_posCycleWrapMap`, `not_isPseudoCovering_posCycleWrapMap`.
  - Proposition 3.4 `(3.8)` & Corollary 3.5(1)–(3): `not_exists_preimage_digitalNbhd_eq_iUnion`, `not_forall_preimage_digitalNbhd_eq_iUnion`, `IsPseudoCovering.surjective_and_isWeaklyLocalDigitalIso`, `not_forall_surjective_wlIso_imp_isPseudoCovering`, `not_forall_surjective_wlIso_iff_isPseudoCovering`, `isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso`.
  - Section 4 Summary & Witnesses: `isRevisedPseudoCovering_iff_surjective_and_isWeaklyLocalDigitalIso`, `isRevisedPseudoCovering_posCycleWrapMap`, `IsDigitalCovering.isRevisedPseudoCovering`, `exists_isRevisedPseudoCovering_not_isDigitalCovering`, `isDigitalCovering_intLine_scFourCycle`, `finiteFiveLine`, `exists_finite_isRevisedPseudoCovering_not_isDigitalCovering`.
