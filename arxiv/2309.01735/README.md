# The Dijkgraaf--Witten Invariant as a Partial Case of the Photography Method (`arXiv:2309.01735`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a partial case of the photography method"* (`arXiv:2309.01735`, `DW-photography-3.tex`, `Pachner.pdf`, `Pachner2.pdf`).

## Formalization Notes

Source: Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a partial case of the photography method"* (`arXiv:2309.01735`, `DW-photography-3.tex`, `Pachner.pdf`, `Pachner2.pdf`).

All results of the paper are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor typographical/sign discrepancies in the compiled TeX refuted by explicit standard-Lean-axioms counterexamples and repaired cleanly as stated below.

### 1. Pachner 2-3 Caption Tetrahedron Label (`DW-photography-3.tex:571`)

- **Compiled text (`DW-photography-3.tex:571`, `fig:Pachner`)**:
  > *"Pachner 2-3 moves. The tetrahedra 0134 and 1234 on the left becomes the tetrahedra 0123, 1234, and 0124 on the right."*
- **Note**: On the right-hand side, `1234` is a typographical slip for `0234`. The proof text (`DW-photography-3.tex:609`) and Figure 1 (`Pachner.pdf`, which adjoins the interior edge `0-2`) use `{0123, 0124, 0234}`. With `1234` in place of `0234`, the two sides do not share the same simplicial boundary for any choice of orientation signs on the left and integer coefficients on the right (the boundary face `{0, 3, 4}` has coefficient `±1` on `{0134, 1234}` and coefficient `0` on `{0123, 1234, 0124}`).
- **Disproof theorem (`0` `sorry`, standard Lean axioms)**:
  `Papers.arxiv_2309_01735.not_caption_pachner23_boundary_eq` (`Papers/arxiv_2309_01735/PhotographyMethod.lean`).
- **Formalization**:
  `Papers.arxiv_2309_01735.pachner23_boundary_eq` proves exact boundary matching `∂([0134] + [1234]) = ∂([0234] + [0124] - [0123])` matching `DW-photography-3.tex:609`, and `Papers.arxiv_2309_01735.IsPachner23Move` / `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_eq_of_isPachner23Move` (`Papers/arxiv_2309_01735/Pachner23Coloring.lean`, `Pachner23Invariance.lean`) prove full Pachner 2-3 state-sum invariance using `{0123, 0124, 0234}`.

### 2. Sign-Omitted 3-Cocycle Displays (`DW-photography-3.tex:609-612`)

- **Compiled text (`DW-photography-3.tex:609-612`)**:
  While describing the cocycle identities *"up to a sign"*, lines 610 and 612 write the additive 2-3 and 1-4 equations literally without orientation signs:
  - Line 610: `α[g|h|k] + α[gh|k|l] + α[g|h|kl] = α[g|hk|l] + α[h|k|l]`
  - Line 612: `α[g|h|k] = α[g|h|kl] + α[gh|k|l] + α[g|hk|l] + α[h|k|l]`
- **Note**: For an additive 3-cocycle satisfying the $n$-cocycle equation (Section 2, `DW-photography-3.tex:546-549`) valued in a general additive abelian group (both for finite groups `G` and for signed Euclidean 3-volume `signedVolumeCocycle 3`), the alternating signs from the coboundary relation are required: `α[g|hk|l]` and `α[h|k|l]` carry the same sign as `α[g|h|k]` in the 2-3 move and appear with minus signs on the right-hand side of the 1-4 move. On finite `G = Multiplicative (ZMod 2)` with `M = ℤ`, the elementary 3-coboundary `dβ` of `β(1, 0) = 1` violates both literal displays (`2 = 0` and `-1 = 1`), and on `signedVolumeCocycle 3` taking `(g, h, k, l) = (e₀, e₁, e₂, 0)` (for 2-3) or `(e₀, e₁, 0, e₂)` (for 1-4) evaluates the literal sign-omitted displays to `1/3 = 0`.
- **Counterexample theorems (`0` `sorry`, standard Lean axioms)**:
  `Papers.arxiv_2309_01735.not_forall_addGroupCocycle_three_unsigned_pachner23_eq`, `Papers.arxiv_2309_01735.not_forall_addGroupCocycle_three_unsigned_pachner14_eq` (strengthened over `[Group G] [Fintype G] [AddCommGroup M]`), `Papers.arxiv_2309_01735.signedVolumeCocycle_three_unsigned_pachner23_counterexample`, and `Papers.arxiv_2309_01735.signedVolumeCocycle_three_unsigned_pachner14_counterexample` (`Papers/arxiv_2309_01735/CocycleAndVolume.lean`).
- **Adjusted formulations**:
  - 2-3 move (`isAddGroupCocycle_three_pachner23_eq`, `isGroupCocycle_three_pachner23_eq`):
    `α[g|h|k] + α[g|hk|l] + α[h|k|l] = α[gh|k|l] + α[g|h|kl]`
    (and multiplicative product counterpart).
  - 1-4 move (`isAddGroupCocycle_three_pachner14_eq`, `isGroupCocycle_three_pachner14_eq`):
    `α[g|h|k] = α[g|h|kl] - α[g|hk|l] + α[gh|k|l] - α[h|k|l]`
    (and multiplicative counterpart).

## Source & Attribution

- **Title**: *The Dijkgraaf-Witten invariant is a partial case of the photography method*
- **Author(s)**: Vassily Olegovich Manturov
- **Copyright**: Copyright © 2023 Vassily Olegovich Manturov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.01735 (`arXiv:2309.01735v2`); arXiv math.GT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, constructions, and joint witnesses are proved in full with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every compiled mathematical result of `DW-photography-3.tex` (and Figures 1--2 in `Pachner.pdf` and `Pachner2.pdf`), built directly on canonical shared simplicial complex, pseudomanifold, orientability, chain-complex, Euclidean simplex-volume, and group-cohomology types:

- **Section 2**: Inhomogeneous group $n$-cocycles (`IsGroupCocycle`, `IsAddGroupCocycle`), equivalence with Mathlib's `inhomogeneousCochains.d`, flat $G$-colorings on oriented edges (`FlatColoring`), $n$-simplex weights `simplexWeight`, Boltzmann weights `boltzmannWeight`, the state sum `dijkgraafWittenStateSum` on oriented closed $n$-pseudomanifolds, and exact evaluation $|G|^{-1}$ on standard spheres `standardSuccSimplexBoundary (n + 2)`.
- **Section 3 (Lemma 3.1, Theorem 3.2)**: Signed Euclidean $n$-volume `signedSimplexVolume` (matching Mathlib's `Affine.Simplex.volume` in absolute value), vanishing of the alternating sum of signed facet volumes for projections $\mathbb{R}^{n+1} \to \mathbb{R}^n$ of $(n+1)$-simplices (`signedVolume_projected_simplex_boundary_sum_eq_zero`, with the $n = 2$ quadrilateral case `signedArea_projected_tetrahedron_eq_zero`), the additive group $n$-cocycle `signedVolumeCocycle`, invariance of `dijkgraafWittenStateSum` under general stellar $(1, m+2)$ moves (`IsPachnerOneSuccMove` with arbitrary vertex-order placement `e : ι₁ ↪o ι₂` and apex `w ∉ Set.range e`), 3-dimensional Pachner 1-4 moves (`IsPachner14Move`, instantiated by concrete stellar subdivision `stellarSubdivisionComplex` and shown to preserve strong, closed weak, and orientable 3-pseudomanifolds and fundamental chains), 3-dimensional Pachner 2-3 moves (`IsPachner23Move` with arbitrary distinct bipyramid poles `p ≠ q : Fin 5`), arbitrary bijective vertex relabeling (`IsRelabeled` along any `e : ι₁ ≃ ι₂`, preserving closedness `K₁.outBoundary ℤ 3 c₁ = 0 ↔ K₂.outBoundary ℤ 3 c₂ = 0` and leaving `dijkgraafWittenStateSum` invariant on closed 3-chains), multi-step `Pachner3Equiv`, Theorem 3.2 `dijkgraafWitten_is_partial_case_of_photography_method`, and joint closed orientable strong 3-pseudomanifold realizations (`pachner14_witness_on_sphere3`, `pachner23_witness_on_octahedralSphere3`) evaluated on the nontrivial Type-I cocycle `zmodTwoTypeICocycle`.

Two minor typographical/sign discrepancies in the compiled TeX are shown not to hold as stated via counterexample and repaired cleanly; see `## Formalization Notes` (`DW-photography-3.tex:571` caption label `1234` vs `0234`, and `DW-photography-3.tex:609-612` sign-omitted 3-cocycle displays refuted via `signedVolumeCocycle 3`).

## Module Map

- `Papers/arxiv_2309_01735/CocycleAndVolume.lean`: Group $n$-cocycles, Mathlib group-cohomology bridge, signed Euclidean simplex volume and Lemma 3.1, signed-volume cocycle, Pachner 2-3 / 1-4 3-cocycle identities, signless-display refutations, and `zmodTwoTypeICocycle`.
- `Papers/arxiv_2309_01735/StateSum.lean`: Flat $G$-colorings, `simplexWeight`, coboundary product cancellation, `boltzmannWeight`, `dijkgraafWittenStateSum`, and standard sphere state-sum evaluation.
- `Papers/arxiv_2309_01735/Pachner14Invariance.lean`: General stellar $(1, m+2)$ and 3D Pachner 1-4 moves (arbitrary vertex-order embedding `e : ι₁ ↪o ι₂` and apex `w ∉ Set.range e`), coloring fiber bijection `FlatColoring K₂ G ≃ FlatColoring K₁ G × G`, and state-sum invariance.
- `Papers/arxiv_2309_01735/Pachner23Coloring.lean`: Pachner 2-3 move specification `IsPachner23Move` (arbitrary distinct bipyramid poles `p, q : Fin 5`) and flat-coloring bijection `pachner23FlatColoringEquiv`.
- `Papers/arxiv_2309_01735/Pachner23Invariance.lean`: Boltzmann weight preservation and state-sum invariance under Pachner 2-3 moves.
- `Papers/arxiv_2309_01735/RelabelingInvariance.lean`: Order-preserving (`IsOrderRelabeled`) and arbitrary bijective (`IsRelabeled`) vertex-relabeling invariance of flat colorings, closedness of oriented 3-chains, Boltzmann weights, and `dijkgraafWittenStateSum`.
- `Papers/arxiv_2309_01735/StellarSubdivision.lean`: Lift of `PreAbstractSimplicialComplex.stellarSubdivision` to `AbstractSimplicialComplex (WithTop ι)`, purity, chain construction, and `IsPachnerOneSuccMove` / `IsPachner14Move` bridge.
- `Papers/arxiv_2309_01735/StellarPseudomanifold.lean`: Proofs that `stellarSubdivisionComplex` preserves `IsWeakPseudomanifold`, `IsClosedWeakPseudomanifold`, `IsPseudomanifold`, `IsFundamentalChain`, and `IsOrientablePseudomanifold`.
- `Papers/arxiv_2309_01735/OctahedralSphere23.lean`: Explicit closed orientable strong 3-pseudomanifold realization (`octahedralSphere3` $\leftrightarrow$ `octahedralSphere3After23`) of a Pachner 2-3 move on `Fin 6` with exact state-sum evaluation $|G|^{-1}$.
- `Papers/arxiv_2309_01735/PhotographyMethod.lean`: Multi-step `Pachner3Equiv` (Pachner 2-3, Pachner 1-4, and arbitrary relabeling on closed 3-chains), Theorem 3.2 (`dijkgraafWitten_is_partial_case_of_photography_method`), Figure 1 caption formalization note disproof and sharp boundary repair, and joint 1-4 / 2-3 witnesses.
- `## Formalization Notes`: Formalized discrepancies, disproof theorems, and adjusted formulations.
