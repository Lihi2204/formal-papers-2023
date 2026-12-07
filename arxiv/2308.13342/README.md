# The Critical Group of a Combinatorial Map (`arXiv:2308.13342`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Criel Merino, Iain Moffatt, and Steven Noble, *The critical group
of a combinatorial map* (*Combinatorial Theory* 5(3), 2025, `arXiv:2308.13342v2`), proved end-to-end
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with **0 `sorry`s** and
**0 custom axioms**.

## Mathematical Overview

Given a finite graph `G`, its classical critical group (also known as the Jacobian, Picard, or
sandpile group) `K(G)` is a finite abelian group of order equal to the number of spanning trees of
`G`, admitting three equivalent descriptions: the cokernel of the reduced Laplacian `Δ^q(G)`, the
cokernel of the signed cycle--cocycle matrix `M(G⃗, T)` relative to a spanning tree `T`, and the
group of critical configurations of the chip-firing (dollar) game on `G`.

Merino, Moffatt, and Noble introduce and develop the **critical group `K(M)` of a combinatorial
map** `M = [σ, α, φ]` (a cellularly embedded graph in a closed orientable surface, represented by a
dart rotation `σ`, fixed-point-free edge-reversal involution `α`, and face permutation `φ` with
`σ φ α = 1`, together with an empty-dart stipulation representing an isolated vertex). In the
topological setting, **spanning quasi-trees** (spanning submaps having a single face, equivalently
subsets `T ⊆ E(M)` whose Chmutov partial dual `M^T` is a one-vertex **bouquet**) take the place of
spanning trees.

For a connected map `M` with edge orientation `ω` and spanning quasi-tree `T`, the skew-symmetric
**interlace matrix** `A(M, ω, T)` records the signed cyclic interlacing `(e⁺ f⁺ e⁻ f⁻)` vs.
`(e⁺ f⁻ e⁻ f⁺)` along the single vertex cycle of `M^T`. The critical group of `M` is defined as the
integer cokernel `ℤ^{E(M)} / ⟨A(M, ω, T) + I⟩` (and as the direct product across connected
components when `M` is disconnected). This package formalizes the complete theory across all nine
sections of the paper:

1. **Combinatorial maps, Chmutov partial duality, and spanning quasi-trees (§2)**: vertex, edge,
   face, Euler characteristic, and genus formulas; partial duality `(M^A)^B = M^{A Δ B}`, geometric
   duality `M^* = M^E`, and surface mirror `M⁻`; induced submaps via first-return permutations; and
   the characterization `T` is a spanning quasi-tree of `M` iff `M^T` is a bouquet iff `E \ T` is a
   spanning quasi-tree of `M^*`.
2. **Well-definedness, bouquet genus, Bouchet invertibility, and duality invariance (§3--§4)**:
   - Bouquet genus formula `2 g(B) = rank_ℝ A(B)`.
   - Bouchet's bouquet theorem: `B` is a quasi-tree iff `A(B)` is invertible over `ℤ`, with
     `A(B)⁻¹ = A(B^*)`.
   - Principal unimodularity of `A(M, ω, T)` and `{0, 1}` principal minors `det(A(B)[X])`.
   - Two-edge partial-dual skew-pivot identity `A(B^{e,f}) = skewPivot A(B) e f` and unimodular
     equivalence of `A(B) + I` and `A(B^{e,f}) + I`, yielding independence of `K(M)` from `ω` and
     `T`, invariance under partial and geometric duality `K(M^A) ≃+ K(M)`, and invariance under
     surface orientation reversal `K(M⁻) ≃+ K(M)`.
3. **Plane specialization and topological perturbation (§5)**: for a spanning tree `T` of the
   underlying abstract multigraph `G`, the `T`-rows of `A(M, ω, T) + I` coincide with the signed
   fundamental cocycle vectors of `G`. When `M` is plane, `A(M, ω, T) + I = M(G⃗, T)` and
   `K(M) ≃+ K(G)`. For general genus, Schur elimination gives `K(M) ≃+ ℤ^{E \ T} / ⟨Bᵀ B + D' + I⟩`
   where `B` is the graphic fundamental cocycle block and `D' = A(M, ω, T)[E \ T]` is skew-symmetric
   and principally unimodular; row supports realize Bouchet's delta-matroid fundamental circuits.
4. **Quasi-tree enumeration, group order, Hurwitz stability, and bicycle spaces (§6)**:
   - Reversed characteristic polynomial identity `t^{|E|} P_{A(B)}(t⁻¹) = ∑_T t^{2 g(T)}` for
     bouquets (and for feasible sets of general skew-symmetric PU matrices / regular
     delta-matroids).
   - **Matrix--Quasi-tree Theorem**: `det(A(M, ω, T) + I) = spanningQuasiTreeCount M`, so
     `|K(M)| = spanningQuasiTreeCount M`, and `K(M) ≃+ K(G)` iff `M` is plane.
   - Counterexample showing `K(M)` is not determined by the regular delta-matroid `D(A(M, T))`: two
     6-edge bouquets with identical binary interlace matrices and identical spanning quasi-tree sets
     having `K(B₁) ≃+ ℤ/3ℤ × ℤ/6ℤ` and `K(B₂) ≃+ ℤ/18ℤ`.
   - **Weighted Matrix--Quasi-tree Theorems** and **Hurwitz stability** of the multivariate
     generating polynomial `Q(M)` over `ℂ`.
   - **Bicycle space `B₂(M)`** and **Berman's divisibility theorem**: `|B₂(M)|` divides
     `spanningQuasiTreeCount M` (along with the classical graph bicycle divisibility theorem).
5. **Directed medial graph Laplacian and intrinsic edge chip-firing (§7--§8)**:
   - Explicit dart-difference isomorphism `K(M) ≃+ K_Δ(M) = (ℤ^m ∩ 1^⊥) / ⟨Δ(M⃗(M))⟩`, combining
     Bouchet's spanning-quasi-tree / Euler-tour bijection on the 2-in-2-out directed medial graph
     `M⃗(M)`, the Tutte--Smith 2-regular BEST bijection, and the Directed Matrix--Tree Theorem.
   - Complete formalization of chip-firing on loopless undirected graphs, strongly connected
     Eulerian directed graphs (unique stabilization, recurrent / once-firing equivalence, unique
     critical state per Laplacian coset), and the intrinsic edge chip-firing game on combinatorial
     maps (`CriticalMapEdgeGroup M hM q ≃+ mapCriticalGroup M`).
6. **Worked examples and infinite bouquet family (§2--§3, §6--§9)**: concrete verification of the
   running 4-edge torus example, toroidal embeddings of `K_5`, `K_{3,3}`, the Petersen graph, `K_7`,
   and the Heawood graph, and the general `m`-edge pairwise-interlaced bouquet `ℕ_m` (`m ≥ 1`) with
   `K(ℕ_m) ≃+ (ℤ/2ℤ)^{m-1}`, `spanningQuasiTreeCount ℕ_m = 2^{m-1}`, and partial-dual vertex bound
   `mapVertexCount (ℕ_m^A) ≤ 2`.

## Open Question (§9, p. 30)

At the end of Section 9, the authors pose the open question of whether every finite abelian group
arises as the critical group of some non-separable combinatorial map (illustrated by
`K(ℕ_3) ≃+ ℤ/2ℤ × ℤ/2ℤ`, formalized as `mapCriticalGroup_pairwiseInterlacedBouquet_three_equiv`,
which cannot occur as the classical critical group of any 2-connected abstract graph). Because this
is an unresolved open question rather than a claimed theorem, the concrete witness `ℕ_3` is proved
in full while the open existence question is recorded here.

## TeX-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2308_13342`.

| Paper item | Module | Main Lean declaration(s) |
|---|---|---|
| §2.1 Theorem 2.1: Reduced Laplacian & Kirchhoff Matrix--Tree Theorem | `ClassicalCriticalGroupExt` | `zeroSumCokernel_weightedLaplacian_equiv_reducedLaplacian`, `matrixTreeTheorem_reducedLaplacian`, `matrixTreeTheorem_reducedLaplacian_of_connected` |
| §2.1 Cycle--cocycle planar orthogonality | `ClassicalCriticalGroup` | `dotProduct_signedFundCocycleVec_signedFundCycleVec`, `signedFundCycleVec_apply_eq_neg_signedFundCocycleVec`, `mem_fundamentalCycle_iff_mem_fundamentalCocycle` |
| §2.1 Theorem 2.2: Classical critical group equivalences & loop deletion | `ClassicalCriticalGroup`, `ClassicalCriticalGroupExt` | `classicalCriticalGroup`, `classicalCriticalGroupEquivReducedLaplacian`, `classicalCriticalGroupEquivCycleCocycle`, `classicalCriticalGroupDeleteLoopsEquiv`, `classicalCriticalGroupEquivPiConnectedComponent` |
| §2.1 Theorem 2.3: Classical critical group order | `ClassicalCriticalGroupExt` | `natCard_classicalCriticalGroup_eq_spanningTreeCount`, `natCard_classicalCriticalGroup_eq_prod` |
| §2.2 Combinatorial maps, Euler genus, partial/Chmutov duals, submaps | `CombinatorialMap`, `MapGraph` | `emptyMap`, `mapVertexCount`, `mapFaceCount`, `mapGenus`, `two_mul_mapGenus_eq`, `partialDual`, `chmutovDual`, `mirrorMap`, `inducedSubmap`, `underlyingGraph`, `MapOrientation` |
| §2.2 Proposition 2.5: spanning quasi-tree characterizations | `CombinatorialMap` | `IsSpanningQuasiTree`, `isSpanningQuasiTree_iff_isCyclicPerm`, `isSpanningQuasiTree_iff_isBouquet_partialDual`, `isSpanningQuasiTree_partialDual_symmDiff_iff`, `spanningQuasiTreeCount_partialDual` |
| §2.2 Example 2.6 | `MapGraph` | `exampleMap1`, `invariants_exampleMap1`, `spanningQuasiTrees_exampleMap1`, `spanningQuasiTreeCount_exampleMap1`, `rot_partialDual_exampleMap1_c`, `rot_partialDual_exampleMap1_abc`, `isBouquet_partialDual_exampleMap1` |
| §2.3 Smith normal form, unimodular cokernels, skew-symmetric minors & PU matrices | `MatrixPivot`, `SkewPivot` | `rowCokernel`, `exists_smith_rowCokernel`, `natCard_rowCokernel_of_det_ne_zero`, `det_eq_zero_of_skewSymm_odd`, `det_nonneg_of_skewSymm`, `IsPrincipallyUnimodular`, `skewPivot` |
| §3 Definition 3.1: interlace matrix `A(G, T)` & bouquet `A(B)` | `InterlaceMatrix` | `interlaceEntry`, `interlaceMatrix`, `bouquetInterlaceMatrix`, `interlaceEntry_eq_dartInterval_diff` |
| §3 Proposition 3.2: induced submap principal submatrix | `InterlaceMatrix` | `bouquetInterlaceMatrix_submap_eq` |
| §3 Lemma 3.3: partial-dual interlace matrix `A(G^T) = A(G, T)` | `InterlaceMatrix` | `bouquetInterlaceMatrix_partialDual` |
| §3 Theorem 3.4: independence of `ℤ^m / ⟨A(G, T) + I⟩` from `ω` and `T` | `MapCriticalGroup` | `rowSpan_interlaceMatrix_add_one_eq`, `rowCokernelInterlaceAddOneEquiv` |
| §3 Definition 3.5: critical group `K(G)` of a combinatorial map | `MapCriticalGroup` | `interlaceRowSpan`, `mapCriticalGroup`, `mapCriticalGroupEquivInterlaceCokernel`, `mapCriticalGroupEquivPiComponent`, `Iso.mapCriticalGroupEquiv` |
| §3 Example 3.6 | `Examples` | `interlaceMatrix_exampleMap1_c`, `interlaceMatrix_exampleMap1_abc`, `skewPivot_interlaceMatrix_exampleMap1_c`, `mapCriticalGroup_exampleMap1_equiv` |
| §4 Theorem 4.1: bouquet genus `g(B) = r(A(B)) / 2` | `BouquetGenus` | `rank_bouquetInterlaceMatrix_eq_two_mul_mapGenus`, `mapGenus_eq_half_rank_bouquetInterlaceMatrix` |
| §4 Theorem 4.2: Bouchet invertibility & `A(B)⁻¹ = A(B^*)` | `BouquetGenus` | `det_bouquetInterlaceMatrix_ne_zero_iff_isQuasiTree`, `isQuasiTree_iff_isUnit_det_bouquetInterlaceMatrix`, `bouquetInterlaceMatrix_mul_chmutovDual`, `inv_bouquetInterlaceMatrix_eq_chmutovDual` |
| §4 Corollary 4.3: `A(G, T)` is principally unimodular | `BouquetGenus` | `isPrincipallyUnimodular_bouquetInterlaceMatrix`, `isPrincipallyUnimodular_interlaceMatrix` |
| §4 Corollary 4.4: `det(A(B)[X]) ∈ {0, 1}` | `BouquetGenus` | `det_finsetSubmatrix_bouquetInterlaceMatrix` |
| §4 Lemma 4.5 & Lemma 4.6: dart-word splice & quasi-tree step connectivity | `BouquetPivot` | `walkNewTree_formPerm`, `rot_partialDual_symmDiff_pair_of_formPerm`, `isSpanningQuasiTree_symmDiff_pair_iff` |
| §4 Lemma 4.7: `A(B^{e,f}) = A(B) * {e, f}` | `BouquetPivot` | `bouquetInterlaceMatrix_partialDual_pair`, `interlaceMatrix_symmDiff_pair_eq_skewPivot` |
| §4 Lemma 4.8: Smith / cokernel invariance of `A(B) + I` under `{e, f}` | `MapCriticalGroup`, `SkewPivot` | `exists_unimodular_mul_bouquetInterlacePivot_add_one`, `rowCokernelBouquetInterlacePivotEquiv`, `rowCokernelSkewPivotAddOneEquiv` |
| §4 Theorem 4.9: partial & geometric dual invariance `K(G^A) ≃+ K(G)` | `MapCriticalGroup` | `mapCriticalGroupPartialDualEquiv`, `mapCriticalGroupChmutovDualEquiv` |
| §4 Theorem 4.10: surface mirror invariance `K(G⁻) ≃+ K(G)` | `MapCriticalGroup` | `mapCriticalGroupMirrorMapEquiv` |
| §5 Lemma 5.1: tree rows of `A(G, T) + I` equal fundamental cocycles | `MapCriticalGroup` | `interlaceMatrix_add_one_row_eq_signedFundCocycleVec` |
| §5 Theorem 5.3: plane map `K(G) ≃+ K(underlyingGraph G)` | `MapCriticalGroup` | `IsPlaneMap.interlaceMatrix_add_one_eq_signedCycleCocycleMatrix`, `IsPlaneMap.mapCriticalGroupEquivClassical` |
| §5 Remark (Bouchet fundamental circuit row supports) | `MapCriticalGroup` | `bouchetFundCircuitPair`, `bouchetFundCircuitPair_spec` |
| §5 Proposition 5.5: classical Schur presentations `I + B Bᵀ` and `Bᵀ B + I` | `ClassicalCriticalGroup`, `ClassicalCriticalGroupExt` | `rowCokernelSignedCycleCocycleEquivRight`, `rowCokernelSignedCycleCocycleEquivLeft`, `classicalCriticalGroupEquivSchurRight`, `classicalCriticalGroupEquivSchurLeft` |
| §5 Lemma 5.6 & Theorem 5.7: `K(G) ≃+ ℤ^{E \ T} / ⟨Bᵀ B + D' + I⟩` | `MapCriticalGroup` | `interlaceMatrix_add_one_submatrix_sumCompl`, `reducedIncidence_cotree_eq_tree_mul_block`, `mapCriticalGroupEquivPerturbedCokernel` |
| §6 Theorem 6.1 & Remark 6.6: genus-enumerating `charpoly` | `QuasiTreeEnumeration` | `charpolyRev_bouquetInterlaceMatrix`, `reverse_charpoly_bouquetInterlaceMatrix`, `pow_edgeCount_mul_eval_inv_charpoly_bouquet`, `pow_card_mul_eval_inv_charpoly_of_pu` |
| §6 Example 6.2 | `Examples` | `example62_partialDual_c`, `example62_partialDual_abc` |
| §6 Theorem 6.3: Matrix--Quasi-tree Theorem | `QuasiTreeEnumeration` | `det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount`, `IsPlaneMap.det_interlaceMatrix_add_one_eq_spanningTreeCount` |
| §6 Theorem 6.4 & Corollary 6.5: `|K(G)|` & plane converse | `QuasiTreeEnumeration` | `natCard_mapCriticalGroup_eq_spanningQuasiTreeCount`, `natCard_mapCriticalGroup_eq_prod_components`, `nonempty_mapCriticalGroup_equiv_classical_iff_isPlaneMap` |
| §6 Remark 6.7: delta-matroid non-determination (`ℤ/3ℤ × ℤ/6ℤ` vs `ℤ/18ℤ`) | `FurtherExamples` | `remark67Bouquet1`, `remark67Bouquet2`, `det_finsetSubmatrix_ne_zero_iff_of_pu_mod_two`, `remark67_binaryInterlace_and_deltaMatroid_eq`, `mapCriticalGroup_remark67Bouquet1_equiv`, `mapCriticalGroup_remark67Bouquet2_equiv`, `not_nonempty_mapCriticalGroup_remark67_equiv` |
| §6 Theorems 6.8--6.10: weighted `Q(G)` & Hurwitz stability | `QuasiTreeEnumeration` | `weightedQuasiTreePoly`, `weightedQuasiTreePoly_bouquet_eq_det`, `eval_weightedQuasiTreePoly_bouquet`, `eval_weightedQuasiTreePoly_eq_det_mul_prod`, `eval_weightedQuasiTreePoly_field`, `isHurwitzStable_weightedQuasiTreePoly` |
| §6 Theorem 6.11: bicycle space `B₂(G)` & Berman divisibility | `QuasiTreeEnumeration` | `binaryInterlaceMatrix`, `ker_binaryInterlaceMatrix_add_one_eq`, `mapBicycleSpace`, `natCard_mapBicycleSpace_dvd_spanningQuasiTreeCount`, `natCard_graphCycleCocycleMod2Ker_dvd_spanningTreeCount` |
| §7 Definition 7.1 & Lemma 7.4 | `MedialGraph`, `MapChipFiring` | `directedMedialGraph`, `laplacianCriticalGroup`, `laplacianCriticalGroupReducedEquiv`, `natCard_laplacianCriticalGroup_eq_det`, `spanningQuasiTreeEquivEulerTour`, `natCard_laplacianCriticalGroup_eq_spanningQuasiTreeCount`, `natCard_mapCriticalGroup_eq_natCard_laplacianCriticalGroup` |
| §7 Example 7.2 | `Examples` | `directedMedialLaplacian_exampleMap1_and_snf`, `laplacianCriticalGroup_exampleMap1_equiv` |
| §7 Theorem 7.3: `K(G) ≃+ K_Δ(G)` | `MapChipFiring` | `bouquetCokernelEquivLaplacianCriticalGroup`, `mapCriticalGroupEquivLaplacian`, `mapCriticalGroupEquivReducedMedialLaplacian` |
| §8 Theorem 8.1: classical graph dollar-game critical group | `ChipFiringGraph` | `existsUnique_criticalGraphState_in_coset`, `CriticalGraphGroup`, `criticalGraphGroupEquivZeroSumCokernel`, `criticalGraphGroupEquivReducedCokernel` |
| §8 Theorem 8.2: Eulerian digraph chip-firing critical group | `ChipFiringDigraph` | `stabilizeDigraph`, `isCriticalDigraphState_iff_onceFiring`, `existsUnique_criticalDigraphState_in_coset`, `CriticalDigraphGroup`, `criticalDigraphGroupEquivZeroSumCokernel`, `criticalDigraphGroupEquivReducedCokernel` |
| §8 Theorem 8.3: intrinsic map edge chip-firing critical group | `MapChipFiring` | `MapEdgeChipState`, `CanFireMapEdge`, `fireMapEdgeState`, `IsCriticalMapEdgeState`, `existsUnique_criticalMapEdgeState_in_coset`, `CriticalMapEdgeGroup`, `criticalMapEdgeGroupEquivMapCriticalGroup` |
| §8 Example 8.4 | `Examples` | `isCriticalMapEdgeState_exampleMap1_iff` |
| §9 Toroidal maps `G₁` (`K_5`), `G₂` (`K_{3,3}`), `G₃` (Petersen), `G₄` (Heawood & `K_7`) | `FurtherExamples` | `bouquetInterlaceMatrix_torusK5Bouquet`, `charpolyRev_torusK5Bouquet_and_count`, `mapCriticalGroup_torusK5Map_equiv`, `mapCriticalGroup_torusK33Map_equiv`, `mapCriticalGroup_torusPetersenMap_equiv`, `mapCriticalGroup_torusHeawoodMap_equiv`, `mapCriticalGroup_torusK7Map_equiv`, `snf_displayed_heawood_schur_matrix` |
| §9 Pairwise-interlaced bouquets `ℕ_m` (`m ≥ 1`) & `ℕ_3` | `FurtherExamples` | `pairwiseInterlacedBouquet`, `bouquetInterlaceMatrix_pairwiseInterlacedBouquet_add_one`, `snf_upperOnesLowerNegOnes`, `mapCriticalGroup_pairwiseInterlacedBouquet_equiv`, `spanningQuasiTreeCount_pairwiseInterlacedBouquet`, `mapVertexCount_partialDual_pairwiseInterlacedBouquet_le_two`, `mapCriticalGroup_pairwiseInterlacedBouquet_three_equiv` |

## Formalization Notes

During the formalization of the source manuscript (`arXiv:2308.13342v2`), no
mathematical discrepancies were found in any theorem, proposition, lemma, corollary, or worked example. The
following minor typographical slips in the LaTeX manuscript are recorded for precision:

1. **Section 9, displayed matrices for `G₂` and `G₃` (missing `+ I` on display LHS)**:
   - The manuscript writes `A(G⃗₂, T₂) = (...)` and `A(G⃗₃, T₃) = (...)`, where both displayed
     `9 × 9` and `15 × 15` matrices have `1`s along the main diagonal.
   - By Definition 3.1, `A(G⃗, T)` is skew-symmetric with `0`s on the main diagonal; the displayed
     matrices are in fact `A(G⃗₂, T₂) + I_9` and `A(G⃗₃, T₃) + I_{15}`, whose integer cokernels /
     Smith normal forms yield the stated critical groups `ℤ/6ℤ ⊕ ℤ/18ℤ` and `ℤ/2ℤ ⊕ ℤ/1270ℤ`.
2. **Section 6, definition of `Q(G)` and Theorem 6.10 prose (bouquet vs. general-map symbol)**:
   - In the definition of the weighted quasi-tree generating polynomial `Q(G)` of a connected map
     `G`, the summation condition writes `B[X]` (and `B⃗`) where `G[X]` (a spanning quasi-tree of
     `G`) is intended, matching Theorem 6.9.
   - Similarly, the prose before Theorem 6.10 writes "Because `A(B⃗, T)` is skew-symmetric" where
     `A(G⃗, T)` is intended.
   - In `Papers/arxiv_2308_13342/QuasiTreeEnumeration.lean`, `weightedQuasiTreePoly` sums over
     `spanningQuasiTreeFinset M` for any map `M`, matching both Theorem 6.8 (where a submap of a
     bouquet `B` is a quasi-tree iff it is a spanning quasi-tree of `B`) and Theorem 6.9.
3. **Section 8, Theorem 8.3**:
   - The manuscript writes "define a group on the set of critical states of `G⃗`" (carried over
     from Theorem 8.2 on Eulerian digraphs) in place of "the set of critical states of `G`".

## Source & Attribution

- **Source paper**: Criel Merino, Iain Moffatt, and Steven Noble, *"The critical group of a
  combinatorial map"*, *Combinatorial Theory* **5**(3) (2025), Paper No. 14,
  DOI: [10.5070/c65365550](https://doi.org/10.5070/c65365550),
  arXiv: [2308.13342v2](https://arxiv.org/abs/2308.13342).
- **Copyright**: Original paper copyright (c) 2025 the author(s) (Criel Merino, Iain Moffatt,
  Steven Noble).
- **License**: Licensed under the Creative Commons Attribution 4.0 International License
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).
- **Disclaimer of warranties**: The original work and this adapted formalization are provided "as
  is", without warranty of any kind, express or implied (see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications**: Adapted work (AI-generated Lean 4 formalization). All mathematical definitions,
  statements, proofs, and worked examples from the source manuscript (`arXiv:2308.13342v2`) have
  been translated into and machine-checked in Lean 4; minor source notation slips are recorded in
  `## Formalization Notes`. No endorsement by the original authors is implied.
