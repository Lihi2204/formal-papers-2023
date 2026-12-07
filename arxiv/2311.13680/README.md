# Qudit Stabilizer Codes, CFTs, and Topological Surfaces (`arXiv:2311.13680v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Matthew Buican and Rajath Radhakrishnan,
*Qudit Stabilizer Codes, CFTs, and Topological Surfaces*, `arXiv:2311.13680v1`, entirely inside
`namespace Papers.arxiv_2311_13680`.

## Source & Attribution

- **Title**: *Qudit Stabilizer Codes, CFTs, and Topological Surfaces*
- **Author(s)**: Matthew Buican, Rajath Radhakrishnan
- **Copyright**: Copyright © 2023 Matthew Buican, Rajath Radhakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.13680 (`arXiv:2311.13680v1`); arXiv hep-th (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Disclosures

- **Open Conjecture Disclosure**: Section 5.2 (`Qudit_codes_and_CFTs_arXiv.tex`, L1685 bullet 2) formulates an open conjecture asserting Clifford equivalence of stabilizer codes assigned by $\mu$ to two non-invertible self-dual surfaces related by fusion with an invertible surface when the fusion group has the form $\prod_i \mathbb{Z}_{d_i}^{n_i}$ with pairwise coprime $d_i$. The single-qudit cyclic case (Footnote 15) is proved unconditionally in `codeEquivalent_fuseSurface_invertible_of_cyclic`, while the general multi-qudit conjecture is captured as the explicit predicate `NoninvertibleFusionCodeEquivConjecture` (`CliffordEquivalence.lean`) without assuming it.
- **Source Discrepancies**: Five statement discrepancies in `arXiv:2311.13680v1` (odd prime-power $L$-matrix representatives, $D_{i,j}$ symplectic matrix, $SU(3)_1$ orbifold generator, Section 5.3 anomaly-connectivity converse on the self-dual subgraph, and the `eq:stabCond` commutator sign) are documented with Lean counterexamples and proved repairs in [Formalization Notes](#formalization-notes).
- **Non-theorem Scope**: Sections 1 (Introduction) and 6 (Conclusion) consist of physical motivation and future directions; all mathematical constructions, theorems, lemmas, examples, Remarks, and appendices (`Ap:1`, Appendix B, `ap:non-self-dual`) of `Qudit_codes_and_CFTs_arXiv.tex` are formalized below.

## Canonical Shared Carriers Reused

- `TauCeti.FiniteQuadraticModule` (`dyadicCyclic`, `oddCyclic`, `dyadicU`, `dyadicV`, `prod`, `neg`, `IsLagrangian`, `IsIsotropic`, `orthogonalQuotient`, `.Isometry`, Nikulin generator factorization `exists_isometry_prod_pi_generators`).
- `TauCeti.expCircle : AddChar (AddCircle (1 : ℚ)) ℂ`, `CharacterModule.sum_expCircle`, `ZMod.toRatAddCircle`.
- `PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg` (`Matrix.quditShift`, `Matrix.quditPhase`, `Matrix.weylHeisenberg`, `Matrix.piKronecker`, `Matrix.subsystemLift`, `WeylHeisenberg.rootOfUnity`).
- `Mathlib` (`Matrix`, `Matrix.unitaryGroup`, `SimpleGraph`, `Subgroup`, `AddSubgroup`, `ZMod`, `legendreSym`).

## Module Map

| Module | Paper Section(s) | Key Declarations |
| :--- | :--- | :--- |
| [`QuditCodes.lean`](Papers/arxiv_2311_13680/QuditCodes.lean) | Sec 2.1 | `pauliGroup`, `AbelianPauli`, `symplecticPairing`, `IsStabilizerSubgroup`, `finrank_codeSubspace`, `exists_stabilizerSubgroup_lift`, `codeGraph` |
| [`AbelianMTC.lean`](Papers/arxiv_2311_13680/AbelianMTC.lean) | Sec 2.2.1 | `topSpin`, `sMatrix`, `CyclicBasis`, `fSymbol`, `rSymbol`, `fSymbol_pentagon` |
| [`HigherGauging.lean`](Papers/arxiv_2311_13680/HigherGauging.lean) | Sec 2.2.1 | `IsThreeCoboundaryOn`, `IsTwoCocycleOn`, `HigherGauging`, `exists_higherGauging_of_order_nsmul_quadratic` |
| [`CochainTrivialization.lean`](Papers/arxiv_2311_13680/CochainTrivialization.lean) | Sec 2.2.1 | `HigherGauging.exists_cochains`, `exists_threeCoboundaryOn_iff_topSpin_pow_order` |
| [`OrbifoldGraph.lean`](Papers/arxiv_2311_13680/OrbifoldGraph.lean) | Sec 2.2.1, 3.3, 5.1–5.3 | `orbifoldSector`, `orbifoldSubgroup`, `higherGaugingEquivLagrangian`, `IsSelfDualSurface`, `IsInvertibleSurface`, `fuseSurface`, `orbifoldGraph`, `hasBoundaryAnomaly_iff_forall_adj_orbifoldGraph` |
| [`CFTCodeMap.lean`](Papers/arxiv_2311_13680/CFTCodeMap.lean) | Sec 3, 5.1 & Erratum 1 | `PrimeBlock`, `MTCDecomposition`, `exists_decomposition_isometry`, `foldedCodeEquiv`, `isSymplecticLagrangian_codeMapSubgroup_iff`, `codeMapGraphEmbedding`, `one_lt_card_orthogonalQuotient_interfaceCondensedLines_iff`, `paperOddL` |
| [`CliffordGates.lean`](Papers/arxiv_2311_13680/CliffordGates.lean) | Sec 5.2 & Erratum 2 | `cliffordGroup`, `cliffordSymplecticEquiv`, `CodeEquivalent`, `siteHadamard`, `siteMul`, `sitePhase`, `ctrlClifford`, `printedCtrlMatrix`, `repairedCtrlMatrix`, `pegs_single`, `generalized_peg`, `generalized_peg_normalized_of_addOrderOf` |
| [`DefectsAndPauli.lean`](Papers/arxiv_2311_13680/DefectsAndPauli.lean) | Sec 4.1–4.2 | `unnormalizedSMatrix`, `unitarySMatrix`, `modularInvariantMatrix`, `verlindeLineMatrix`, `invertibleDefectPauliMap`, `sTransformMatrix_sumDefectMatrices`, `surjective_foldedCodeEquiv_twistedSectors_of_isLagrangian` |
| [`CliffordEquivalence.lean`](Papers/arxiv_2311_13680/CliffordEquivalence.lean) | Sec 5.2, Fn 15 & Conjecture | `exists_clifford_map_eq_pureZ_of_uniform`, `codeEquivalent_cardy_of_isInvertibleSurface_single`, `codeEquivalent_cardy_of_isInvertibleSurface_coprime`, `codeEquivalent_fuseSurface_invertible_of_cyclic`, `NoninvertibleFusionCodeEquivConjecture` |
| [`NoGoEmbedding.lean`](Papers/arxiv_2311_13680/NoGoEmbedding.lean) | App A & App C | `e2rFamily`, `no_lagrangian_map_e2r`, `no_universal_code_embedding_e2r`, `e2FullGraphEmbedding`, `nonSelfDualCodeMap`, `nonSelfDualGraphEmbedding` |
| [`OddPrimeExamples.lean`](Papers/arxiv_2311_13680/OddPrimeExamples.lean) | Sec 2.3.1–2.3.2 | `higherGaugingComap`, `bOddGauging`, `b3_lagrangian_exhaustive`, `fig4B3_orbifolds_disjoint_and_images`, `b9_lagrangian_exhaustive`, `b9_orbifoldGraph_path`, `fig5B9_images` |
| [`CodeExamples.lean`](Papers/arxiv_2311_13680/CodeExamples.lean) | Sec 3.1, 3.4 & Errata 3, 5 | `a4a3Decomp_cardy_apply`, `a4_r1_r2_codes_and_equivalence`, `su3_codes_erratum3_and_equivalence`, `erratum5_stabCond_counterexample` |
| [`DualitiesAndComparison.lean`](Papers/arxiv_2311_13680/DualitiesAndComparison.lean) | Sec 5.2 ($K_1 \leftrightarrow K_2$), 5.3 & Erratum 4 | `k1CongruenceMatrix`, `k1_k2_distinct_and_cnot_equivalent`, `k1_k2_codeEquivalent_for_all_selfDual`, `e2_selfDualLagrangian_iff`, `erratum4_e2_anomaly_connectivity_counterexample` |
| [`QubitMapComparison.lean`](Papers/arxiv_2311_13680/QubitMapComparison.lean) | App B & Remark | `bdr21CodeMap`, `bdr21CodeMap_eq_foldedCodeEquiv_of_all_two`, `bdr21CodeMap_collapses_a4_while_foldedCodeEquiv_injective`, `e2_f2_same_sMatrix_diff_topSpin`, `e2_f2_orbifold_codes_and_comparison` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2311_13680'
lake exe axioms --module 'Papers.arxiv_2311_13680'
```

## Formalization Notes

This note records five statement discrepancies identified in the compiled source
`Qudit_codes_and_CFTs_arXiv.tex` (`arXiv:2311.13680v1`: Matthew
Buican and Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and Topological Surfaces*). Each
entry includes a compiling Lean 4 counterexample satisfying the source's standing hypotheses and the
corresponding repaired result proved under standard Lean axioms in `Papers.arxiv_2311_13680`.

### 1. Odd prime-power $L$-matrix representatives (`eq:L def`, L781)

- **Source statement**: Eq. `eq:L def` (`L781`) assigns $L_{A_{p^r}} = 4$ and $L_{B_{p^r}} = 2$ for
  the two isometry classes of odd prime-power cyclic Abelian Chern–Simons blocks of order $p^r$.
- **Discrepancy**: In $\mathbb{Z}/p\mathbb{Z}$, $4 = 2^2$ is always a quadratic residue whereas
  $2$ is a quadratic residue iff the Legendre symbol $(2 / p) = +1$ (i.e., $p \equiv \pm 1
  \pmod 8$). Thus $\{2, 4\}$ separates and exhausts the two quadratic-form classes only when
  $(2 / p) = -1$ ($p \equiv \pm 3 \pmod 8$, such as $p = 3$); when $(2 / p) = +1$, $L = 4$ and
  $L = 2$ define isometric quadratic modules and omit the non-square class.
- **Lean counterexample & repair** (`Papers/arxiv_2311_13680/CFTCodeMap.lean`):
  - `not_nonempty_isometry_oddCyclic_four_two` and
    `exists_isometry_paperOddL_of_legendreSym_two_eq_neg_one` prove that `paperOddL` (`2`, `4`)
    succeeds whenever `legendreSym p 2 = -1`.
  - `nonempty_isometry_oddCyclic_seven_four_two` proves that at $p = 7$, `oddCyclic 7 _ 4` and
    `oddCyclic 7 _ 2` are isometric, while `isNondegenerate_oddCyclic_seven_six` and
    `not_nonempty_isometry_oddCyclic_seven_six_paperOddL` prove that `oddCyclic 7 _ 6` is a
    nondegenerate block isometric to neither printed representative.
  - The formalization repairs this by parametrizing `PrimeBlock.odd p r hp θ hθ` directly with an
    arbitrary coprime quadratic coefficient $\theta$ (`IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ`).

### 2. Symplectic $4 \times 4$ matrix for the controlled gate $D_{i,j}$ (`L1510`)

- **Source statement**: Following the conjugation formula (`L1506`)
  $X^{\alpha_1} \otimes X^{\alpha_2} \circ Z^{\beta_1} \otimes Z^{\beta_2} \mapsto
  X^{\alpha_1} \otimes X^{\alpha_2 - \alpha_1} \circ Z^{\beta_1 + \beta_2} \otimes Z^{\beta_2}$,
  the displayed matrix (`L1510`) acting on $(\alpha_1, \beta_1, \alpha_2, \beta_2)^T$ has rows
  $(1, 0, 0, 0)$, $(0, 1, 0, 1)$, $(0, 0, 1, 0)$, and $(0, 1, 0, 1)$.
- **Discrepancy**: Rows 2 and 4 are identical, making the printed matrix singular ($\det = 0$) and
  mapping $\alpha_2 \mapsto \alpha_2$ rather than $\alpha_2 - \alpha_1$ and $\beta_2 \mapsto
  \beta_1 + \beta_2$ rather than $\beta_2$. The symplectic matrix implementing `L1506` has third
  row $(-1, 0, 1, 0)$ and fourth row $(0, 0, 0, 1)$, with $\det = 1$.
- **Lean counterexample & repair** (`Papers/arxiv_2311_13680/CliffordGates.lean`):
  - `det_printedCtrlMatrix` proves `(printedCtrlMatrix d₀).det = 0`, and
    `printedCtrlMatrix_mulVec_ne_ctrlUnitary` proves `printedCtrlMatrix d₀` disagrees with
    `cliffordSymplecticEquiv _ (ctrlClifford ...)` for all $d_0 \ge 2$.
  - `det_repairedCtrlMatrix` and `repairedCtrlMatrix_mulVec_eq_ctrlUnitary` prove
    `(repairedCtrlMatrix d₀).det = 1` and exact agreement with `ctrlClifford` for all $d_0 \ge 1$.

### 3. $SU(3)_1$ WZW $\mathbb{Z}_3$-orbifold stabilizer generator (`SU3code2`, L1064–L1068)

- **Source statement**: For $SU(3)_1$ ($B_3$, $L = 2$ modulo $3$), Eq. `SU3code2` (`L1066`) writes
  $\mathcal{O}_{1,1} \xrightarrow{\mu} X_{(3)} \circ Z_{(3)}$ and
  $\mathcal{O}_{2,2} \xrightarrow{\mu} X_{(3)}^2 \circ Z_{(3)}^2$, concluding that the
  $\mathbb{Z}_3$-orbifold code is generated by $X_{(3)} \circ Z_{(3)}$.
- **Discrepancy**: Under Eq. `genqudit` ($\mu(\mathcal{O}_{p, \overline{p+g}}) = X^g \circ
  Z^{Lp}$) with $\overline{1} = -1 \equiv 2 \pmod 3$, the primary $\mathcal{O}_{1,1} =
  \mathcal{O}_{1, \overline{2}}$ has $p = 1$ and $g = 2 - 1 = 1$, so $L p = 2 \cdot 1 = 2 \pmod 3$
  and $\mu(\mathcal{O}_{1,1}) = X_{(3)} \circ Z_{(3)}^2$ (while $X_{(3)} \circ Z_{(3)}$ is the
  image of $(p, q) = (2, 0)$).
- **Lean counterexample & repair** (`Papers/arxiv_2311_13680/CodeExamples.lean`):
  - `su3_codes_erratum3_and_equivalence` proves the Cardy code is
    `AddSubgroup.zmultiples (0, fun _ ↦ 1)`, the $\mathbb{Z}_3$-orbifold code is
    `AddSubgroup.zmultiples (fun _ ↦ 1, fun _ ↦ 2)`, and `(fun _ ↦ 1, fun _ ↦ 1)` is not in the
    orbifold code, while establishing Clifford equivalence between the two codes.

### 4. Anomaly-connectivity converse on the self-dual subgraph (Section 5.3, L1764)

- **Source statement**: In Section 5.3 (`L1764`), after showing that an anomalous 0-form symmetry
  realized by a gapped boundary $\mathcal{B}(Q_1, [\sigma_1])$ forces its vertex to be adjacent to
  every other gapped-boundary vertex, the text asserts the converse: any vertex connected to all
  other vertices necessarily realizes an anomalous symmetry.
- **Discrepancy**: On the full orbifold graph `orbifoldGraph` over all Lagrangian subgroups of
  $\mathcal{I} \times \overline{\mathcal{I}}$, the converse indeed holds because anomaly-free
  symmetries admit a complementary Lagrangian subgroup corresponding to a non-self-dual interface.
  When restricted to the self-dual subgraph `selfDualOrbifoldGraph` and its embedded image in
  `codeGraph`, however, that complementary non-self-dual boundary is absent and the converse fails.
- **Lean counterexample & repair** (`OrbifoldGraph.lean` and `DualitiesAndComparison.lean`):
  - `hasBoundaryAnomaly_iff_forall_adj_orbifoldGraph` (`OrbifoldGraph.lean`) proves the exact
    equivalence on the full `orbifoldGraph`.
  - `erratum4_e2_anomaly_connectivity_counterexample` (`DualitiesAndComparison.lean`) exhibits
    Toric Code $E_2 = \mathrm{dyadicU}\, 1$ (`e2Decomp`), where the Cardy boundary
    `L₀ = orbifoldSubgroup (e2rFamily 1 0)` is anomaly-free (`¬ HasBoundaryAnomaly _ L₀.1`,
    witnessed by `e2rFamily 1 5`) yet is adjacent to every other self-dual vertex in both
    `selfDualOrbifoldGraph (dyadicU 1)` and the embedded image of `codeMapGraphEmbedding` in
    `codeGraph e2Decomp.quditDims`.

### 5. Commutator phase in `eq:stabCond` (`L866`)

- **Source statement**: Using $S_{\vec{p}, \vec{q}} = e^{2\pi i \vec{p}^T M L \vec{q}}$ and the
  orbifold-sector relation $S_{\vec{h}, \vec{p}} \Xi(\vec{h}, \vec{g}) = 1$ (`pconst2`), Eq.
  `stabCond` (`L866`) writes the commutator phase
  $S_{\vec{g}_2, \vec{p}_1} S_{\vec{g}_1, \vec{p}_2}^{-1}$ as
  $\Xi(\vec{g}_2, \vec{g}_1) \Xi(\vec{g}_1, \vec{g}_2)^{-1}$.
- **Discrepancy**: Since $S_{\vec{g}_2, \vec{p}_1} = \Xi(\vec{g}_2, \vec{g}_1)^{-1}$ and
  $S_{\vec{g}_1, \vec{p}_2} = \Xi(\vec{g}_1, \vec{g}_2)^{-1}$, the ratio is the reciprocal
  $\Xi(\vec{g}_2, \vec{g}_1)^{-1} \Xi(\vec{g}_1, \vec{g}_2)$ (leaving the symmetry condition
  $\Xi(\vec{g}_1, \vec{g}_2) = \Xi(\vec{g}_2, \vec{g}_1)$ in Eq. `stabcond2` unchanged).
- **Lean counterexample & repair** (`Papers/arxiv_2311_13680/CFTCodeMap.lean` &
  `CodeExamples.lean`):
  - `expCircle_symplecticPairing_orbifoldSubgroup` (`CFTCodeMap.lean`) proves the exact phase
    `(D.xiComplex ⟨q₂ - p₂, hq₂⟩ ⟨q₁ - p₁, hq₁⟩)⁻¹ * D.xiComplex ⟨q₁ - p₁, hq₁⟩ ⟨q₂ - p₂, hq₂⟩`.
  - `erratum5_stabCond_counterexample` (`CodeExamples.lean`) evaluates the non-self-dual gauging
    `e2rFamily 2 5` on $E_4$ (`e4Decomp`) at `pq₁ = ((0, 0), (0, 1))`, `pq₂ = ((3, 0), (0, 0))`,
    showing the actual commutator phase is `+Complex.I` while the printed formula evaluates to
    `-Complex.I`.
