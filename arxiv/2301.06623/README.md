# Formalization of `arXiv:2301.06623`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, proposition, theorem, and remark in
Sergiy Borodachov, *Universal minima of potentials of certain spherical designs contained in the
fewest parallel hyperplanes* (`arXiv:2301.06623`).

## Source & Attribution

- **Title**: *Universal minima of potentials of certain spherical designs contained in the fewest parallel hyperplanes*
- **Author(s)**: Sergiy Borodachov
- **Copyright**: Copyright © 2023 Sergiy Borodachov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06623 (`arXiv:2301.06623v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, lemma, proposition, theorem, and remark in
  `main.tex` (Sections 1–6) is formalized and proved inside
  `namespace Papers.arxiv_2301_06623` and re-exported by `Papers.arxiv_2301_06623`.
- All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical shared carriers are reused from `Mathlib`, `TauCeti`, and `PaperLib` (including
  `Quadrature.UnitSphere`, `Quadrature.IsSphericalDesign`, `Polynomial.sphericalGegenbauerPoly`,
  `Polynomial.gegenbauerZero`, `Polynomial.gaussJacobiWeight`, `TauCeti.leechLattice`, and
  `TauCeti.BinaryGolay.code`).

## Module Map

| Module | Contents |
|---|---|
| `Papers.arxiv_2301_06623.Defs` | Admissible potentials `IsAdmissiblePotential`, sphere potential `potential`, `infPotential`, `IsMinOnSphere`, `gegenbauerWeight`, `gegenbauerZeroCoeff`, `indexSet`, `dotSet`, `dualConfig`, `IsMStiff`, Gegenbauer zeros `sphereGegenbauerZero`, Lagrange basis `lagrangeGegenbauer`, Gauss weights `sphereGaussWeight`. |
| `Papers.arxiv_2301_06623.GegenbauerAndDesigns` | Spherical design equivalences (Theorem 2.1), Gauss–Gegenbauer tightness (Proposition 2.3, including `m = 2`), and rationality remark on Gauss–Gegenbauer weights. |
| `Papers.arxiv_2301_06623.HermiteAndRolle` | Explicit Hermite interpolation polynomials and Rolle sign-pattern bounds for convex `(2m - 2)`-th derivatives and nonnegative `(2m - 2), (2m - 1), (2m)`-th derivatives. |
| `Papers.arxiv_2301_06623.DelsarteTheorems` | Delsarte–Yudin polarization theorems: `theorem_2m_sub_1` (Theorem 2.5) and the "skip one add two" theorem `theorem_generalth` (Theorem 2.6). |
| `Papers.arxiv_2301_06623.Demicube` | Inscribed cube `cubeSet`/`cubeVertex`, regular cross-polytope `crossPolytopeConfig`, $d$-demicube `demicubeConfig`, antidemicube `antidemicubeConfig`, antipodality properties, and cube/cross-polytope duality. |
| `Papers.arxiv_2301_06623.DemicubeTheorems` | Section 3 results on cube subsets and the $d$-demicube: `lemma_3design` (Lemma 3.1), `lemma_2stiff` (Lemma 3.2), `lemma_dual` (Lemma 3.3), strict double-dual remark, and `theorem_demicube` (Theorem 3.4). |
| `Papers.arxiv_2301_06623.Polytope241` | $E_8$ minimal vectors (`e8RootSet`, `omega240`) and the $2_{41}$ polytope (`polytope241Set`, `omega2160`, Types I–III) on $S^7$, cardinality proofs (`240` and `2160`), antipodality, and integer-coordinate summation bridges. |
| `Papers.arxiv_2301_06623.Polytope241Theorems` | Section 4 results on `omega2160`: inner-product distribution and Gegenbauer sum identity (10), `7`-design / non-`8`-design strength, Lemma 4.1 (`lemma_E8_*`), and Theorem 4.2 (`theorem_2_41p`). |
| `Papers.arxiv_2301_06623.HigmanSims` | Leech-lattice (`TauCeti.leechLattice`) and binary Golay (`TauCeti.BinaryGolay.code`) construction of the `100`-point Higman–Sims `3`-design (`hs100`) and its `352`-point antipodal dual subset (`hs352`) on $S^{21}$. |
| `Papers.arxiv_2301_06623.McLaughlin` | Leech-lattice construction of the `275`-point McLaughlin code (`mcl275`) on $S^{21}$ and the derived `162`- and `112`-point sharp `3`-designs (`mcl162`, `mcl112`, and their realizations on `\widetilde{S}^{20} = S^{21} \cap H`). |
| `Papers.arxiv_2301_06623.SymmetrizedCodes` | Symmetrization lemma `lemma_symm` (Lemma 5.1), symmetrized codes `hs200`, `mcl324`, `mcl224`, and Proposition 5.2 (`proposition_thsym` and `proposition_thsym_tildeS20`). |
| `Papers.arxiv_2301_06623.GeneralStiff` | Section 6 general properties of stiff configurations: `proposition_1stiff` (Proposition 6.1), `proposition_perp` (Proposition 6.2), `proposition_S1` (Proposition 6.3), `proposition_symm'` (Proposition 6.4), `proposition_gp` (Proposition 6.5), and `proposition_semigroup` (Proposition 6.6). |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2301_06623.*`) |
|---|---|
| Theorem 2.1 (L177–189) | `theorem_cd_i_iff_ii`, `theorem_cd_i_iff_iv`, `theorem_cd_const_eq` |
| Definition 2.2 (L200–204) | `IsMStiff`, `dualConfig` |
| Proposition 2.3 (L209–214) | `proposition_mtight`, `proposition_mtight_two` |
| Remark 2.4 (L216–220) | `remark_stiff_rational_weights` |
| Theorem 2.5 (L223–231) | `theorem_2m_sub_1` |
| Theorem 2.6 (L235–246) | `theorem_generalth` |
| Lemma 3.1 (L355–405) | `lemma_3design` |
| Lemma 3.2 (L408–414) | `lemma_2stiff` |
| Lemma 3.3 (L418–428) | `lemma_dual`, `range_demicubeConfig_ssubset_doubleDual` |
| Theorem 3.4 (L431–445) | `theorem_demicube` |
| Eq. (10) (L475–481) | `polytope241_gegenbauer_identity`, `polytope241_mem_indexSet`, `polytope241_isSphericalDesign_seven`, `polytope241_not_isSphericalDesign_eight` |
| Lemma 4.1 (L482–498) | `lemma_E8_card_ge_five`, `lemma_E8_dualConfig_five`, `lemma_E8_dualConfig_five_eq_range`, `lemma_E8_dotSet_e8Root`, `lemma_E8_not_isMStiff_four` |
| Theorem 4.2 (L501–512) | `theorem_2_41p` |
| Lemma 5.1 (L538–543) | `lemma_symm` |
| Proposition 5.2 (L577–587) | `proposition_thsym`, `proposition_thsym_tildeS20` |
| Proposition 6.1 (L622–627) | `proposition_1stiff` |
| Proposition 6.2 (L630–640) | `proposition_perp` |
| Proposition 6.3 (L645–658) | `proposition_S1` |
| Proposition 6.4 (L661–678) | `proposition_symm'` |
| Proposition 6.5 (L686–703) | `proposition_gp` |
| Proposition 6.6 (L708–727) | `proposition_semigroup` |

## Formalization Notes

Source: Sergiy Borodachov, *Universal minima of potentials of certain spherical designs contained in the fewest parallel hyperplanes*, `arXiv:2301.06623` (`main.tex`).
