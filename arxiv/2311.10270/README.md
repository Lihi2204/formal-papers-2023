# Multiscale Hodge Scattering Networks for Data Analysis

## Source & Attribution

- **Title**: *Multiscale Hodge Scattering Networks for Data Analysis*
- **Author(s)**: Naoki Saito, Stefan C. Schonsheck, Eugene Shvarts
- **Copyright**: Copyright © 2023 Naoki Saito, Stefan C. Schonsheck, Eugene Shvarts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10270 (`arXiv:2311.10270v6`); DOI: https://doi.org/10.1016/j.acha.2026.101876; ACHA.84.2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, constructions, remarks, and theorems (Theorems 1–4, Remarks 1–2,
Figure 1's two-triangle complex, Hodge Laplacians, hierarchical bipartition trees, multiscale
$\kappa$-HGLET and $\kappa$-GHWT dictionaries, scattering transform operators, feature counts, and
simplex-averaged input signals) from `arXiv:2311.10270v6` (`main.tex`)
are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Empirical machine learning experiments, SVM/SVR cross-validation benchmarks, and dataset accuracy
tables in Sections 5–7 (`tab:5-NN`, `tab:10-NN`, `tab:graphclassification`, `tab:parameters`,
`tab:MD`) are outside the mathematical theorem scope.

## Module Map

- [SimplicialHodge.lean](Papers/arxiv_2311_10270/SimplicialHodge.lean) — Simplicial complexes, $\kappa$-regions, weak /
  strong / $\kappa$-adjacency (`IsWeaklyAdjacent`, `IsStronglyAdjacent`, `IsKappaAdjacent`), the
  two-triangle $2$-complex (`twoTriangleComplex`), natural parity, oriented boundary/coboundary
  matrices (`orientedBoundaryMatrix`, `orientedCoboundaryMatrix`), combinatorial and symmetrically
  normalized weighted Hodge Laplacians (`combHodgeLaplacianMatrix`, `symNormHodgeLaplacianMatrix`),
  and the Section 6 off-diagonal $\kappa$-adjacency characterization.
- [MultiscaleDict.lean](Papers/arxiv_2311_10270/MultiscaleDict.lean) — Hierarchical bipartition trees
  (`HierarchicalBipartitionTree`), tree distance `treeDist` and Hölder semi-norm
  `treeHolderSeminorm`, multiscale ONB dictionaries (`MultiscaleONBDictionary`), spectral
  $\kappa$-HGLET region eigenbases (`hgletRegionEigenbasis`), bottom-up $\kappa$-GHWT scaling and
  Haar vectors (`regionScalingVec`, `regionHaarVec`), Theorem 3 (`fast_decay_multiscale_coeff`,
  `fast_decay_hglet_and_ghwt`), and Theorem 4 (`approximation_power_multiscale_basis`).
- [Scattering.lean](Papers/arxiv_2311_10270/Scattering.lean) — Weighted inner product/norm (`weightedInner`,
  `weightedNorm`), global- and local-pooling MHST operators (`mhstZero`, `mhstFirst`, `mhstOrder`,
  `mhstLocal`), feature count identities (`localPoolFeatureCount_comm`,
  `localPoolFeatureCount_const_one`), Remark 1 (`mhst_tight_frame`,
  `finiteFrame_isTight_stackedONB`), Theorem 1 (`mhstFirst_nonexpansive`, `mhstOrder_nonexpansive`,
  `mhstLocal_nonexpansive`, `mhstLocal_l2_nonexpansive`), Theorem 2 (`mhst_permutation_invariant`,
  `mhstLocal_equivariant`), and Section 5 simplex-averaged signals (`simplexAvgSignal`).
- [../arxiv-2311.10270.lean](Papers/arxiv_2311_10270/) — Root umbrella export.

## Formalization Notes

All mathematical theorems and constructions formalized from `arXiv:2311.10270v6` (*Multiscale Hodge
Scattering Networks for Data Analysis*, Naoki Saito, Stefan C. Schonsheck, and Eugene Shvarts)
hold once the standard implicit domain assumptions (nonempty simplicial complexes, orthonormal
dictionary bases, and nonnegative simplex weights `w`) are made explicit, subject to the
clarifications below:

- **Section 3 (Local Pooling Feature Count)**: In the count formula `localPoolFeatureCount`,
  setting `K^j ≡ 1` recovers the global-pooling feature count `globalPoolFeatureCount` via the
  hockey-stick identity. In `localPoolFeatureCount_const_one`, the hypothesis `hM : M ≤ J + 1` is
  a proof-convenience hypothesis rather than a mathematical necessity (the identity holds for all
  `M : ℕ` since summands with `m > J` vanish on both sides).
- **Section 4, Theorem 1 (Non-expansiveness)**: In `main.tex:370, 374`, Theorem 1 writes
  `‖S f₁ - S f₂‖_w ≤ ‖f₁ - f₂‖_w` and `‖S_j f₁ - S_j f₂‖_w ≤ ‖f₁ - f₂‖_w`, where `S f` is
  scalar/path-indexed and `S_j f` is indexed by `K^j` tree regions rather than `C_κ`. In
  [Scattering.lean](Papers/arxiv_2311_10270/Scattering.lean), `mhstFirst_nonexpansive` proves the first-order global
  bound `|mhstFirst Φ 1 j f₁ - mhstFirst Φ 1 j f₂| ≤ weightedNorm w (f₁ - f₂)` for arbitrary
  nonnegative weights `w ≥ 0` (following `main.tex:405-427`, using Cauchy–Schwarz in
  `(X_κ, ‖·‖_w)` with unit-norm rows `‖Φ^j(i, :)‖_w = 1`). For higher orders `m ≥ 2` and
  local pooling, `norm_mhstLayer_sub_le`, `mhstOrder_nonexpansive`, `mhstLocal_nonexpansive`,
  and `mhstLocal_l2_nonexpansive` restrict Theorem 1 to the unweighted `EuclideanSpace ℝ α`
  setting (`w ≡ 1`) and bound single scale-paths `js` (whereas `m ≥ 2` fails non-expansiveness
  in `‖·‖_w` for general non-unit weights `w`).
