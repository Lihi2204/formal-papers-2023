# Two-Point Patterns Determined by Curves (`arXiv:2304.02882v1`, `2025-08-20`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Two-point patterns determined by curves* by Benjamin B. Bruce and
Malabika Pramanik (*Mathematische Annalen*, 2025).

## Formalization Notes

Source: Benjamin B. Bruce and Malabika Pramanik, *"Two-point patterns determined by curves"*,
`arXiv:2304.02882v1` (*Mathematische Annalen*, 2025, DOI `10.1007/s00208-025-03254-y`),
`main.tex` (staged journal-published source dated `2025-08-20`;
`NOTICE` carries no separate `vN` tag).

### 1. Anisotropic dyadic box preimages under rescaling (Section 8.2.3)

- **Location**: `main.tex` (`2025-08-20`), Section 8.2.3
  (*Verification of the energy condition*), lines 1231–1236.
- **Source statement**: In verifying the anisotropic Frostman condition `μ(Q') ≤ 4 ℓ(Q')^s` for the
  blow-up measure `μ = ν^Q`, the text asserts that for all `Q, Q' ∈ 𝒟*`,
  `T_Q(Q') ∈ 𝒟*` with `ℓ(T_Q(Q')) = ℓ(Q') / ℓ(Q)` and equivalently `T_Q⁻¹(Q') ∈ 𝒟*` with
  `ℓ(T_Q⁻¹(Q')) = ℓ(Q) ℓ(Q')`.
- **Note**: Write `Q = a + ∏_{i=1}^d [0, 2^{-n_i j}) ∈ 𝒟_j` with `a_i ∈ 2^{-n_i j} ℤ` and
  `Q' = a' + ∏_{i=1}^d [0, 2^{-n_i j'}) ∈ 𝒟_{j'}` with `a'_i ∈ 2^{-n_i j'} ℤ`. The preimage
  `T_Q⁻¹(Q')` has lower-left corner `a_i + 2^{-n_i j} a'_i` and side lengths
  `2^{-n_i (j + j')}`. For `T_Q⁻¹(Q')` to belong to `𝒟_{j + j'}`, each coordinate `a_i` must lie on
  the grid `2^{-n_i (j + j')} ℤ`. When `j' < 0` (i.e., `ℓ(Q') > 1`), the grid `2^{-n_i (j + j')} ℤ`
  is strictly coarser than `2^{-n_i j} ℤ`, so `T_Q⁻¹(Q')` need not belong to `𝒟*`. Dually,
  `T_Q(Q') ∈ 𝒟*` requires `j' ≥ j` (`ℓ(Q') ≤ ℓ(Q)`).
- **Lean counterexample**: `Papers.arxiv_2304_02882.exists_anisoBox_rescale_preimage_not_anisoBox_dim2`
  in `Papers/arxiv_2304_02882/MainResults.lean` gives an explicit counterexample in ambient
  dimension `d = 2` with strictly increasing positive exponents `n = (1, 2)`: taking
  `Q = [1/2, 1) × [0, 1/4) ∈ 𝒟_1` and `Q' = [0, 2) × [0, 4) ∈ 𝒟_{-1}` yields
  `T_Q⁻¹(Q') = [1/2, 3/2) × [0, 1) ∉ 𝒟*` (see also the one-dimensional instance
  `Papers.arxiv_2304_02882.exists_anisoBox_rescale_preimage_not_anisoBox` in
  `Papers/arxiv_2304_02882/AnisotropicBoxes.lean`).
- **Amended statement and impact**: Restricting to `j' ≥ 0` (`ℓ(Q') ≤ 1`) restores the exact
  membership identity `T_Q⁻¹(Q') ∈ 𝒟_{j + j'}` with `ℓ(T_Q⁻¹(Q')) = ℓ(Q) ℓ(Q')`, formalized as
  `Papers.arxiv_2304_02882.AnisoBox.rescale_preimage_toSet` in
  `Papers/arxiv_2304_02882/AnisotropicBoxes.lean` (and dually
  `Papers.arxiv_2304_02882.AnisoBox.rescale_image_toSet_box` for `j ≤ j'`). In the proof of Proposition 2.4
  (`Papers.arxiv_2304_02882.exists_measure_spectral_gap_and_energy` in
  `Papers/arxiv_2304_02882/MeasureConstruction.lean`), the remaining case `j' < 0` (`ℓ(Q') > 1`)
  holds directly without using `T_Q⁻¹(Q') ∈ 𝒟*`: since `μ` is a probability measure and `s ≥ 0`,
  `μ(Q') ≤ 1 ≤ 4 ℓ(Q')^s`. None of the theorems, propositions, lemmas, or corollaries in the article
  are affected.

### 2. Weak-* Portmanteau proof step on half-open boxes in Lemma 8.3 (Appendix 10.3.3)

- **Location**: `main.tex` (`2025-08-20`), Lemma 8.3 (lines 1048–1050) and Appendix 10.3.3
  (*Proof of Lemma 8.3*, lines 1476–1482).
- **Source statement**: In proving that the weak-* limit `ϑ` of the discrete dyadic Frostman
  approximations `ϑ^{j_m}` satisfies `ϑ(Q) ≤ ℓ(Q)^s` for every half-open box `Q ∈ 𝒟*`, line 1481
  deduces `ϑ(Q) ≤ ℓ(Q)^s` directly from `ϑ^{j_m}(Q) ≤ ℓ(Q)^s` for `ℓ(Q) ≤ 2^{-J}`.
- **Note**: Each `Q = ∏_{i=1}^d [a_i, a_i + 2^{-n_i j}) ∈ 𝒟*` is half-open rather than open,
  so Portmanteau lower semicontinuity under weak-* convergence `ϑ^{j_m} ⇀ ϑ` applies to the open
  interior `int(Q)` rather than `Q` itself: mass supported just outside the lower-left faces of `Q`
  can accumulate onto `Q \ int(Q)` in the weak-* limit.
- **Lean counterexample**: `Papers.arxiv_2304_02882.exists_tendsto_measure_halfOpen_anisoBox_portmanteau_fails`
  in `Papers/arxiv_2304_02882/MainResults.lean` constructs an explicit weak-* convergent sequence of
  probability measures `ϑ_k = δ_{(1/2 - 2^{-(k+2)}, 0)} ⇀ δ_{(1/2, 0)} = ϑ_lim` in ambient
  dimension `d = 2` with strictly increasing positive exponents `n = (1, 2)` and the level-`1`
  half-open box `Q = [1/2, 1) × [0, 1/4) ∈ 𝒟_1*`: `ϑ_k(Q) = 0` for every `k ∈ ℕ`, whereas
  `ϑ_lim(Q) = 1`.
- **Resolution and impact**: Although the weak-* Portmanteau proof step in Appendix 10.3.3 does not
  directly yield the half-open box bound, **Lemma 8.3 itself holds unconditionally as stated for
  every compact `E ⊂ ℝ^d` and every `s ≥ 0`**:
  `Papers.arxiv_2304_02882.exists_aniso_frostman_measure_of_isCompact` (in
  `Papers/arxiv_2304_02882/AnisotropicFrostman.lean`) establishes the exact unit-constant bound
  `ϑ(Q) ≤ ℓ(Q)^s` for all half-open boxes `Q ∈ 𝒟*` and all `s ≥ 0` by identifying `[0, 1)^d` with
  a `G_δ` subset of an anisotropic Cantor tree (`Papers/arxiv_2304_02882/AnisotropicCantorTree.lean`),
  proving exact Frostman measure existence on `[0, 1)^d` via Choquet upward continuity and
  residual-capacity exhaustion (`Papers/arxiv_2304_02882/AnisotropicCantorFrostman.lean`,
  `exists_aniso_frostman_unitCube`), and gluing across the `2^d` coarse orthants covering `E`.
  Whenever `s > S[n] - 1`, `Papers.arxiv_2304_02882.exists_aniso_frostman_measure_exact_of_isCompact`
  (`Papers/arxiv_2304_02882/MeasureConstruction.lean`) additionally records box-frontier vanishing
  `ϑ(∂Q) = 0` (`Papers.arxiv_2304_02882.anisoBox_frontier_null_of_frostman`). Hence Lemma 8.3 and
  all theorems, propositions, lemmas, and corollaries in the article hold with exact fidelity.

## Source & Attribution

- **Title**: *Two-point patterns determined by curves*
- **Author(s)**: Benjamin B. Bruce, Malabika Pramanik
- **Copyright**: Copyright © 2023 Benjamin B. Bruce, Malabika Pramanik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.02882 (`arXiv:2304.02882v1`, staged journal-published version dated `2025-08-20`); DOI: https://doi.org/10.1007/s00208-025-03254-y; *Mathematische Annalen*, 2025.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theorems, propositions, lemmas, corollaries, concrete examples, and
the Section 9 metric-space Hausdorff dimension comparison from `main.tex`
(source distributed under CC BY 4.0 for `arXiv:2304.02882v1`, staged `2025-08-20`).

- **Carrier fidelity**: Curves, Borel sets, Hausdorff dimension `dimH`, Borel measures, Riesz
  energies, Schwartz functions, Fourier transforms of finite measures, and polynomials are modeled
  directly on canonical Mathlib/Euclidean spaces (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.Measure`,
  `MeasureTheory.dimH`, `SchwartzMap`, `Polynomial ℝ`).
- **Formalization notes**: Two proof-step gaps — (1) in Section 8.2.3 regarding preimages `T_Q⁻¹(Q')` of
  anisotropic dyadic boxes with `Q'.level < 0`, and (2) in Appendix 10.3.3 regarding weak-*
  Portmanteau limits on half-open boxes `Q ∈ 𝒟*` (whereas Lemma 8.3 itself holds unconditionally as
  stated for all `s ≥ 0`) — are documented with compiling Lean counterexamples and full proofs in
  `## Formalization Notes`. All theorems, propositions, lemmas, and corollaries hold as stated.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1.1: Smooth curves, unavoidability, curve type at the origin | `Defs.lean` | `Papers.arxiv_2304_02882.IsSmoothCurve`, `Papers.arxiv_2304_02882.HasUnavoidabilityThreshold`, `Papers.arxiv_2304_02882.IsUnavoidableSet`, `Papers.arxiv_2304_02882.IsAvoidableSet`, `Papers.arxiv_2304_02882.HasCurveTypeAt`, `Papers.arxiv_2304_02882.HasExactSetCurveTypeAtOrigin`, `Papers.arxiv_2304_02882.IsFiniteTypeSetAtOrigin`, `Papers.arxiv_2304_02882.hasCurveTypeAt_iff_span_eq_top` |
| Section 1.2, Theorem 1.1 (finite type result) | `MainResults.lean` | `Papers.arxiv_2304_02882.isUnavoidableSet_of_isFiniteTypeSetAtOrigin` |
| Section 1.2, Corollary 1.2 | `MainResults.lean` | `Papers.arxiv_2304_02882.nonempty_inter_sub_of_dimH_eq_dim` |
| Section 1.2, Theorem 1.3 (graph result) | `MainResults.lean`, `GraphAvoidance.lean` | `Papers.arxiv_2304_02882.isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isSmoothGraphCurve` |
| Section 1.2, Theorem 1.4 (polynomial result) | `MainResults.lean`, `PolynomialAvoidance.lean` | `Papers.arxiv_2304_02882.polynomialCurve_five_tfae`, `Papers.arxiv_2304_02882.polynomialCurve_tfae_two_to_five` |
| Section 1.2, Theorem 1.5 (uniform result) & Section 2.3 | `MainResults.lean` | `Papers.arxiv_2304_02882.exists_hasUnavoidabilityThreshold_of_hasSetCurveTypeAtOrigin`, `Papers.arxiv_2304_02882.exists_hasUnavoidabilityThreshold_of_exactSetCurveTypeAtOrigin`, `Papers.arxiv_2304_02882.exists_hasUnavoidabilityThreshold_standardized` |
| Section 2.1 & Appendix 10.1, Lemma 2.1 (linear transformation) | `Standardization.lean` | `Papers.arxiv_2304_02882.IsStandardizedCurve`, `Papers.arxiv_2304_02882.exists_continuousLinearEquiv_isStandardizedCurve`, `Papers.arxiv_2304_02882.hasUnavoidabilityThreshold_of_standardized` |
| Section 2.2.1 & Section 6, Proposition 2.2 (existence of pattern) | `ConfigurationIntegral.lean` | `Papers.arxiv_2304_02882.configIntegral`, `Papers.arxiv_2304_02882.gaussianSchwartz`, `Papers.arxiv_2304_02882.exists_mem_support_inter_sub_of_configIntegral_pos`, `Papers.arxiv_2304_02882.norm_configIntegralAt_gaussianSchwartz_sub_le` |
| Section 2.2.2 & Section 7, Proposition 2.3 (spectral gap lemma), Lemmas 7.1, 7.3, 7.4, Corollary 7.2 | `SpectralGap.lean` | `Papers.arxiv_2304_02882.piMeasure`, `Papers.arxiv_2304_02882.piMeasure_ball_lower_bound`, `Papers.arxiv_2304_02882.measureConvFn_gaussianSchwartz_piMeasure_ge`, `Papers.arxiv_2304_02882.exists_ratio_splitting_index`, `Papers.arxiv_2304_02882.norm_fourierMeasure_piMeasure_le`, `Papers.arxiv_2304_02882.spectral_gap_configIntegral_lower_bound` |
| Section 2.2.3 & Section 8.2, Proposition 2.4 (existence of measure) | `MeasureConstruction.lean` | `Papers.arxiv_2304_02882.unitCubeBumpMeasure`, `Papers.arxiv_2304_02882.exists_aniso_frostman_measure_exact_of_isCompact`, `Papers.arxiv_2304_02882.exists_anisoBox_high_density`, `Papers.arxiv_2304_02882.exists_measure_spectral_gap_and_energy` |
| Section 3, Proposition 3.1 (high dimensional graph) | `HighDimGraph.lean` | `Papers.arxiv_2304_02882.holderNormIcc`, `Papers.arxiv_2304_02882.exists_holder_graph_dimH_eq`, `Papers.arxiv_2304_02882.exists_holder_graph_cle_slice` |
| Section 4 & Appendix 10.2, Propositions 4.1 & 4.2 (graph-like curves and quantitative partial avoidance) | `GraphAvoidance.lean`, `MainResults.lean` | `Papers.arxiv_2304_02882.isUnavoidableSet_iff_isFiniteTypeSetAtOrigin_of_isGraphLikeCurve`, `Papers.arxiv_2304_02882.isAvoidableSet_of_isGraphLikeCurve_not_isFiniteType`, `Papers.arxiv_2304_02882.exists_avoiding_set_of_isGraphLikeCurve_type_subtype`, `Papers.arxiv_2304_02882.unavoidabilityThreshold_le_of_exactType` |
| Section 5.1–5.2: Polynomial avoidability, criterion, and `d = 3` examples | `PolynomialAvoidance.lean`, `MainResults.lean` | `Papers.arxiv_2304_02882.isAvoidableSet_of_isPolynomialCurve_not_isFiniteType`, `Papers.arxiv_2304_02882.isUnavoidableSet_polyCurveEval_iff`, `Papers.arxiv_2304_02882.isUnavoidableSet_polyExample1`, `Papers.arxiv_2304_02882.isAvoidableSet_polyExample2_Icc_zero_two`, `Papers.arxiv_2304_02882.isAvoidableSet_polyExample3` |
| Section 8.1 & Appendix 10.3.1–10.3.2, Lemmas 8.1 & 8.2 (positivity, reversed inequality) | `AnisotropicBoxes.lean` | `Papers.arxiv_2304_02882.AnisoBox`, `Papers.arxiv_2304_02882.AnisoBox.rescale`, `Papers.arxiv_2304_02882.anisoBlowUp`, `Papers.arxiv_2304_02882.anisoContent`, `Papers.arxiv_2304_02882.anisoContent_pos_of_lt_dimH`, `Papers.arxiv_2304_02882.anisoContent_eq_anisoContentFrom_of_subset_box` |
| Anisotropic Cantor space encoding `[0, 1)^d` as a `G_δ` subset | `AnisotropicCantorTree.lean` | `Papers.arxiv_2304_02882.AnisoCantor`, `Papers.arxiv_2304_02882.CantorNode`, `Papers.arxiv_2304_02882.cantorEval`, `Papers.arxiv_2304_02882.cantorSection`, `Papers.arxiv_2304_02882.goodSet` |
| Exact anisotropic Frostman measure on `[0, 1)^d` (Choquet upward continuity & residual capacity) | `AnisotropicCantorFrostman.lean` | `Papers.arxiv_2304_02882.exists_aniso_frostman_unitCube` |
| Section 8.1, Section 8.2.2 & Appendix 10.3.3–10.3.4, Lemmas 8.3 & 8.4 (exact Frostman, frontier nullity, energy bound) | `AnisotropicFrostman.lean` | `Papers.arxiv_2304_02882.exists_aniso_frostman_measure_of_isCompact`, `Papers.arxiv_2304_02882.anisoBox_frontier_null_of_frostman`, `Papers.arxiv_2304_02882.rieszEnergy_le_of_aniso_frostman` |
| Section 9: Anisotropic metric space `(ℝ^d, ρ[n])` and Hausdorff dimension comparison | `AnisotropicMetric.lean` | `Papers.arxiv_2304_02882.WithAnisoMetric`, `Papers.arxiv_2304_02882.anisoDist`, `Papers.arxiv_2304_02882.closure_toSet_eq_closedBall_anisoMetric`, `Papers.arxiv_2304_02882.le_dimH_anisoMetric`, `Papers.arxiv_2304_02882.dimH_anisoMetric_le` |
