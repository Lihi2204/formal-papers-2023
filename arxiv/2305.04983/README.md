# Low-Degree Testing Over Grids (`arXiv:2305.04983`)

Lean 4 (`v4.36.0`) formalization of *Low-Degree Testing Over Grids* by Prashanth Amireddy, Srikanth
Srinivasan, and Madhu Sudan (`arXiv:2305.04983`). All definitions, claims, lemmas, theorems, and
corollaries from the compiled source (`main.tex` and `macros.tex`) are formalized in
`namespace Papers.arxiv_2305_04983` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Low-Degree Testing Over Grids*
- **Author(s)**: Prashanth Amireddy, Srikanth Srinivasan, Madhu Sudan
- **Copyright**: Copyright © 2023 Prashanth Amireddy, Srikanth Srinivasan, Madhu Sudan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04983 (`arXiv:2305.04983`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2305_04983.lean`: Umbrella entry point re-exporting all nine paper modules.
- `Papers/arxiv_2305_04983/Defs.lean`: Section 2 preliminaries — balanced subsets (`balancedSet`,
  `balancedBlockFinset`), relative Hamming distance (`relDist`, `relDistToFamily`), one-sided
  non-adaptive and adaptive `q`-query local testers (`LocalTester`, `AdaptiveLocalTester`,
  `IsQLocallyTestable`, `IsNonAdaptiveQLocallyTestable`), adaptive-to-non-adaptive equivalence for
  linear subspaces (`linear_subspace_qLocallyTestable_iff_nonAdaptive`), `d`-juntas and junta-degree
  over Abelian groups (`IsDJunta`, `IsJuntaDegreeLE`, `juntaDegreeOf`, `claim_2_5_junta_unique`,
  `claim_2_7_junta_polys_sz`), multivariate polynomial degree on finite grids (`IsPolyDegreeLEOn`,
  `IsGridDegreeLE`, `claim_2_8_unique_poly`), and finite-grid Fourier / Efron–Stein characters and
  noise stability (`def_2_9_fourier_unique`, `claim_2_10_char_props`, `lemma_2_12_noise_stability`,
  `fourierDegree_eq_juntaDegree`, `fourierDegree_real_eq_juntaDegree`).
- `Papers/arxiv_2305_04983/NobleSubsets.lean`: Section 6 spherical hypercontractivity and small-set
  expansion on `[s]^m` (`lemma_6_3_fourier_bern`, `theorem_6_4_small_set_3`,
  `remark_6_5_small_set_2`) and Section 3.1.2 existence of `(s, d)`-noble subsets on `{0, 1}^w`
  (`claim_3_6_noble_0`, `claim_3_5_noble`) together with `d = 0` boundary witnesses.
- `Papers/arxiv_2305_04983/SmallDistanceJunta.lean`: Section 3.0–3.1.1 recursive dimension-reduction
  junta-degree tester `juntaDegTester`, Pólya-urn spreading analysis (`lemma_3_4_spread`), distance
  preservation under noble coordinate-identification embeddings (`claim_3_7_delta`), and
  small-distance soundness (`lemma_3_1_small_distance`).
- `Papers/arxiv_2305_04983/JuntaInterpolationTest.lean`: Section 3.2.1–3.2.2 digraph
  matching-or-star decomposition (`exists_matching_or_star_of_card_gt`), difference-junta polynomial
  representation (`claim_3_9_diff_junta`), and low-degree interpolation under noise agreement
  (`claim_3_8_low_deg_interpolation`).
- `Papers/arxiv_2305_04983/JuntaTesting.lean`: Section 3.2–3.3 large-distance soundness
  (`lemma_3_2_large_distance`) and symmetric-grid junta-degree testing
  (`theorem_3_3_junta_deg_test`).
- `Papers/arxiv_2305_04983/BalancedPolynomials.lean`: Section 4.1–4.2 degree-adapted univariate and
  product interpolation bases (`lemma_4_2_degree_adapted_basis`), balanced-subset cardinality lower
  bounds (`card_balancedSet_cube_gt`), and single-block balanced projection preservation
  (`claim_4_5_goodmufinal`).
- `Papers/arxiv_2305_04983/GoodMu.lean`: Section 4.2 dual annihilation and non-vanishing of
  individual-degree-reduced block polynomials on balanced subsets (`claim_4_4_goodmu`,
  `claim_4_4_counterexample_unreduced`) and existence of degree-preserving balanced projections
  (`exists_good_mu`).
- `Papers/arxiv_2305_04983/LowDegreeTesting.lean`: Section 4 weak degree tester `weakDegTester`
  (`claim_4_3_weakdegtest_g`), combined low-degree tester `degTester`, single-invocation soundness
  (`theorem_4_1_deg_test_single`), symmetric-grid low-degree testing over arbitrary fields
  (`theorem_1_3_deg_test`), and the Kaufman–Ron finite-field corollary (`corollary_1_4_kaufman_ron`).
- `Papers/arxiv_2305_04983/GeneralDomains.lean`: Section 5.1 asymmetric product-grid junta-degree
  testing via `lcm` embeddings (`theorem_1_1_symmetric_junta`, `theorem_1_1_gen_dom_junta`), Section
  1.1 Fourier-degree corollaries (`corollary_1_2_fourier_degree_testable`,
  `corollary_1_2_fourier_degree_complex`), Section 5.2 degree-`1` query lower bound `n ≤ 6 · 3^q`
  over general size-`3` product grids (`theorem_1_5_impossible_quantitative`,
  `theorem_1_5_impossible`), and intended-domain non-vacuity witnesses.

### Shared `PaperLib` Foundations

General textbook results developed for this formalization reside in `PaperLib` (`namespace PaperLib`):

- `PaperLib.Probability.Concentration.HypergeometricConvex`: Hoeffding convex-order domination of
  sampling without replacement by sampling with replacement, hypergeometric Chernoff bounds, and
  occupancy / spreading tail bounds for uniform random maps and Pólya-urn processes.
- `PaperLib.Computability.QueryComplexity.LinearPropertyTesting`: relative Hamming distance to a
  property, non-adaptive and adaptive `q`-query testers, repetition amplification, and the
  Ben-Sasson–Harsha–Raskhodnikova reduction from adaptive to one-sided non-adaptive linear-subspace
  testing over finite fields.
- `PaperLib.InformationTheory.Coding.JuntaDegree`: `d`-juntas, junta-degree `juntaDegree` over
  arbitrary additive Abelian groups, M\"obius / inclusion-exclusion uniqueness of anchored junta
  expansions, and the Abelian group Schwartz–Zippel distance bound `(1 / s)^d`.
- `PaperLib.InformationTheory.Coding.JuntaInterpolation`: directional finite-difference operators on
  product grids, hypergraph matching/star extraction, and low-degree junta interpolation under
  low-noise agreement.
- `PaperLib.Analysis.Fourier.GridHypercontractivity`: finite-grid Efron–Stein decompositions, Bonami
  and Wolff hypercontractivity on `[s]^m`, and spherical hypercontractivity / small-set expansion.
- `PaperLib.Analysis.Fourier.FiniteGridNoise`: Markov-semigroup noise operators `T_ρ` on `[s]^m`,
  spectral decay by Efron–Stein degree, noise-test stability bounds, and equivalence between Fourier
  degree and junta-degree over `ℝ` and `ℂ`.

## Main Results & Source Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2305_04983` | Summary |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:gen-dom-junta`, `main.tex:80`) | `theorem_1_1_symmetric_junta`, `theorem_1_1_gen_dom_junta` | Dimension-independent one-sided non-adaptive local testability of `junta-deg(f) ≤ d` on symmetric grids (`s^{O(s^2 d)}` queries) and general finite grids `S_1 × ⋯ × S_n` (`O_{s, d}(1)` queries, `s = max_i |S_i|`) into any Abelian group `G`. |
| Corollary 1.2 (`main.tex:110`) | `corollary_1_2_fourier_degree_testable`, `corollary_1_2_fourier_degree_complex` | Dimension-independent local testability of Fourier degree `≤ d` for real-valued and complex-valued functions on `Ω^n` in `s^{O(s^2 d)}` queries (`s = |Ω|`). |
| Theorem 1.3 (`thm:deg-test`, `main.tex:115`) | `theorem_1_3_deg_test` | Non-adaptive one-sided local testability of polynomial degree `≤ d` on symmetric grids `S^n ⊆ F^n` (`|S| = s`) over any field `F` in `(s d)^{O(s^3 d)} = O_{s, d}(1)` queries. |
| Corollary 1.4 (`main.tex:123`) | `corollary_1_4_kaufman_ron` | Recovery of Kaufman–Ron finite-field low-degree testability on `F_q^n → F_q` in `(q d)^{O(q^3 d)} = O_{q, d}(1)` queries. |
| Theorem 1.5 (`thm:impossible`, `main.tex:130`, `main.tex:1165`) | `theorem_1_5_impossible_quantitative`, `theorem_1_5_impossible` | For every `n ≥ 1`, constructs a prime field `F = ZMod p` and subsets `S_1, ..., S_n ⊆ F` of size `3` such that any (even adaptive) `q`-query tester for degree-`1` functions `S_1 × ⋯ × S_n → F` requires `n ≤ 6 · 3^q` (`q = Ω(log n)`). |
| Definitions 2.1–2.3 (`def:local-tester`, `main.tex:182–209`) | `relDist`, `relDistToFamily`, `IsDeltaFar`, `IsDeltaClose`, `LocalTester`, `AdaptiveLocalTester`, `IsQLocallyTestable`, `IsNonAdaptiveQLocallyTestable`, `linear_subspace_qLocallyTestable_iff_nonAdaptive` | Relative Hamming distance, adaptive and non-adaptive `q`-locally testable families, and adaptive-to-non-adaptive equivalence for linear subspaces. |
| Claim 2.5 & Definition 2.6 (`clm:junta-unique`, `main.tex:219–242`) | `IsDJunta`, `IsJuntaDegreeLE`, `juntaDegreeOf`, `claim_2_5_junta_unique`, `juntaPolyDegree_juntaPolyCoeff_eq_juntaDegree` | Unique Kronecker-delta junta-polynomial decomposition over any Abelian group `G`. |
| Claim 2.7 (`clm:junta-polys-sz`, `main.tex:256`) | `claim_2_7_junta_polys_sz`, `relDist_ge_inv_pow_of_juntaDegreeLE_ne` | Schwartz–Zippel non-roots bound `≥ s^{n - d}` (fraction `≥ s^{-d}`) for non-zero junta-degree-`≤ d` functions into any Abelian group. |
| Claim 2.8 (`clm:unique-poly`, `main.tex:294`) | `IsPolyDegreeLEOn`, `IsGridDegreeLE`, `claim_2_8_unique_poly`, `degree_le_implies_junta_degree_le`, `junta_degree_le_implies_degree_le`, `degree_le_iff_junta_degree_le_of_card_two` | Unique reduced-individual-degree polynomial representation on `S_1 × ⋯ × S_n`, relation between polynomial degree and junta-degree, and equality when `|S_i| = 2`. |
| Definition 2.9 & Claim 2.10 (`def:fourier`, `main.tex:311–326, 347`) | `def_2_9_fourier_unique`, `claim_2_10_char_props`, `OrthonormalOneDimBasis`, `canonicalOrthonormalBasis`, `fourierDegree_eq_juntaDegree`, `fourierDegree_real_eq_juntaDegree` | Orthogonal Fourier / character decomposition on finite product grids and equality of Fourier degree with junta-degree. |
| Definition 2.11 & Lemma 2.12 (`lem:ns`, `main.tex:328–343`) | `lemma_2_12_noise_stability` | Noise stability identity `𝔼[f(x) f(x + y)] = ∑_α |f̂(α)|^2 ρ^{#α}` for real-valued functions on `ℤ_s^n`. |
| Lemma 3.1 (`lem:small`, `main.tex:386`) | `lemma_3_1_small_distance` | Small-distance soundness `Pr[T_r rejects f] ≥ ε_small · δ_d(f)` when `δ_d(f) ≤ ε_1`. |
| Lemma 3.2 (`lem:large`, `main.tex:392`) | `lemma_3_2_large_distance` | Upper bound `k^2 / (2 r (r - 1))` on the fraction of dimension-reduction steps dropping distance below `ε_0` when `δ_d(f) > ε_1`. |
| Theorem 3.3 (`main.tex:400`) | `theorem_3_3_junta_deg_test` | Completeness and linear-in-distance soundness `ε_junta(s, d) · δ_d(f)` of `juntaDegTester` in `s^{\min(n, k)} = s^{O(s^2 d)}` queries. |
| Lemma 3.4 (`lem:spread`, `main.tex:480`) | `lemma_3_4_spread` | Pólya-urn spreading probability lower bound `2^{-O(k)}` for the unrolled junta-degree tester. |
| Claims 3.5 & 3.6 (`clm:noble`, `clm:noble-0`, `main.tex:511, 602`) | `claim_3_5_noble`, `claim_3_6_noble_0`, `claim_3_5_counterexample_d_zero`, `claim_3_6_counterexample_d_zero` | Existence of `(s, d)`-noble subsets on `{0, 1}^w` and `ℤ_s^k` (with `nobleEffDeg d = max d 1` covering `d = 0`). |
| Claim 3.7 (`clm:delta`, `main.tex:546`) | `claim_3_7_delta` | Spherical-noise coupling `x' ~ S_ν(x)` (`ν ∈ [1/32, 31/32]`) for distinct points in a noble subset under a good partition `σ`. |
| Claim 3.8 (`clm:low-deg-interpolation`, `main.tex:732`) | `claim_3_8_low_deg_interpolation` | Low-junta-degree interpolation and proximity bound from `L` close coordinate-identification projections. |
| Claim 3.9 (`clm:diff-junta`, `main.tex:787`) | `claim_3_9_diff_junta` | Unique difference-junta polynomial representation `∑_{|α| ≤ d} c_α ∏_{i ∈ L} (δ_{α_i}(x_i) - δ_{α_i}(x_{τ(i)})) ∏_{i ∉ L} δ_{α_i}(x_i)`. |
| Theorem 4.1 (`main.tex:931`) | `theorem_4_1_deg_test_single` | Single-invocation completeness and linear-in-distance soundness `ε_deg(s, d) · δ'_d(f)` of `degTester` on `S^n → F`. |
| Claim 4.3 (`clm:weakdegtestg`, `main.tex:965`) | `claim_4_3_weakdegtest_g` | Rejection probability `≥ 1 / K^d` of `weakDegTester` on junta-degree-`≤ d` functions of polynomial degree `> d`. |
| Lemma 4.2 (`lem:basis`, `main.tex:983`) | `lemma_4_2_degree_adapted_basis` | Degree-adapted basis of `T → F` separating functions of polynomial degree `≤ d` on `T`. |
| Claims 4.4 & 4.5 (`clm:goodmu`, `clm:goodmufinal`, `main.tex:1065, 1071`) | `claim_4_4_goodmu`, `claim_4_4_counterexample_unreduced`, `claim_4_5_goodmufinal`, `exists_good_mu` | Exact functional degree of individual-degree-reduced first-row polynomials on `B(S, s^3)^w` and existence of a degree-preserving projection `μ`. |
| Section 6 (`lem:fourier-bern`, `thm:small-set-3`, `main.tex:1244–1266`) | `lemma_6_3_fourier_bern`, `theorem_6_4_small_set_3`, `remark_6_5_small_set_2`, `spherical_small_set_expansion_unified` | Bernoulli and spherical small-set expansion on `ℤ_s^n` for `s ≥ 3` and `s = 2`. |

## Formalization Notes

Two boundary parameterizations in the compiled `arXiv:2305.04983` TeX (`main.tex`) require making a
standing degree convention explicit so that the statements hold for all valid inputs:

1. **Degree-zero boundary in `Claim 3.6` (`clm:noble-0`, `main.tex:602`) and `Claim 3.5`
   (`clm:noble`, `main.tex:511`)**:
   In Section 3.1 (`main.tex:513`), the dimension parameter is written as
   `w = ⌈log_2(8 ψ s^2) · d⌉` for `d ≥ 0` and `s ≥ 2`. When `d = 0`, this evaluates to `w = 0`, so
   every subset `U ⊆ {0, 1}^0` has cardinality at most `1`. For `U` of size `1`, the constrained
   character sum in `Claim 3.6` at `I = ∅` equals `χ(0) = ±1 ≠ 0`, and in `Claim 3.5` two distinct
   constant (`junta-deg ≤ 0`) functions `P ≡ 0` and `Q ≡ g_0 ≠ 0` disagree at the unique point of
   `U` without satisfying `P = Q` on `ℤ_s^k`. These `d = 0` boundary instances are recorded in
   `Papers.arxiv_2305_04983.claim_3_6_counterexample_d_zero` and
   `Papers.arxiv_2305_04983.claim_3_5_counterexample_d_zero` (with non-vacuity witness
   `Papers.arxiv_2305_04983.claim_3_5_counterexample_nonvacuous`). Replacing `d` by
   `nobleEffDeg d := max d 1` in `nobleW` preserves the `O(s^2 d)` asymptotics while yielding the
   unconditionally valid statements `Papers.arxiv_2305_04983.claim_3_6_noble_0` and
   `Papers.arxiv_2305_04983.claim_3_5_noble` for all `d ≥ 0` and all downstream results
   (`Lemma 3.1`, `Theorem 3.3`, `Theorem 1.1`, `Theorem 1.3`).
2. **Individual-degree reduction in `Claim 4.4` (`clm:goodmu`, `main.tex:1065`)**:
   The paragraph immediately preceding `Claim 4.4` (`main.tex:1063`) transforms `Q(y)` so that it
   has individual degree at most `s - 1` (via `Claim 2.8`), whereas the standalone statement of
   `Claim 4.4` (`main.tex:1065–1068`) quantifies over a polynomial `Q(y)` of degree `d' ≥ 0`
   containing only first-row variables without repeating `deg_{y_{(i, j)}}(Q) ≤ s - 1`. Without
   individual-degree reduction, over `F_2` with `S = F_2`, `s = 2`, `t = 8`, and `w = 2`, the
   non-zero degree-`2` first-row polynomial `Q(y) = y_{(0, 0)}^2 - y_{(0, 0)}` vanishes identically
   on `B(F_2, 8)^2`, as witnessed by `Papers.arxiv_2305_04983.claim_4_4_counterexample_unreduced`.
   Including the preceding paragraph's individual-degree bound `∀ ij, Q.degreeOf ij ≤ s - 1` yields
   `Papers.arxiv_2305_04983.claim_4_4_goodmu`, from which `Claim 4.5`, `Claim 4.3`, `Theorem 4.1`,
   and `Theorem 1.3` follow in full generality.
