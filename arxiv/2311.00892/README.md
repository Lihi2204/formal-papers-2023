# A PTAS for $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals (`arXiv:2311.00892`)

Lean 4 (`v4.36.0`) formalization of **Vincent Cohen-Addad, Chenglin Fan, Suprovat Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, and Tony Chang Wang**, *"A PTAS for $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals"* (`arXiv:2311.00892`).

All declarations live inside `namespace Papers.arxiv_2311_00892` and are proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A PTAS for $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals*
- **Author(s)**: Vincent Cohen-Addad, Chenglin Fan, Suprovat Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang
- **Copyright**: Copyright © 2023 Vincent Cohen-Addad, Chenglin Fan, Suprovat Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00892 (`arXiv:2311.00892`); arXiv:2311.00892
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

- **Additive PTAS (Section 3, Theorem `thm:additive`)**: Full proof of supersaturated Kövári–Sós–Turán (`lem:kst1`), core piece covering (`lem:kst`), repaired row-space inner-product lemma (`lem:linear`), Affine Helly theorem and repaired `Supercore` proposition (`P:supercore`), bounded-alphabet reduction (`prop:maxptas-blackbox`), bipartite dense Max-2-CSP additive approximation, and Theorem `thm:additive`.
- **Multiplicative PTAS (Section 4, Theorem `thm:main`)**: Full 4-phase proof covering the Layer Lemma (unconditional `≤ k + 1` and nonzero `≤ k`), VC dimension of affine subspaces and hyperplanes (`≤ k + 1`), uniform deviation and basis change, full Voting Lemma (`lem:min`, both First and Second Claims), hyperblock trichotomy and area bound (`claim:half-clean`, `claim:clean`), explicit parameter hierarchy (`PTASParams`), Phases 1–4, and Theorem `thm:main` (both structural voting form and Thom-encoded rational-matrix output).
- **Real-Algebraic Solver & Thom Encodings (Section 2.2, `thm:ETR`)**: Connects `TauCeti`'s Rolle theorem and Thom encodings (`Polynomial.thomEncoding`) with `CslibFrontier`'s critical-point univariate reduction (`MvPolynomial.CriticalSystem`) and certified polynomial-time Sturm root isolation (`Cslib.Complexity.RealAlgebraic.isolateRootsTotal_computableInPolyTime`) to prove uniqueness of `ThomReal`, univariate feasibility reduction for real polynomial systems (`exists_zero_iff_univariate_root_lt_of_polySystem`), and existence of Thom-encoded solutions for rational supercores (`exists_thomEncoded_supercore_solution`) and `(1 + ε)`-approximate factorizations (`exists_thomEncoded_multiplicative_l0_approx`).
- **Hardness of Approximation (Section 5, Theorem `thm:hardness`)**: Full multi-tape Turing machine polynomial-time reduction `setCoverToL0LRA` (using `CslibFrontier`'s certified polynomial-time Bareiss–Jordan rational linear algebra `ratKernelBasis_computableInPolyTime` and `ratSolve_computableInPolyTime`), proving Claim `main.tex:1507–1512`, exact-cover completeness, and unconditional soundness. This yields:
  1. **Unconditional constant-factor NP-hardness** of `GapL0LRA c` for every constant `c > 1` (`gapL0LRA_npHard_const`, `P_eq_NP_of_l0LRA_approx_const`), proved directly by establishing exact-YES completeness of `CslibFrontier`'s Lund–Yannakakis Set Cover reduction (`setSystemOf_exact_complete`);
  2. **Conditional $\Omega(\log N)$-gap NP-hardness** (`gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard`) reducing Theorem `thm:set-cover` (Feige / Dinur–Steurer `ExactGapSetCoverFn` with $\Omega(\log n)$ gap) to `GapL0LRAFn` with $\Omega(\log N)$ gap; and
  3. **Per-instance $\Omega(\log N)$-gap families** (`exists_l0LRA_log_gap`) directly from `Cslib.Complexity.exists_setCover_log_gap`.

## Upstream Libraries Reused

- **`Mathlib`**: `Matrix`, `EuclideanSpace`, `AffineSubspace`, `Submodule.starProjection`, `Finset.vcDim`, `MvPolynomial`, `Polynomial.hasDerivAt`, `exists_deriv_eq_zero`, `Matrix.exists_mulVec_eq_zero_iff`.
- **`TauCeti`**: `TauCeti.PolynomialRolle`, `Polynomial.thomEncoding`, `Polynomial.thomEncoding_mem_thomEncodings`, `Polynomial.existsUnique_eval_eq_zero_thomEncoding_eq`.
- **`CslibFrontier`**:
  - `Matrix.rigidity` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity`) — canonical carrier for `l0Opt`.
  - `MvPolynomial.CriticalSystem.{exists_mem_coordinateRootGrid_of_isClopen, leadingCoeff_swap_parametricCoordinatePolynomial_bounds, exists_zero_iff_exists_root_lt_at_integerParameterExclusion}` and `Cslib.Complexity.RealAlgebraic.isolateRootsTotal_computableInPolyTime`.
  - `Cslib.LinearAlgebra.{rationalElim, ratKernelBasis, ratSolve}` and their polynomial-time Turing machine certificates `ratKernelBasis_computableInPolyTime`, `ratSolve_computableInPolyTime`.
  - `Cslib.Complexity.{SetSystem, GapSetCoverFn, PromiseProblem, PromiseP, GapLabelCover, exists_GapLabelCover_npHard, exists_setCover_log_gap}` and `Cslib.Complexity.SetCoverReduction.*`.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2311_00892.lean`](Papers/arxiv_2311_00892/) | Umbrella re-export module |
| [`Defs.lean`](Papers/arxiv_2311_00892/Defs.lean) | `l0Error`, `submatrixL0Error`, `l0Opt` (`Matrix.rigidity`), `ProjectionConstraints`, `Supercore`, `LayerDecomposition`, `BlockStatus`, `IsTauGoodLayer`, `ExactGapSetCoverFn`, `L0LRAInstance`, `encL0LRA`, `GapL0LRAFn`, `ThomReal`, `ThomEncodedFactorization` |
| [`KovariSosTuran.lean`](Papers/arxiv_2311_00892/KovariSosTuran.lean) | `supersaturated_kst` (`lem:kst1`), `card_inefficientEdges_le`, `exists_core_covering_pieces` (`lem:kst`), counterexample and row-space repair for `lem:linear` |
| [`Supercore.lean`](Papers/arxiv_2311_00892/Supercore.lean) | `helly_affineSubspace`, counterexample `not_helly_affineSubspace_of_le_rank`, `kappa1`, `exists_supercore_near_opt` (`P:supercore`) |
| [`AdditivePTAS.lean`](Papers/arxiv_2311_00892/AdditivePTAS.lean) | `exists_restricted_alphabet_family` (`prop:maxptas-blackbox`), `dense_bipartite_max2csp_additive_approx`, `exists_additive_l0_approx` (`thm:additive`) |
| [`LayersAndBlocks.lean`](Papers/arxiv_2311_00892/LayersAndBlocks.lean) | `LayerSystem`, `exists_layer_decomposition`, `exists_layer_decomposition_nonzero`, `not_exists_layers_le_rank_with_zero`, `inner_eq_inner_proj_of_clean` (`claim:clean`), superlayers, `halfCleanHyperblock_card_le` (`claim:half-clean`), `mRow`/`mCol` |
| [`Phase1Samples.lean`](Papers/arxiv_2311_00892/Phase1Samples.lean) | `vcDim_affineSubspaces_le`, `vcDim_hyperplanes_le`, `prob_vc_uniform_deviation_le`, `prob_not_isTauGoodLayer_le`, `prob_not_span_layer_le`, `exists_basis_change_eq_std` |
| [`VotingCore.lean`](Papers/arxiv_2311_00892/VotingCore.lean) | `VotingSample`, `IsVotingMinimizer`, `voting_eq_target_of_gamma_le`, `prob_single_layer_gamma_gt_le`, `prob_tail_layers_gamma_ge_le`, `voting_mistake_prob_le` (`lem:min` First Claim) |
| [`VotingLemma.lean`](Papers/arxiv_2311_00892/VotingLemma.lean) | `abs_betaLayer_sub_gammaLayer_le`, `voting_method2_layer_bound`, `voting_expected_error_le` (`lem:min` Second Claim), `voting_lemma` (full `lem:min`) |
| [`PTASParams.lean`](Papers/arxiv_2311_00892/PTASParams.lean) | `PTASParams`, `mkPTASParams`, `mkPTASParams_valid`, `LayerSystem.perturb`, `PerfectInitialSample`, `prob_perfectInitialSample_ge` |
| [`PTASPhase2.lean`](Papers/arxiv_2311_00892/PTASPhase2.lean) | `exists_phase2_row_voted`, `exists_phase2_voted_solution` (two-sided Phase 2 voting) |
| [`Hyperblocks.lean`](Papers/arxiv_2311_00892/Hyperblocks.lean) | `sameColHyper_of_between`, `hyperblock_trichotomy`, `hyperRepRow`/`hyperRepCol`, `buildHyperblockConstraints`, `l0Error_eq_sum_blocks` |
| [`MultiplicativePTAS.lean`](Papers/arxiv_2311_00892/MultiplicativePTAS.lean) | `exists_phase3_alphabet_solution`, `exists_phase4_voted_solution`, `exists_multiplicative_l0_approx_voting`, `exists_multiplicative_l0_approx` (`thm:main`) |
| [`RealAlgebraicSolver.lean`](Papers/arxiv_2311_00892/RealAlgebraicSolver.lean) | `polynomialRolle_real`, `ThomReal.unique_val`, `exists_thomReal_solution_of_polySystem`, `exists_zero_iff_univariate_root_lt_of_polySystem` (`thm:ETR`), `exists_thomEncoded_supercore_solution`, `exists_thomEncoded_multiplicative_l0_approx` |
| [`Hardness.lean`](Papers/arxiv_2311_00892/Hardness.lean) | `setCoverToL0LRA`, `computableInPolyTime_setCoverToL0LRA`, `colSpace_eq_ker_of_diffCount_le`, `setCoverToL0LRA_complete`, `setCoverToL0LRA_sound`, `gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard`, `setSystemOf_exact_complete`, `gapL0LRA_npHard_const`, `P_eq_NP_of_l0LRA_approx_const`, `exists_l0LRA_log_gap` |
| [`Witnesses.lean`](Papers/arxiv_2311_00892/Witnesses.lean) | Unconditional non-degenerate joint-hypothesis witnesses for all headline objects and promise problems |

## Correspondence to `main.tex`

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2311_00892` | Status |
| :--- | :--- | :--- |
| Theorem `thm:main` (`main.tex:209–214`) | `exists_multiplicative_l0_approx_voting`, `exists_multiplicative_l0_approx`, `exists_thomEncoded_multiplicative_l0_approx` | Proved (structural voting + Thom-encoded output) |
| Theorem `thm:additive` (`main.tex:230–232`) | `exists_additive_l0_approx` | Proved |
| Theorem `thm:hardness` (`main.tex:239–241, 1480–1514`) | `gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard`, `gapL0LRA_npHard_const`, `P_eq_NP_of_l0LRA_approx_const`, `exists_l0LRA_log_gap` | Proved (unconditional constant-factor + conditional $\Omega(\log N)$ from `thm:set-cover` + per-instance $\Omega(\log N)$) |
| Theorem `thm:ETR` & Thom encodings (`main.tex:591–600`) | `exists_zero_iff_univariate_root_lt_of_polySystem`, `univariate_root_isolation_polyTime`, `exists_thomReal_solution_of_polySystem`, `ThomReal.unique_val`, `exists_thomEncoded_supercore_solution` | Proved via `CslibFrontier` + `TauCeti` |
| Lemma `lem:kst1` (`main.tex:609–612`) | `supersaturated_kst` | Proved |
| Proposition `P:supercore` (`main.tex:718–723`) | `exists_supercore_near_opt`, `not_helly_affineSubspace_of_le_rank` | Repaired (`≤ k + 1` auxiliary cores; see Formalization Notes) |
| Lemma `lem:kst` (`main.tex:751–753`) | `exists_core_covering_pieces` | Proved |
| Claim (`main.tex:765–767`) | `card_inefficientEdges_le` | Proved |
| Lemma `lem:linear` (`main.tex:797–803`) | `inner_eq_of_mulVec_eq_rowSpace`, `not_inner_eq_of_mulVec_eq_colSpace` | Repaired (row spaces; see Formalization Notes) |
| Layer Lemma (`main.tex:879–906`) | `exists_layer_decomposition`, `exists_layer_decomposition_nonzero`, `not_exists_layers_le_rank_with_zero` | Proved (`ℓ ≤ k + 1` general, `ℓ ≤ k` nonzero; see Formalization Notes) |
| Claim `claim:half-clean` (`main.tex:1023–1025`) | `halfCleanHyperblock_card_le` | Proved |
| Lemma `lem:min` (`main.tex:1071–1077, 1309–1473`) | `voting_mistake_prob_le`, `voting_expected_error_le`, `voting_lemma` | Proved (both First and Second Claims) |
| Claim `claim:clean` (`main.tex:1139–1146`) | `inner_eq_inner_proj_of_clean` | Proved |
| Proposition `prop:maxptas-blackbox` (`main.tex:1181–1204`) | `exists_restricted_alphabet_family` | Proved |
| Claim (`main.tex:1332–1334`) | `voting_eq_target_of_gamma_le` | Proved |
| Theorem `thm:set-cover` (`main.tex:1484–1490`) | `exactGapSetCover_npHard_const` (constant gap); passed as explicit hypothesis in `gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard` | Unconditional constant gap; $\Omega(\log n)$ parameterized |
| Claim (`main.tex:1507–1512`) | `colSpace_eq_ker_of_diffCount_le` | Proved |

## Formalization Notes

1. **Row-space vs. column-space wording in Lemma `lem:linear` (`main.tex:797–803`, `arXiv:2311.00892`)**:
   The text of Lemma `lem:linear` states that vectors $u, v \in \mathbb{R}^k$ lying in the *column spaces* of $A$ and $B$ with $A u' = A u$ and $B v' = B v$ satisfy $\langle u, v \rangle = \langle u', v' \rangle$. For non-symmetric matrices this fails because $\ker(A) = (\mathrm{row}(A))^\perp$ rather than $(\mathrm{col}(A))^\perp$. `not_inner_eq_of_mulVec_eq_colSpace` proves an explicit $2 \times 2$ counterexample over $\mathbb{R}$, and `inner_eq_of_mulVec_eq_rowSpace` proves the intended statement with row spaces (matching how Lemma `lem:linear` is applied to piece constraints in Section 3).
2. **Helly bound `k + 1` in Proposition `P:supercore` (`main.tex:787, 819`, `arXiv:2311.00892`)**:
   In the proof of Proposition `P:supercore`, intersecting a family of affine subspaces of $\mathbb{R}^k$ is bounded using at most $k$ constraints, whereas the Affine Helly theorem in $\mathbb{R}^k$ requires at most $k + 1$ constraints (for example, three pairwise-intersecting lines in $\mathbb{R}^2$ with empty triple intersection, formalized in `not_helly_affineSubspace_of_le_rank`). We prove the sharp Affine Helly theorem `helly_affineSubspace` and prove `exists_supercore_near_opt` with at most $k + 1$ auxiliary cores (adjusting `kappa1` by one factor while preserving the same asymptotic bound and all downstream results).
3. **Zero vectors in the Layer Lemma (`main.tex:879–906`, `arXiv:2311.00892`)**:
   The Layer Lemma states that any finite family in $\mathbb{R}^k$ decomposes into $\ell \le k$ layers. When the zero vector is present with high multiplicity, $\{0\}$ forms a $0$-dimensional first layer before the dimension rises from $0$ to $k$, which forces $\ell = k + 1$ layers; `not_exists_layers_le_rank_with_zero` proves an explicit witness in $\mathbb{R}^1$ with 21 vectors (20 copies of $0$ and one copy of $1$) at $\delta_0 = 1 / 20$. We prove `exists_layer_decomposition` with $\ell \le k + 1$ unconditionally (used throughout Phases 1–4) and `exists_layer_decomposition_nonzero` with the sharp bound $\ell \le k$ when all vectors are nonzero.

## Implementation Notes

- **Second Claim of Lemma `lem:min` (`main.tex:1382, 1437–1451`)**: Uniform VC deviation for both $\{W_{i, y}\}_y$ and $\{N_y \cap W_i\}_y$ is combined via a two-valued deviation threshold `τ'` and weighted Chernoff tail-layer bounds (`prob_tail_layers_gamma_ge_le`, `voting_method2_layer_bound`, `voting_expected_error_le`).
- **Layer-decay preservation in Phase 2b and Phase 4 (`main.tex:1118–1122, 1265–1272`)**: `exists_phase2_row_voted` filters to good samples where at most a $\delta_0 / 2$ fraction of rows per layer are mistaken (`phase2_goodSmall_card_ge`), preserving `LayerSystem` invariants via `LayerSystem.perturb`; Phase 4 (`exists_phase4_voted_solution`) constructs a fresh `LayerDecomposition` on the Phase-3 bounded-alphabet column vectors before invoking Lemma `lem:min`.
- **Hyperblock trichotomy (`main.tex:1001–1012`)**: `hyperblock_trichotomy` uses interval convexity of column and row hyperblock classes (`sameColHyper_of_between`) under $\delta_2 < \varepsilon_1^2$.
- **Section 5 reduction (`main.tex:1480–1514`)**: When $A w = -1$ is infeasible, `setCoverToL0LRA` outputs the $(m + 1) \times (m + 1)$ all-ones matrix with target rank $0$ (whose optimal $\ell_0$-error is $(m + 1)^2 \ge m \ge \mathrm{optCoverSize}(S)$ for any coverable $S$), certifying polynomial-time computability unconditionally on multi-tape Turing machines via `CslibFrontier`'s Bareiss–Jordan elimination. Because `CslibFrontier` provides unconditional NP-hardness of constant-round `GapLabelCover` (giving constant-factor NP-hardness for every $c > 1$) alongside per-instance $\Omega(\log n)$ Set Cover gaps (`exists_setCover_log_gap`), we prove both unconditional constant-factor NP-hardness (`gapL0LRA_npHard_const`) and the exact polynomial-time reduction from logarithmic-gap Exact-Yes Set Cover (Theorem `thm:set-cover`, Feige / Dinur–Steurer) to logarithmic-gap $\ell_0$-LRA (`gapL0LRA_log_npHard_of_exactGapSetCover_log_npHard`).
