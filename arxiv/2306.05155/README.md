# Distance and Distance Signless Laplacian Spectral Radius of Complements of Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Iswar Mahato and M. Rajesh Kannan, *A note on the distance and distance signless Laplacian spectral radius of complements of trees* (`arXiv:2306.05155`, `15-04-2023.tex`, published in *Linear Algebra and its Applications*, DOI `10.1016/j.laa.2023.06.029`).

Verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

## Formalization Notes

The notes below record verified statement and proof discrepancies in the compiled source `15-04-2023.tex` (`arXiv:2306.05155`), together with compiling Lean 4 counterexamples and amended formulations.

### 1. Remark `\label{remark}` (`15-04-2023.tex`, lines 54–56): Missing Adjacency and Non-Pendant Hypotheses

- **Compiled source**: States unconditionally for any tree $T$ and Kelmans transformation $T'$ that the number of pendant vertices increases by $1$ and $\diam(T') \in \{\diam(T), \diam(T) - 1\}$.
- **Note**: Both conclusions require $uv \in E(T)$ (to preserve connectedness and the tree property), and the pendant-count increment requires neither $u$ nor $v$ to be a pendant vertex of $T$.
- **Counterexample**: [`remark_counterexample_pendant`](Papers/arxiv_2306_05155/Counterexamples.lean) exhibits `pathGraph 4`:
  1. Along the pendant edge `0 ~ 1`, `(pathGraph 4).kelmans 0 1` leaves `(pendantFinset ((pathGraph 4).kelmans 0 1)).card = (pendantFinset (pathGraph 4)).card = 2`.
  2. For non-adjacent vertices `0` and `3`, `(pathGraph 4).kelmans 0 3` is disconnected and not a tree.
- **Formalization**: [`isTree_kelmans_of_adj`](Papers/arxiv_2306_05155/Kelmans.lean) and [`diam_kelmans_repaired`](Papers/arxiv_2306_05155/Kelmans.lean) assume `T.Adj u v`, and [`card_pendantFinset_kelmans_repaired`](Papers/arxiv_2306_05155/Kelmans.lean) assumes `T.Adj u v`, `¬ T.IsTerminalVertex u`, and `¬ T.IsTerminalVertex v`.

### 2. Theorem `\label{Dist-comple-min}` (`15-04-2023.tex`, lines 72–74; Lin–Drury 2017, Theorem 5): Strict Inequality and Vertex-Label Typo

- **Compiled source**: Prints $\lambda_1(\overline{T'}) > \lambda_1(\overline{P_n})$ with equality if and only if $T \cong P_n$.
- **Note**: $T'$ is a typographical slip for $T$, and the inequality must be non-strict ($\geq$) when $T \cong P_n$ is permitted.
- **Counterexample**: [`not_distSpectralRadius_compl_pathGraph_five_gt`](Papers/arxiv_2306_05155/Counterexamples.lean) verifies that `T = pathGraph 5` satisfies all stated hypotheses (`5 ≥ 4`, tree, `≄ starGraph 0`) while strict inequality fails (`¬ ((pathGraph 5)ᶜ.distSpectralRadius < (pathGraph 5)ᶜ.distSpectralRadius)`).
- **Formalization**: [`distSpectralRadius_compl_ge_pathGraph`](Papers/arxiv_2306_05155/SpectralMonotonicity.lean) proves `λ₁((pathGraph n)ᶜ) ≤ λ₁(Tᶜ)` for every non-star tree `T` on `n ≥ 4` vertices, and [`distSpectralRadius_compl_eq_pathGraph_iff`](Papers/arxiv_2306_05155/SpectralMonotonicity.lean) characterizes equality as `Nonempty (T ≃g pathGraph n)`.

### 3. Section 2 Proofs (`15-04-2023.tex`, lines 132, 135, 158, 189): Distance-Matrix Coefficient and Remaining-Pair Inequalities

- **Compiled source**:
  1. The proof of Theorem `\label{dist-comple}` (lines 132 and 135) writes $D(\overline{T}) = 2A(T) + J - I$ and $2A(T_1) - 2A(T)$ (yielding factor $4$ in line 136).
  2. The proofs of Theorems `\label{distsign-comple}` and `\label{dalpha-comple}` (lines 158 and 189) state that all remaining pairwise complement distances are equal between $\overline{T}$ and $\overline{T_1}$.
- **Note**:
  1. Since adjacent vertices in a tree $T$ with $\diam(T) \geq 4$ have distance $2 = 1 + 1$ in $\overline{T}$, the exact matrix identity is $D(\overline{T}) = A(T) + J - I$ (verified in [`distanceMatrix_compl_eq_adjMatrix_add_of_four_le_diam`](Papers/arxiv_2306_05155/ComplTree.lean)), so the difference bound is $D(\overline{T_1}) - D(\overline{T}) \geq A(T_1) - A(T)$ with factor $2(x_u - x_v)\sum_{z \in S} x_z$.
  2. For remaining distinct pairs $\{a, b\}$, the complement distance can strictly increase from $2$ to $3$ when $\diam(T) = 4$ drops to $\diam(T_1) = 3$, so only the entrywise inequality $d_{\overline{T}}(a, b) \leq d_{\overline{T_1}}(a, b)$ holds in general (verified in [`compl_dist_genTreeShift_cases`](Papers/arxiv_2306_05155/GeneralizedTreeShift.lean)).
- **Impact**: Both Theorems `\label{dist-comple}` and `\label{distsign-comple}` remain completely true and are proved unconditionally in [`distSpectralRadius_compl_properGTS_gt`](Papers/arxiv_2306_05155/SpectralMonotonicity.lean) and [`distSignlessLapSpectralRadius_compl_properGTS_gt`](Papers/arxiv_2306_05155/SpectralMonotonicity.lean).

### 4. Theorem `\label{dalpha-comple}` (`15-04-2023.tex`, lines 174–176): Missing `α < 1` Hypothesis for Strict Monotonicity

- **Compiled source**: States unconditionally (following Section `\label{sec1}` where $\alpha \in [0, 1]$) that a proper GTS on a tree $T$ with $\diam(T) \geq 4$ satisfies $\rho_\alpha(\overline{T_1}) > \rho_\alpha(\overline{T})$.
- **Note**: At $\alpha = 1$, $D_1(\overline{T}) = \Tr(\overline{T})$ is diagonal, so $\rho_1(\overline{T})$ equals the maximum vertex transmission in $\overline{T}$. If the proper GTS does not increase the maximum vertex degree of $T$ (or another vertex already attains a strictly larger degree than $u$ and $v$), $\rho_1(\overline{T_1}) = \rho_1(\overline{T})$.
- **Counterexample**: [`not_distAlphaSpectralRadius_compl_properGTS_gt_at_one`](Papers/arxiv_2306_05155/Counterexamples.lean) constructs `dalphaOneCounterexampleTree : SimpleGraph (Fin 7)` (`0-1-2-3-4-5` with pendant `6` at `1`), proves it is a tree of diameter `5 ≥ 4` with proper GTS pair `(3, 4)`, and proves `dalphaOneCounterexampleTreeᶜ.distAlphaSpectralRadius 1 = 9 = (genTreeShift dalphaOneCounterexampleTree 3 4)ᶜ.distAlphaSpectralRadius 1` (vertex `1` retains maximum degree `3` in both trees). Meanwhile, [`dalphaOneCounterexampleTree_distAlphaSpectralRadius_lt_of_lt_one`](Papers/arxiv_2306_05155/Counterexamples.lean) confirms strict monotonicity holds on this exact tree for every `0 ≤ α < 1`.
- **Formalization**: [`distAlphaSpectralRadius_compl_properGTS_gt`](Papers/arxiv_2306_05155/SpectralMonotonicity.lean) assumes `0 ≤ α` and `α < 1`. Part 3 of the Final Theorem ([`pathGraphCompl_distAlphaSpectralRadius_lt`](Papers/arxiv_2306_05155/SpectralMonotonicity.lean)) nevertheless holds for all `0 ≤ α ≤ 1`: at `α = 1`, [`maxTransmission_compl_pathGraph`](Papers/arxiv_2306_05155/ComplTree.lean) gives `ρ₁((pathGraph n)ᶜ) = n + 1`, whereas [`card_add_two_le_maxTransmission_compl`](Papers/arxiv_2306_05155/ComplTree.lean) gives `n + 2 ≤ ρ₁(Tᶜ)` for every non-star, non-path tree `T`.

## Source & Attribution

- **Title**: *A note on the distance and distance signless Laplacian spectral radius of complements of trees*
- **Author(s)**: Iswar Mahato, M. Rajesh Kannan
- **Copyright**: Copyright © 2023 Iswar Mahato, M. Rajesh Kannan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05155 (`arXiv:2306.05155v1`); DOI: https://doi.org/10.1016/j.laa.2023.06.029; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All compiled mathematical definitions, constructions, remarks, counterexamples, figure data (`T-tilde.jpg`), and theorems of `15-04-2023.tex` (`arXiv:2306.05155`) are formalized on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `PaperLib/Combinatorics/DistanceSpectrum/DAlpha.lean`):

- **Complement structure & transmissions**: connectedness of `Tᶜ` for `3 ≤ T.diam`, the distance matrix identity `D(Tᶜ) = A(T) + J - I` for `4 ≤ T.diam`, pendant-count characterizations, `4`-vertex tree classification, and complement vertex-transmission bounds.
- **Kelmans transformation & Lin–Drury results**: repaired invariants for Remark `\label{remark}`, non-strict Kelmans monotonicity, and strict monotonicity under edge collapse plus pendant attachment (`\label{transfom 2}` via `edgeCollapsePendant` and `edgeCollapsePendantIsoKelmans`).
- **Counterexamples & Figure 1 (`T-tilde.jpg`)**: disproofs of the unguarded Kelmans remark (`pathGraph 4`) and literal strict inequality typo in `\label{Dist-comple-min}` (`pathGraph 5`), non-reachability of `tildeTree` (`spiderGraph ![2, 2, 2]`) and arbitrary order-`n` trees with `3` pendant vertices and `diam ≤ n - 3`, and a `7`-vertex sharpness example showing `α < 1` is necessary in Theorem `\label{dalpha-comple}`.
- **Generalized tree shift & extremal path complement**: Csikvári's GTS operation, path-reversal symmetry (`genTreeShiftSymmIso`), pendant-endpoint invariance, poset minimality/maximality, strict spectral monotonicity for `D_α` (`0 ≤ α < 1`), `D`, and `D^Q` under proper GTS, amended Theorem `\label{Dist-comple-min}`, and the Final Theorem establishing strict minimality of `(pathGraph n)ᶜ` for all `0 ≤ α ≤ 1`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2306_05155`](Papers/arxiv_2306_05155/) | Root export umbrella |
| [`ComplTree`](Papers/arxiv_2306_05155/ComplTree.lean) | Diameters, star classification, complement distances & matrix identity, pendant counts, transmissions |
| [`Kelmans`](Papers/arxiv_2306_05155/Kelmans.lean) | Repaired Kelmans invariants and Lin–Drury monotonicity theorems |
| [`GeneralizedTreeShift`](Papers/arxiv_2306_05155/GeneralizedTreeShift.lean) | Definition `\label{GTS}`, invariants, metric comparisons, `GTSChain` |
| [`ShiftSymmetry`](Papers/arxiv_2306_05155/ShiftSymmetry.lean) | `genTreeShiftSymmIso`, pendant invariance, minimal/maximal poset extrema |
| [`SpectralMonotonicity`](Papers/arxiv_2306_05155/SpectralMonotonicity.lean) | `\label{dalpha-comple}`, Final Theorem, `broomFive` witness |
| [`Counterexamples`](Papers/arxiv_2306_05155/Counterexamples.lean) | Disproofs of unguarded `\label{remark}` and `>` typo, Figure 1 `tildeTree` non-reachability, `α = 1` sharpness |

## Source Correspondence

| Source Item (`15-04-2023.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section `\label{sec1}` definitions | `SimpleGraph.distAlphaMatrix`, `SimpleGraph.distAlphaSpectralRadius`, `SimpleGraph.distSpectralRadius`, `SimpleGraph.distSignlessLapSpectralRadius` |
| Remark `\label{remark}` (L54–56) | `remark_counterexample_pendant`, `isTree_kelmans_of_adj`, `card_pendantFinset_kelmans_repaired`, `diam_kelmans_repaired` |
| Theorem `\label{transfom 1}` (L59–63) | `kelmans_eq_rotateEdges_sdiff_singleton_of_adj`, `distSpectralRadius_compl_kelmans_ge` |
| Theorem `\label{transfom 2}` (L66–68) | `edgeCollapsePendant`, `edgeCollapsePendantIsoKelmans`, `isTree_edgeCollapsePendant`, `distSpectralRadius_compl_kelmans_gt`, `distSpectralRadius_compl_edgeCollapsePendant_gt` |
| Theorem `\label{Dist-comple-min}` (L72–74) | `not_distSpectralRadius_compl_pathGraph_five_gt`, `distSpectralRadius_compl_ge_pathGraph`, `distSpectralRadius_compl_eq_pathGraph_iff` |
| Figure `\label{fig1}` (`T-tilde.jpg`, L79–90) | `tildeTree`, `isTree_tildeTree`, `card_pendantFinset_tildeTree`, `diam_tildeTree`, `ReachableByKelmansTransform2`, `not_reachableByKelmansTransform2_of_three_pendants_diam_le`, `not_reachableByKelmansTransform2_tildeTree` |
| Definition `\label{GTS}` & Note (L102–106) | `gtsNeighbor`, `IsGTSPair`, `genTreeShift`, `IsProperGTSPair`, `iso_genTreeShift_of_isTerminalVertex`, `card_pendantFinset_genTreeShift` |
| Theorem `\label{GTS-minimal}` & poset extrema (L111–117) | `exists_properGTS_eq_of_not_iso_pathGraph`, `GTSChain`, `exists_gtsChain_from_pathGraph`, `not_exists_properGTS_eq_pathGraph`, `not_isProperGTSPair_starGraph`, `exists_isProperGTSPair_of_not_iso_starGraph` |
| Theorem `\label{dist-comple}` (L123–125) | `distSpectralRadius_compl_properGTS_gt` |
| Theorem `\label{distsign-comple}` (L143–145) | `distSignlessLapSpectralRadius_compl_properGTS_gt` |
| Theorem `\label{dalpha-comple}` (L174–176) | `distAlphaSpectralRadius_compl_properGTS_gt` (`0 ≤ α < 1`), `not_distAlphaSpectralRadius_compl_properGTS_gt_at_one` (`α = 1`) |
| Final Theorem (L208–215) | `pathGraphCompl_distSpectralRadius_lt`, `pathGraphCompl_distSignlessLapSpectralRadius_lt`, `pathGraphCompl_distAlphaSpectralRadius_lt`, `broomFive_joint_witness` |

## Verification

```bash
lake build PaperLib.Combinatorics.DistanceSpectrum.DAlpha
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2306_05155' PaperLib.Combinatorics.DistanceSpectrum.DAlpha
lake exe axioms --module 'Papers.arxiv_2306_05155'
```
