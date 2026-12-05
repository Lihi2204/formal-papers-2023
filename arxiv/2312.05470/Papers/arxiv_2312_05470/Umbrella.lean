/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05470.Algorithms
public import Papers.arxiv_2312_05470.ContractionMatrix
public import Papers.arxiv_2312_05470.Counterexamples
public import Papers.arxiv_2312_05470.ErrorAnalysis
public import Papers.arxiv_2312_05470.OptimalTime
public import Papers.arxiv_2312_05470.OptimalTimeOptimality
public import Papers.arxiv_2312_05470.OriginalRCMC
public import Papers.arxiv_2312_05470.RankOneUpdateM
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.SimplexProjection
public import Papers.arxiv_2312_05470.StabilizationAndDPP
public import Papers.arxiv_2312_05470.WeightedNorms
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum

/-!
# Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance

Root umbrella re-exporting the Lean 4 formalization of:

* **Title**: *Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed
  Balance*
* **Authors**: Satoru Iwata, Taihei Oki, Shinsaku Sakaue
* **Source**: `arXiv:2312.05470`, DOI `10.1137/24m1668639`

All mathematical statements and proofs across Sections 1–5 (plus Section 6 mathematical reference
time definitions) of `main.tex` and Sections A–F of `supplement.tex` are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace
Papers.arxiv_2312_05470`.

## Modules

* `WeightedSpace`, `WeightedSpectrum`, `WeightedNorms`: diagonal `π`-inner product spaces,
  whitening congruence, `π`-Loewner order, `π`-PSD square root, and operator norms.
* `RateConstantMatrix`: rate constant matrices, graph Laplacian, M-matrix structure, master equation
  semigroup, QSSA subspace, and Schur-complement closure.
* `SimplexProjection`: `π`-weighted simplex projection, Pythagorean bound, KKT characterization,
  and water-filling algorithm.
* `ContractionMatrix`: Type A/B contraction matrices, `(V1)`–`(V4)` characterizations, Loewner
  bounds, and Woodbury complement `I - V_B`.
* `OptimalTime`, `OptimalTimeOptimality`: scalar minimax objective and global optimality of
  `t* = ln 2 / √(ab)`.
* `ErrorAnalysis`: relative `π`-weighted error, uniform bound, eigenbasis expansion, commutator
  estimates, main error theorem `thm_error_main_pointwise` / `thm_error_main_expectation`, and
  optimal-time corollary.
* `OriginalRCMC`: original RCMC method (`alg:original`), Schur representation, rank bound, and
  equivalence with Type A contraction.
* `Algorithms`, `StabilizationAndDPP`, `RankOneUpdateM`: Algorithm 1, reference-time monotonicity,
  incremental `π`-Cholesky update of `-K`, sign stabilization, Gershgorin time computation, DPP MAP
  inference submodularity, and rank-one `π`-Cholesky update for `M^(k)`.
* `Counterexamples`: compiling counterexamples and sharp repairs for verified source
  discrepancies documented in `Papers/arxiv_2312_05470/README.md`.
-/

namespace Papers.arxiv_2312_05470
end Papers.arxiv_2312_05470
