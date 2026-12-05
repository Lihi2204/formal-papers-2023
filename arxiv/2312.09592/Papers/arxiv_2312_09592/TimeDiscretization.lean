module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v1), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09592.TimeDiscretization.Schemes
public import Papers.arxiv_2312_09592.TimeDiscretization.NodeComparison
public import Papers.arxiv_2312_09592.TimeDiscretization.StageAnalysis
public import Papers.arxiv_2312_09592.TimeDiscretization.Convergence
public import Papers.arxiv_2312_09592.TimeDiscretization.Adaptive
public import Papers.arxiv_2312_09592.TimeDiscretization.SpaceTime

/-!
# Explicit Spectral Discontinuous Galerkin and Spectral Deferred Correction Time Discretizations

Umbrella module re-exporting the `ExSDG` and `ExSDC` time discretization schemes and initial-stage
counterexample (`TimeDiscretization.Schemes`), Remark 4.2 quadrature non-exactness and collocation
order-reduction barriers (`TimeDiscretization.NodeComparison`), local sweep contraction and stage
error analysis (`TimeDiscretization.StageAnalysis`), $\min\{2p+1, K+1\}$-order global convergence on
$\mathbb{R}^{n_s}$ (`TimeDiscretization.Convergence`), adaptive stopping error indicators
(`TimeDiscretization.Adaptive`), and Remark 4.1, per-step operator-evaluation parity, coupled
space-time $O(h^{2p+1} + \Delta t^{2p+1})$ post-processed convergence, and Section 5 benchmarks
(`TimeDiscretization.SpaceTime`) from Xiaozhou Li, *Efficient Time Discretization for Exploring
Spatial Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`).
-/
