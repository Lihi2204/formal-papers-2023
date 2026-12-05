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

public import Papers.arxiv_2312_09592.Superconvergence.Projection
public import Papers.arxiv_2312_09592.Superconvergence.GaussRadau
public import Papers.arxiv_2312_09592.Superconvergence.SemiDiscreteError
public import Papers.arxiv_2312_09592.Superconvergence.InterfaceTraces
public import Papers.arxiv_2312_09592.Superconvergence.NegativeNorm
public import Papers.arxiv_2312_09592.Superconvergence.PostProcessing

/-!
# Spatial Superconvergence of SIAC Post-Processed Discontinuous Galerkin Solutions

Umbrella module re-exporting the orthogonal $L^2$ projection, polynomial inverse bounds, and
semi-discrete linear advection DG evolution (`Superconvergence.Projection`), the upwind
Gauss–Radau projection (`Superconvergence.GaussRadau`), the semi-discrete $O(h^{p+1})$ $L^2$ error
bound (`Superconvergence.SemiDiscreteError`), the $O(h^{p+1/2})$ interface trace estimate
(`Superconvergence.InterfaceTraces`), the $O(h^{2p+1})$ negative-order dual error bound and
divided-difference translation invariance (`Superconvergence.NegativeNorm`), and the
Cockburn–Luskin–Shu–Süli $O(h^{2p+1})$ $L^2([a, b])$ SIAC post-processing superconvergence theorem
(`Superconvergence.PostProcessing`) from Xiaozhou Li, *Efficient Time Discretization for Exploring
Spatial Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`).
-/
