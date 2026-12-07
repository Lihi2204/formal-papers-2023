module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.Spaces
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.SpatialRK

/-!
# Spatial Discontinuous Galerkin Discretization, Lax–Friedrichs Flux, and RKDG Time-Step Scaling

Umbrella module re-exporting the spatial discontinuous Galerkin spaces, topological interface
traces, and Legendre modal basis isometry (`DiscontinuousGalerkin.Spaces`) together with the
Lax–Friedrichs semi-discrete DG operator, TVD RK3 / classical RK4 Runge–Kutta schemes, and
superconvergence time-step scaling (`DiscontinuousGalerkin.SpatialRK`) from Xiaozhou Li,
*Efficient Time Discretization for Exploring Spatial Superconvergence of Discontinuous Galerkin
Methods* (`arXiv:2312.09592v2`).
-/
