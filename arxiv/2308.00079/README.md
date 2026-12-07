# Convex relaxations for large-scale graphically structured nonconvex problems with spherical constraints: An optimal transport approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
> Robin Kenis, Emanuel Laude, and Panagiotis Patrinos, *"Convex relaxations for large-scale graphically structured nonconvex problems with spherical constraints: An optimal transport approach"*, `arXiv:2308.00079v2` ([https://arxiv.org/abs/2308.00079](https://arxiv.org/abs/2308.00079)).

## Source & Attribution

- **Title**: *Convex relaxations for large-scale graphically structured nonconvex problems with spherical constraints: An optimal transport approach*
- **Author(s)**: Robin Kenis, Emanuel Laude, Panagiotis Patrinos
- **Copyright**: Copyright © 2023 Robin Kenis, Emanuel Laude, Panagiotis Patrinos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.00079 (`arXiv:2308.00079v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- In **Corollary 3.4** (`thm:jackson`, `content.tex:218-220`, `arXiv:2308.00079v2`), the first sentence states the general-graph geodesic polynomial duality-gap bound as `4 C_m |\mathcal{E}| m / n`, whereas the second sentence (tree case) and the immediately following discussion (`content.tex:221`, comparing with the metric rate `2 C_m |\mathcal{E}| / n`) state `4 C_m |\mathcal{E}| / n` without the extra factor of `m` (since geodesic distance `d_g` on `S^m` has modulus of continuity `ω(t) = t` independent of `m`, so `ω(1/n) = 1/n` in Theorem 3.2 yields `4 C_m |\mathcal{E}| / n`). In `Papers.arxiv_2308_00079.jackson_geodesic_general_rate` (`Papers/arxiv_2308_00079/SphericalConvergence.lean`), we prove **both** the sharp bound `4 C_m |\mathcal{E}| / n` and the literal published bound `4 C_m |\mathcal{E}| m / n` for all `m : ℕ` and `n ≥ 1` (note that for `m = 0` on `S^0 = {-1, 1}`, every continuous function is already a degree-`1` polynomial so the duality gap vanishes identically, making both bounds `0 ≤ 0` hold).
- In **Theorem 3.2**, **Corollary 3.4**, and **Theorem 3.5** (`content.tex:210-230`), the authors write `m \in \mathbb{N}` (which in their convention often means positive dimension `m ≥ 1`, as needed for geodesic rotations in Lemma 3.6 and continuous tangent frames in Section 4.2). In our formalization (`general_spherical_convergence_rate`, `jackson_geodesic_general_rate`, and `geodesic_metric_convergence_rate`), all three theorems hold literally for **every** `m : ℕ` (including `m = 0`, where `S^0` is finite of cardinality `2` and every real function is affine), while Lemma 3.6 (`exists_geodesic_rotation`), Theorem 3.7 (`sphereJacksonOp_isLipschitz`), Theorem 3.8 part 2 (`degree_one_relaxation_metric`), and the Hairy Ball obstruction (`not_exists_continuous_tangent_frame_evenSphere`) explicitly assume `1 ≤ m` where positive dimension is mathematically required.
- Section 5 (`sec:experiments`) and Appendix F (`content_supplementary.tex:227-276`) report empirical numerical experiments (quiver plots, SAR interferometry, ROF image denoising/inpainting, pose graph optimization, and numerical multiplier plots) rather than mathematical theorems; the underlying optimization objectives and SDP reformulations are formalized in Sections 2–4.

## Statement-by-Statement Fidelity Table

| Source Item | Source Location | Lean Declaration | Module | Status |
| :--- | :--- | :--- | :--- | :--- |
| Problem `(P)`, `(R-P)`, `OT`, `(R-D)`, `(mR-D)` | `content.tex:4-163` | `mrfPrimalVal`, `globalMarginalVal`, `otCost`, `localMarginalVal`, `localMarginalDualVal`, `metricDualVal` | `Defs.lean` | Formalized |
| Ordering `(R-P) ≤ global = (P)` & weak duality | `content.tex:80-81,126` | `globalMarginalVal_eq_mrfPrimalVal`, `localMarginalVal_le_globalMarginalVal`, `localMarginalDualVal_le_localMarginalVal` | `Basic.lean` | Formalized |
| Unconstrained duals `(14)–(15)` | `content.tex:199-206` | `localMarginalDualVal_eq_unconstrainedDualVal`, `polyDualVal_eq_unconstrainedPolyDualVal` | `Basic.lean` | Formalized |
| **Theorem 2.1** (`thm:thightness_tree`) | `content.tex:84-99` | `localMarginalVal_eq_mrfPrimalVal_of_isDirectedTree` | `TreeTightness.lean` | Formalized |
| **Example A.1** (`ex:counterexample_LMP`) | `content_supplementary.tex:5-25` | `counterexample_LMP_primal_eq`, `counterexample_LMP_local_le`, `counterexample_LMP_not_tight` | `TreeTightness.lean` | Formalized |
| **Theorem 2.2** (`thm:duality_general`) | `content.tex:129-131` | `strong_duality_and_primal_existence` | `Duality.lean` | Formalized |
| **Definition 2.3** (`c`-transform & `c`-concavity) | `content.tex:136-144` | `TauCeti.cTransform`, `TauCeti.cTransformSymm`, `TauCeti.IsCConcave`, `cTransform_eq_cTransformSymm_of_symm` | `Duality.lean` | Formalized |
| **Theorem 2.4** (`thm:duality_existence`) | `content.tex:146-148` | `dual_maximizer_existence_cConcave`, `dual_maximizer_existence_cConcave_dist` | `Duality.lean` | Formalized |
| **Corollary 2.5** (`thm:duality_metric`) | `content.tex:165-167` | `metric_duality_and_attainment`, `metric_duality_and_attainment_dist` | `Duality.lean` | Formalized |
| Polynomial duals `(R-D^n)`, `(mR-D^n)` | `content.tex:179-181,224-226` | `IsPolyOfDegreeLe`, `polyDualVal`, `metricPolyDualVal` | `Defs.lean` | Formalized |
| **Theorem 3.1** (`thm:polynomial_duality_gap_vanishes`) | `content.tex:184-186` | `polyDualVal_tendsto_localMarginalVal`, `polyDualVal_tendsto_mrfPrimalVal_of_isDirectedTree` | `PolyGapCore.lean` | Formalized |
| **Theorem 3.2** (`thm:GeneralmetricProblemConvergenceRate`) | `content.tex:210-212` | `general_spherical_convergence_rate`, `general_spherical_convergence_rate_tree` | `SphericalConvergence.lean` | Formalized |
| **Corollary 3.4** (`thm:jackson`) | `content.tex:218-220` | `jackson_geodesic_general_rate`, `jackson_geodesic_general_rate_tree` | `SphericalConvergence.lean` | Formalized |
| **Theorem 3.5** (`thm:geodesic_approximation`) | `content.tex:228-230` | `geodesic_metric_convergence_rate`, `geodesic_metric_convergence_rate_tree` | `SphericalConvergence.lean` | Formalized |
| **Lemma 3.6** (`lma:GeodesicRotation`) | `content.tex:252-285` | `exists_geodesic_rotation` | `SphericalJackson.lean` | Formalized |
| Spherical Jackson operator `K_n` | `content.tex:239-249` | `sphereJacksonKernel`, `sphereJacksonOp`, `sphereJacksonOp_isPolyOfDegreeLe`, `sphereJacksonOp_uniform_bound`, `sphereJacksonOp_uniform_bound_lipschitz` | `SphericalJackson.lean`, `SphericalJacksonRates.lean` | Formalized |
| **Theorem 3.7** (`thm:polynomial_approximation_is_Lipschitz`) | `content.tex:287-329` | `sphereJacksonOp_isLipschitz` | `SphericalJackson.lean` | Formalized |
| **Theorem 3.8** (degree-1 relaxation `(19)`, `(20)`) | `content.tex:361-451` | `degree_one_relaxation_general`, `degree_one_relaxation_metric`, `effectiveDomain_biconj_eq_convexHull`, `convexHull_unitSphere_eq_closedBall` | `DegreeOne.lean` | Formalized |
| **Remark** (degree-1 relative error) | `content.tex:452-454` | `sphere_chord_eq_two_mul_sin`, `sphere_chord_div_geodesic_eq_sinc`, `degree_one_ot_dirac_eq_chord` | `SDP.lean` | Formalized |
| **Section 4** (SDP identities & remarks) | `content.tex:458-527` | `neg_probSupportFun_eq_iInf_and_iSup`, `inner_proj_eq_inner_factor`, `norm_sq_eq_norm_sq_factor_of_proj_eq`, `norm_le_iff_forall_sphere_sub_inner_nonneg`, `not_exists_continuous_tangent_frame_evenSphere`, `ball_constraint_nonneg_of_mem_sphere` | `SDP.lean` | Formalized |
| Non-vacuity witness | `content.tex:84-451` | `nonvacuity_witness_circle_tree` | `SDP.lean` | Formalized |
