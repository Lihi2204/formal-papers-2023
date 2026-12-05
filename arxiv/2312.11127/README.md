# User-centric Flexible Resource Management Framework for LEO Satellites with Fully Regenerative Payload (`arXiv:2312.11127v1`)

Lean 4 formalization of the analytical system model, spot-beam coverage optimization,
difference-of-convex (DC) / successive convex approximation (SCA) resource allocation, joint
handover transmission and CNN-CSI representation, centralized collaboration handover, and
distributed zero-forcing handover with joint concavity analysis from Sovit Bhandari, Thang X. Vu,
and Symeon Chatzinotas, *"User-centric Flexible Resource Management Framework for LEO Satellites
with Fully Regenerative Payload"* (`arXiv:2312.11127v1`).

## Formalization Notes

All line numbers and equation references below refer to the compiled source
`Final_version_Dec17.tex` (`arXiv:2312.11127v1`).

### 1. Small-Scale Rician Fading Normalization Prefactor (Section II-C, line 212)

- **Source statement**: In Section II-C (line 212 of `Final_version_Dec17.tex`), the small-scale
  fading coefficient is written as
  $$\hat{g}_u = \alpha_u \left(h_{\mathrm{LoS}}\sqrt{\frac{\kappa_u}{\kappa_u+1}} + h_{\mathrm{NLoS}}\sqrt{\frac{1}{\kappa_u+1}}\right),$$
  with $\alpha_u = \mathbb{E}[|\hat{g}_u|^2]$ and real and imaginary parts distributed as
  $\mathcal{N}\!\left(\sqrt{\frac{\kappa_u \alpha_u}{2(\kappa_u+1)}},\, \frac{\alpha_u}{2(\kappa_u+1)}\right)$.
- **Note**: For unit-power deterministic $h_{\mathrm{LoS}}$ ($|h_{\mathrm{LoS}}|^2 = 1$) and
  zero-mean unit-variance $h_{\mathrm{NLoS}}$ ($\mathbb{E}[|h_{\mathrm{NLoS}}|^2] = 1$), the outer
  factor $\alpha_u$ yields $\mathbb{E}[|\hat{g}_u|^2] = \alpha_u^2$ and quadrature laws scaled
  by $\alpha_u^2$ rather than $\alpha_u$, disagreeing with $\alpha_u = \mathbb{E}[|\hat{g}_u|^2]$
  and the stated Gaussian variance whenever $\alpha_u \notin \{0, 1\}$.
- **Lean counterexample**: `Papers.arxiv_2312_11127.exists_ricianSmallScaleUnscaled_secondMoment_ne`
  in `Papers/arxiv_2312_11127/SystemModel.lean` (at $\alpha_u = 2, \kappa_u = 1$, where the unscaled
  expression gives $\mathbb{E}[\|\hat{g}_u\|^2] = 4 \neq 2$).
- **Amended formalization**: `Papers.arxiv_2312_11127.ricianSmallScale` uses the outer
  prefactor $\sqrt{\alpha_u}$, proven to satisfy both $\mathbb{E}[\|\hat{g}_u\|^2] = \alpha_u$
  (`integral_norm_sq_ricianSmallScale`) and the stated Gaussian quadrature laws
  (`hasLaw_ricianSmallScale_parts`).

### 2. Wirtinger Real Part and Hermitian Transpose in SINR SCA Linearization (Section III-B-2, Eq. 18, line 382)

- **Source statement**: Equation (18) (line 382 of `Final_version_Dec17.tex`) writes the
  first-order SCA surrogate of Eq. (17) as
  $$\frac{2\boldsymbol{w}_{k,a,m}^H \boldsymbol{H}_{u,k,a,m}\bar{\boldsymbol{w}}_{k,a,m}}{\bar{\gamma}_{k,a,m}} - \gamma_{k,a,m}\frac{\bar{\boldsymbol{w}}_{k,a,m}\boldsymbol{H}_{u,k,a,m}\bar{\boldsymbol{w}}_{k,a,m}}{\bar{\gamma}_{k,a,m}^2} \ge \sum_{k' \in \mathcal{K}_{a,m}\setminus k} \boldsymbol{w}_{k',a,m}^H \boldsymbol{H}_{u,k,a,m}\boldsymbol{w}_{k',a,m} + \hat{I}_{agg}b_{a,m}.$$
- **Note**: Two typographical omissions appear on the left-hand side:
  1. $\boldsymbol{w}_{k,a,m}^H \boldsymbol{H}_{u,k,a,m}\bar{\boldsymbol{w}}_{k,a,m} = (\boldsymbol{h}_{u,k,a,m}^H \boldsymbol{w}_{k,a,m})^* (\boldsymbol{h}_{u,k,a,m}^H \bar{\boldsymbol{w}}_{k,a,m})$ is complex-valued unless the real part $\operatorname{Re}(\cdot)$ is taken, whereas the right-hand side is real and the real Wirtinger differential of $|\boldsymbol{h}^H\boldsymbol{w}|^2$ uses $2\operatorname{Re}(\boldsymbol{w}^H \boldsymbol{H}\bar{\boldsymbol{w}})$.
  2. The left factor $\bar{\boldsymbol{w}}_{k,a,m}$ in the second numerator omits the Hermitian transpose $^H$ (i.e., $\bar{\boldsymbol{w}}_{k,a,m}^H \boldsymbol{H}_{u,k,a,m}\bar{\boldsymbol{w}}_{k,a,m}$).
- **Amended formalization**: `Papers.arxiv_2312_11127.sinr_perspective_sub_linearization_eq`,
  `sinr_perspective_linearization_le`, and `sca_sinr_surrogate_implies_sinr` in
  `Papers/arxiv_2312_11127/ScaOptimization.lean`.

### 3. Precoder Subscript in Handover SINR Numerator (Section IV-A, Eq. 23, line 512)

- **Source statement**: Equation (23) (line 512 of `Final_version_Dec17.tex`) writes the handover
  SINR numerator as $|\boldsymbol{h}_{1,u,\mathtt{X}}^H \boldsymbol{w}_{2,\mathtt{X}} + \boldsymbol{h}_{2,u,\mathtt{X}}^H \boldsymbol{w}_{2,\mathtt{X}}|^2$.
- **Note**: In the received handover signal model Eq. (20) (line 492), LEO satellite 1
  transmits with precoder $\boldsymbol{w}_{1,\mathtt{X}}$ and LEO satellite 2 transmits with
  precoder $\boldsymbol{w}_{2,\mathtt{X}}$, so the desired signal numerator is
  $|\boldsymbol{h}_{1,u,\mathtt{X}}^H \boldsymbol{w}_{1,\mathtt{X}} + \boldsymbol{h}_{2,u,\mathtt{X}}^H \boldsymbol{w}_{2,\mathtt{X}}|^2$ rather than repeating $\boldsymbol{w}_{2,\mathtt{X}}$.
- **Lean counterexample**: `Papers.arxiv_2312_11127.exists_hoUserSinrTypo_ne` in
  `Papers/arxiv_2312_11127/HandoverCentralized.lean` (exhibiting orthogonal unit channels and
  $\boldsymbol{w}_1 \neq \boldsymbol{w}_2$ where the literal Eq. 23 expression gives SINR $1$
  while the true received-signal SINR is $4$).
- **Amended formalization**: `Papers.arxiv_2312_11127.hoUserSinr` in
  `Papers/arxiv_2312_11127/HandoverCentralized.lean`.

### 4. Denominator Factor of 2 in LEO 2 Square-Root Linearization (Section V-B, Eq. 36, line 782)

- **Source statement**: In the linearized LEO 2 subproblem $\mathcal{P}_{LEO2}^{DC,ZF'}$,
  Eq. (36) (line 782 of `Final_version_Dec17.tex`) writes
  $$\sqrt{\bar{p}_{1,\mathtt{X}}} + \sqrt{p_{2,\mathtt{X}}} \ge \frac{x_{2,\mathtt{X}}}{\sqrt{\bar{x}_{2,\mathtt{X}}}} + \frac{\sqrt{\bar{x}_{2,\mathtt{X}}}}{2}.$$
- **Note**: The first-order Taylor upper bound of the concave function $\sqrt{x}$ at
  $\bar{x} > 0$ (correctly stated for LEO 1 in Eq. 33, line 731) is
  $\frac{x}{2\sqrt{\bar{x}}} + \frac{\sqrt{\bar{x}}}{2}$. Omitting the factor of $2$ in the
  denominator of $\frac{x_{2,\mathtt{X}}}{\sqrt{\bar{x}_{2,\mathtt{X}}}}$ evaluates to
  $\frac{3}{2}\sqrt{\bar{x}_{2,\mathtt{X}}} > \sqrt{\bar{x}_{2,\mathtt{X}}}$ at the expansion
  point $x_{2,\mathtt{X}} = \bar{x}_{2,\mathtt{X}} > 0$, rendering an expansion point with
  $\sqrt{\bar{p}_{1,\mathtt{X}}} + \sqrt{\bar{p}_{2,\mathtt{X}}} = \sqrt{\bar{x}_{2,\mathtt{X}}}$
  infeasible for the linearized subproblem.
- **Lean counterexample**: `Papers.arxiv_2312_11127.exists_eq36_self_infeasible` in
  `Papers/arxiv_2312_11127/DistributedHandover.lean` (at $x = \bar{x} = 1, p_1 = 0, p_2 = 1$, where
  $1 \ge 1$ holds in Eq. 32 but $1 \ge 3/2$ fails in Eq. 36).
- **Amended formalization**: `Papers.arxiv_2312_11127.sqrt_le_linearization`,
  `sca_dcZf_surrogate_implies_sqrt`, and `IsDcZfLeo2SubproblemFeasible` in
  `Papers/arxiv_2312_11127/DistributedHandover.lean`.

### 5. Hessian Quadratic-Form Denominator Exponent (Appendix A, line 1147)

- **Source statement**: In Appendix A (line 1147 of `Final_version_Dec17.tex`), the quadratic form
  of the Hessian $\mathcal{H}_{\mathrm{g}}$ of $\mathrm{g}(u, v) = u\log(1 + v/u)$ is written as
  $$\mathbf{x}^T \mathcal{H}_{\mathrm{g}} \mathbf{x} = -\frac{(pv - qu)^2}{u^2(u+v)^2}.$$
- **Note**: Expanding $\mathbf{x}^T \mathcal{H}_{\mathrm{g}} \mathbf{x}$ from the Hessian
  entries in Eq. (37) yields
  $$p^2 \frac{-v^2}{u(u+v)^2} + 2pq\frac{v}{(u+v)^2} + q^2\frac{-u}{(u+v)^2} = -\frac{(pv - qu)^2}{u(u+v)^2},$$
  with first power $u$ rather than $u^2$ in the denominator. Both forms are non-positive for
  $u > 0$, so Proposition 1 holds without change.
- **Amended formalization**: `Papers.arxiv_2312_11127.perspectiveLogHessian_quadForm_eq` and
  `concaveOn_perspectiveLogOnePlus` in `Papers/arxiv_2312_11127/DistributedHandover.lean`.

## Source & Attribution

- **Title**: *User-centric Flexible Resource Management Framework for LEO Satellites with Fully Regenerative Payload*
- **Author(s)**: Sovit Bhandari, Thang X. Vu, Symeon Chatzinotas
- **Copyright**: Copyright © 2023 Sovit Bhandari, Thang X. Vu, Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.11127 (`arXiv:2312.11127v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**:
  - **System model, Rician channel, AUG grouping & Problem $\mathcal{P}$** (Sections II, III-A, VI-F):
    spot-beam antenna gain, large-scale path loss, Rician small-scale fading second-moment
    identities and Gaussian quadrature bridge, AUG cardinality and constructive disjoint
    partitioning, received signal second-moment power decomposition, downlink SINR and multicast
    rate, imperfect-CSI SINR degradation, caching-aware backhaul latency, joint optimization
    feasibility, and a multi-beam multi-AUG non-vacuity witness.
  - **Spot-beam coverage clustering & elevation geometry** (Sections III-B-1, VI-C):
    spot-beam area minimization $\mathcal{P}_1$, $K$-means++ / Voronoi clustering reformulation
    $\mathcal{P}_1'$ built on `PaperLib.Statistics.Clustering.KMeans`, Algorithm 1 empirical
    centroid optimality, Lloyd one-step WCSS descent, ceiling enclosing-disk radius minimality,
    and ECEF elevation angle bounds.
  - **DC / SCA resource optimization** (Sections III-B-2, VI-F):
    short-term subproblem $\mathcal{P}_2$, slack reformulation $\mathcal{P}_2'$ and exact
    feasibility/objective equivalence, auxiliary variable splitting, DC quadratic identity,
    bilinear and perspective-quadratic SCA inner approximations (including the imperfect-CSI
    variant), convex subproblem $\mathcal{P}_2''$, and Algorithm 2 monotone objective descent.
  - **Joint handover, CNN-CSI representation & centralized collaboration** (Sections IV, V-A, VI-D):
    two-satellite joint handover SINR and effective rate, constructive coherent combining gain,
    $\mathbb{R}$-linear complex-to-real channel representation $\xi$, pixel-based MSE training
    loss, Jakes temporal correlation second-moment preservation, and centralized collaboration
    CC-HO with compound $2N$ antenna arrays and binary diagonal selection matrices
    $\boldsymbol{J}_1, \boldsymbol{J}_2$.
  - **Distributed zero-forcing handover & Proposition 1** (Section V-B, Appendix A):
    right-inverse zero-forcing beamforming, exact intra-beam interference cancellation and rate
    reduction, Appendix A Hessian quadratic-form identity and joint concavity of
    $u \log(1 + v/u)$ and $R^{DC,ZF}$ (Proposition 1), square-root SCA linearization, and
    alternating LEO 1 / LEO 2 descent for $\mathcal{P}^{DC,ZF}$.
- **Scope boundary**: Empirical simulation plots on the MovieLens dataset (Section VI-E) and
  numerical solver runtime benchmarks are not formalized.

## Module Structure

| Module | Source Sections (`Final_version_Dec17.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2312_11127.lean` | Umbrella re-export | Re-exports all five formalization modules |
| `Papers/arxiv_2312_11127/SystemModel.lean` | Sections II, III-A (Eqs. 1–8), VI-F | `spotBeamGain`, `ricianSmallScale`, `IsAugPartition`, `exists_augPartition`, `receivedSignal_secondMoment`, `groupEffectiveRate`, `imperfectCsiSinr_lt_userSinr`, `IsMainProblemFeasible`, `exists_nontrivial_mainProblemFeasible` |
| `Papers/arxiv_2312_11127/SpotBeamCoverage.lean` | Sections III-B-1 (Eqs. 9–10, Alg. 1), VI-C | `totalBeamArea`, `IsBeamAreaFeasible`, `IsClusterCoverageFeasible`, `alg1_lloydStep_wcss_le`, `alg1ClusterRadius`, `ueElevationAngle`, `exists_nontrivial_clusterCoverageFeasible` |
| `Papers/arxiv_2312_11127/ScaOptimization.lean` | Sections III-B-2 (Eqs. 11–19, Alg. 2), VI-F | `IsP2Feasible`, `IsP2PrimeFeasible`, `mul_ge_iff_dc_sq`, `sca_bilinear_sound`, `sinr_perspective_sub_linearization_eq`, `sca_sinr_surrogate_implies_sinr`, `IsP2DoublePrimeFeasible`, `alg2_monotone_descent` |
| `Papers/arxiv_2312_11127/HandoverCentralized.lean` | Sections IV (Eqs. 20–25), V-A (Eq. 27), VI-D | `hoUserSinr`, `hoGroupEffectiveRate`, `coherent_combining_gain`, `complexToRealChannels`, `cnnCsiBatchLoss`, `jakesTemporalChannel_secondMoment`, `compoundVector`, `selectionMatrix1`, `selectionMatrix2`, `IsCcHoFeasible` |
| `Papers/arxiv_2312_11127/DistributedHandover.lean` | Section V-B (Eqs. 28–36, Algs. 3–4), Appendix A (Prop. 1) | `zfBeamformingMatrix`, `dcZf_sinr_eq`, `dcZf_rate_eq`, `perspectiveLogHessian_quadForm_eq`, `concaveOn_perspectiveLogOnePlus`, `concaveOn_dcZfRate`, `sqrt_le_linearization`, `dcHo_alternating_descent` |
| `## Formalization Notes` | Formalization notes | Five localized discrepancies in `arXiv:2312.11127v1` with counterexamples and repairs |
