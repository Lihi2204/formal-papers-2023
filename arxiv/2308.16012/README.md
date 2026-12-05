# Formalization of *Geometric Integration on Symmetric Spaces* (`arXiv:2308.16012v1`)

Lean 4 formalization of Hans Munthe-Kaas, *Geometric integration on symmetric spaces*
(`arXiv:2308.16012v1`, `math.NA`, 2023), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Geometric integration on symmetric spaces*
- **Author(s)**: Hans Munthe-Kaas
- **Copyright**: Copyright © 2023 Hans Munthe-Kaas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.16012 (`arXiv:2308.16012v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers Sections 2 and 3 of `arXiv:2308.16012v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Abstract Symmetric Spaces & Lie Triple Systems (Section 2.2)**:
  Axiomatic symmetric spaces $(M, \cdot)$ (`SymmetricSpace`), point reflections $\sigma_x$,
  automorphism group $\mathrm{Aut}(M)$ (`SymAut`), normal displacement subgroup
  $G(M) \trianglelefteq \mathrm{Aut}(M)$ (`displacementGroup`), pointed symmetric spaces
  $(M, \cdot, o)$ (`PointedSymmetricSpace`), quadratic representation
  $Q_x = \sigma_x \sigma_o$ with $Q_{x \cdot y} = Q_x Q_y^{-1} Q_x$, infinitesimal
  generators $\xi_V$ (`IsInfinitesimalGen`), geodesic exponential $\mathrm{Exp}$
  (Definition 2.2 and Proposition 2.3), parallel transport $\Gamma_V$ (Definition 2.3),
  canonical torsion-free connection at the basepoint (`IsCanonicalConnectionAtBase`), and
  Lie triple systems (Definitions 2.4–2.5).
- **Differential of $\mathrm{Exp}$ & Canonical Symmetric Space Integrators (Sections 2.1–2.2)**:
  Convergent Banach-space operator power series for $\mathrm{dExp}_V$ (`dExpOp`) and
  $\mathrm{dExp}_V^{-1}$ (`dExpInvOp`, `dExpInvTrunc3`) via Bernoulli numbers, formal and
  norm-convergent inversion $\mathrm{dExp}(A) \cdot \mathrm{dExp}^{-1}(A) = I$
  (`dExp_cauchy_dExpInv`, `dExpOp_mul_dExpInvOp`, `dExpInvOp_mul_dExpOp`), the operator
  identity $\exp(\frac{1}{2}B)\frac{1-\exp(-B)}{B} = \mathrm{dExp}((\frac{1}{2}B)^2)$
  (`exp_half_mul_oneSubExpNegDivSelf_eq_dExpOp`), Proposition 2.1 (`IsDExpFormula`),
  the `dexpinv` differential equation on a Lie triple system (Proposition 2.2,
  `dexpinv_ode_on_lts`), the pullback ODE for $y(t) = Q_s(\mathrm{Exp}(\theta(t)))$
  (Proposition 2.4, `quadRep_pullback_ode`), and Canonical Symmetric Space Integrators
  (Algorithms 1, 2, and 3 — CSSI).
- **Symmetric Spaces on Lie Groups & Symmetric Positive Definite Matrices (Section 3.1)**:
  Canonical symmetric space $L^+ = (L, \cdot, e)$ via $x \cdot y = x y^{-1} x$,
  quadratic representation $Q_x y = x y x$, infinitesimal generators
  $\xi_V(g) = \frac{1}{2}(Vg + gV)$ (`isInfinitesimalGen_group`), geodesic exponential
  $\mathrm{Exp}(V) = \exp(V)$ and uniqueness of pointed symmetric space homomorphisms
  $(\mathbb{R}, \cdot, 0) \to (R^\times, \cdot, 1)$ (`unitsGeodesicExpModel`,
  `unique_units_pointedSymHom_of_deriv`, Proposition 2.3), Jacobi brackets of left- and
  right-invariant vector fields, triple bracket $[V, W, Z] = \frac{1}{4}[[V, W], Z]$
  (`groupTripleBracket_eq`), parallel transport $\Gamma_V W = \exp(\frac{1}{2}V) W \exp(\frac{1}{2}V)$,
  the unconditional Banach-algebra proof of Proposition 2.1
  (`hasFDerivAt_exp_eq_groupParallelTransport_dExpOp`, `isDExpFormula_groupExp`) and
  Proposition 2.2 (`group_dexpinv_ode`), torsion-freeness of the canonical connection on $L^+$
  (`isCanonicalConnectionAtBase_group`, `group_canonicalConnection_torsion_free`), Canonical
  Symmetric Group Integrator (Algorithm 4 — CSGI) preserving symmetric positive definite matrices
  (`csgiStep_posDef`), and involutive automorphisms $S(A) = A^{-T}$ with $\mathbb{Z}_2$-grading
  and generalized polar decomposition $A = QP$.
- **Spherical Geometry & Canonical Spherical Integrator (Section 3.2)**:
  Unit sphere $S^n \subset \mathbb{R}^{n+1}$ with reflection $x \cdot y = 2\langle x, y\rangle x - y$,
  isometric reflections $\sigma_x \in O(n+1)$, quadratic representation
  $Q_x = \sigma_x \sigma_o \in \mathrm{SO}(n+1)$, infinitesimal generator and spherical hat map
  $\hat{v} = v o^T - o v^T \in \mathfrak{so}(n+1)$ (`isInfinitesimalGen_sphere`), Lie triple
  system (`isLieTripleSystem_sphereTripleBracket`, `sphereTripleBracket_eq_commutator_apply`)
  and $\mathrm{ad}^2_v$, closed-form $\mathrm{dExp}_v$ and $\mathrm{dExp}_v^{-1}$ with exact
  inversion for $\sin \|v\| \ne 0$ (`sphereDExpInv_sphereDExp`, `sphereDExp_sphereDExpInv`),
  spherical Rodrigues formula (`sphereRodriguesMatrix_eq_exp`, `sphereRodriguesMatrix_eq_halfAngle`),
  geodesic exponential $\mathrm{Exp}_o(v) = \sin(\varphi)\frac{v}{\|v\|} + \cos(\varphi) o$ and
  Proposition 2.3 uniqueness (`unique_sphere_pointedSymHom_of_deriv`), geodesic midpoint identity,
  parallel transport $\Gamma_\theta^{-1}$, and Canonical Spherical Integrator (Algorithm 5 — CSI,
  `csiStep_mem_unitSphere`).
- **Hyperbolic Geometry & Canonical Hyperbolic Integrator (Section 3.3)**:
  Hyperboloid model $H^n \subset \mathbb{R}^{n,1}$ with Minkowski inner product
  $\langle \mathbf{y}, \mathbf{z} \rangle = \mathbf{y}^T J \mathbf{z}$ and equivalence with
  `TauCeti.hyperboloid`, Lorentz group $O(n, 1)$, involutions $\alpha(A) = A^{-T}$ and
  $\beta(A) = J A J$, polar decomposition $A = U S_{\mathbf{s}}$ (Proposition 3.1,
  `lorentz_polar_decomposition`) with SPD spatial block $\widetilde{S} = \sqrt{I_n + \mathbf{s}\mathbf{s}^T}$
  (`lorentzBoostSpatialBlock_sq`, `lorentzBoostSpatialBlock_posDef`), SPD boost $S_{\mathbf{s}}$
  with $\det(S_{\mathbf{s}}) = 1$ (`lorentzBoostMatrix_posDef`, `lorentzBoostMatrix_det`),
  subgroups $O_0(n, 1)$, $\mathrm{SO}(n, 1)$, and $\mathrm{SO}_0(n, 1)$ with transitive action on
  $H^n$ and $O(n)$ stabilizer at $o$ (`properOrthochronousLorentzGroup_transitive`,
  `lorentzGroup_stabilizer_basepoint_iff`), hyperbolic reflections $\sigma_{\mathbf{s}}$,
  quadratic representation $Q_{\mathbf{s}} = S_{\mathbf{s}}^2 = S_{2 s_0 \mathbf{s}}$
  (`hyperbolicQuadRepMatrix_eq_boost_sq`), hat map $\hat{\mathbf{v}} \in d\alpha^- \cap d\beta^-$
  and infinitesimal generator (`isInfinitesimalGen_hyperbolic`,
  `hyperbolicHat_mem_antiFixed_dalpha_dbeta`), Lie triple system
  (`isLieTripleSystem_hyperbolicTripleBracket`, `hyperbolicTripleBracket_spatial_eq`),
  $\mathrm{dExp}_{\mathbf{v}}$ and $\mathrm{dExp}_{\mathbf{v}}^{-1}$ with unconditional inversion
  on $T_o H^n$ (`hyperbolicDExpInv_hyperbolicDExp`), hyperbolic Rodrigues formula
  (`hyperbolicRodriguesMatrix_eq_exp`, `hyperbolicRodriguesMatrix_eq_halfAngle`), geodesic
  exponential $\mathrm{Exp}_o(\mathbf{v}) = \frac{\sinh \varphi}{\varphi}\mathbf{v} + \cosh(\varphi) o$
  and Proposition 2.3 uniqueness (`unique_hyperbolic_pointedSymHom_of_deriv`), parallel transport
  $\Gamma_\theta^{-1} = -T\sigma_{\mathbf{s}}$, and Canonical Hyperbolic Integrator
  (Algorithm 6 — CHI, `chiStep_mem_hyperbolic`).

Section 4 (*Final remarks*) consists of qualitative discussion of prospective applications
(spherical PDEs, special relativity, Lie–Poisson symplectic leaves, SPD flows, and Grassmann
manifolds) and contains no additional definitions, propositions, theorems, or algorithms.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root re-export | [`Papers/arxiv-2308.16012.lean`](Papers/arxiv_2308_16012/) | Re-exports all 6 modules below |
| Section 2.2 (Defs. 2.1–2.5, Prop. 2.3) | [`SymmetricSpace.lean`](Papers/arxiv_2308_16012/SymmetricSpace.lean) | `SymmetricSpace`, `symmetryAut`, `displacementGroup_normal`, `PointedSymmetricSpace`, `quadRep_symMul`, `GeodesicExpModel`, `GeodesicExpModel.exp_eq_quadRep_half`, `unique_real_pointedSymHom_of_deriv`, `parallelTransport`, `IsCanonicalConnectionAtBase`, `IsLieTripleSystem`, `symmetricDecomposition_isLieTripleSystem` |
| Sections 2.1–2.2 (Props. 2.1, 2.2, 2.4; Algs. 1–3) | [`Integrator.lean`](Papers/arxiv_2308_16012/Integrator.lean) | `dExpOp`, `dExpInvOp`, `dExp_cauchy_dExpInv`, `dExpOp_mul_dExpInvOp`, `dExpInvOp_mul_dExpOp`, `exp_half_mul_oneSubExpNegDivSelf_eq_dExpOp`, `dExpInvTrunc3`, `dexpinv_ode_on_lts`, `quadRep_pullback_ode`, `alg1Step`, `alg1ExplicitStages_isStageSolution`, `alg2Step_id_eq_alg1Step`, `IsCSSIStep` |
| Sections 3.1 & 3.1.1 (Props. 2.1–2.3 on $L^+$, Alg. 4 CSGI, polar decomp.) | [`LieGroup.lean`](Papers/arxiv_2308_16012/LieGroup.lean) | `unitsPointedSymmetricSpace`, `isInfinitesimalGen_group`, `unitsGeodesicExpModel`, `unique_units_pointedSymHom_of_deriv`, `groupTripleBracket_eq`, `hasFDerivAt_exp_eq_groupParallelTransport_dExpOp`, `isDExpFormula_groupExp`, `group_dexpinv_ode`, `group_canonicalConnection_torsion_free`, `csgiStep_posDef`, `csgi_polar_factorization`, `involutive_lieAut_z2_grading` |
| Section 3.2 (Alg. 5 CSI on $S^n$) | [`Sphere.lean`](Papers/arxiv_2308_16012/Sphere.lean) | `instPointedSymmetricSpaceUnitSphere`, `sphereQuadRepMatrix_mem_specialOrthogonalGroup`, `isInfinitesimalGen_sphere`, `isLieTripleSystem_sphereTripleBracket`, `sphereTripleBracket_eq_commutator_apply`, `sphereDExpInv_sphereDExp`, `sphereRodriguesMatrix_eq_exp`, `unique_sphere_pointedSymHom_of_deriv`, `sphereMidpoint_eq_exp_half`, `csiStep_mem_unitSphere` |
| Section 3.3 (Prop. 3.1, $O_0(n, 1)$, $\mathrm{SO}_0(n, 1)$) | [`Hyperbolic.lean`](Papers/arxiv_2308_16012/Hyperbolic.lean) | `minkowskiInner`, `HyperbolicSpace`, `instPointedSymmetricSpaceHyperbolicSpace`, `lorentzGroup`, `lorentz_polar_decomposition`, `lorentzBoostSpatialBlock_posDef`, `lorentzBoostMatrix_posDef`, `lorentzBoostMatrix_det`, `orthochronousLorentzGroup`, `specialLorentzGroup`, `properOrthochronousLorentzGroup_transitive`, `lorentzGroup_stabilizer_basepoint_iff` |
| Section 3.3 (Alg. 6 CHI on $H^n$) | [`HyperbolicIntegrator.lean`](Papers/arxiv_2308_16012/HyperbolicIntegrator.lean) | `hyperbolicQuadRepMatrix_eq_boost_sq`, `isInfinitesimalGen_hyperbolic`, `hyperbolicHat_mem_antiFixed_dalpha_dbeta`, `isLieTripleSystem_hyperbolicTripleBracket`, `hyperbolicDExpInv_hyperbolicDExp`, `hyperbolicRodriguesMatrix_eq_exp`, `unique_hyperbolic_pointedSymHom_of_deriv`, `hyperbolicExp_half_eq`, `chiStep_mem_hyperbolic` |
