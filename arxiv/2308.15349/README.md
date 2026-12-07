# Lie-Poisson Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, geometric derivations, and analytical test-case
constructions of **Christopher Eldred, François Gay-Balmaz, Sofiia Huraka, and Vakhtang
Putkaradze**, *"Lie-Poisson Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems
with Symmetries"*, `arXiv:2308.15349v1` (2023).

## Formalization Notes

The notes below record minor sign, normalization, and typographic discrepancies encountered in compiled
formulas of Christopher Eldred, François Gay-Balmaz, Sofiia Huraka, and Vakhtang Putkaradze,
*"Lie-Poisson Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems with
Symmetries"*, `arXiv:2308.15349v1` (`Main_Elsarticle.tex`). None of
these discrepancies affect the core geometric Lie–Poisson or G-LPNets framework; each item below
cites the exact compiled location, references a compiling counterexample in
`namespace Papers.arxiv_2308_15349`, and states the amended formula proved in Lean.

1. **Section 2.1, Eq. (10) (`Main_Elsarticle.tex` lines 524–536) —
   inverse sign on the canonical symplectic matrix $\mathbb{J}$**:
   With $\mathbf{u} = (\mathbf{q}, \mathbf{p})$ and
   $\mathbb{J} = \begin{pmatrix} 0 & \mathbb{I}_n \\ -\mathbb{I}_n & 0 \end{pmatrix}$ (matching
   Eq. (2)), one has $\mathbb{J}^{-1} = -\mathbb{J}$. Writing
   $\{F, H\} = \frac{\partial F}{\partial \mathbf{u}} \cdot \mathbb{J}^{-1} \frac{\partial H}{\partial \mathbf{u}}$
   and $\dot{\mathbf{u}} = \mathbb{J}^{-1} \frac{\partial H}{\partial \mathbf{u}}$ in Eq. (10)
   reverses the sign relative to Eqs. (8)–(9):
   for $n = 1$, $F(q, p) = q$, and $H(q, p) = p$, the formula with $\mathbb{J}^{-1}$ evaluates to
   $-1$ whereas $\{q, p\} = +1$.
   - *Counterexample*: `canonicalJMatrix_inv_bracket_counterexample` (`LiePoissonBrackets.lean`).
   - *Amended statement*: `canonicalJMatrix_repaired_bracket_and_ode` (`LiePoissonBrackets.lean`),
     using $\mathbb{J}$ (as in Eq. (2)) rather than $\mathbb{J}^{-1}$.

2. **Section 5.1, Eq. (29) and rotation convention (`Main_Elsarticle.tex` lines 768–772)**:
   Under the standard right-hand hat-map convention $\widehat{\mathbf{A}}\mathbf{v} = \mathbf{A} \times \mathbf{v}$
   (Eq. (50)) and right-hand rotation matrix
   $\mathbb{R}(\mathbf{n}, \phi) = \exp(\phi \widehat{\mathbf{n}})$, the linear rigid-body flow of
   $\dot{\boldsymbol{\Pi}} = -\mathbf{A}_i \times \boldsymbol{\Pi}$ at time $h$ is
   $\exp(-h \widehat{\mathbf{A}}_i)\boldsymbol{\Pi}(0) = \mathbb{R}(-\mathbf{n}_{\mathbf{A}_i}, |\mathbf{A}_i| h)\boldsymbol{\Pi}(0) = \mathbb{R}(\mathbf{n}_{\mathbf{A}_i}, |\mathbf{A}_i| h)^{\top}\boldsymbol{\Pi}(0)$,
   opposite in rotation sense to $\mathbb{R}(\mathbf{n}_{\mathbf{A}_i}, |\mathbf{A}_i| h)\boldsymbol{\Pi}(0)$.
   - *Counterexample*: `so3EulerFlow_sign_counterexample` (`RigidBody.lean`).
   - *Amended statement*: `exp_neg_smul_crossProductMatrix_eq_rodriguesRotation` and
     `so3Geodesic_exact_reconstruction` (`RigidBody.lean`).

3. **Section 5.1, Eq. (30) (`Main_Elsarticle.tex` lines 782–786) — sphere
   radius and inverse-trigonometric angle in rigid-body data preparation**:
   Defining $\mathbf{A}_i = \frac{1}{h} \boldsymbol{\Pi}_i^0 \times \boldsymbol{\Pi}_i^f$ gives
   $|\mathbf{A}_i| h = |\boldsymbol{\Pi}_i^0|\,|\boldsymbol{\Pi}_i^f| \sin \theta_i$ rather than the
   geodesic angle $\theta_i$ between $\boldsymbol{\Pi}_i^0$ and $\boldsymbol{\Pi}_i^f$ along the
   sphere $|\boldsymbol{\Pi}| = \mathrm{const}$ (for instance, on the benchmark sphere
   $|\boldsymbol{\Pi}|^2 = 2$ of line 792 with $\theta_i = \pi / 2$, $|\mathbf{A}_i| h = 2 \neq \pi / 2$).
   - *Counterexample*: `so3PrintedAxis_angle_counterexample` (`RigidBody.lean`).
   - *Amended statement*: `so3RepairedGenerator`, `so3Geodesic_exact_reconstruction`, and
     `so3GeodesicAngle_eq_arcsin_of_nonneg` (`RigidBody.lean`), normalizing the axis by
     $|\boldsymbol{\Pi}_i^0 \times \boldsymbol{\Pi}_i^f|$ and setting
     $\theta_i = \arccos\!\bigl((\boldsymbol{\Pi}_i^0 \cdot \boldsymbol{\Pi}_i^f)/(|\boldsymbol{\Pi}_i^0|\,|\boldsymbol{\Pi}_i^f|)\bigr)$.

4. **Section 5.1, Prediction paragraph (`Main_Elsarticle.tex` line 797) — division vs.
   multiplication by $h$ in the predicted rotation angle**:
   Line 797 writes $\phi_j = |\mathbf{A}_j| / h$ instead of $\phi_j = |\mathbf{A}_j| h$ (line 772);
   since $\mathbf{A}_j$ already carries a factor $1 / h$ from data normalization, dividing by $h$ a
   second time scales the angle by $1 / h^2$.
   - *Counterexample*: `so3PredictionDivH_counterexample` (`RigidBody.lean`).
   - *Amended statement*: `so3Geodesic_exact_reconstruction` and `so3LPNetStep` (`RigidBody.lean`).

5. **Section 5.2, Eq. (42) (`Main_Elsarticle.tex` lines 1029–1033) —
   infinitesimal vs. finite-substep invariance under $\boldsymbol{\alpha} \mapsto \boldsymbol{\alpha} + k \nabla C$**:
   Because the affine Poisson matrix $\mathbb{B}(\mathbf{y})$ of Eq. (35) varies with $\mathbf{y}$
   and $\mathbf{T}_3 \circ \mathbf{T}_2 \circ \mathbf{T}_1$ applies three finite substeps
   sequentially, shifting $\boldsymbol{\alpha}_i \mapsto \boldsymbol{\alpha}_i + k \nabla C(\mathbf{y}_i)$
   preserves the infinitesimal generator $\mathbb{B}(\mathbf{y}_i)\boldsymbol{\alpha}_i$ (and the
   continuous Hamiltonian vector field $X_{H + k C} = X_H$), but alters the finite composition
   $\mathbf{T}_3 \circ \mathbf{T}_2 \circ \mathbf{T}_1$ once $\mathbf{T}_1$ moves off $\mathbf{y}_i$.
   - *Counterexample*: `extPendulumCompose_add_smul_grad_casimir_ne` (`ExtendedPendulum.lean`).
   - *Amended statement*: `extPendulumB_mulVec_add_smul_grad_casimir` and
     `noncanonicalHamiltonianVec_add_mul_casimir` (`ExtendedPendulum.lean`).

6. **Section 5.2, Eq. (44) (`Main_Elsarticle.tex` line 1046) — linear
   term in $\Delta t$ for the intermediate coordinate $y_3^*$**:
   Applying $\mathbf{T}_1(\Delta t, \alpha_1, \cdot)$ followed by
   $\mathbf{T}_2(\Delta t, \alpha_2, \cdot)$ from Eq. (40) gives
   $y_3^* = y_3 + 2(\alpha_1 y_2 - \alpha_2 y_1)\Delta t + (\alpha_1^2 + \alpha_2^2)\Delta t^2$,
   rather than the printed $y_3 + (\alpha_1 - \alpha_2)\Delta t + (\alpha_1^2 + \alpha_2^2)\Delta t^2$
   (note that the subsequent Casimir compatibility identity Eq. (46) and exact solution Eq. (47)
   already use the true expression and hold without change).
   - *Counterexample*: `extPendulumT2_T1_two_ne_printed` (`ExtendedPendulum.lean`).
   - *Amended statement*: `extPendulumT2_extPendulumT1` and `extPendulumCompose_exactAlpha`
     (`ExtendedPendulum.lean`).

7. **Section 5.3, Eq. (52) (`Main_Elsarticle.tex` line
   1176) — mass factor $1 / m$ under the $(\mathbf{p}, \mathbf{x})$ bracket of Eq. (48)**:
   Combining the Poisson matrix of Eq. (48) (whose upper-left block
   is $-\frac{q}{m}\widehat{B}(\mathbf{x})$) with the Hamiltonian
   $H(\mathbf{x}, \mathbf{p}) = \frac{1}{2m}|\mathbf{p}|^2 + q\varphi(\mathbf{x})$ of Eq. (49)
   yields $\dot{\mathbf{x}} = \frac{1}{m}\mathbf{p}$ and
   $\dot{\mathbf{p}} = -\frac{q}{m}(\mathbf{B}(\mathbf{x}) \times \dot{\mathbf{x}}) - q\nabla\varphi(\mathbf{x})$,
   so for planar radial motion $\dot{M}_3 = -\frac{q}{m} B_3(r)\,\mathbf{x} \cdot \dot{\mathbf{x}} = -\frac{q}{m} B_3(r) r \dot{r}$
   (which coincides with the printed $-q B_3(r)\,\mathbf{x} \cdot \dot{\mathbf{x}}$ at the paper's
   benchmark mass $m = 1$ in Eq. (51), where Eq. (53) holds as written).
   - *Counterexample* (at $m = 2$): `planarAngMom_lieDeriv_ne_printed_of_mass_two`
     (`ChargedParticle.lean`).
   - *Amended statement*: `hasDerivAt_planarAngMom_radial` and
     `hasDerivAt_planarAngMom_radial_unitMass` (`ChargedParticle.lean`).

8. **Section 5.3, Eqs. (56) and (58) (`Main_Elsarticle.tex` lines
   1225–1237 and 1279–1281) — $\boldsymbol{\alpha}$ weights and fourth-row initial coordinate in
   $\mathbf{T}_1$**:
   For $H_1 = \alpha_1 p_1 + \alpha_2 p_2$ under Eq. (48) with $q = m = 1$, the equations of motion
   are $\dot{x}_1 = \alpha_1$, $\dot{x}_2 = \alpha_2$, $\dot{p}_1 = \alpha_2 B_3(\mathbf{x})$, and
   $\dot{p}_2 = -\alpha_1 B_3(\mathbf{x})$. In Eq. (56), row 4 prints $\alpha_2 t + x_1(0)$ instead
   of $\alpha_2 t + x_2(0)$ (failing the initial condition at $t = 0$ when $x_1(0) \neq x_2(0)$),
   and rows 1–2 (and $p_{1,i}^*, p_{2,i}^*$ in Eq. (58)) write $\mp \Delta \Phi$ without the
   factors $+\alpha_2 \Delta \Phi$ and $-\alpha_1 \Delta \Phi$ (failing both the Hamiltonian ODE and
   the Poisson-map identity).
   - *Counterexamples*: `magT1Printed_zero_ne_id`, `not_hasDerivAt_magT1Printed_hamiltonianVec`,
     and `not_isPoissonMap_magT1Printed` (`ChargedParticle.lean`).
   - *Amended statement*: `magT1`, `hasDerivAt_magT1`, `isPoissonMap_magT1`, and
     `magT2_comp_magT1_eq_iff` (`ChargedParticle.lean`).

9. **Section 5.4, Eq. (65) (`Main_Elsarticle.tex` lines 1377–1380) — initial
   momentum $\mathbf{p}^0_j$ and norm in the moving-frame vector $\boldsymbol{\xi}^2_j$**:
   The printed formula $\boldsymbol{\xi}^2_j = (\mathbf{p}^f_j \times \boldsymbol{\xi}_1) / \|\mathbf{p}^0_j \times \mathbf{e}_1\|$
   uses $\mathbf{p}^f_j$ rather than $\mathbf{p}^0_j$ (so $\boldsymbol{\xi}^2_j$ is neither
   orthogonal to $\mathbf{p}^0_j$ nor computable from $\mathbf{p}^0$ alone during Evaluation Step 2
   on line 1414) and divides by $\|\mathbf{p}^0_j \times \mathbf{e}_1\|$ rather than
   $\|\mathbf{p}^0_j\|$ (failing unit length since $\boldsymbol{\xi}^1_j$ is already unit-norm and
   orthogonal to $\mathbf{p}^0_j$).
   - *Counterexamples*: `se3Xi2Printed_not_orth_counterexample` and
     `se3Xi2Printed_not_unit_counterexample` (`KirchhoffUnderwater.lean`).
   - *Amended statement*: `se3Xi2` and `se3Xi_orthonormal_and_reconstruct`
     (`KirchhoffUnderwater.lean`), setting
     $\boldsymbol{\xi}^2_j = (\mathbf{p}^0_j \times \boldsymbol{\xi}^1_j) / \|\mathbf{p}^0_j\|$.

10. **Section 5.4, Eq. (68) (`Main_Elsarticle.tex` lines 1399–1402) —
    rotated intermediate momentum $\boldsymbol{\Pi}^*$ in $\widetilde{b}^{1,2}$ and coadjoint shear
    vector $\mathbf{b}$**:
    Because Evaluation Step 5 (line 1425) updates
    $\boldsymbol{\Pi}_f = \boldsymbol{\Pi}_* - \widetilde{b}_1 \mathbf{E}_1 - \widetilde{b}_2 \mathbf{E}_2$
    from the rotated intermediate angular momentum $\boldsymbol{\Pi}_* = \mathbb{R}\boldsymbol{\Pi}_0$,
    matching $\boldsymbol{\Pi}_f = \boldsymbol{\Pi}^f$ requires projecting
    $\boldsymbol{\Pi}^* - \boldsymbol{\Pi}^f$ (rather than $\boldsymbol{\Pi}^f - \boldsymbol{\Pi}^0$)
    onto $\mathbf{E}_{1,2}$, and the coadjoint shear vector satisfying
    $\mathbf{b} \times \mathbf{p}^f = \widetilde{b}^1 \mathbf{E}_1 + \widetilde{b}^2 \mathbf{E}_2$
    is $\mathbf{b} = \|\mathbf{p}^f\|^{-1}(\widetilde{b}^2 \mathbf{E}_1 - \widetilde{b}^1 \mathbf{E}_2)$.
    - *Counterexample*: `se3TildeBPrinted_counterexample` (`KirchhoffUnderwater.lean`).
    - *Amended statement*: `se3TildeB`, `se3ShearVec`, and `se3ShearVec_cross_and_exact_update`
      (`KirchhoffUnderwater.lean`).

11. **Section 5.4, Evaluation Step 3 (`Main_Elsarticle.tex` line 1416) — duplicate division by
    $\|\mathbf{p}_0\|^2$ in the rotation angle $\phi$**:
    Since Eq. (64) (line 1372) already normalizes
    $\mathbf{A}_j = \frac{1}{h}\frac{\mathbf{p}^0_j \times \mathbf{p}^f_j}{\|\mathbf{p}^0_j\|\,\|\mathbf{p}^f_j\|}$,
    one has $\|\mathbf{A}_j\| h = \sin \phi$, so the acute rotation angle is
    $\phi = \arcsin(\|\mathbf{A}\| h)$ rather than $\arcsin(\|\mathbf{A}\| h / \|\mathbf{p}_0\|^2)$
    whenever $\|\mathbf{p}_0\| \neq 1$ (including the paper's benchmark
    $\bar{\mathbf{p}}^0 = (-1, 1, 2)^{\top}$ with $\|\bar{\mathbf{p}}^0\|^2 = 6$).
    - *Counterexample*: `se3PrintedAngle_counterexample` (`KirchhoffUnderwater.lean`).
    - *Amended statement*: `se3EncodeFourParams`, `se3ReconstructFourParams`, and
      `se3FourParam_exact_reconstruction` (`KirchhoffUnderwater.lean`).

12. **Section 3, Theorem 3.2 (`Main_Elsarticle.tex` lines 614–622) — explicit global-flow manifold
    hypotheses**:
    In the prose statement of Theorem 3.2 (citing Marsden–Ratiu Theorem 10.3.1), global existence of
    the Hamiltonian flow $\phi_t^H$ for all $t \in \mathbb{R}$ implicitly assumes a smooth
    finite-dimensional Hausdorff boundaryless Poisson manifold $(P, \{\cdot, \cdot\})$ and a complete
    Hamiltonian vector field $X_H$. In Lean, `hamiltonianFlow_solves_and_preserves_bracket`
    (`LiePoissonBrackets.lean`) makes these standard hypotheses explicit (`[FiniteDimensional ℝ E]`,
    `[T2Space P]`, `[BoundarylessManifold I P]`, and
    `hc : IsCompleteVectorField (hB.hamiltonianVectorField H)`), matching
    `PaperLib.Geometry.Manifold.PoissonManifold.Flow`.

13. **Sections 5.1 & 5.4 (`Main_Elsarticle.tex` lines 780–798 and 1375–1428) — explicit
    non-collinearity and acute-angle domain guards for geodesic/frame reconstruction**:
    The geodesic generator in Section 5.1 (`so3Geodesic_exact_reconstruction`, `RigidBody.lean`)
    explicitly guards `0 < h` and `m₀ ⨯₃ mf ≠ 0` so that the normalized axis
    $(\boldsymbol{\Pi}^0 \times \boldsymbol{\Pi}^f) / \|\boldsymbol{\Pi}^0 \times \boldsymbol{\Pi}^f\|$
    is non-degenerate and $\theta \in (0, \pi)$. Likewise, the 4-parameter $SE(3)$ moving-frame
    reconstruction in Section 5.4 (`se3FourParam_exact_reconstruction`, `KirchhoffUnderwater.lean`)
    explicitly guards `0 < h`, `0 < ‖p₀‖²`, non-collinearity `p₀ ⨯₃ ![1, 0, 0] ≠ 0` and
    `p₀ ⨯₃ pf ≠ 0`, and `0 ≤ p₀ ⬝ᵥ pf` (acute step angle $\phi \in (0, \pi / 2)$ where
    $\arcsin(\sin \phi) = \phi$).

## Source & Attribution

- **Title**: *Lie-Poisson Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems with Symmetries*
- **Author(s)**: Christopher Eldred, François Gay-Balmaz, Sofiia Huraka, Vakhtang Putkaradze
- **Copyright**: Copyright © 2023 Christopher Eldred, François Gay-Balmaz, Sofiia Huraka, Vakhtang Putkaradze (retained under CC BY 4.0). Per the source acknowledgements (`Main_Elsarticle.tex`, Section 8), this article was co-authored by an employee of National Technology & Engineering Solutions of Sandia, LLC under Contract No. DE-NA0003525 with the U.S. Department of Energy (DOE), with retained U.S. Government license rights as stated therein.
- **Source**: https://arxiv.org/abs/2308.15349 (`arXiv:2308.15349v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers the mathematical definitions, equations, propositions, theorems,
  remarks, coordinate-free Lie-group derivations, and analytical data-preparation/evaluation
  constructions across Sections 1–6 and Appendix A of `arXiv:2308.15349v1` (`Main_Elsarticle.tex`).
  All declarations in `Papers/arxiv_2308_15349/` reside inside `namespace Papers.arxiv_2308_15349`
  and compile `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Empirical boundary**: Numerical ODE reference integrations (SciPy BDF), neural-network training
  hyperparameters and optimization runs (TensorFlow / Keras Adam and SciPy BFGS), empirical MSE
  losses, Lyapunov-exponent estimates, and simulation plots in Figures 1–13 are numerical
  experiments rather than mathematical theorems and are outside formal scope.
- **Statement discrepancies**: Minor sign, normalization, and index discrepancies in compiled
  display formulas of `arXiv:2308.15349v1` are documented in `## Formalization Notes`, each paired
  with a compiling counterexample and the amended theorem.

## Module Map

| Module | Sections in `arXiv:2308.15349v1` | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2308_15349.CoadjointReduction` | Appendix A (lines 1609–1662) | Left-invariant cotangent reduction `T*G → 𝔤*` (`bodyMomentumCLM`, `reducedHamiltonian`), intrinsic `(±)` Lie–Poisson brackets and canonical cotangent Poisson reduction (`poissonBracket_comp_bodyMomentumCLM`), coadjoint curve derivative (`hasDerivAt_rightCoadjoint`), coadjoint-orbit invariance, exponential linear-Hamiltonian flow `Ad*_{exp(t α)} μ₀`, and explicit `SO(3)` / `SE(3)` coadjoint actions. |
| `Papers.arxiv_2308_15349.LiePoissonBrackets` | Sections 1.1, 2.1, 2.2, 3 (lines 350–626) | Legendre transformation, canonical `(q, p)` Hamilton equations and bracket properties, Eq. (10) `J⁻¹` vs. `J` sign discrepancy and repair, symplectic maps iff canonical Poisson maps, Casimir level-set confinement, `SO(3)` rigid-body momentum reduction, structure-constant `(±)` Lie–Poisson brackets bridged to `𝔤*` via `lieDualCoordCLE`, Definition 3.1, and Theorem 3.2 (`hamiltonianFlow_solves_and_preserves_bracket`). |
| `Papers.arxiv_2308_15349.LieGroupOperators` | Section 4, Part 1 & Remark 4.1 (lines 627–695) | Linear momentum Hamiltonians `H_α(μ) = ⟨α, μ⟩`, operators `𝕄(α)` and `ℕ(μ)` bridged to `ad*_α` and `ξ ↦ ad*_ξ μ`, Casimir kernel characterization, Remark 4.1 rank-nullity `k(μ₀) + dim O_{μ₀} = n`, orbit-invariance of `k(μ₀)`, `d ≤ k(μ₀)` with `SE(3)` generic (`k = 2`) vs. exceptional (`k = 4`) witness, and exponential flow `𝕋(t, α)` as an exact Lie–Poisson, Casimir-preserving, and coadjoint-orbit-preserving map. |
| `Papers.arxiv_2308_15349.LieGroupLPNets` | Section 4, Part 2 & Remark 4.1 (lines 686–744) | Coordinate-axis blocks `𝕋_a(t, α^a)`, ordered multi-axis composition `𝕋(ᾱ)`, `𝔰𝔬(3)` non-commutativity witness, Casimir gradient Gram matrix and orthogonal projection `lpCasimirProject`, local Casimir-surface completeness (`exists_lpComposedTransform_eq_on_casimir_nhd`) via the inverse function theorem, `SE(3)` exceptional-orbit non-reachability sharpness, pointwise loss, and unconditional learned-rollout Casimir and coadjoint-orbit preservation. |
| `Papers.arxiv_2308_15349.RigidBody` | Section 5.1 (lines 750–843) | `𝔰𝔬(3)` structure constants and cross-product bracket, sphere Casimir `‖Π‖²` and ellipsoid-sphere confinement, linear and scalar-projection Hamiltonians `f(A · Π)` with Footnote 4 anisotropic non-conservation witness, Rodrigues `SO(3)` Poisson maps, compiled-source discrepancies in Eqs. (29)–(30) and line 797 with repaired sphere-geodesic reconstruction (`so3Geodesic_exact_reconstruction`), and multi-step `SO(3)` LPNet Casimir conservation. |
| `Papers.arxiv_2308_15349.ExtendedPendulum` | Section 5.2 (lines 844–1108) | Standard 2D pendulum, 3D rank-2 extension, parabolic diffeomorphism `θ` pushing forward the rank-2 bracket to the affine Poisson tensor `B(y)`, 1D kernel and Casimir `C(y) = r - u² - v²`, closed-form Poisson flows `T₁, T₂, T₃`, Casimir shift and two-substep discrepancies with repairs, and exact snapshot solvability iff `C(y_{i+1}) = C(y_i)` (`exists_extPendulumCompose_eq_iff`). |
| `Papers.arxiv_2308_15349.ChargedParticle` | Section 5.3 (lines 1109–1321) | 6D magnetic Lorentz operator (`det = 1`, no non-constant Casimirs, Jacobi identity iff `∇ · B = 0`), planar 4D reduction, radial angular-momentum evolution (noting the `1 / m` factor for `m ≠ 1`) and conservation of `H` and `I = x₁ p₂ - x₂ p₁ + (1/3)(x₁² + x₂²)^{3/2}`, magnetic quadrature `Φ` and closed-form logarithmic antiderivative, Eq. (56) discrepancies and repaired Poisson flows `T₁, T₂`, and unique root-free 2-step parameter inversion. |
| `Papers.arxiv_2308_15349.KirchhoffUnderwater` | Section 5.4 (lines 1322–1459) | `𝔰𝔢(3)*` semidirect Lie–Poisson operator and Jacobi identity, Kirchhoff Hamiltonian and ODEs, Casimirs `‖p‖²` and `Π · p`, linear rotation/shear flows and `SE(3)` coadjoint Poisson maps, moving-frame discrepancies in Eqs. (65), (68), and Step 3 (line 1416), repaired 4-parameter encoder/decoder (`se3FourParam_exact_reconstruction`), and unconditional evaluation-step Casimir conservation. |
| `Papers.arxiv_2308_15349.GlobalLPNets` | Section 6 (lines 1460–1566) | Nonlinear scalar-function test Hamiltonians `φ(⟨α, μ⟩)`, state-dependent rate Lie–Poisson transformations `T̃(α, t)` with nonlinear Jacobian congruence `D T̃ · B_± · (D T̃)ᵀ = B_± ∘ T̃`, smooth sigmoid G-LPNet modules `T̃_s` and MSE loss, Casimir-gradient gauge invariance, and 6-module (18-parameter) rigid-body G-LPNets across all Casimir spheres with off-axis non-Poisson sharpness. |

## Shared Upstream Foundations Added

Two paper-independent modules were contributed to `PaperLib`:

- `PaperLib.Geometry.Manifold.PoissonManifold.Flow`: global `C^∞` flows of complete Hamiltonian
  vector fields on smooth Hausdorff boundaryless finite-dimensional Poisson manifolds, energy and
  Casimir conservation, and Marsden–Ratiu Theorem 10.3.1 showing Hamiltonian flows act by smooth
  Poisson diffeomorphisms.
- `PaperLib.Dynamics.NoncanonicalPoisson.PoissonMap`: rectangular coordinate Jacobians,
  coordinate Poisson maps between Euclidean spaces of arbitrary dimension, the Jacobian congruence
  criterion `Dφ · J₁ · Dφᵀ = J₂ ∘ φ`, surjective `C^2` pushforward of Poisson operator fields,
  Casimir pullback/descent, and trajectory conservation laws.
