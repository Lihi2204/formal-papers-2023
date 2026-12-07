# Constructing Displacement Vectors (`arXiv:2308.03049`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Alon Agin's *Constructing Displacement Vectors* (`main.tex`).

## Formalization Notes

### Note 1 — Remark 1 & Corollary 1: Diagonal Quadratic Norms (`a ≠ c`) vs. Uniform Dirichlet Constant

1. **Source location**: `main.tex`, lines 220–224 (Remark 1) and lines 232–233 (Corollary 1).
2. **Counterexample & mathematical explanation**:
   Remark 1 claims that for any diagonal quadratic norm $\|(x,y)\| = \sqrt{ax^2 + cy^2}$ ($a, c > 0$), the packing-density formula gives $\gamma_{\|\cdot\|} = (4ac/3)^{1/4} = M_{\|\cdot\|}$, and Corollary 1 deduces $\mathbb{D}_{2,\|\cdot\|} = [0, \gamma_{\|\cdot\|}]$.
   While the asymptotic identity $\gamma_{\|\cdot\|}^{\mathrm{asymp}} = (4ac/3)^{1/4} = M_{\|\cdot\|}$ holds for all $a, c > 0$ (via Ollerenshaw's critical determinant $\sqrt{3}/2$ of the unit circular cylinder), and the uniform identity $M_{\|\cdot\|} = \gamma_{\|\cdot\|}$ holds whenever $a = c > 0$, both uniform claims fail for general $a \neq c$.
   Specifically, for $(a, c) = (1/100, 1)$, $M_{\|\cdot\|} = (4/300)^{1/4} < 0.34$. Evaluating $\vec{v} = (\sqrt{2}/100, 1/2)$ at $T = 3/2$ leaves only $q = 1 \in [1, 3/2]$, where $\langle \vec{v} \rangle_{\|\cdot\|} \ge 1/2$ and $(3/2)^{1/2} \langle \vec{v} \rangle_{\|\cdot\|} \ge \sqrt{3/8} > (4/300)^{1/4} = M_{\|\cdot\|}$. Hence $M_{\|\cdot\|} < \gamma_{\|\cdot\|}$ and $\gamma_{\|\cdot\|} \notin \mathbb{D}_{2,\|\cdot\|} \subseteq [0, M_{\|\cdot\|}]$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2308_03049.erratum1_bestEllipsoidVal_lt_uniformDirichletConst` (`Papers/arxiv_2308_03049/BestEllipsoid.lean`, backed by `TauCeti.lt_uniformDirichletConst_diagQuad_separation` and `TauCeti.dirichletSpectrum_diagQuadSeminorm_subset` in `PaperLib/NumberTheory/DiophantineApproximation/DisplacementVectors/QuadDirichlet.lean`), proving `bestEllipsoidVal N < TauCeti.uniformDirichletConst N ∧ TauCeti.uniformDirichletConst N ∉ TauCeti.dirichletSpectrum 2 N` for `N = TauCeti.diagQuadSeminorm (1 / 100) 1`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2308_03049.corollary_one_diagQuad` (`Papers/arxiv_2308_03049/MainTheorem.lean`): for all $a, c > 0$,
     `TauCeti.dirichletSpectrum 2 N = Set.Icc 0 (bestEllipsoidVal N)`, `TauCeti.limDirichletSpectrum 2 N = Set.Icc 0 (bestEllipsoidVal N)`, and `TauCeti.asympDirichletConst N = bestEllipsoidVal N`.
   - `Papers.arxiv_2308_03049.corollary_one_diagQuad_self` (`Papers/arxiv_2308_03049/MainTheorem.lean`): under the sharp hypothesis $a = c > 0$, `bestEllipsoidVal N = TauCeti.uniformDirichletConst N` and `TauCeti.dirichletSpectrum 2 N = TauCeti.limDirichletSpectrum 2 N = Set.Icc 0 (TauCeti.uniformDirichletConst N)`.

### Note 2 — Corollary 3: `min` vs. `inf` at $r = 0$ (and Proof Interval Endpoints)

1. **Source location**: `main.tex`, lines 253–255 (statement of Corollary 3) and line 263 (proof target intervals).
2. **Counterexample & mathematical explanation**:
   Corollary 3 states that for all $r \in [0, M_{\|\cdot\|}^{2/3}]$, there exist continuum many lattices $L \in \mathbb{X}_3$ satisfying $r = \min \{ \varepsilon > 0 \mid g_t L \notin \mathbb{K}_{\varepsilon}^{\|\cdot\|^*} \text{ for all } t \text{ large enough} \}$. Because the set strictly requires $\varepsilon > 0$, the threshold $0$ does not belong to the set and therefore can never attain a minimum (`IsLeast`) for any lattice $L \in \mathbb{X}_3$ or any norm. (Additionally, the proof on line 263 writes $[r - 1/(n+1), r - 1/(n+2)]^{3/2}$, which has negative endpoints for $r = 0$ and small $r > 0$.)
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2308_03049.not_isLeast_escape_zero` (`Papers/arxiv_2308_03049/LatticeDynamics.lean`, incorporated into `corollary_three_zero` in `Papers/arxiv_2308_03049/MainTheorem.lean`), proving `¬ IsLeast {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop, diagFlow 2 t • L ∉ mahlerCompactSet 3 (prodMaxSeminorm N) ε} 0` for every $L$ and $M$, together with the concrete witness `escape_zero_witness_finTwo_sqrtTwo` at $\vec{v} = (0, \sqrt{2})$.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2308_03049.corollary_three_pos` (`Papers/arxiv_2308_03049/MainTheorem.lean`): for $0 < r \le M_N^{2/3}$, using $I_n = [r^{3/2}(1 - 1/(n+2)),\, r^{3/2}(1 - 1/(n+3))] \subseteq (0, M_N]$, continuum many unimodular lattices attain $r$ as `IsLeast`.
   - `Papers.arxiv_2308_03049.corollary_three_zero` (`Papers/arxiv_2308_03049/MainTheorem.lean`): at $r = 0$, `IsLeast` fails for all $L$, while `IsGLB` ($\inf$) is attained by continuum many unimodular lattices (via $I_n = [0, M_N / (n + 2)]$).

## Source & Attribution

- **Title**: *Constructing Displacement Vectors*
- **Author(s)**: Alon Agin
- **Copyright**: Copyright © 2023 Alon Agin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.03049 (`arXiv:2308.03049v1`); DOI: https://doi.org/10.2140/cnt.2024.13.239; Comb. Number Th. 13 (2024) 239-264
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Layer 3 Additions (`PaperLib/`)

- `PaperLib/Geometry/SpherePacking/{TruncatedVoronoi,ThueCylinder}.lean`: Ollerenshaw's critical determinant $\sqrt{3}/2$ for the open unit circular cylinder $C_3$, rescaled elliptical-cylinder theorem, $A_2 \oplus \mathbb{Z}$ extremal lattice witness, and diagonal counterexample.
- `PaperLib/NumberTheory/DiophantineApproximation/DisplacementVectors/{Basic,DirichletSpectrum,QuadDirichlet}.lean`: arbitrary-norm lattice distances $\langle \vec{u} \rangle_{\|\cdot\|}$, uniform and asymptotic Dirichlet constants ($\gamma_N$, $\gamma_N^{\mathrm{asymp}}$), best approximation sequences and displacement vectors ($\vec{\alpha}_n$, $\vec{\beta}_n$), Dirichlet/BA/limiting spectra, cylinder criterion, unbounded-denominator non-BA criterion, and diagonal quadratic Dirichlet upper bounds with strict $\gamma^{\mathrm{asymp}} < \gamma$ separation at $(1/100, 1)$.

## Layer 4 Modules (`Papers/arxiv_2308_03049/`)

- `BestEllipsoid.lean`: `ellipsoidBoundConstant`, `IsEllipsoidBounds`, `bestEllipsoidVal`, `IsBestEllipsoid`, compactness existence of best ellipsoids, scaling reduction `proposition_one` and `exists_scale_isBestEllipsoid_fst_eq_one`, exact Table `(4)` evaluations for `lpSeminorm` (`l²`, `l∞`, `l^p` for $p > 2$ and $1 \le p < 2$), and `erratum1_bestEllipsoidVal_lt_uniformDirichletConst`.
- `DirectionCone.lean`: `coneRegion`, `InOppositeQuadrants`, `IsIntLatticeBasis3`, `IsPrimitivePair3`, base triple `exists_intLatticeBasis3_base`, and Lemma 14 norm expansion `tendsto_unitDir_norm_lt_norm_add`.
- `LatticeDynamics.lean`: `prodMaxSeminorm`, `latticeFirstMin`, `mahlerCompactSet`, Mahler compactness/exhaustion, `diagFlow`, `shearMatrix`, `unimodularLatticeOfVec`, `cardinal_image_unimodularLatticeOfVec`, switch-time escape characterization `escapeMin_isLeast_of_tendsto_longDisplacement`, `not_isLeast_escape_zero`, `isGLB_escape_zero_of_tendsto_zero`, and witnesses.
- `ShearDomain.lean`: Lemma `(G.1)`–`(G.11)` (`exists_shearGL_of_isIntLatticeBasis3`), cylinders `pi1Cylinder`, `pi2Cylinder`, `f2Map`, Lebesgue cylinder volume formulas (`volume_pi1Cylinder_f2Map`), and star-shaped open domain `b2Set` (`isOpen_b2Set`, `shear_mem_b2Set`, `frontierPointB2_mem_frontier_b2Set`).
- `RectangleSelection.lean`: shrinking rectangles `rectK ⊆ b2Set` (`exists_pos_rectK_subset_b2Set`), parabolic image bounds (Lemma 8), Kronecker selection (`exists_kronecker_rectK_points`), and irrational parameter choice (`exists_t0_irrational_rectK`).
- `StepCylinder.lean`: `approxVec`, `stepDisp`, `stepRadius`, `stepCylinder`, `IsCongrRecurrence`, `IsTheoremTwoSeq`, convergence and cylinder stability lemmas.
- `StepExtension.lean`: `stepSeqQ`, `stepSeqP`, `prevStepDisp`, prefix invariant `StepProps`, base triple `exists_base_stepProps`, and two-branch inductive extension `exists_two_ext_stepProps`.
- `InductiveConstruction.lean`: inductive binary tree `exists_tree_theorem_two_strong` and `theorem_two`.
- `MainTheorem.lean`: `TheoremOneProperty`, `proposition_two`, `proposition_four`, `theorem_one_of_fst_eq_one`, `theorem_one`, `theorem_one_table`, `bestEllipsoidVal_le_uniformDirichletConst`, `corollary_one`, `corollary_one_diagQuad`, `corollary_one_diagQuad_self`, `corollary_two`, `corollary_three_pos`, `corollary_three_zero`, `remark_three_necessity`, and `theorem_one_concrete_witness`.
