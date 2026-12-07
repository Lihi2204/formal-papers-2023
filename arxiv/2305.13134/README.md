# The Minimizer of the Sum of Two Strongly Convex Functions (`arXiv:2305.13134v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Kananart Kuwaranancharoen and Shreyas Sundaram, *The Minimizer of the Sum of Two Strongly Convex
> Functions*, `arXiv:2305.13134v2` (published in *Optimization*, 2024, 1–41,
> DOI: https://doi.org/10.1080/02331934.2024.2402923).

## Formalization Notes

The notes below record compiled-source discrepancies identified while formalizing
Kananart Kuwaranancharoen and Shreyas Sundaram, *The Minimizer of the Sum of Two Strongly Convex
Functions*, `arXiv:2305.13134v2` (DOI: `10.1080/02331934.2024.2402923`).

---

### 1. Section 3.1 (`contents/sec-problem.tex`, lines 24–28): Parameter Range in the Unbounded-$L$ Exclusion Set $\mathcal{L}$

- **Source location (`arXiv:2305.13134v2`)**: Section 3.1 (*Discussion of assumptions*),
  `contents/sec-problem.tex:24-28`.
- **Compiled statement**: Given $x_1^*, x_2^* \in \mathbb{R}^n$ with $x_1^* \neq x_2^*$, the text
  defines
  $$\mathcal{L} = \big\{ x \in \mathbb{R}^n : \exists\, k \in \mathbb{R} \setminus (-1, 1) \text{ such that } x - x_1^* = k (x_2^* - x_1^*) \big\}$$
  and states that without Assumption 3 (arbitrary gradient-norm bound $L > 0$), the potential
  solution region equals $\mathbb{R}^n \setminus \mathcal{L}$.
- **Note**: Along the affine line $x(k) = x_1^* + k (x_2^* - x_1^*)$, the open
  line segment strictly between $x_1^*$ ($k = 0$) and $x_2^*$ ($k = 1$) corresponds to
  $k \in (0, 1)$, not $k \in (-1, 1)$. For any $k \in (-1, 0]$, the point $x(k)$ satisfies
  $x(k) \notin \mathcal{L}$ under the written formula $k \in \mathbb{R} \setminus (-1, 1)$, yet
  $x(k)$ cannot belong to $\mathcal{M}(x_1^*, x_2^*, \sigma_1, \sigma_2, L)$ for any $L > 0$:
  - at $k = 0$, $x(0) = x_1^*$ is excluded by Proposition 4.1 (`x₁Star_not_mem_solutionRegion`);
  - for $k \in (-1, 0)$, $x(k) - x_2^* = \frac{k - 1}{k} (x(k) - x_1^*)$ with $\frac{k - 1}{k} > 0$,
    so $\sigma_i$-strong convexity forces $\langle \nabla f_1(x(k)), x(k) - x_1^* \rangle > 0$ and
    $\langle \nabla f_2(x(k)), x(k) - x_1^* \rangle > 0$, precluding $\nabla f_1(x(k)) = -\nabla f_2(x(k))$.
- **Lean counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2305_13134.erratum_sec31_unbounded_L_counterexample` in
    `Papers/arxiv_2305_13134/MeasureDiscussion.lean` ($n = 2$, $x_1^* = (0, 0)$, $x_2^* = (2, 0)$,
    $\sigma_1 = \sigma_2 = 1$, $x = (-1, 0)$ corresponding to $k = -1/2 \in (-1, 0)$).
  - Repaired characterization (with $k \in \mathbb{R} \setminus (0, 1)$):
    `Papers.arxiv_2305_13134.iUnion_solutionRegion_eq_compl_exteriorLineSet` and
    `Papers.arxiv_2305_13134.volume_exteriorLineSet_eq_zero` in
    `Papers/arxiv_2305_13134/Correspondence.lean`.

---

### 2. Section 7.1 (`contents/sec-discussion.tex`, line 11, eq. (47)): Dimension $n \ge 2$ Requirement for Strict Monotonicity in $L$

- **Source location (`arXiv:2305.13134v2`)**: Section 7.1 (*A different perspective of
  Assumption 3*), `contents/sec-discussion.tex:10-16`, eq. (47).
- **Compiled statement**: Equation (47) asserts that whenever
  $2r \big(\frac{1}{\sigma_1} + \frac{1}{\sigma_2}\big)^{-1} \le L_{\mathrm{a}} < L_{\mathrm{b}}$,
  $$\emptyset \neq \mathcal{M}(x_1^*, x_2^*, \sigma_1, \sigma_2, L_{\mathrm{a}}) \subset \mathcal{M}(x_1^*, x_2^*, \sigma_1, \sigma_2, L_{\mathrm{b}}),$$
  using $\subset$ for strict inclusion (contrasted with $\subseteq$ in Section 2.1).
- **Note**: In dimension $n = 1$, once $L_{\mathrm{a}} \ge 2r \max(\sigma_1, \sigma_2)$,
  the potential solution region saturates the entire open interval $(x_1^*, x_2^*)$ between the two
  minimizers (points outside $(x_1^*, x_2^*)$ have $\nabla f_1(x)$ and $\nabla f_2(x)$ of the same
  sign or zero at the endpoints, so $\nabla f_1(x) + \nabla f_2(x) \neq 0$ for every $L > 0$). Thus
  for $n = 1$ with $x_1^* = -1$, $x_2^* = 1$, $\sigma_1 = \sigma_2 = 1$, $L_{\mathrm{a}} = 3$, and
  $L_{\mathrm{b}} = 4$, one has $2r (1/\sigma_1 + 1/\sigma_2)^{-1} = 1 \le 3 < 4$, yet
  $\mathcal{M}(-1, 1, 1, 1, 3) = (-1, 1) = \mathcal{M}(-1, 1, 1, 1, 4)$, so strict inclusion fails
  in $\mathbb{R}^1$. For $n \ge 2$, transverse directions perpendicular to $x_2^* - x_1^*$ guarantee
  strict expansion for all $2r (1/\sigma_1 + 1/\sigma_2)^{-1} \le L_{\mathrm{a}} < L_{\mathrm{b}}$.
- **Lean counterexample & amended statement**:
  - Counterexample ($n = 1$): `Papers.arxiv_2305_13134.erratum_sec71_strict_inclusion_dim1_counterexample`
    in `Papers/arxiv_2305_13134/Correspondence.lean`.
  - Weak monotonicity for all $n \ge 1$: `Papers.arxiv_2305_13134.solutionRegion_mono_L` in
    `Papers/arxiv_2305_13134/Correspondence.lean`.
  - Sharp strict inclusion for all $n \ge 2$:
    `Papers.arxiv_2305_13134.solutionRegion_ssubset_of_L_lt` in
    `Papers/arxiv_2305_13134/Correspondence.lean`.

---

### 3. Section 7.2 (`contents/sec-discussion.tex`, line 40): Centering Point in the Affine-Shifted Quadratic Condition-Number Angle Bound

- **Source location (`arXiv:2305.13134v2`)**: Section 7.2 (*Alternative assumptions*),
  `contents/sec-discussion.tex:36-40`.
- **Compiled statement**: After deriving $\sec\big(\sup_{x \neq 0} \angle(g(x), x)\big) \le (\|A\| \cdot \|A^{-1}\|)^2$
  for $f(x) = \frac{1}{2} \|A x\|^2$ with $A \in \mathbb{R}^{d \times d}$ positive definite, line 40 states
  that the same inequality, with $\sup_{x \neq 0} \angle(g(x), x)$ replaced by
  $\sup_{x \neq x_*} \angle(g(x), x - x_*)$, holds for the more general case
  $f(x) = \frac{1}{2} \|A (x - x_*) + b\|^2$ with $x_* \in \mathbb{R}^d$ and $b \in \mathbb{R}^d$.
- **Note**: For invertible $A$, writing $A(x - x_*) + b = A(x - (x_* - A^{-1} b))$
  shows that the unique minimizer of $f(x) = \frac{1}{2} \|A(x - x_*) + b\|^2$ is
  $x_{\min}^* = x_* - A^{-1} b$, which coincides with $x_*$ only when $b = 0$. When $b \neq 0$,
  measuring $\angle(\nabla f(x), x - x_*)$ relative to the unshifted point $x_*$ fails even for
  symmetric positive definite $A = I_2$: with $x_* = 0$ and $b = (1, 0)$, the gradient is
  $\nabla f(x) = x + (1, 0)$, so at $x = (-1/2, 0) \neq x_*$ one has $\angle(\nabla f(x), x - x_*) = \pi$
  (giving $\cos(\sup_{x \neq x_*} \angle(\nabla f(x), x - x_*)) = -1 < 1 = (\|A^{-1}\| \cdot \|A\|)^{-2}$),
  and at $x' = (-1/2, 1/2) \neq x_*$ one has $\angle(\nabla f(x'), x' - x_*) = \pi/2$ ($\cos = 0$).
  Centering the displacement at the true minimizer $x_{\min}^* = x_* - A^{-1} b$ recovers the
  condition-number angle bound for all invertible $A$ and all $x_*, b \in \mathbb{R}^d$.
- **Lean counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_2305_13134.erratum_sec72_quad_affine_shift_counterexample` in
    `Papers/arxiv_2305_13134/MeasureDiscussion.lean` ($d = 2$, $A = I_2$, $x_* = 0$, $b = (1, 0)$).
  - Repaired minimizer, gradient, pointwise, and supremum bounds for arbitrary $x_0, b \in \mathbb{R}^d$:
    `isMinOn_quad_affine_shift`, `gradient_quad_affine_shift`,
    `cos_angle_quad_affine_shift_ge_inv_cond_sq`, and
    `cos_iSup_angle_quad_affine_shift_ge_inv_cond_sq` in
    `Papers/arxiv_2305_13134/MeasureDiscussion.lean`.

---

### 4. Appendix C (`contents/supp-discussion.tex`, lines 8–55): Degenerate Sphere Fiber in the Proof of Lemma C.1

- **Source location (`arXiv:2305.13134v2`)**: Appendix C (*Proof of Theorem 7.1*, Proof of
  Lemma C.1), `contents/supp-discussion.tex:8-55`.
- **Compiled statement**: The first step of the proof claims that for every $c \in \mathbb{R}$,
  $$\big|\{x_1 \in \mathbb{R} : x = (x_1, \tilde{x}) \in \mathcal{T},\; \|x\|^2 = c\}\big| \le 3,$$
  by rewriting the squared defining equation of $\mathcal{T}$ on the sphere $\|x\|^2 = c$ as
  $$\frac{\hat{x}_1^2 - c_1}{\hat{x}_1^2 - c_2} = c_3 \hat{x}_1 + c_4$$
  with $\hat{x}_1 = 2 r x_1$, $c_1 = 4 r^2 c$, $c_2 = (c + r^2)^2$,
  $c_3 = \frac{1}{\gamma_1} - \frac{1}{\gamma_2}$, and
  $c_4 = \frac{2}{\sqrt{\gamma_1 \gamma_2}}(c - r^2) + \big(\frac{1}{\gamma_1} + \frac{1}{\gamma_2}\big)(c + r^2)$,
  and invoking the Fundamental Theorem of Algebra on the resulting cubic polynomial.
- **Note**: When $n \ge 2$, $\sigma_1 = \sigma_2$ (so $\gamma_1 = \gamma_2 = 4 r^2$
  at $r = \frac{L}{2 \sigma_1}$) and $c = r^2$, one has $c_1 = c_2 = 4 r^4$, $c_3 = 0$, and $c_4 = 1$,
  so the cubic polynomial $(c_3 \hat{x}_1 + c_4)(\hat{x}_1^2 - c_2) - (\hat{x}_1^2 - c_1)$ vanishes
  identically. Geometrically, for $n \ge 2$, $\sigma_1 = \sigma_2$, and $r = \frac{L}{2 \sigma_1}$,
  every point $x$ on the sphere $\|x\|^2 = r^2$ other than $x_1^*, x_2^*$ satisfies $\psi(x) = \pi/2$
  and $\tilde{\phi}_1(x) + \tilde{\phi}_2(x) = \pi/2$, hence lies in $\mathcal{T}$; the set of
  realized $x_1$-coordinates on $\|x\|^2 = r^2$ is the entire open interval $(-r, r)$.
  The statement of Lemma C.1 itself ($\mu(\mathcal{T}) = 0$) remains valid for all parameter values:
  fixing the transverse vector $\tilde{x}$ instead of $\|x\|^2$ yields a degree-$6$ polynomial in
  $x_1$ whose leading coefficient is $\frac{(\sigma_1 + \sigma_2)^2}{L^2} > 0$, which never vanishes.
- **Lean counterexample & proved lemma**:
  - Counterexample to the intermediate sphere-fiber bound:
    `Papers.arxiv_2305_13134.erratum_lemmaA1_sphere_fiber_counterexample` in
    `Papers/arxiv_2305_13134/MeasureDiscussion.lean` ($n = 2$, $r = \sigma_1 = \sigma_2 = 1$,
    $L = 2$, $c = 1$).
  - Unconditional proof of Lemma C.1 ($\mu(\mathcal{T}) = 0$):
    `Papers.arxiv_2305_13134.volume_algBoundarySet_eq_zero` in
    `Papers/arxiv_2305_13134/MeasureDiscussion.lean`.

## Source & Attribution

- **Title**: *The Minimizer of the Sum of Two Strongly Convex Functions*
- **Author(s)**: Kananart Kuwaranancharoen, Shreyas Sundaram
- **Copyright**: Copyright © 2023 Kananart Kuwaranancharoen, Shreyas Sundaram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.13134 (`arXiv:2305.13134v2`); DOI: https://doi.org/10.1080/02331934.2024.2402923; Optimization, 2024, 1–41
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2305.13134v2` are
formalized inside `namespace Papers.arxiv_2305_13134` on standard `Mathlib` Euclidean inner
product space, Fréchet gradient, strong-convexity, spectral, topological, Lebesgue-measure, and
cardinal carriers (`EuclideanSpace ℝ (Fin n)`, `gradient`, `StrongConvexOn`,
`InnerProductGeometry.angle`, `MeasureTheory.volume`, `Cardinal.continuum`), and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
or unproved hypotheses. Four minor discrepancies in compiled remarks/intermediate proof steps are
documented with counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Contents | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 2–3, 4–5, 7 | Core definitions: $\mathcal{S}(x^*, \sigma)$, $\mathcal{Q}^{(n)}(x^*, \sigma)$, $\mathcal{M}$, $\mathcal{M}^\uparrow$, $\mathcal{M}_\downarrow$, $\tilde{\phi}_i$, $\alpha_i$, $\psi$, $\varphi$, $\mathcal{X}$, $\mathcal{T}$, $\widetilde{\mathcal{T}}$, $\lambda_i$, $\nu_i$, $\mathcal{H}_i^\pm$, $\mathcal{C}_i$, $\Phi_i$, $\mathcal{F}_{\mathcal{S}}(x)$, $\mathbf{p}$, RSI, RSC | `Papers/arxiv_2305_13134/Defs.lean` | `strongConvexClass`, `quadClass`, `solutionRegion`, `outerApprox`, `innerApprox`, `algBoundarySet`, `funcPairs`, `oneShotPoint`, `satisfiesRSI`, `isRestrictedStronglyConvex` |
| Section 2 & Section 3.3 | Lemma 2.1 (partition interior formula), Lemma 2.2 (orthogonal affine invariance of strong convexity), canonical coordinate reduction $x_1^* = (-r, \mathbf{0})$, $x_2^* = (r, \mathbf{0})$, trigonometric & continuity properties of $\alpha_i$, $\psi$, $\tilde{\phi}_i$, $\varphi$ | `Papers/arxiv_2305_13134/Basic.lean` | `interior_eq_biUnion_inter_diff_frontier`, `strongConvex_comp_orthogonal_affine_iff`, `solutionRegion_self`, `exists_affine_isometry_to_canonical`, `psiAngle_eq_angle_unitDir_neg`, `continuousOn_varphiGap` |
| Section 4 & Appendix A.1–A.5 | Proposition 4.1 ($\mathcal{M} \subseteq \mathcal{M}^\uparrow$), Proposition 4.2 ($\mathcal{T} = \{\varphi = 0\}$), Lemmas 4.3–4.7 (1D endpoints, vertical monotonicity, boundary spheres $\partial \mathcal{B}_i$, seam spheres, $\lambda_i$ comparisons) | `Papers/arxiv_2305_13134/OuterLemmas.lean` | `solutionRegion_subset_outerApprox`, `algBoundarySet_eq_varphiGap_zero`, `canonicalX1_mem_frontier_outerApprox`, `varphiGap_pos_of_norm_tailVec_lt`, `varphiGap_pos_iff_of_mem_sphere1`, `algBoundarySet_inter_sphere1_eq_seamSet1`, `lambda1_lt_iff` |
| Section 4 & Appendix A.6–A.7 | Lemma 4.8 ($\mathcal{T} \subseteq \partial \mathcal{M}^\uparrow \cap \partial \mathcal{M}_\downarrow$ via normal-ray perturbation) and Lemma 4.9 (sphere-cap inclusions into $\mathrm{dom}(\varphi)$) | `Papers/arxiv_2305_13134/OuterBoundaryLemmas.lean` | `tailVec_ne_zero_of_mem_algBoundarySet`, `algBoundarySet_subset_frontier_outerApprox`, `algBoundarySet_subset_frontier_innerApprox`, `Icc_lambda1_subset_Ioo`, `sphere1_inter_halfSpacePlus_subset_validDomain` |
| Section 5.1–5.2 & Appendix B.1 | Lemma B.1 ($\mathbb{R}^2$ quadratic synthesis), Proposition 5.1 & Corollary 5.2 ($\mathbb{R}^n$ quadratic synthesis for $n \ge 2$), Proposition 5.3 ($\mathcal{M}_\downarrow \subseteq \mathcal{M}$) | `Papers/arxiv_2305_13134/QuadraticInner.lean` | `exists_quadClass_grad_iff_two`, `exists_quadClass_grad_iff`, `exists_iUnion_quadClass_grad_iff`, `sSup_admissibleAngleSet_eq_phiTilde`, `innerApprox_subset_solutionRegion` |
| Section 4, 5.2, 6 & Appendix B.2 | Theorem 4.10 ($\partial \mathcal{M}^\uparrow$ and $(\mathcal{M}^\uparrow)^\circ$), Theorem 5.4 ($\partial \mathcal{M}_\downarrow$ and $(\mathcal{M}_\downarrow)^\circ$), Proposition 6.1 ($\mathcal{M}_\downarrow \subseteq \mathcal{M} \subseteq \mathcal{M}^\uparrow$), Theorem 6.2 ($\partial \mathcal{M} = \partial \mathcal{M}^\uparrow = \partial \mathcal{M}_\downarrow$), eq. (36) five-regime characterization of $\mathcal{M}$, and Figure 1/3/5 $\mathbb{R}^2$ witnesses | `Papers/arxiv_2305_13134/BoundaryTheorems.lean` | `outerApprox_boundary_part1`–`outerApprox_eq_empty_part5`, `innerApprox_boundary_part1`–`innerApprox_eq_empty_part5`, `innerApprox_subset_solutionRegion_subset_outerApprox`, `frontier_solutionRegion_eq`, `solutionRegion_boundary_part1`–`solutionRegion_eq_empty_part5`, `nonvacuity_figure_regimes` |
| Section 1.3, 7.2, 7.7 & Appendix C | Lemma C.1 ($\mu(\mathcal{T}) = 0$), Section 7.2 Lipschitz-gradient diameter and quadratic condition-number angle bounds (including $+ b$ centered at the true minimizer), Section 7.7 RSI/RSC hierarchy and outer-approximation extension, Section 1.3 benchmark example | `Papers/arxiv_2305_13134/MeasureDiscussion.lean` | `volume_algBoundarySet_eq_zero`, `norm_gradient_le_diam_mul_max_lipschitz`, `cos_iSup_angle_quad_ge_inv_cond_sq`, `cos_iSup_angle_quad_affine_shift_ge_inv_cond_sq`, `strongConvexClass_subset_rsc`, `mem_outerApprox_of_satisfiesRSI_singleton`, `introExample_minimizer_not_mem_convexHull` |
| Section 3.1, 7.1, 7.4, 7.6 & Appendix C | Theorem 7.1 ($|\mathcal{F}_{\mathcal{S}}(x)| = \mathfrak{c}$ a.e. on $\mathcal{M}$), Section 7.1 monotonicity & strict expansion in $L$, Section 7.6 one-shot point $\mathbf{p}$, Section 3.1 unbounded-$L$ union characterization | `Papers/arxiv_2305_13134/Correspondence.lean` | `card_funcPairs_eq_continuum_ae`, `card_quadPairs_eq_continuum_ae`, `solutionRegion_mono_L`, `solutionRegion_ssubset_of_L_lt`, `oneShotPoint_mem_solutionRegion`, `iUnion_solutionRegion_eq_compl_exteriorLineSet` |
