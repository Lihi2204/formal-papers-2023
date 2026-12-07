# Formalization of `arXiv:2307.00296v2`: Accelerated Primal-Dual Methods with Enlarged Step Sizes for Nonsmooth Optimal Control Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, closed-form proximal updates, and elliptic PDE optimal control instantiations of `arXiv:2307.00296v2` (*"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth optimal control problems"*), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The mathematical arguments and main convergence theorems of Yongcun Song, Xiaoming Yuan, and Hangrui Yue, *"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth optimal control problems"* (`arXiv:2307.00296v2`, `PDOL_final_1.tex`), are sound. During formalization in Lean 4, four minor typographical or domain-specification points in `arXiv:2307.00296v2` required localized adjustment; none affects the paper's main theorems.

---

### 1. Section 2.3, Eq. `\label{VIorg1}` (`PDOL_final_1.tex`, line 377) — Iterate Index $y^k$ vs. $y^{k+1}$ in the First Subproblem Variational Inequality

- **Source (`arXiv:2307.00296v2`, `PDOL_final_1.tex`, line 377)**: For the linearized ADMM update, the first subproblem variational inequality is printed as
  $$\langle y - y^{k+1},\; y^k - y_d - s(S u^k - y^{k+1}) - \lambda^k \rangle \ge 0.$$
- **Clarification**: Since $y^{k+1}$ minimizes $\frac{1}{2}\|y - y_d\|^2 - \langle \lambda^k, S u^k - y \rangle + \frac{s}{2}\|S u^k - y\|^2$, the exact optimality residual vanishes with $y^{k+1}$ in the leading term:
  $$y^{k+1} - y_d - s(S u^k - y^{k+1}) - \lambda^k = 0,$$
  which matches the reformulated inequality $\langle y - y^{k+1}, y^{k+1} - y_d - p^k \rangle \ge 0$ written by the authors fourteen lines later in Eq. `\label{VIkplus1}` (line 391). With $y^k$ in place of $y^{k+1}$, the printed inner product at $k = 0$ can be strictly negative whenever $y^0 \ne y^1$.
- **Lean Declarations**:
  - Repaired residual and variational inequality: `Papers.arxiv_2307_00296.ladmmIter_yNext_sub_eq_zero`, `Papers.arxiv_2307_00296.ladmmIter_vi_org1_repaired`, and `Papers.arxiv_2307_00296.ladmmIter_vi_1`.
  - Counterexamples to the literal $y^k$ expression: `Papers.arxiv_2307_00296.exists_not_ladmmIter_vi_org1_literal` and the infinite-dimensional Dirichlet Poisson sparse optimal control instance `Papers.arxiv_2307_00296.unitDisk2D_not_ladmmIter_vi_org1_literal` on $L^2(B(0, 1))$.

---

### 2. Section 2.3, Proof of Theorem 2.7 (`PDOL_final_1.tex`, line 630) — Iterate Index $y^k$ vs. $y^{k+1}$ in the Multiplier Error Norm Identity

- **Source (`arXiv:2307.00296v2`, `PDOL_final_1.tex`, line 630)**: In the final step of the proof of Theorem 2.7, after noting $\lambda^\star = y^\star - y_d$ and $\lambda^k = -s S u^k + y^{k+1} - y_d + s y^{k+1}$ (line 626), line 630 writes
  $$\|\lambda^k - \lambda^\star\| = \|-s(S u^k - y^k) + (y^{k+1} - y^\star)\| \le s\|S u^k - y^k\| + \|y^{k+1} - y^\star\|.$$
- **Clarification**: Subtracting $\lambda^\star = y^\star - y_d$ from line 626 yields $-s(S u^k - y^{k+1}) + (y^{k+1} - y^\star)$ (with $y^{k+1}$ rather than $y^k$ inside $-s(S u^k - y^{k+1})$). Since $\|S u^k - y^{k+1}\| \to 0$ and $\|y^{k+1} - y^\star\| \to 0$, the strong convergence $\lambda^k \to \lambda^\star$ in Theorem 2.7 holds without change.
- **Lean Declarations**:
  - Exact multiplier error identity and Theorem 2.7 strong convergence: `Papers.arxiv_2307_00296.ladmmIter_lam_sub_lamStar_eq` and `Papers.arxiv_2307_00296.ladmmIter_tendsto_strong`.
  - Counterexamples to the literal $y^k$ equality at $k = 0$: `Papers.arxiv_2307_00296.exists_not_ladmmIter_lam_sub_lamStar_norm_eq_literal` and the infinite-dimensional Dirichlet Poisson instance `Papers.arxiv_2307_00296.unitDisk2D_not_ladmmIter_lam_sub_lamStar_norm_eq_literal` on $L^2(B(0, 1))$ under strictly enlarged step sizes.

---

### 3. Section 3, Manufactured Exact Solution (`PDOL_final_1.tex`, line 662) — Clamping Bound Order in $\min(-0.5, \max(0.5, -q/\alpha))$

- **Source (`arXiv:2307.00296v2`, `PDOL_final_1.tex`, line 662)**: For the box-constrained benchmark problem `\label{ex1_Problem}` with $a = -0.5$ and $b = 0.5$, line 662 prints $u = \min(-0.5, \max(0.5, -q/\alpha))$.
- **Clarification**: Because $\max(0.5, x) \ge 0.5 > -0.5$ for every $x \in \mathbb{R}$, $\min(-0.5, \max(0.5, -q/\alpha))$ evaluates identically to the constant $-0.5$. The intended projection onto $[a, b] = [-0.5, 0.5]$ is $\max(-0.5, \min(0.5, -q/\alpha))$, consistent with $P_{U_{\mathrm{ad}}}(v) = \max\{a, \min\{v, b\}\}$ in Section 1.2 (line 210), Section 4.1 (line 883), and Section 5 (line 1208).
- **Lean Declarations**:
  - Constant collapse of the literal expression (and inequality against `scalarBoxClamp (-1 / 2) (1 / 2) 0` at $v = 0$) and repaired manufactured optimality: `Papers.arxiv_2307_00296.min_neg_half_max_half_eq` and `Papers.arxiv_2307_00296.isMinOn_optimalControlConstrainedObj_affine_of_boxClamp_adjoint`.

---

### 4. Sections 4.1 & 5, Admissible Box Set (`PDOL_final_1.tex`, lines 867–869, 883, and 1202–1203) — $L^\infty(\Omega)$ Membership under $L^2(\Omega)$ Box Bounds

- **Source (`arXiv:2307.00296v2`, `PDOL_final_1.tex`, lines 867–869, 883, and 1202–1203)**: Section 4.1 writes $U_{\mathrm{ad}} := \{u \in L^\infty(\Omega) \mid a \le u(x) \le b \text{ a.e. in } \Omega\} \subset L^2(\Omega)$ while assuming only $a, b \in L^2(\Omega)$ with $a < 0 < b$ almost everywhere (and analogously $a, b \in L^2(\Omega)$ in Section 5, lines 1202–1203), and defines $P_{U_{\mathrm{ad}}}(v)(x) := \max\{a(x), \min\{v(x), b(x)\}\}$ for $v \in L^2(\Omega)$ (line 883).
- **Clarification**: When $a, b \in L^2(\Omega)$ satisfy $a < 0 < b$ a.e. but $b \notin L^\infty(\Omega)$, the pointwise clamping $\max\{a, \min\{v, b\}\}$ of $v \in L^2(\Omega)$ need not belong to $L^\infty(\Omega)$ (and $\{u \in L^\infty(\Omega) \mid a \le u \le b \text{ a.e.}\}$ need not be closed in $L^2(\Omega)$). Defining `lpBoxAdmissibleSet` directly in $L^2(\Omega)$ as $\{u \in L^2(\Omega) \mid a \le u \le b \text{ a.e.}\}$ ensures norm closedness, convexity, and well-defined $L^2(\Omega)$ projection `lpBoxClamp` for all $a, b \in L^2(\Omega)$ with $a \le b$ a.e., while coinciding identically with the $L^\infty(\Omega)$-restricted set whenever $a, b \in L^2(\Omega) \cap L^\infty(\Omega)$ (including all constant box bounds).
- **Lean Declarations**:
  - Equivalence when $a, b \in L^2 \cap L^\infty$: `Papers.arxiv_2307_00296.memLp_top_of_mem_lpBoxAdmissibleSet`, `Papers.arxiv_2307_00296.lpBoxAdmissibleSet_eq_inter_memLp_top`, and `Papers.arxiv_2307_00296.memLp_top_of_mem_lpConstBoxSet`.
  - Counterexample on $\Omega = B(0, 1) \subset \mathbb{R}^2$ with $a, b \in L^2(B(0, 1))$ and $a < 0 < b$ a.e. whose clamped output does not lie in $L^\infty(B(0, 1))$: `Papers.arxiv_2307_00296.exists_unitDisk2D_lpBoxClamp_not_memLp_top`.

## Source & Attribution

- **Title**: *Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth optimal control problems*
- **Author(s)**: Yongcun Song, Xiaoming Yuan, Hangrui Yue
- **Copyright**: Copyright © 2023 Yongcun Song, Xiaoming Yuan, Hangrui Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00296 (`arXiv:2307.00296v2`, `arXiv:2307.00296v2`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, lemmas, propositions, and theorems of `PDOL_final_1.tex` (`arXiv:2307.00296v2`) are formalized inside `namespace Papers.arxiv_2307_00296` under standard Lean axioms. At the PDE level, concrete weak $H^1_0(\Omega)$ Sobolev solution operators are constructed for the Dirichlet Poisson equation (`dirichletLaplacianSolOp`) and the Dirichlet reaction-diffusion equation (`dirichletReactionDiffusionSolOp`, which also governs each backward-Euler elliptic step `\label{ell_step}`–`\label{ell2_step}`), while the time-dependent linear parabolic state and adjoint PDEs in Sections 1.2, 3, and 5.2 Example 4 are represented at the paper's reduced bounded linear control-to-state operator level $S : L^2(\nu) \to_L Y$ (`PDOL_final_1.tex`, lines 182 and 273).

1. **Abstract Nonsmooth Optimal Control & Saddle-Point Duality (Sections 1.1–1.2 & 2.1)**:
   - Constrained objective $\frac{1}{2}\|y - y_d\|_Y^2 + \frac{\alpha}{2}\|u\|_U^2 + \theta(u)$ subject to $y = S u$ (`optimalControlConstrainedObj`), reduced objective $f(S u) + g(u)$ (`optimalControlReducedObj`), inhomogeneous affine state shift $y = S u + y_0$ (`optimalControlConstrainedObj_affine_eq`), and unique global minimizer existence (`existsUnique_isMinOn_optimalControlReducedObj`, `existsUnique_isMinOn_optimalControlConstrainedObj`) for any bounded linear control-to-state operator $S : U \to_L Y$ between real Hilbert spaces, $\alpha > 0$, and proper convex lower-semicontinuous $\theta : U \to \overline{\mathbb{R}}$.
   - Exact Fenchel conjugate $f^*(p) = \langle p, y_d \rangle_Y + \frac{1}{2}\|p\|_Y^2$ and biconjugate $f^{**} = f$ (`fenchelConjugate_trackingCostEReal`, `biconjugate_trackingCostEReal`), primal-dual Fenchel–Rockafellar saddle problem (`pdSaddleFunctional`, `IsPdSaddlePoint`, `existsUnique_isPdSaddlePoint`), and Section 2.1 four-way equivalence (`isControlSaddlePoint_tfae`) between ADMM Lagrangian saddle points (`IsControlSaddlePoint`), first-order subdifferential KKT triples (`IsControlKKTPoint`), real variational inequalities (`IsControlVIPoint`), and extended-real variational inequalities (`IsControlVIERealPoint`).

2. **Moreau Identity, Primal-Dual / Linearized ADMM Equivalence & Subproblem VIs (Sections 1.2 & 2.1–2.3)**:
   - Hilbert-space Moreau decomposition Lemma 2.1 (`moreau_identity_one`, `moreau_identity_scaled`, `moreau_identity_of_isMinOn`) derived on canonical `VariationalAnalysis.proximalOp` and `TauCeti.fenchelConjugate`.
   - Chambolle–Pock primal-dual iteration (`pdPrimalStep`, `pdExtrapolate`, `pdDualStep`, `pdIter`) with exact closed-form dual update $p^{k+1} = \frac{1}{1 + 1/s}(S \bar{u}^{k+1} + \frac{1}{s} p^k - y_d)$, linearized ADMM (`ladmmYStep`, `ladmmUStep`, `ladmmLamStep`, `ladmmIter`) with exact closed-form $y$-update $y^{k+1} = \frac{1}{1 + s}(y_d + s S u^k + \lambda^k)$, Section 2.2 iterate bijection (`pdIter_to_ladmmIter`, `ladmmIter_to_pdIter`), and Section 2.3 subproblem variational inequalities (`ladmmIter_vi_org1_repaired`, `ladmmIter_vi_org2`, `ladmmIter_vi_org3`, `ladmmIter_vi_1`–`ladmmIter_vi_3`).

3. **Enlarged Step Sizes, Lyapunov Monotonicity & Global Strong Convergence (Sections 1.3 & 2.3)**:
   - Enlarged step-size condition $r s \|S\|^2 < \frac{4 + 2\alpha r}{3}$ (`enlargedStepFactor`, `stepSize_mul_lt_iff_lt_div`, `stepSize_mul_lt_of_lt_div`), strict improvement $\frac{4}{3} < \frac{4 + 2\alpha r}{3}$ over the generic convex threshold (`four_div_three_lt_enlargedStepFactor`), and existence of strictly enlarged step sizes (`exists_strictly_enlarged_stepSizes`).
   - Auxiliary parameter $\sigma = \frac{2 + 4\alpha r}{2 + \alpha r} s$ (`ladmmSigma`), metric operator $D = \frac{1}{r} I - \frac{3s}{4 + 2\alpha r} S^* S$ (`ladmmMetricOp`), inner-product lower bounds Lemma 2.2 (`ladmmIter_inner_diff_ge`), Lemma 2.3 (`ladmmIter_two_inner_diff_ge`), Lemma 2.4 (`ladmmIter_neg_inner_diff_ge_metric`), and Lemma 2.5 (`ladmmIter_neg_inner_diff_ge_quad`), strict Lyapunov contraction Lemma 2.6 (`ladmmEnergy_succ_le`, `exists_delta_ladmmEnergy_succ_le`), asymptotic regularity, iterate boundedness, and Theorem 2.7 global strong convergence in $U \times Y$ for both `ladmmIter` (`ladmmIter_tendsto_strong`, `ladmmIter_tendsto_strong_div`) and `pdIter` (`pdIter_tendsto_strong`, `pdIter_tendsto_strong_div`).

4. **Closed-Form Box & Sparse $L^1$ Proximal Updates, Elliptic PDE Control & Unit-Disk Witnesses (Sections 1.2, 3, 4.1 & 5)**:
   - Pointwise and $L^2(\nu)$ box clamping $P_{U_{\mathrm{ad}}}$ (`scalarBoxClamp`, `lpBoxClamp`) and soft-thresholding shrinkage $\mathbb{S}_\zeta$ (`lpShrinkage`), exact proximal operator identities for $I_{U_{\mathrm{ad}}}$ and $\mu \|u\|_{L^1(\nu)} + I_{U_{\mathrm{ad}}}$ (`proximalOp_indicator_lpBoxAdmissibleSet`, `proximalOp_sparseBoxPotential`), closed-form primal steps (`pdPrimalStep_boxIndicator`, `pdPrimalStep_sparseBoxPotential`), and manufactured exact-solution optimality criteria (`isControlSaddlePoint_of_boxClamp_adjoint`, `isControlSaddlePoint_of_shrinkage_boxClamp_adjoint`, `isMinOn_optimalControlConstrainedObj_affine_of_boxClamp_adjoint`).
   - Weak $H^1_0(\Omega)$ Dirichlet Poisson solution operator $S = (-\Delta)^{-1}$ (`dirichletLaplacianSolOp`) on bounded open domains $\Omega \subset \mathbb{R}^{n+1}$ (unique weak solvability, self-adjointness $S^* = S$, compactness, positivity, $\|S\| > 0$ on nonempty domains, unique optimal control–state pair `sparseElliptic_existsUnique_optimal_pair`, closed-form iteration `sparseElliptic_pdIter_succ_eq`, and strong $L^2(\Omega)$ convergence `sparseElliptic_pdIter_tendsto_strong_div` / `sparseElliptic_ladmmIter_tendsto_strong_div`), weak Dirichlet reaction-diffusion operator $\bar{S} = (-\kappa\Delta + I)^{-1}$ (`dirichletReactionDiffusionSolOp`, with `reactionDiffusion_boxControl_affine_optimal_and_tendsto` formulated for $f \in L^2(\Omega)$ matching $\bar{S}(u + f)$ on lines 1209 and 1219, while general $H^{-1}(\Omega)$ state offsets reduce via `optimalControlConstrainedObj_affine_eq`), and concrete 2D unit-disk non-vacuity and counterexample witnesses on $\Omega = B(0, 1) \subset \mathbb{R}^2$ (`UnitDiskWitnesses`).

5. **Numerical Benchmarks & DeepONet Surrogate Experiments (Sections 3, 4.2 & 5)**:
   - Finite-difference / finite-element MATLAB timing tables in Sections 3 and 4.2 and empirical PyTorch DeepONet training/inference experiments in Section 5 report numerical benchmarks without mathematical convergence or error theorems; as noted by the authors in Section 6 (`PDOL_final_1.tex`, line 1376), theoretical convergence and error analysis for operator-learning surrogates are left as open questions for future study. For the benchmark problems in Sections 3 and 5, manufactured exact optimality is proved at the bounded linear operator-adjoint level (`isMinOn_optimalControlConstrainedObj_affine_of_boxClamp_adjoint`) and instantiated on the weak $H^1_0(\Omega)$ reaction-diffusion PDE of Example 3 (`reactionDiffusion_boxControl_affine_optimal_and_tendsto`).

## Module Architecture

| Module | Lines | Source Section(s) | Key Declarations |
|:--- | ---: |:--- |:--- |
| `Papers/arxiv_2307_00296/ProblemSetup.lean` | 705 | §§1.1–1.2 | `optimalControlConstrainedObj`, `optimalControlReducedObj`, `existsUnique_isMinOn_optimalControlReducedObj`, `fenchelConjugate_trackingCostEReal`, `IsPdSaddlePoint`, `existsUnique_isPdSaddlePoint` |
| `Papers/arxiv_2307_00296/SaddleOptimality.lean` | 424 | §2.1 | `admmControlLagrangian`, `IsControlSaddlePoint`, `IsControlKKTPoint`, `IsControlVIPoint`, `isControlSaddlePoint_tfae`, `existsUnique_isControlSaddlePoint` |
| `Papers/arxiv_2307_00296/MoreauAndSchemes.lean` | 544 | §§1.2, 2.1–2.2 | `moreau_identity_one`, `moreau_identity_scaled`, `pdPrimalStep`, `pdDualStep`, `pdIter`, `ladmmYStep`, `ladmmUStep`, `ladmmLamStep`, `ladmmIter` |
| `Papers/arxiv_2307_00296/PrimalDualEquivalence.lean` | 466 | §§2.2–2.3 | `moreau_section22_identity`, `pdIter_to_ladmmIter`, `ladmmIter_to_pdIter`, `ladmmIter_vi_org1_repaired`, `ladmmIter_vi_org2`, `ladmmIter_vi_org3`, `ladmmIter_vi_1`–`ladmmIter_vi_3` |
| `Papers/arxiv_2307_00296/LyapunovEstimates.lean` | 771 | §§1.3, 2.3 | `enlargedStepFactor`, `exists_strictly_enlarged_stepSizes`, `ladmmMetricOp`, `ladmmIter_inner_diff_ge`, `ladmmIter_two_inner_diff_ge`, `ladmmIter_neg_inner_diff_ge_metric`, `ladmmIter_neg_inner_diff_ge_quad`, `ladmmEnergy_succ_le`, `exists_delta_ladmmEnergy_succ_le` |
| `Papers/arxiv_2307_00296/GlobalConvergence.lean` | 577 | §2.3 | `summable_ladmmIter_diff_norm_sq`, `isBounded_range_ladmmIter_u`, `ladmmIter_lam_sub_lamStar_eq`, `ladmmIter_tendsto_strong`, `pdIter_tendsto_strong` |
| `Papers/arxiv_2307_00296/BoxShrinkageProximal.lean` | 775 | §§1.2, 3, 4.1 | `scalarBoxClamp`, `min_neg_half_max_half_eq`, `lpBoxAdmissibleSet`, `lpBoxClamp`, `lpShrinkage`, `sparseBoxPotential`, `proximalOp_sparseBoxPotential`, `pdPrimalStep_sparseBoxPotential`, `isMinOn_optimalControlConstrainedObj_affine_of_boxClamp_adjoint` |
| `Papers/arxiv_2307_00296/EllipticPDEControl.lean` | 723 | §§4.1, 5 | `lpBoxAdmissibleSet_eq_inter_memLp_top`, `dirichletLaplacianSolOp`, `adjoint_dirichletLaplacianSolOp`, `sparseElliptic_existsUnique_optimal_pair`, `sparseElliptic_pdIter_tendsto_strong_div`, `dirichletReactionDiffusionSolOp`, `reactionDiffusion_boxControl_affine_optimal_and_tendsto` |
| `Papers/arxiv_2307_00296/UnitDiskWitnesses.lean` | 432 | §§1.3, 2.3, 4.1 | `unitDisk2D`, `exists_unitDisk2D_sparseElliptic_enlarged_convergence`, `unitDisk2D_not_ladmmIter_vi_org1_literal`, `unitDisk2D_not_ladmmIter_lam_sub_lamStar_norm_eq_literal`, `exists_unitDisk2D_lpBoxClamp_not_memLp_top` |

## Upstream Foundations

- **Canonical Upstream Carriers**: Real Hilbert spaces and continuous linear adjoints (`InnerProductSpace ℝ`, `ContinuousLinearMap.adjoint`), extended-real Fenchel–Moreau convex analysis (`TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, `VariationalAnalysis.IsProperPotential`, `VariationalAnalysis.proximalOp`, `MonotoneOperator.indicatorEReal`, `Real.softThreshold`), $L^p$ Bochner spaces (`MeasureTheory.Lp`), and weak $H^1_0(\Omega)$ Dirichlet elliptic solution operators (`TauCeti.W1p0`, `TauCeti.PDE.dirichletSolutionOperator`, `TauCeti.PDE.IsWeakSolutionDirichlet`).
- **Source Notes**: Minor typographical discrepancies in intermediate equations of `arXiv:2307.00296v2` and their formal repairs are documented in `## Formalization Notes`.
