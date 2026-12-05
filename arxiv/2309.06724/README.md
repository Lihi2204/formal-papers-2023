# Deep Nonparametric Convexified Filtering for Computational Photography, Image Synthesis and Adversarial Defense

## Formalization Notes

The following three statement discrepancies were identified while formalizing Section 5 of the
compiled source `iccv.tex` (`arXiv:2309.06724v1`). Each entry
records the exact compiled source location, the mathematical issue, a compiling Lean
counterexample on `EuclideanSpace ℝ`, and the repaired formalization in
[NullspaceOptimization.lean](Papers/arxiv_2309_06724/NullspaceOptimization.lean).

### 1. Definition 1 & Eq. (12): Nullspace Annihilation Subspace (`iccv.tex`, lines 611–616)

- **Compiled source (`arXiv:2309.06724v1`, `iccv.tex`, lines 611–616)**:
  Definition 1 introduces a subspace $\Phi$ (written $\Phi \in \mathbb{R}^{K'}$ rather than a
  subspace $\Phi \le \mathbb{R}^K$) on which $f(y) = f'(\mathrm{Proj}_{\Phi}(y))$, and requires
  the Hessian $H(z)$ to satisfy
  \[
    v^{\top} H(z) v \ge m \|v\|^2, \qquad v^{\top} H(z) = 0, \qquad \forall v \in \Phi.
  \]
- **Note**: While the preceding sentence (`iccv.tex`, line 610) explains that $f$ is
  strongly convex on $\Phi$ and degenerate on the orthogonal complement $\Phi^{\perp}$, Eq. (12)
  quantifies $v^{\top} H(z) = 0$ over $v \in \Phi$ instead of $u \in \Phi^{\perp}$. For any
  $m > 0$ and any nontrivial subspace $\Phi \neq \{0\}$, choosing a nonzero $v \in \Phi$ yields
  $0 = (v^{\top} H(z)) v = v^{\top} H(z) v \ge m \|v\|^2 > 0$, making the two conditions jointly
  unsatisfiable.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2309_06724.literal_paper_cnsc_unsatisfiable` proves that on
    `EuclideanSpace ℝ (Fin 2)` with $\Phi = \mathrm{span}\{e_0\}$ and any $m > 0$, no symmetric
    matrix $H$ satisfies both $\forall v \in \Phi,\, m \|v\|^2 \le v^{\top} H v$ and
    $\forall v \in \Phi,\, H^{\top} v = 0$.
  - `Papers.arxiv_2309_06724.not_isLiteralPaperCnsc_of_ne_bot` proves `¬ IsLiteralPaperCnsc f Φ m`
    for every $K \in \mathbb{N}$, $f : \mathbb{R}^K \to \mathbb{R}$, $\Phi \neq \perp$, and $m > 0$.
- **Amended formalization**: `Papers.arxiv_2309_06724.IsPaperCnsc` and
  `Papers.arxiv_2309_06724.IsPaperCnscFin` (equivalent to `Optimization.IsCnsc` via
  `isPaperCnsc_iff_isCnsc` and `isPaperCnscFin_iff_isCnsc`) treat $\Phi \le E$ as a linear
  subspace and require $H(y) u = 0$ for $u \in \Phi^{\perp}$, yielding the global
  Polyak–Łojasiewicz inequality and $(1 - m / L)^k$ linear convergence rate of gradient descent in
  `paper_cnsc_pl_and_gd_rate` and `paper_cnsc_pl_and_gd_rate_fin`.

### 2. Eq. (13): Ambient Weight Decay in Last-Layer Gradient Containment (`iccv.tex`, lines 620–623)

- **Compiled source (`arXiv:2309.06724v1`, `iccv.tex`, lines 620–623)**:
  For the single-layer objective
  \[
    \mathcal{L}(y) = \|\sigma(\theta_l^{\top} y + \theta_l^{\top} f_h(z) + b) - I_s\|_2^2 + \lambda \|y\|^2,
  \]
  the text states that the gradient vector $\partial \mathcal{L}(y)$ lies in the subspace spanned
  by $\theta_l$.
- **Note**: Differentiating with respect to $y$ gives
  $\nabla \mathcal{L}(y) = 2(\sigma(\cdots) - I_s)\sigma'(\cdots)\theta_l + 2\lambda y$. Because of
  the ambient regularization term $\lambda \|y\|^2$, whenever $\lambda \neq 0$ and
  $y \notin \mathrm{span}\{\theta_l\}$, the component $2\lambda y$ has a nonzero projection onto
  $\mathrm{span}\{\theta_l\}^{\perp}$, so $\nabla \mathcal{L}(y) \notin \mathrm{span}\{\theta_l\}$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2309_06724.lastLayerLoss_gradient_not_in_span_of_lambda_ne_zero` constructs
    $\theta_l = e_0$ and $y = e_1 \notin \mathrm{span}\{e_0\}$ in `EuclideanSpace ℝ (Fin 2)` with
    $\sigma = \mathrm{id}$ and $c = I_s = 0$, proving that
    `gradient (lastLayerLoss id θl 0 0 lam) y = (2 * lam) • y ∉ Submodule.span ℝ {θl}` for every
    $\lambda \neq 0$.
- **Amended formalization**:
  - `Papers.arxiv_2309_06724.lastLayerLoss_subspaceFactored_and_gradient_mem` proves that when
    $\lambda = 0$, $\mathcal{L}(y)$ is subspace-factored along $\Phi = \mathrm{span}\{\theta_l\}$
    with $\nabla \mathcal{L}(y) \in \Phi$ and $H(y)|_{\Phi^{\perp}} = 0$ everywhere.
  - `Papers.arxiv_2309_06724.lastLayerProjectedLoss_subspaceFactored_and_gradient_mem` proves the
    same subspace factorization, gradient containment, and nullspace Hessian annihilation for
    arbitrary $\lambda \in \mathbb{R}$ when $\lambda \|y\|^2$ is replaced by the projected penalty
    $\lambda \|\mathrm{Proj}_{\Phi}(y)\|^2$.

### 3. Eq. (14): Descent vs. Ascent Direction in Quasi-Newton Subproblem (`iccv.tex`, lines 628–631)

- **Compiled source (`arXiv:2309.06724v1`, `iccv.tex`, lines 628–631)**:
  Given the current iterate $y_t$, gradient $p_t = \partial \mathcal{L} / \partial y^t$, and
  Hessian approximation $B_t \in \mathbb{R}^{D \times D}$, the text defines
  \[
    d_t = \arg\min_d p_t^{\top} d + \frac{1}{2} d^{\top} B_t d
  \]
  and refers to $d_t$ as the "ascent direction" of the iteration before applying the Armijo
  sufficient-decrease condition $\mathcal{L}(y^t + \alpha_t d_t) \le \mathcal{L}(y^t) + \alpha_t \xi p_t^{\top} d_t$
  ($\xi \in (0, 1)$) in Eq. (15).
- **Note**: When $B_t$ is symmetric positive definite and $p_t \neq 0$, the unique global
  minimizer of $d \mapsto p_t^{\top} d + \frac{1}{2} d^{\top} B_t d$ is $d_t = -B_t^{-1} p_t$, which
  satisfies $p_t^{\top} d_t = -d_t^{\top} B_t d_t < 0$ and is therefore a strict *descent*
  direction. Conversely, any genuine ascent direction ($p_t^{\top} d > 0$) increases the objective
  for small positive stepsizes and violates the Armijo condition in Eq. (15) for all sufficiently
  small $\alpha_t > 0$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2309_06724.quasiNewtonDir_is_descent_not_ascent` exhibits $B = I_2$ and
    $p = e_0 \neq 0$ in `EuclideanSpace ℝ (Fin 2)`, proving that $d^{\star} = -e_0$ is the unique
    minimizer of `Optimization.quasiNewtonQuad f y p B` with $\langle p, d^{\star} \rangle = -1 < 0$,
    while for any differentiable $f$ with $\nabla f(y) = p$, any direction $d$ with
    $\langle p, d \rangle > 0$, and any $\xi \in (0, 1)$, there exists $\alpha_0 > 0$ such that
    `¬ Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • d)) ξ α` for all
    $0 < \alpha < \alpha_0$.
- **Amended formalization**: `Papers.arxiv_2309_06724.paper_quasiNewton_subproblem_descent` and
  `Papers.arxiv_2309_06724.paper_armijo_geometric_termination` formalize $d^{\star}$ as a strict
  descent direction ($\langle p, d^{\star} \rangle \le -c_{\min} \|d^{\star}\|^2 < 0$) and prove
  finite termination of geometric Armijo backtracking along strict descent directions.

## Source & Attribution

- **Title**: *Deep Nonparametric Convexified Filtering for Computational Photography, Image Synthesis and Adversarial Defense*
- **Author(s)**: Jianqiao Wangni
- **Copyright**: Copyright © 2023 Jianqiao Wangni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06724 (`arXiv:2309.06724v1`); arXiv cs.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical models, definitions, convexification theorems,
optimization guarantees, and analytical claims in the compiled LaTeX source
`iccv.tex` (`arXiv:2309.06724v1`, following the active `\input` graph
up to `\end{document}` and excluding commented-out blocks, uncompiled draft fragments, and
empirical ImageNet/imaging benchmark tables and plots in Tables 1–2 and Figures 1–7).

Every theorem, lemma, and concrete finite-dimensional separation witness is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional
axioms. Three literal statement discrepancies in Section 5 of `iccv.tex` (Definition 1 / Eq. (12),
Eq. (13), and Eq. (14)) are formalized with both compiling counterexamples to the literal text and
amended theorems; see `## Formalization Notes` for details.

## Module & Section Correspondence

| Source Section (`iccv.tex`) | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (Eqs. 1–3) | DIP manifold indicator equivalence and biconvexity / joint nonconvexity of blind deconvolution | [FilteringModels.lean](Papers/arxiv_2309_06724/FilteringModels.lean) |
| Section 2 (Eqs. 4–7, `OPT`) | DNCF loss strong convexity, identity non-collapse, connected `OPT` selector, full/partial negative-weight penalties, and partial layer convexification (`SeqNet`, `MLPSpec`, `Ficnn`) | [FilteringModels.lean](Papers/arxiv_2309_06724/FilteringModels.lean), [NonnegPenalty.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/InputConvexNetwork/NonnegPenalty.lean), [LayerConvexification.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/InputConvexNetwork/LayerConvexification.lean) |
| Section 3 | Denoising, binary-mask inpainting (convexity & strong convexity), super-resolution, and flash/no-flash reconstruction losses | [FilteringModels.lean](Papers/arxiv_2309_06724/FilteringModels.lean) |
| Section 4 (Eqs. 8–11) | FGSM, $\ell_\infty$ clipping (`Set.projIcc`/`Set.projIccPi`), BIM, box-constrained L-BFGS attack, Carlini–Wagner margin loss, and DNCF defense | [AdversarialFiltering.lean](Papers/arxiv_2309_06724/AdversarialFiltering.lean) |
| Section 5 (Def. 1, Lemma 2, Eqs. 12–16) | Subspace-factored calculus, CNSC, `IsPolyakLojasiewicz`, GD linear rate, Armijo backtracking (`SatisfiesArmijo`), quasi-Newton subproblem, closed-loop BFGS subspace invariance, and $\mathbb{R}^4$ witnesses | [NullspaceOptimization.lean](Papers/arxiv_2309_06724/NullspaceOptimization.lean), [NullspaceWitnesses.lean](Papers/arxiv_2309_06724/NullspaceWitnesses.lean), [SubspaceFactored.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/SubspaceFactored.lean), [NullspaceStrongConvexity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/NullspaceStrongConvexity.lean), [SubspaceQuasiNewton.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/SubspaceQuasiNewton.lean) |
| Section 6 (Eq. 17) | Adaptive quartering regularization schedule, synthetic CVXR-Net / FICNN convexity, and end-to-end filtering pipeline witness | [AdversarialFiltering.lean](Papers/arxiv_2309_06724/AdversarialFiltering.lean) |
| Root umbrella | Re-exports all paper modules | [arxiv-2309.06724.lean](Papers/arxiv_2309_06724/) |
