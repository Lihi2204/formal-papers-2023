# Learning the Hub Graphical Lasso Model with the Structured Sparsity via an Efficient Algorithm

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Chengjing Wang, Peipei Tang, Wenling He, and Meixia Lin, *"Learning the Hub Graphical Lasso Model with the Structured Sparsity via an Efficient Algorithm"* (`arXiv:2308.08852v2`, originally posted in 2023 and revised in April 2025 for *Journal of Scientific Computing* (2025); compiled source `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`).

## Source & Attribution

- **Title**: *Learning the Hub Graphical Lasso Model with the Structured Sparsity via an Efficient Algorithm*
- **Author(s)**: Chengjing Wang, Peipei Tang, Wenling He, Meixia Lin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2308.08852 (`arXiv:2308.08852v2`, revised April 2025); DOI: https://doi.org/10.1007/s10915-025-02922-0; *Journal of Scientific Computing* (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization produced by Google DeepMind and adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Coverage**: All compiled mathematical definitions, variational formulations, propositions, theorems, generalized Jacobian analyses, convergence theorems, preconditioner diagonal identities, KKT residuals, and Appendix A from Sections 1–4, Section 5.1, and Appendix A are formalized inside `namespace Papers.arxiv_2308_08852`, including an explicit joint non-vacuity witness on `Fin 2` (`exists_dhgl_fin2_nonvacuity_witness`).
- **Source Discrepancies & Technical Hypotheses**: Ten minor, repairable discrepancies found in the compiled LaTeX source (all repairable without invalidating any main convergence result), together with one explicit technical hypothesis specification used in the Lean theorems, are documented in [Formalization Notes](#formalization-notes).
- **Empirical / Numerical Sections**: Sections 5.2–5.3, Algorithms 4–5 (heuristic parameter-tuning and benchmark wrapper procedures), and the six numerical figures (Figures 1–6) report synthetic and real-data MATLAB experiments and heuristic tuning protocols rather than mathematical theorems; they have no proof obligations beyond the KKT stopping residuals from Section 5.1 formalized in `Preconditioner.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_2308_08852/`)

| Module | Paper Section(s) | Key Formalized Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2308_08852/Defs.lean` | Sec. 1, Sec. 2.1–2.2 | Symmetric matrix space `SymMatrix p`, Frobenius product Hilbert spaces, linear operators `symSumCLM` ($\mathcal{T}$), `offDiagColCLM` ($\mathcal{P}_j$), `offDiagStackCLM` ($\mathcal{P}$) and adjoints, regularizers $Q, \psi, \varphi, R, P, \widetilde{P}$, primal `(2)`, dual `(D)` / `(10)`, Lagrangians $\mathcal{L}, \mathcal{L}_\sigma$, KKT system `IsDhglKKT`, and dual Slater CQ `HasDualSlaterCQ`. |
| `Papers/arxiv_2308_08852/Duality.lean` | Sec. 2.1–2.2 | Effective-domain compactness of $Q^*$ and $R^*$, weak duality (`dhgl_weak_duality`), KKT optimality equivalence (`isPrimalOptimal_iff_exists_isDhglKKT`), and KKT existence under dual Slater CQ (`exists_isDhglKKT_of_hasDualSlaterCQ`) for all nonnegative penalties `0 ≤ lam₁, ..., lam₅`. |
| `Papers/arxiv_2308_08852/SpectralProx.lean` | Sec. 2.3 | Spectral operators $\phi_\gamma^\pm$ (`phiPlus`, `phiMinus`), positive definiteness, spectral decomposition, $C^2$ smoothness, Fréchet derivative and strong semismoothness (Prop. 1), negative log-determinant proximal map and Moreau envelope gradient (Prop. 2), plus Note 1 witness (`prop_phi1_inner_ne_gamma_witness`). |
| `Papers/arxiv_2308_08852/ProximalAndJacobians.lean` | Sec. 2.4–2.5, App. A | Proximal maps and Moreau envelope gradients for $Q$ and $Q^*$ (Prop. 3), symmetrized surrogate Jacobian `symSurrogateJacProxQ` and Note 2 witness (`exists_not_isSymm_surrogateJacProxQ`), Appendix A subdifferential inclusion (`subdifferential_psiPenalty_subset_proxPhi`), proximal maps for $R$ and $R^*$ (Prop. 4), repaired surrogate Jacobian `surrogateJacProxR` (Def. 1, returning `{0}` when `w₂ j ≤ 0`) with Note 9 witness (`exists_not_isStronglySemismoothWrtAt_paper_def1_w2_zero`), symmetry and PSD property, and strong semismoothness of $\operatorname{prox}_Q$ and $\operatorname{prox}_R$ for all nonnegative weights (Prop. 5). |
| `Papers/arxiv_2308_08852/DualAdmmSetup.lean` | Sec. 3.1 | Dual ADMM (Alg. 1) block minimization characterizations, repaired $Y$-update `dualAdmmYUpdate`, Notes 3–4 witnesses (`alg1_stepLength_typo_witness`, `exists_nonsym_alg1_step1`), sequence predicate `IsDualAdmmSeq`, existence (`exists_isDualAdmmSeq`), and two-block ADMM operator setup. |
| `Papers/arxiv_2308_08852/DualAdmm.lean` | Sec. 3.1 | Equivalence between two-block ADMM KKT points and DHGL KKT points (`isTwoBlockAdmmKKT_iff_isDhglKKT`) and global convergence of dual ADMM for $\tau \in (0, (1+\sqrt{5})/2)$ (**Theorem 1**: `dualAdmm_convergence`, `dualAdmm_convergence_of_hasDualSlaterCQ`, `dualAdmm_convergence_of_isPrimalOptimal`). |
| `Papers/arxiv_2308_08852/AlmSetup.lean` | Sec. 3.2.1–3.2.2 | Reduced ALM subproblem $\Phi_k$, gradient (`hasGradientAt_almReducedObj`), maximal monotone subdifferential operator $\mathcal{T}_f$ (`dhglSubdiffOp`), primal/dual subproblem objectives $f_k, g_k$, strong duality of subproblems (`iInf_almDualSubObj_eq_iSup_almPrimalSubObj`), stopping criteria `(A)`, `(B)`, `(A')`, `(B')`, and Note 6 witness (`almPrimalSubObj_eq_bot_of_not_feasible`). |
| `Papers/arxiv_2308_08852/AlmConvergence.lean` | Sec. 3.2.2 | Implications `(A') => (A)` and `(B') => (B)`, dual uniqueness (`isDualOptimal_unique`), global convergence of the inexact ALM for all nonnegative penalties (**Theorem 2(i)**: `alm_global_convergence`, `alm_global_convergence_of_stoppingA'`), asymptotic superlinear convergence under the error-bound condition (**Theorem 2(ii)**: `alm_superlinear_convergence`, `alm_superlinear_convergence_of_stopping'`), and Note 5 counterexample (`alm_theorem2_unbounded_without_cq`). |
| `Papers/arxiv_2308_08852/SsnConvergence.lean` | Sec. 3.2.3 | Repaired symmetric gradient `gradSsnObj` and surrogate Hessian `ssnSurrogateJac`, Note 7 witnesses (`exists_nonsym_paper_gradSsnObj`, `exists_nonsym_paper_ssnHessian`), $L$-smoothness, strong convexity on sublevel balls, coercivity, unique minimizer, strong semismoothness of $\nabla\Phi$, Armijo–Galerkin SSN sequence existence, global and local superlinear/quadratic convergence for all nonnegative penalties (**Theorem 3**: `ssn_convergence`), Note 10 witness (`exists_ssn_ascent_without_galerkin`), and joint `Fin 2` non-vacuity witness (`exists_dhgl_fin2_nonvacuity_witness`). |
| `Papers/arxiv_2308_08852/Preconditioner.lean` | Sec. 4, Sec. 5.1 | Orthonormal symmetric matrix basis $E_{ij}$ (`symBasis`), exact diagonal formulas for $\mathcal{T}^\phi$ (`diag_spectralCongruenceOp_eq`), $\mathcal{W}^Q$ (`diag_newtonWQ_eq`), and repaired $\mathcal{W}^R$ (`diag_newtonWR_eq`, with `newtonBlockPhiCol` returning `0` when `w₂ j ≤ 0`), Note 8 witnesses (`exists_diag_WR_ne_paper_formula`, `exists_nonsym_paper_precondMatrix`), symmetric positive definite diagonal preconditioner `precondOp_symm_posDef` and Newton operator `newtonLinearOp_symm_posDef` for all nonnegative penalties, and KKT residuals $R_P, R_D, R_C$ (`kktResidual_eq_zero_iff_isDhglKKT`). |

### Reusable General Theory Added to `PaperLib`

- `PaperLib.Optimization.FirstOrder.GoldenRatioAdmm`: Finite-dimensional Hilbert-space global convergence of two-block proximal ADMM for golden-ratio step sizes $\tau \in (0, (1+\sqrt{5})/2)$ (Fazel–Pong–Sun–Tseng, 2013, Theorem B.1), proved under standard Lean axioms.
- `PaperLib.Optimization.FirstOrder.SemismoothChainRule`: $C^2$ maps are strongly semismooth, composition chain rule for `Optimization.IsStronglySemismoothWrtAt`, and global plus local superlinear/quadratic convergence of Armijo–Galerkin semismooth Newton methods on strongly convex sublevel sets, proved under standard Lean axioms.

## Verification

From the repository root (all proofs use only standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
for mod in Defs Duality SpectralProx ProximalAndJacobians DualAdmmSetup DualAdmm AlmSetup AlmConvergence SsnConvergence Preconditioner; do
  lake exe axioms --module Papers.arxiv_2308_08852.$mod
done
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root .
```

## Formalization Notes

The following ten minor, repairable mathematical discrepancies were identified while formalizing the compiled source `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex` (`arXiv:2308.08852v2`, Chengjing Wang, Peipei Tang, Wenling He, and Meixia Lin, *"Learning the Hub Graphical Lasso Model with the Structured Sparsity via an Efficient Algorithm"*). For each item below, the formalization in `namespace Papers.arxiv_2308_08852` proves both a concrete counterexample theorem to the literal printed expression (under standard Lean axioms) and the exact repaired statement used throughout all downstream theorems. One additional technical hypothesis specification made explicit in the Lean formalization is summarized at the end of this section.

---

### 1. Inner Product vs. Matrix Product in Proposition 1(i)
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, line 438 (Proposition 1, item (i)).
- **Discrepancy**: The paper writes
  $$\langle \phi_\gamma^+(X), \phi_\gamma^-(X) \rangle = \gamma I_p,$$
  confusing the matrix product $\phi_\gamma^+(X)\phi_\gamma^-(X) = \gamma I_p \in \mathbb{S}^p$ with the Frobenius inner product $\langle \phi_\gamma^+(X), \phi_\gamma^-(X) \rangle = \operatorname{tr}(\phi_\gamma^+(X)\phi_\gamma^-(X)) = p\gamma \in \mathbb{R}$. Even interpreting the right-hand side as scalar $\gamma$, the scalar equality fails whenever $p \neq 1$ and $\gamma \neq 0$.
- **Counterexample witness**: `Papers.arxiv_2308_08852.prop_phi1_inner_ne_gamma_witness` in `SpectralProx.lean` ($p = 2$, $\gamma = 1$, $X = 0$, where $\langle \phi_1^+(0), \phi_1^-(0) \rangle = 2 \neq 1$).
- **Repair**: Formalized both exact identities: matrix product `coe_phiPlus_mul_coe_phiMinus` ($\phi_\gamma^+(X)\phi_\gamma^-(X) = \gamma I_p$) and Frobenius inner product `inner_phiPlus_phiMinus` ($\langle \phi_\gamma^+(X), \phi_\gamma^-(X) \rangle = p\gamma$).

---

### 2. Non-Symmetric Outputs of the Column-Wise Surrogate Jacobian $\widehat{\partial}\operatorname{prox}_Q(Y)$
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, line 531 (Section 2.4).
- **Discrepancy**: The paper defines $\widehat{\partial}\operatorname{prox}_Q(Y)$ using independent entrywise/columnwise masks without enforcing mask symmetry and claims $\widehat{\partial}\operatorname{prox}_Q(Y)[H] = \partial\operatorname{prox}_Q(Y)[H]$ as operators on $\mathbb{S}^p$. When an off-diagonal entry satisfies $|Y_{ij}| = \lambda_1$ with $i \neq j$, selecting asymmetric multipliers $u_{ij} \neq u_{ji} \in [0, 1]$ yields a non-symmetric output $U \circ H \notin \mathbb{S}^p$ for symmetric $H \in \mathbb{S}^p$.
- **Counterexample witness**: `Papers.arxiv_2308_08852.exists_not_isSymm_surrogateJacProxQ` in `ProximalAndJacobians.lean` ($p = 2$, symmetric $Y$ and $H$ with an asymmetric mask giving a non-symmetric image).
- **Repair**: Defined the symmetric-preserving surrogate Jacobian `symSurrogateJacProxQ` on $\mathbb{S}^p$ via symmetric projection (equivalently restricting to symmetric masks $U \in \mathbb{S}^p$), proved self-adjointness and positive semidefiniteness (`symSurrogateJacProxQ_symm_psd`), and proved agreement whenever the mask is symmetric (`isSymm_and_coe_symPart_surrogateJacProxQ_of_isSymm_mask`).

---

### 3. Step-Length Upper Bound Typo in Algorithm 1 Input
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, line 719 (Algorithm 1, Input line).
- **Discrepancy**: Algorithm 1 prints $\tau \in (0, (1 + \sqrt{2})/2)$ while immediately remarking that $\tau$ is typically chosen as $1.618$ and stating Theorem 1 with the golden-ratio bound $\tau \in (0, (1 + \sqrt{5})/2)$. Since $(1 + \sqrt{2})/2 \approx 1.207 < 1.618 < (1 + \sqrt{5})/2 \approx 1.61803$, the printed value $1.618$ violates the printed Algorithm 1 input bound.
- **Counterexample witness**: `Papers.arxiv_2308_08852.alg1_stepLength_typo_witness` in `DualAdmmSetup.lean` ($(1 + \sqrt{2})/2 < 1618 / 1000 < (1 + \sqrt{5})/2$).
- **Repair**: Formalized Algorithm 1 and Theorem 1 (`dualAdmm_convergence`) with the golden-ratio condition $\tau \in (0, (1 + \sqrt{5})/2)$.

---

### 4. Dual Variable Domain $\Lambda \in \mathbb{M}^p$ and $Y$-Update Formula in Algorithm 1
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, lines 691, 702, 719, and 723 (Section 3.1 and Algorithm 1, Step 1).
- **Discrepancy**: In the dual problem and Algorithm 1, the paper writes $\Lambda \in \mathbb{S}^p$ and sets the $Y$-update to
  $$Y^{k+1} = \frac{1}{6\sigma}(\Theta^k - Z^k - V^k - (V^k)^T) + \frac{1}{6}(\Gamma^k + 2\Lambda^k - (S - \Omega^k)).$$
  However, the dual variable $\Lambda$ pairs with $V \in \mathbb{M}^p$ under the discriminated hub penalty $R$ (which has asymmetric column weights when $\mathcal{D}$ is nontrivial), so $\Lambda$ lies in $\mathbb{M}^p$ rather than $\mathbb{S}^p$. When $\Lambda^k \in \mathbb{M}^p$ is non-symmetric, the printed right-hand side is not even symmetric and fails to minimize the augmented Lagrangian over $Y \in \mathbb{S}^p$.
- **Counterexample witness**: `Papers.arxiv_2308_08852.exists_nonsym_alg1_step1` in `DualAdmmSetup.lean` ($p = 2$, showing the literal formula with $2\Lambda^k$ produces a non-symmetric matrix).
- **Repair**: Replaced $2\Lambda^k$ by the exact adjoint term $\mathcal{T}(\Lambda^k) = \Lambda^k + (\Lambda^k)^T$ in `dualAdmmYUpdate`, proved that it agrees with the printed formula whenever $\Lambda^k$ is symmetric (`dualAdmmYUpdate_eq_paper_of_isSymm`), and proved that it is the exact minimizer of the augmented Lagrangian over $Y \in \mathbb{S}^p$ (`isMinOn_dualAugLag_Y_iff`), yielding Theorem 1 (`dualAdmm_convergence`).

---

### 5. Missing Solution-Set Nonemptiness / Constraint Qualification in Theorem 2(i)
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, line 926 (Theorem 2(i)).
- **Discrepancy**: The literal statement of Theorem 2(i) asserts that any sequence generated by Algorithm 2 under stopping criterion `(A)` (or `(A')`) is bounded and converges to an optimal solution without assuming that the primal solution set is nonempty (or that a constraint qualification such as Slater's condition holds). Even with strictly positive penalty weights $\lambda_1 = \dots = \lambda_5 = 1 > 0$, when $p = 1$ and $S = 0$, all off-diagonal penalties vanish identically and the primal problem minimizes $-\log\det(\Theta)$ over $\Theta > 0$, which is unbounded below with empty solution set; exact ALM iterates with $\varepsilon_k = 0$ satisfy `(A')` at every step yet diverge to $+\infty$.
- **Counterexample witness**: `Papers.arxiv_2308_08852.alm_theorem2_unbounded_without_cq` in `AlmConvergence.lean` ($p = 1$, $S = 0$, $\lambda_1 = \dots = \lambda_5 = 1 > 0$, exhibiting an exact ALM sequence satisfying `(A')` whose primal iterates diverge unboundedly).
- **Repair**: Added the standard nonemptiness hypothesis (equivalently, existence of a KKT point / dual Slater CQ as in Theorem 1) in `alm_global_convergence` and `alm_global_convergence_of_stoppingA'`, proved for all nonnegative penalties $0 \le \lambda_1, \dots, \lambda_5$.

---

### 6. Implicit Primal Feasibility Enforced by $g_k$ in Stopping Criterion `(A')`
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, lines 878 and 906 (Section 3.2.1).
- **Discrepancy**: The paper defines the primal subproblem objective $g_k(\Theta, Z, V)$ with the term $-\delta_{F_P}(\Theta, Z, V)$ and then imposes the stopping criterion
  $$f_k(X_D^{k+1}) - g_k(X_P^{k+1}) \le \frac{\varepsilon_k^2}{2\sigma_k}.$$
  Because $-\delta_{F_P}(X_P^{k+1}) = -\infty$ whenever $X_P^{k+1} \notin F_P$, any iterate violating exact linear feasibility $\Theta^{k+1} = Z^{k+1} + V^{k+1} + (V^{k+1})^T$ makes the left-hand side $+\infty$ and cannot satisfy `(A')` for any finite $\varepsilon_k$.
- **Counterexample / characterization witnesses**: `Papers.arxiv_2308_08852.almPrimalSubObj_eq_bot_of_not_feasible` in `AlmSetup.lean` and `Papers.arxiv_2308_08852.mem_primalLinearSet_of_almStoppingA'` in `AlmConvergence.lean`.
- **Repair**: Retained the exact definition of $g_k$ and stopping criteria `(A')`/`(B')`, proved that `(A')` implies `(A)` (`almStoppingA_of_almStoppingA'`) and `(B')` implies `(B)` (`almStoppingB_of_almStoppingB'`), and established Theorem 2(i)–(ii) under both `(A)`/`(B)` and `(A')`/`(B')`.

---

### 7. Non-Symmetric Gradient $\nabla\Phi(Y)$ and Surrogate Hessian $\mathcal{V}(Y)$ in Section 3.2.3
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, lines 967, 979, and 991 (Section 3.2.3 and Algorithm 3).
- **Discrepancy**: The paper writes the gradient of the reduced ALM subproblem $\Phi : \mathbb{S}^p \to \mathbb{R}$ as
  $$\nabla\Phi(Y) = -\phi_\sigma^+(-\sigma(S+Y)+\overline{\Theta}) + \operatorname{prox}_{\sigma Q}(\sigma Y + \overline{Z}) + 2\operatorname{prox}_{\sigma R}(2\sigma Y + \overline{V})$$
  and the surrogate generalized Jacobian as
  $$\mathcal{V}(Y) = \sigma\bigl[(\phi_\sigma^+)'(-\sigma(S+Y)+\overline{\Theta}) + \widehat{\partial}\operatorname{prox}_{\sigma Q}(\sigma Y + \overline{Z}) + 4\widehat{\partial}\operatorname{prox}_{\sigma R}(2\sigma Y + \overline{V})\bigr].$$
  Because $R$ is defined on $\mathbb{M}^p$ with potentially asymmetric hub-set weights and $\overline{V} \in \mathbb{M}^p$ need not be symmetric, both $2\operatorname{prox}_{\sigma R}(2\sigma Y + \overline{V})$ and $4\mathcal{W}^R(H)$ fail in general to lie in $\mathbb{S}^p$.
- **Counterexample witnesses**: `Papers.arxiv_2308_08852.exists_nonsym_paper_gradSsnObj` and `Papers.arxiv_2308_08852.exists_nonsym_paper_ssnHessian` in `SsnConvergence.lean`.
- **Repair**: Derived the exact chain-rule gradient using $\mathcal{T}(\operatorname{prox}_{\sigma R}(\sigma\mathcal{T}^* Y + \overline{V}))$ (`gradSsnObj`, `hasGradientAt_ssnSubproblemObj`) and the exact self-adjoint positive definite surrogate Hessian using $\mathcal{T} \circ \mathcal{W}^R \circ \mathcal{T}^*$ (`ssnSurrogateJac`, `ssnSurrogateJac_symm_posDef_on_ball`), and proved Theorem 3 (`ssn_convergence`).

---

### 8. Diagonal Formula for $\mathcal{W}^R$ and Symmetry of the Preconditioner Matrix $D$ in Section 4
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, lines 1093, 1095, and 1101 (Section 4, diagonal formula for $\mathbf{W}^R$ and preconditioner definition).
- **Discrepancy**:
  1. Line 1093 contains a typographical error writing $\mathcal{W}^Q$ instead of $\mathcal{W}^R$ in $\mathbf{W}^R_{(ij),(ij)} = \langle E_{ij}, \mathcal{W}^Q(E_{ij}) \rangle$.
  2. Line 1095 states $\mathbf{W}^R_{(ij),(ij)} = 1 - \Sigma^\psi_{ij} - \langle E_{ij}, \mathcal{P}^*\Sigma^\varphi\mathcal{P}(E_{ij} - \Sigma^\psi \circ E_{ij}) \rangle$. For off-diagonal symmetric basis elements $E_{ij} = \frac{1}{\sqrt{2}}(e_i e_j^T + e_j e_i^T)$ ($i \neq j$), the exact inner product is $1 - \frac{1}{2}(\Sigma^\psi_{ij} + \Sigma^\psi_{ji}) - \langle E_{ij}, \mathcal{P}^*\Sigma^\varphi\mathcal{P}(E_{ij} - \Sigma^\psi \circ E_{ij}) \rangle$, which differs from the printed expression whenever $\Sigma^\psi_{ij} \neq \Sigma^\psi_{ji}$.
  3. Line 1101 claims $D \in \mathbb{S}^p$ with $D_{ij} = ((P \circ P) M (P \circ P)^T)_{ij} + 1 - U_{ij} + 4(1 - \Sigma^\psi_{ij})$, which fails to be symmetric whenever $\Sigma^\psi$ is non-symmetric.
- **Counterexample witnesses**: `Papers.arxiv_2308_08852.exists_diag_WR_ne_paper_formula` and `Papers.arxiv_2308_08852.exists_nonsym_paper_precondMatrix` in `Preconditioner.lean`.
- **Repair**: Proved the exact symmetric diagonal formula `diag_newtonWR_eq` (with $\frac{1}{2}(\Sigma^\psi_{ij} + \Sigma^\psi_{ji})$ and exact agreement with the printed formula when $\Sigma^\psi$ is symmetric in `diag_newtonWR_eq_paper_of_isSymm`), defined the symmetrized positive preconditioner matrix `precondDiagMatrix` (with `isSymm_precondDiagMatrix`, `precondDiagMatrix_pos`, and agreement when $\Sigma^\psi$ is symmetric in `precondDiagMatrix_eq_paper_of_isSymm`), and proved that the induced preconditioner operator is symmetric positive definite on $\mathbb{S}^p$ (`precondOp_symm_posDef`).

---

### 9. Division-by-Zero Degeneracy in Definition 1 and Section 4 at $w_{2,j} = 0$
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, lines 327, 640–648, and 1064 (Definition 1 and Section 4).
- **Discrepancy**: Definition 1 writes $\partial\Pi_{\mathcal{B}_2^{w_{2,j}}}(y) = \{I_p - t \frac{yy^T}{(w_{2,j})^2} \mid 0 \le t \le 1\}$ when $\|y\| = w_{2,j}$ and $\{I_p\}$ when $\|y\| < w_{2,j}$, and Section 4 similarly assigns $\Sigma^\varphi_j = I_p$ when $\|z_j\| \le \sigma w_{2,j}$. When $w_{2,j} = 0$ (e.g., $\lambda_3 = 0$ or $\lambda_5 = 0$), $\Pi_{\mathcal{B}_2^0}(y) \equiv 0$ has exact Clarke generalized Jacobian $\{0\}$, whereas Definition 1 divides by $(w_{2,j})^2 = 0$ and assigns $\{I_p\}$ at $y = 0$, breaking outer semicontinuity and strong semismoothness at $U = \begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$ (where $\operatorname{prox}_\psi(U) = 0$).
- **Counterexample witness**: `Papers.arxiv_2308_08852.exists_not_isStronglySemismoothWrtAt_paper_def1_w2_zero` in `ProximalAndJacobians.lean` ($p = 2$, $w_1 \equiv 1$, $w_2 \equiv 0$, proving strong semismoothness fails at $U = \begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$ under the literal Definition 1 formula).
- **Repair**: Returned `{0}` in `surrogateJacProxR` and `0` in `newtonBlockPhiCol` whenever `w₂ j ≤ 0` (matching the exact Clarke Jacobian of $\Pi_{\mathcal{B}_2^0} \equiv 0$, and identical to the printed formula whenever $w_{2,j} > 0$). This yields `surrogateJacProxR_symm_psd`, Proposition 5 (`isStronglySemismoothWrtAt_proxHubGroup`), `newtonLinearOp_symm_posDef`, and Theorem 3 (`ssn_convergence`) unconditionally for all nonnegative weights $0 \le \lambda_1, \dots, \lambda_5$.

---

### 10. Missing PCG Galerkin Descent Condition in Algorithm 3 Step 1
- **Source location**: `HubGranpicalLasso_JSC_09Apr2025_arXiv.tex`, lines 991–999 (Algorithm 3, Step 1–Step 2) and Theorem 3 (line 1010).
- **Discrepancy**: Algorithm 3 prints only the linear-system residual tolerance $\|W[H^j] + \nabla\Phi(Y^j)\| \le \min(\eta, \|\nabla\Phi(Y^j)\|^{1+\beta})$ in Step 1 while specifying Step 2's Armijo backtracking search $\Phi(Y^j + \delta^m H^j) \le \Phi(Y^j) + \mu \delta^m \langle \nabla\Phi(Y^j), H^j \rangle$. Because the Newton operator $W$ can be arbitrarily ill-conditioned while $\eta \in (0, 1)$ is fixed (e.g., $\eta = 1/2$), the printed residual bound alone does not enforce $\langle \nabla\Phi(Y^j), H^j \rangle \le 0$ and admits strict ascent directions for which Step 2 fails for every $m \in \mathbb{N}$.
- **Counterexample witness**: `Papers.arxiv_2308_08852.exists_ssn_ascent_without_galerkin` in `SsnConvergence.lean` ($p = 2$, $S \succ 0$, $\lambda_1 = \dots = \lambda_5 = 10 > 0$, $\sigma = 1$, $\eta = 1/2$, $\beta = 1$, $\mu = 1/4$, $\delta = 1/2$, exhibiting $W \in \mathcal{V}(Y^0)$ and $H$ satisfying the printed residual bound with $\langle \nabla\Phi(Y^0), H \rangle > 0$ and $\Phi(Y^0) + \mu \delta^m \langle \nabla\Phi(Y^0), H \rangle < \Phi(Y^0 + \delta^m H)$ for all $m \in \mathbb{N}$).
- **Repair**: Made explicit the standard Preconditioned Conjugate Gradient (PCG) Galerkin orthogonality / descent inequality $\langle W_j(H^j) + \nabla\Phi(Y^j), H^j \rangle \le 0$ (which holds automatically for exact CG/PCG iterates initialized at $0$) in `IsSsnSeq`, ensuring Armijo descent and global plus local Q-superlinear convergence in Theorem 3 (`ssn_convergence`).

---

### Additional Technical Hypotheses Made Explicit

In addition to the ten source discrepancies above, the formalization makes explicit one technical hypothesis that is implicit in the paper's convex-duality framework:

- **Effective-domain finiteness in `HasDualSlaterCQ` (Section 3.1)**: The literal constraint qualification **CQ** in Section 3.1 only states the existence of $X_D^0 = (Y^0, \Omega^0, \Gamma^0, \Lambda^0) \in \mathbb{S}^p \times \mathbb{S}^p_{++} \times \mathbb{S}^p \times \mathbb{S}^p \cap P$ satisfying the linear constraints in `(10)`. In `Defs.lean`, `HasDualSlaterCQ` strengthens this by additionally requiring that the Slater point lies in the effective domains of the conjugates, i.e., $Q^*(\Gamma^0) < \infty$ and $R^*(\Lambda^0) < \infty$. Without finiteness of $Q^*$ and $R^*$, the literal algebraic **CQ** can hold even when the dual problem is infeasible or the primal problem is unbounded (for instance, on $p = 1, S = 0$, the linear constraints are trivially satisfied by $\Omega^0 = Y^0 = \Gamma^0 = I_1$ and $\Lambda^0 = 2 I_1$, whereas $Q^*(\Gamma^0) = \infty$ and $R^*(\Lambda^0) = \infty$ whenever the diagonal is nonzero, and the primal objective is unbounded below).
