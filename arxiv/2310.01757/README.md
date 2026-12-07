# MinAres: An Iterative Solver for Symmetric Linear Systems (`arXiv:2310.01757`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexis Montoison, Dominique Orban, and Michael A. Saunders, *MinAres: An Iterative Solver for Symmetric Linear Systems* (`arXiv:2310.01757`).

## Source & Attribution

- **Title**: *MinAres: An Iterative Solver for Symmetric Linear Systems*
- **Author(s)**: Alexis Montoison, Dominique Orban, Michael A. Saunders
- **Copyright**: Copyright © 2023 Alexis Montoison, Dominique Orban, Michael A. Saunders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.01757 (`arXiv:2310.01757v1`); DOI: https://doi.org/10.1137/23m1605454; SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: All mathematical constructions, equations, rank/consistency theorems, three-term recurrences, LQ stopping-rule derivations, `CG`/`CR`/`cAr` equivalences, and SPD monotonicity theorems across Sections 1–6 of `minares.tex`, including concrete finite-dimensional SPD and singular (consistent and inconsistent) witnesses.
- **Outside Mathematical Scope**: Section 7 (`Implementation and numerical experiments`, Figures 7.1–7.2) reports Julia (`Krylov.jl`) floating-point iteration counts and plots on SuiteSparse matrices, which are empirical benchmarks rather than formal theorems; finite-precision rounding comments (e.g., loss of exact orthogonality of Lanczos vectors in floating-point arithmetic) are likewise informal remarks.
- **Uniform Grade Handling**: Where the paper displays $e_2$ in $\beta_1 \alpha_1 e_1 + \beta_1 \beta_2 e_2$ assuming $\ell \ge 2$ before rewriting it as $\beta_1 T_\ell e_1$, the formalization defines `lanczosAbVec` uniformly across all Lanczos grades $\ell \ge 1$. Minor typographical discrepancies verified false as written are documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`Subproblems.lean`](Papers/arxiv_2310_01757/Subproblems.lean) | Secs. 1, 2.1, 3, 4.1 (Algorithm 3.1, Eqs. (4.1a)–(4.2c), Theorems 4.1–4.3) | Equivalence of $A^2 x = A b$ with least squares, augmented symmetric singular-value reduction, $A$-residual representations, full column rank of $T_{k+2,k+1} T_{k+1,k}$ and $T_\ell T_{\ell,\ell-1}$, unconditional consistency of $T_\ell^2 y_\ell = T_\ell (\beta_1 e_1)$, subproblem optimality, and subproblem minimum-norm consistency. |
| [`QrT.lean`](Papers/arxiv_2310_01757/QrT.lean) | Sec. 4.2, Sec. 4.3 (Eq. (4.7)), Sec. 5 (Eq. (5.7)) | Incremental planar-reflection QR factorization of $T_{k+1,k}$ and $T_\ell$ (`qrTQ`, `qrTSqQ`, `qrTR`), recurrence (4.5), bottom-two-row identities (4.7), right-hand-side recurrence `qrTChi`/`qrTChiBar`, and rank/invertibility criteria at grade $\ell$. |
| [`MatrixN.lean`](Papers/arxiv_2310_01757/MatrixN.lean) | Sec. 4.3 & Sec. 4.4 (Eqs. (4.6)–(4.14)) | Explicit banded matrices `minaresN`, `minaresNPredGrade`, and `minaresNGrade`; planar-reflection QR factorization `qrNQ` and `qrNU`; right-hand-side updates `qrNZeta`; subproblem reduction; exact $\|A r_k\|$ estimates; and counterexamples to `minares.tex:475, 700, 950`. |
| [`MinAresAlgorithm.lean`](Papers/arxiv_2310_01757/MinAresAlgorithm.lean) | Sec. 4.5 (Eqs. (4.15)–(4.16), Theorems 4.4–4.5) | Three-term recurrences `minaresW`, `minaresD`, `minaresX`, `minaresR`; lower-triangular factorization $V_k y = W_k R_k y = D_k U_k R_k y = D_k z_k$; Krylov optimality and antitonicity of $\|A r_k\|$; consistent minimum-length solution $x_\ell = A^+ b$; and inconsistent termination $\zeta_\ell = 0, A r_{\ell-1} = 0$. |
| [`StoppingRules.lean`](Papers/arxiv_2310_01757/StoppingRules.lean) | Sec. 5 (Eqs. (5.1)–(5.11), Lemma 5.1) | Orthogonal LQ factorization `qrNU A b k = lqL A b k * lqP A b k`, updates `lqPi`/`lqTau`, uniform cancellation `lqPi_eq_lqTau`, closed-form residual norms (5.10) and (5.11), and counterexamples to `minares.tex:1020, 1040, 1241, 1250`. |
| [`ConjugateFamilies.lean`](Papers/arxiv_2310_01757/ConjugateFamilies.lean) | Sec. 6 (Theorem 6.1, Algorithms 6.1–6.2) | Quadratic objectives `cgQuadObj`, `crQuadObj`, `carQuadObj`; $A$-energy norm `aEnergyNorm`; unified step-size and conjugation characterization (Theorem 6.1); and explicit `CG` and `CR` iterations bridged to `Matrix.conjDirIter`. |
| [`CAR.lean`](Papers/arxiv_2310_01757/CAR.lean) | Sec. 6 (Algorithm 6.3, Lemma 6.2(b)–(e)) | Explicit seven-vector `cAr` state and iteration, auxiliary invariants $s_k = A r_k$, $q_k = A p_k$, $t_k = A s_k$, $u_k = A q_k$, exact equivalence to `Matrix.conjDirIter A b 3`, and Krylov-subspace optimality. |
| [`CARProperties.lean`](Papers/arxiv_2310_01757/CARProperties.lean) | Sec. 6 (Theorems 6.3–6.4) | Eleven orthogonality, conjugacy, and inner-product nonnegativity laws (Theorem 6.3(a)–(k)), SPD monotonicity of $\|x_k\|$, $\|x^\star - x_k\|$, $\|x^\star - x_k\|_A$, $\|r_k\|$, and $\|A r_k\|$, $3 \times 3$ SPD witness, and counterexamples to proof typos at `minares.tex:1626, 1657`. |
| [`MinAresEquiv.lean`](Papers/arxiv_2310_01757/MinAresEquiv.lean) | Secs. 2.1, 4.5, 5, 6 (Algorithm 4.1, Lemma 6.2(a), Theorem 6.4) | Direct stopping-rule formulas on `minaresR`, bundled Algorithm 4.1 correctness, exact `MinAres` ↔ `cAr` equivalence on SPD systems, Lemma 6.2(a), SPD monotonicity of `MinAres`, concrete SPD and singular consistent/inconsistent witnesses, and `Fin 3` counterexample to `minares.tex:1025–1031, 1039–1040`. |

## Verification

From the repository root, the project builds and passes all mechanical checks on `HEAD` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2310_01757
lake exe axioms --module Papers.arxiv_2310_01757
```

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2310.01757`)

This note records mathematical discrepancies between the compiled LaTeX source `minares.tex` (`arXiv:2310.01757`) and the verified definitions and proofs in Lean 4, together with explicit counterexamples formalized on genuine finite-dimensional SPD carriers.

1. **Step-1 residual norm formula in Eq. (5.10a) (`minares.tex:1250`)**
   - **Source text**:
     $$\|r_1\| = \sqrt{(\bar{\pi}_1^2 - \bar{\tau}_1^2) + \bar{\chi}_2^2}.$$
   - **Discrepancy**: The first term subtracts squares $\bar{\pi}_1^2 - \bar{\tau}_1^2$ instead of taking the squared difference $(\bar{\pi}_1 - \bar{\tau}_1)^2$ (matching the $k \ge 2$ expression in Eq. (5.10b) on line 1251). For $p_2 - \begin{bmatrix} t_1 \\ 0 \end{bmatrix} = (\bar{\pi}_1 - \bar{\tau}_1, \bar{\chi}_2)$, the Euclidean norm satisfies $\|r_1\| = \sqrt{(\bar{\pi}_1 - \bar{\tau}_1)^2 + \bar{\chi}_2^2}$.
   - **Counterexample & repair**: `Papers.arxiv_2310_01757.exists_norm_residual_one_paper_formula_ne` (`StoppingRules.lean`) exhibits the $2 \times 2$ SPD system $A = \begin{bmatrix} 4 & 3 \\ 3 & 4 \end{bmatrix}$, $b = (1, 0)$ ($\ell = 2$), proving $\|r_1\| = \sqrt{(\bar{\pi}_1 - \bar{\tau}_1)^2 + \bar{\chi}_2^2}$ and $\|r_1\| \ne \sqrt{(\bar{\pi}_1^2 - \bar{\tau}_1^2) + \bar{\chi}_2^2}$. The repaired formula is proved in `norm_residual_one_eq` and `norm_minaresR_one_eq_sqrt`.

2. **Single-bar $\bar{\tau}_{k-1}$ in Eq. (5.9b) and Algorithm 4.1 (`minares.tex:1020, 1039, 1040, 1241`)**
   - **Source text**:
     - Eq. (5.9b) (`minares.tex:1241`), the `k == 2` branch of Algorithm 4.1 (`minares.tex:1020`), and the `k >= 3` branch (`minares.tex:1040`) all print
       $$\bar{\tau}_k = (\xi_k - \bar{\theta}_{k-1} \bar{\tau}_{k-1}) / \bar{\psi}_k.$$
     - Additionally, in the `k >= 3` branch of Algorithm 4.1 (`minares.tex:1039`), the preceding assignment prints single-bar $\bar{\tau}_{k-1}$ on the left-hand side:
       $$\bar{\tau}_{k-1} = (\xi_{k-1} - \theta_{k-2} \tau_{k-2}) / \bar{\bar{\psi}}_{k-1}.$$
   - **Discrepancy**: In row $k$ of the lower-triangular system $\hat{L}_k t_k = z_k$ (`minares.tex:1093, 1214`), column $k - 1$ of $t_k$ is $\bar{\bar{\tau}}_{k-1}$ (`minares.tex:1242`), not the provisional scalar $\bar{\tau}_{k-1}$ from step $k - 1$. The exact back-substitution relation in Eq. (5.9b) (`1241`) and both `k == 2` (`1020`) and `k >= 3` (`1040`) branches of Algorithm 4.1 is $\bar{\tau}_k = (\xi_k - \bar{\theta}_{k-1} \bar{\bar{\tau}}_{k-1}) / \bar{\psi}_k$, and line `1039` must assign $\bar{\bar{\tau}}_{k-1}$ (which is read by line `1040` and the $\|r_k\|$ update on line `1042`; writing $\bar{\tau}_{k-1}$ on line `1039` overwrites step $k - 1$'s $\bar{\tau}_{k-1}$ and leaves $\bar{\bar{\tau}}_{k-1}$ stale or unassigned).
   - **Counterexamples & repair**: `Papers.arxiv_2310_01757.exists_lqTauBar_two_paper_formula_ne` (`StoppingRules.lean`) shows on $A = \begin{bmatrix} 4 & 3 \\ 3 & 4 \end{bmatrix}$, $b = (1, 0)$ ($\ell = 2$) that replacing $\bar{\bar{\tau}}_1$ by $\bar{\tau}_1$ in $\bar{\tau}_2$ violates $\hat{L}_2 t_2 = z_2$ and $\|r_2\|$. `Papers.arxiv_2310_01757.exists_alg_minares_step_three_discrepancies` (`MinAresEquiv.lean`) shows on $A = \begin{bmatrix} 4 & 3 & 0 \\ 3 & 6 & 4 \\ 0 & 4 & 5 \end{bmatrix}$, $b = (1, 0, 0)$ ($\ell = 3$) that step-2 $\bar{\tau}_2$, stale $\bar{\bar{\tau}}_1$, and step-3 $\bar{\bar{\tau}}_2$ are pairwise distinct and replacing $\bar{\bar{\tau}}_2$ by $\bar{\tau}_2$ in $\bar{\tau}_3$ violates $\hat{L}_3 t_3 = z_3$ and $\|r_3\|$, whereas the repaired `lqTauBar`/`lqTauBarBar` recurrences satisfy `lqL_toEuclideanLin_lqTVec` and recover $\|r_k\|$ exactly.

3. **Evaluation order of $\delta_k$ in Algorithm 4.1 (`k >= 3` branch, `minares.tex:1025–1031`)**
   - **Source text**: Lines `1025–1027` of Algorithm 4.1 compute
     $$\bar{\bar{\psi}}_{k-1} = (\bar{\psi}_{k-1}^2 + \delta_k^2)^{1/2}, \quad \hat{c}_{2k-3} = \bar{\psi}_{k-1} / \bar{\bar{\psi}}_{k-1}, \quad \hat{s}_{2k-3} = \delta_k / \bar{\bar{\psi}}_{k-1}$$
     before line `1030` computes $\delta_k = \hat{s}_{2k-4} \bar{\theta}_{k-2} - \hat{c}_{2k-4} \phi_{k-1}$.
   - **Discrepancy**: In Eq. (5.4) (`minares.tex:1177–1199`), $\hat{P}_{k-2,k}$ (using $\hat{c}_{2k-4}, \hat{s}_{2k-4}$ from lines `1022–1024`) forms $\theta_{k-2}, \omega_{k-2}, \delta_k, \eta_k$ before $\hat{P}_{k-1,k}$ defines $\bar{\bar{\psi}}_{k-1}, \hat{c}_{2k-3}, \hat{s}_{2k-3}$ to zero $\delta_k$; lines `1028–1031` must therefore precede lines `1025–1027`.
   - **Counterexample & repair**: `Papers.arxiv_2310_01757.exists_alg_minares_step_three_discrepancies` (`MinAresEquiv.lean`) verifies on $A = \begin{bmatrix} 4 & 3 & 0 \\ 3 & 6 & 4 \\ 0 & 4 & 5 \end{bmatrix}$, $b = (1, 0, 0)$ at $k = 3$ that $\delta_3 \ne 0$ and $\sqrt{\bar{\psi}_2^2 + 0^2} \ne \bar{\bar{\psi}}_2$; `lqAux` and `lqL_toEuclideanLin_lqTVec` (`StoppingRules.lean`) evaluate $\delta_k$ before $\bar{\bar{\psi}}_{k-1}, \hat{c}_{2k-3}, \hat{s}_{2k-3}$ matching Eq. (5.4).

4. **Matrix dimensions and bottom-row indices of $N_{\ell-1}$ in Eq. (4.6b), Eq. (4.8), and the proof of Theorem 4.2 (`minares.tex:475, 655, 700`)**
   - **Source text**: Line 655 defines $N_{\ell-1} := T_{\ell,\ell-1} Q_{\ell-1} \begin{bmatrix} I_{\ell-1} \\ 0 \end{bmatrix}$, and lines 475 and 700 write the bottom row of $N_{\ell-1}$ as $\varepsilon_{\ell-1} e_{\ell-1}^T + \gamma_\ell e_\ell^T$ (with factor $R_{\ell-1}$ on line 475).
   - **Discrepancy**: In $N_{\ell-1} R_{\ell-1} = T_\ell T_{\ell,\ell-1}$, $T_{\ell,\ell-1}$ has shape $\ell \times (\ell - 1)$ while $Q_{\ell-1}$ has shape $\ell \times \ell$; the left factor in $N_{\ell-1}$ is therefore square $T_\ell$ (matching $T_{k+2,k+1}$ at $k = \ell - 2$), giving $N_{\ell-1} := T_\ell Q_{\ell-1} \begin{bmatrix} I_{\ell-1} \\ 0 \end{bmatrix} \in \mathbb{R}^{\ell \times (\ell - 1)}$ with bottom row $\varepsilon_{\ell-2} e_{\ell-2}^T + \gamma_{\ell-1} e_{\ell-1}^T \in \mathbb{R}^{1 \times (\ell-1)}$.
   - **Counterexample & repair**: `Papers.arxiv_2310_01757.exists_minaresNPredGrade_bottom_row_ne_zero` (`MatrixN.lean`) exhibits a $2 \times 2$ SPD system with $\ell = 2$ where the bottom entry of $N_{\ell-1}$ is nonzero while $\varepsilon_{\ell-1} = \varepsilon_1 = 0$ and $\gamma_\ell = \gamma_2 = 0$. `minaresNPredGrade` and `minaresNPredGrade_apply_last` implement the exact identity.

5. **Initial $\|A r_0\|$ formula in Algorithm 4.1 (`minares.tex:950`)**
   - **Source text**: Line 8 of Algorithm 4.1 (`minares.tex:950`) writes $\|A r_0\| = (\bar{\bar{\zeta}}_1^2 + \bar{\bar{\zeta}}_2^2)^{1/2}$.
   - **Discrepancy**: At initialization (`minares.tex:809, 944–945`), $\bar{\bar{\zeta}}_1 = \beta_1 \alpha_1$ and $\bar{\zeta}_2 = \beta_1 \beta_2$; the scalar $\bar{\bar{\zeta}}_2$ is not initialized at $k = 0$ and is computed during iteration $k = 1$. The exact norm is $\|A r_0\| = (\bar{\bar{\zeta}}_1^2 + \bar{\zeta}_2^2)^{1/2}$, matching Eq. (4.14) at $k = 0$.
   - **Counterexample & repair**: `Papers.arxiv_2310_01757.exists_norm_A_b_ne_zetaBarBar_sq` (`MatrixN.lean`) proves on a $2 \times 2$ SPD system that $\|A b\| = \sqrt{\bar{\bar{\zeta}}_1^2 + \bar{\zeta}_2^2}$ while $\|A b\| \ne \sqrt{\bar{\bar{\zeta}}_1^2 + \bar{\bar{\zeta}}_2^2}$.

6. **Summation upper limit in the proof of Theorem 6.3(j) (`minares.tex:1626`)**
   - **Source text**: *"By construction, $x_i = \sum_{k=0}^{i} \alpha_k p_k$"*.
   - **Discrepancy**: With $x_0 = 0$ and $x_{k+1} = x_k + \alpha_k p_k$ in Algorithm 6.3, the iterate is $x_i = \sum_{k=0}^{i-1} \alpha_k p_k$ (empty sum for $i = 0$). The nonnegativity claim $x_i^T p_j \ge 0$ holds as stated (`carX_inner_carP_nonneg`).
   - **Counterexamples & repair**: `Papers.arxiv_2310_01757.exists_car_sum_inclusive_ne_carX` ($i = 1$) and `exists_car_sum_zero_ne_carX` ($i = 0$) in `CARProperties.lean` exhibit the discrepancy on $A = \mathrm{diag}(1, 2, 5)$, $b = (1, 1, 1)$, alongside the exact sum `carX_eq_sum_carP`.

7. **Shifted step indices in the proof of Theorem 6.4 (`minares.tex:1657, 1663, 1669`)**
   - **Source text**: Line 1657 writes $\|x_k\|^2 - \|x_{k-1}\|^2 = (x_{k-1} + \alpha_k p_k)^T (x_{k-1} + \alpha_k p_k) - x_{k-1}^T x_{k-1}$, and lines 1663 and 1669 write tail sums starting at $i = k$ for $x^\star - x_{k-1}$ and $i = k + 1$ for $x^\star - x_k$.
   - **Discrepancy**: Because $x_k = x_{k-1} + \alpha_{k-1} p_{k-1}$, the exact expansions use $\alpha_{k-1} p_{k-1}$ in line 1657 and lower summation limits $i = k - 1$ and $i = k$ in lines 1663 and 1669. All four monotonicity conclusions of Theorem 6.4 hold as stated (`car_monotonicity`, `minares_monotonicity`).
   - **Counterexample**: `Papers.arxiv_2310_01757.exists_car_shifted_step_norm_sq_ne` (`CARProperties.lean`) verifies $\|x_1\|^2 - \|x_0\|^2 \ne \|x_0 + \alpha_1 p_1\|^2 - \|x_0\|^2$ on $A = \mathrm{diag}(1, 2, 5)$, $b = (1, 1, 1)$.
