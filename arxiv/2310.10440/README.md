# Monotonicity of Positive Solutions for an Indefinite Logarithmic Laplacian Equation

Lean 4 formalization of the Dirichlet problem for the indefinite logarithmic Laplacian equation
$$
\begin{cases}
L_\Delta u(x) = a(x_n)\, f(u(x)), & x \in \Omega, \\
u(x) = 0, & x \in \mathbb{R}^n \setminus \Omega,
\end{cases}
$$
on a Lipschitz coercive epigraph $\Omega = \{x = (x', x_n) \in \mathbb{R}^n \mid x_n > \varphi(x')\}$ ($n \ge 1$), where $L_\Delta = (-\Delta)^L + \rho_n$ denotes the logarithmic Laplacian.

## Formalization Notes

The notes below record four mathematical and technical refinements identified while formalizing Baiyu Liu and Shasha Xu, *Monotonicity of positive solutions for an indefinite logarithmic Laplacian equation*, `arXiv:2310.10440v1` (`ind-ellip-20230822.tex`), together with the corresponding Lean 4 statements and counterexamples.

### 1. Unit-ball strong maximum principle dimension threshold (Proposition 3.1 and Remark 3.2, Section 3)

- **Source statement**: Proposition 3.1 (Section 3, Equation (36)) states the strong maximum principle on the shifted unit ball $B_1(R e_n) \subset \mathbb{R}^n$ for the full logarithmic Laplacian $L_\Delta = (-\Delta)^L + \rho_n$ without restricting the spatial dimension $n$, and its proof asserts $\rho_n > 0$ after Equation (39).
- **Mathematical analysis**: The zero-order spectral constant is $\rho_n = 2\ln 2 + \psi(n/2) - \gamma$, where $\psi = \Gamma'/\Gamma$ is the digamma function and $\gamma$ is the Euler–Mascheroni constant. Because $\psi$ is strictly increasing on $(0, +\infty)$ and $\psi(1) = -\gamma$, one has $\rho_2 = 2\ln 2 - 2\gamma > 0$ and hence $\rho_n > 0$ for every integer $n \ge 2$. In dimension $n = 1$, however, Gauss's digamma formula gives $\psi(1/2) = -\gamma - 2\ln 2$, so
  $$
  \rho_1 = 2\ln 2 + \psi(1/2) - \gamma = -2\gamma < 0.
  $$
  Because $\rho_1 < 0$, the zero-order term $\rho_1 u(x_0)$ is strictly positive at a negative minimum $u(x_0) < 0$ and can dominate $(-\Delta)^L u(x_0) < 0$.
- **Lean formalization & counterexample**:
  - In dimension $n = 1$, `Papers.arxiv_2310_10440.unitBall_strong_max_principle_counterexample_dim_one` (`Papers/arxiv_2310_10440/Nonexistence.lean`), instantiated via `PaperLib.PDE.exists_counterexample_unitBall_logLaplacian_one` (`PaperLib/Analysis/PDE/LogarithmicLaplacian/MaximumPrinciple.lean`), constructs for every $R \in \mathbb{R}$ a function $u \in L_0(\mathbb{R}) \cap C^{1,1}_{\mathrm{loc}}(B_1(R e_1)) \cap C(\mathbb{R})$ satisfying $u > 0$ on $B_1(R e_1)^c$ and $L_\Delta u > 0$ on $B_1(R e_1)$, yet $u(R e_1) < 0$.
  - For every dimension $n \ge 2$, Proposition 3.1 holds as stated (`Papers.arxiv_2310_10440.unitBall_strong_max_principle` in `Papers/arxiv_2310_10440/Nonexistence.lean`).
  - For the principal-value logarithmic Laplacian $(-\Delta)^L$ without the zero-order term $\rho_n u$, the strong maximum principle on $B_1(R e_n)$ holds in every dimension $n \ge 1$ (`Papers.arxiv_2310_10440.unitBall_pv_strong_max_principle`, corresponding to Remark 3.2 in Section 3). In the first display of Remark 3.2, the geometric balance condition also omits the positive dimensional normalization factor $C_n = \pi^{-n/2}\Gamma(n/2)$ multiplying the kernel difference (`Papers.arxiv_2310_10440.boundedDomain_strong_max_principle`).
  - The Section 3 nonexistence step (`Papers.arxiv_2310_10440.no_pos_bounded_indefLogLaplacianSol_of_mono`) tests the PDE directly against a radial quadratic barrier via Green-type integration by parts on shifted unit balls $B_1(R e_n) \subset \Omega$, bypassing Proposition 3.1 and thus proving nonexistence from monotonicity in every dimension $n \ge 1$.

### 2. Uniform boundedness of the nonlinear difference quotient up to $\partial\Omega$ (Equation (10), Section 2)

- **Source statement**: Equation (10) in Section 2 states that when $u$ is bounded and $f$ is locally Lipschitz continuous and nondecreasing on $(0, +\infty)$, the nonlinear difference quotient
  $$
  M(\lambda, x) = \frac{f(u_\lambda(x)) - f(u(x))}{u_\lambda(x) - u(x)}
  $$
  is bounded and nonnegative on $H_\lambda$.
- **Mathematical analysis**: Because $u \in C(\overline{\Omega})$ vanishes outside $\Omega$, both $u(x)$ and $u_\lambda(x)$ approach $0^+$ as $x \in H_\lambda$ approaches $\partial\Omega \cap \Sigma_\lambda$. Local Lipschitz continuity of $f$ on the open half-line $(0, +\infty)$ allows the local Lipschitz constant to diverge as $s \to 0^+$: for example, $f(s) = \sqrt{s}$ is smooth (hence locally Lipschitz), strictly positive, and increasing on $(0, +\infty)$, yet
  $$
  M(\lambda, x) = \frac{\sqrt{u_\lambda(x)} - \sqrt{u(x)}}{u_\lambda(x) - u(x)} = \frac{1}{\sqrt{u_\lambda(x)} + \sqrt{u(x)}} \to +\infty
  $$
  whenever $u(x), u_\lambda(x) \to 0^+$ with $u_\lambda(x) \ne u(x)$.
- **Lean formalization**: Pointwise nonnegativity $M(\lambda, x) \ge 0$ on $H_\lambda$ holds under monotonicity of $f$ on $(0, +\infty)$ (`Papers.arxiv_2310_10440.nonlinDiffQuot_nonneg` in `Papers/arxiv_2310_10440/Defs.lean`), while uniform boundedness across all $\lambda > l$ and $x \in H_\lambda$ holds when $f$ is locally Lipschitz continuous on the closed half-line $[0, +\infty)$ (`Papers.arxiv_2310_10440.exists_bound_nonlinDiffQuot` in `Papers/arxiv_2310_10440/Defs.lean`). The counterexample for $f(s) = \sqrt{s}$ on $\Omega = (0, +\infty)$ is formalized in `Papers.arxiv_2310_10440.exists_unbounded_nonlinDiffQuot_sqrt`. Accordingly, Theorem 1.1 (`strictMonoOn_lastCoord_of_isIndefLogLaplacianSol`, `monoOn_lastCoord_of_isIndefLogLaplacianSol`) and Theorem 1.2 (`no_pos_bounded_indefLogLaplacianSol`) explicitly assume `LocallyLipschitzOn (Set.Ici 0) f`.

### 3. Boundary differentiability at limit contact points (Theorem 1.1, Step 2, Equations (32)–(35), Section 2)

- **Source statement**: In Step 2 of the proof of Theorem 1.1 (Section 2, Equations (32)–(35)), when the sequence of negative interior minima $x^k \in H_{\lambda_k}$ of $w_{\lambda_k}$ converges as $\lambda_k \downarrow \lambda_0$ to a point $x^0 \in \overline{H_{\lambda_0}} \cap T_{\lambda_0}$, the proof passes to the limit $\partial_{x_n} u((x^k)', x^k_n) \to \partial_{x_n} u(x^0)$ in Equation (32) to obtain $\partial_{x_n} u(x^0) = 0$ in Equation (33), and applies the mean value theorem to $u((x^k)', \cdot)$ in Equation (35) to conclude $w_{\lambda_k}(x^k) / \delta_k \to 0$.
- **Mathematical analysis**: In dimensions $n \ge 2$, the limit point $x^0 \in \overline{H_{\lambda_0}} \cap T_{\lambda_0}$ can lie on $\partial\Omega \cap T_{\lambda_0}$ (where $\varphi(x^0{}') = \lambda_0$), whereas the hypothesis $u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(\Omega) \cap C(\overline{\Omega})$ in Theorem 1.1 only specifies $C^{1,1}_{\mathrm{loc}}$ regularity in the interior $\Omega$. Differentiability of $u$ on $\partial\Omega$ and continuity of $Du$ on $\overline{\Omega}$ are consistent with the paper's standing assumption $u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ stated in Section 1.
- **Lean formalization**:
  - In dimension $n = 1$, $\Omega = (l, +\infty)$ and $T_{\lambda_0} = \{\lambda_0\} \subset \Omega$ for every $\lambda_0 > l$, so $x^0 = \lambda_0$ is strictly interior to $\Omega$ and $C^{1,1}_{\mathrm{loc}}(\Omega)$ automatically yields $C^1$ regularity near $x^0$.
  - In general dimension $n \ge 1$, `Papers.arxiv_2310_10440.reflectedDiff_pos_of_gt`, `strictMonoOn_lastCoord_of_isIndefLogLaplacianSol`, `monoOn_lastCoord_of_isIndefLogLaplacianSol`, and `no_pos_bounded_indefLogLaplacianSol` (`Papers/arxiv_2310_10440/Monotonicity.lean`) explicitly assume differentiability of $u$ on $\partial\Omega$ (`hu_bdry_diff`) and continuity of $Du$ on $\overline{\Omega}$ (`hu_fderiv_cont`), closing the limit arguments in Equations (32)–(35). Theorem 1.2 (`no_pos_bounded_indefLogLaplacianSol`) inherits these hypotheses and `LocallyLipschitzOn (Set.Ici 0) f` through Theorem 1.1, while `no_pos_bounded_indefLogLaplacianSol_of_mono` proves nonexistence from monotonicity without them.

### 4. Boundary estimate operator and upper-limit conventions (Lemma 2.2, Section 2)

- **Source statement**: Lemma 2.2 (Section 2) asserts that as $\lambda_k \downarrow \lambda_0 > l$ and negative minima $x^k \in H_{\lambda_k}$ converge to $x^0 \in \partial\Sigma_{\lambda_0}$ with $\delta_k = \lambda_k - x^k_n$, both $\limsup_{\delta_k \to 0} (-\Delta)^L w_{\lambda_k}(x^k) / \delta_k < 0$ and $\limsup_{\delta_k \to 0} L_\Delta w_{\lambda_k}(x^k) / \delta_k < 0$.
- **Mathematical & formalization analysis**:
  - **Dimension threshold vs. vanishing quotient for $L_\Delta$**: For the principal-value operator $(-\Delta)^L$, the boundary estimate holds unconditionally in every dimension $n \ge 1$. For the full operator $L_\Delta = (-\Delta)^L + \rho_n$, the final display of Lemma 2.2 uses $\rho_n w_{\lambda_k}(x^k) < 0$, which requires $\rho_n > 0$ and therefore holds automatically for $n \ge 2$ (`Papers.arxiv_2310_10440.boundary_estimate_logLaplacian_of_two_le`, taking `2 ≤ n`). In dimension $n = 1$, $\rho_1 = -2\gamma < 0$ makes $\rho_1 w_{\lambda_k}(x^k) > 0$; accordingly, the dimension-independent $L_\Delta$ theorems (`eventually_le_neg_logLaplacian_div`, `boundary_estimate_logLaplacian_ereal`, `boundary_estimate_logLaplacian`) hold for all $n \ge 1$ under the additional vanishing-quotient hypothesis $w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \to 0$ (which is precisely the limit established in Equation (35) during Step 2 of Theorem 1.1).
  - **`EReal`-valued vs. $\mathbb{R}$-valued `Filter.limsup`**: In Mathlib's conditionally complete lattice $\mathbb{R}$, `Filter.limsup` defaults to $0$ on sequences diverging to $-\infty$ (via `Real.sInf_univ`). Accordingly, `Papers/arxiv_2310_10440/BoundaryEstimate.lean` provides unconditional versions stated either as an eventual strict negative upper bound $\le c < 0$ (`eventually_le_neg_logLaplacianPV_div`, `eventually_le_neg_logLaplacian_div`) or via `EReal`-valued `Filter.limsup` (`boundary_estimate_logLaplacianPV_ereal`, `boundary_estimate_logLaplacian_ereal`), while the $\mathbb{R}$-valued `Filter.limsup` statements (`boundary_estimate_logLaplacianPV`, `boundary_estimate_logLaplacian`, `boundary_estimate_logLaplacian_of_two_le`) include the lower-coboundedness hypothesis `Filter.IsCoboundedUnder (· ≤ ·)`.

## Source & Attribution

- **Title**: *Monotonicity of positive solutions for an indefinite logarithmic Laplacian equation*
- **Author(s)**: Baiyu Liu, Shasha Xu
- **Copyright**: Copyright © 2023 Baiyu Liu, Shasha Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.10440 (`arXiv:2310.10440v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes monotonicity in the $x_n$-direction and nonexistence of positive bounded solutions $u \in L_0(\mathbb{R}^n) \cap C^{1,1}_{\mathrm{loc}}(\Omega) \cap C(\overline{\Omega})$ via the direct method of moving planes:

1. **Reflection calculus & antisymmetric maximum principle**: For hyperplanes $T_\lambda = \{x_n = \lambda\}$ ($\lambda > l = \inf_{\mathbb{R}^{n-1}} \varphi$), the reflected difference $w_\lambda(x) = u(x', 2\lambda - x_n) - u(x', x_n)$ is antisymmetric across $T_\lambda$ and satisfies the linear differential inequality $L_\Delta w_\lambda(x) \ge a(x_n) M(\lambda, x) w_\lambda(x)$ on the sublevel slice $H_\lambda = \{x \in \Omega \mid x_n < \lambda\}$. Under monotonicity and sub-logarithmic boundary behavior of $a$ near $l$ together with positivity and local Lipschitz monotonicity of $f$, $w_\lambda$ obeys a strong maximum principle on $H_\lambda$.
2. **Moving-planes boundary estimate**: When a sequence of reflection levels $\lambda_k \downarrow \lambda_0 > l$ admits negative interior minima $x^k \in H_{\lambda_k}$ of $w_{\lambda_k}$ converging to $x^0 \in \partial\Sigma_{\lambda_0}$, the logarithmic blow-up of the reflected singular kernel forces $\limsup_{k \to \infty} (-\Delta)^L w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) < 0$ (and likewise for $L_\Delta w_{\lambda_k}(x^k) / (\lambda_k - x^k_n)$).
3. **Monotonicity along $x_n$**: Combining the antisymmetric strong maximum principle with the boundary estimate initiates the moving-planes procedure for $\lambda$ near $l$ and extends it to all $\lambda > l$, proving that every positive bounded solution is monotone nondecreasing in $x_n$.
4. **Unit-ball strong maximum principle & nonexistence**: When additionally $a(t) \to +\infty$ as $t \to +\infty$, testing the equation against a radial quadratic barrier on shifted unit balls $B_1(R e_n) \subset \Omega$ via Green-type integration by parts shows that no monotone positive bounded solution can exist.

## Module Layout

### Paper Modules (`Papers/arxiv_2310_10440/`)

- [`Papers/arxiv_2310_10440.lean`](Papers/arxiv_2310_10440/): Umbrella module re-exporting all five formalization modules.
- [`Papers/arxiv_2310_10440/Defs.lean`](Papers/arxiv_2310_10440/Defs.lean): Dirichlet problem predicate (`IsIndefLogLaplacianSol`), structural hypotheses (i)–(iv) (`HasMonotoneCoeff`, `HasSublogBoundaryCoeff`, `HasPosMonotoneNonlin`, `HasCoerciveCoeff`), reflection operations (`reflectedFn`, `reflectedDiff`, `nonlinDiffQuot`), reflection equivariance of $(-\Delta)^L$ and $L_\Delta$, regularity preservation, boundedness and the $f(s) = \sqrt{s}$ counterexample (`exists_bound_nonlinDiffQuot`, `exists_unbounded_nonlinDiffQuot_sqrt`), and the differential inequality `le_logLaplacian_reflectedDiff`.
- [`Papers/arxiv_2310_10440/AntisymmetricSMP.lean`](Papers/arxiv_2310_10440/AntisymmetricSMP.lean): Strong maximum principle for antisymmetric functions (`strong_max_principle_antisymmetric`) and minimum-point singular integral upper bounds (`logLaplacianPV_le_of_isMinOn_antisymmetric`, `logLaplacianPV_le_of_isMinOn_antisymmetric_ball`, `logLaplacianPV_le_of_isMinOn_antisymmetric_small_height`).
- [`Papers/arxiv_2310_10440/BoundaryEstimate.lean`](Papers/arxiv_2310_10440/BoundaryEstimate.lean): Logarithmic blow-up estimate for the reflected singular kernel (`exists_const_reflected_kernel_log_bound`) and asymptotic boundary estimates for negative minima approaching $T_{\lambda_0}$ (`eventually_le_neg_logLaplacianPV_div`, `boundary_estimate_logLaplacianPV_ereal`, `boundary_estimate_logLaplacianPV`, `eventually_le_neg_logLaplacian_div`, `boundary_estimate_logLaplacian_ereal`, `boundary_estimate_logLaplacian`, `boundary_estimate_logLaplacian_of_two_le`).
- [`Papers/arxiv_2310_10440/Monotonicity.lean`](Papers/arxiv_2310_10440/Monotonicity.lean): Small-height starting step (`reflectedDiff_nonneg_of_lt_add`), full moving-planes positivity (`reflectedDiff_pos_of_gt`), monotonicity of positive bounded solutions along the $x_n$-direction (`strictMonoOn_lastCoord_of_isIndefLogLaplacianSol`, `monoOn_lastCoord_of_isIndefLogLaplacianSol`), and unconditional nonexistence under coercivity (`no_pos_bounded_indefLogLaplacianSol`).
- [`Papers/arxiv_2310_10440/Nonexistence.lean`](Papers/arxiv_2310_10440/Nonexistence.lean): Unit-ball strong maximum principle for $n \ge 2$ (`unitBall_strong_max_principle`), dimension $n = 1$ counterexample (`unitBall_strong_max_principle_counterexample_dim_one`), Remark 3.2 bounded-domain and principal-value maximum principles (`boundedDomain_strong_max_principle`, `unitBall_pv_strong_max_principle`), and nonexistence of monotone positive bounded solutions (`no_pos_bounded_indefLogLaplacianSol_of_mono`).

### Shared Logarithmic Laplacian Modules (`PaperLib/Analysis/PDE/LogarithmicLaplacian/`)

- `PaperLib/Analysis/PDE/LogarithmicLaplacian/Defs.lean`: Dimensional constants $C_n$ and $\rho_n$ (including $\rho_1 = -2\gamma < 0$ and $\rho_n > 0$ for $n \ge 2$), weighted tail space $L_0(\mathbb{R}^n)$, local $C^{1,1}$ predicate, principal-value operator $(-\Delta)^L$, full operator $L_\Delta$, linearity, and affine isometry equivariance.
- `PaperLib/Analysis/PDE/LogarithmicLaplacian/Epigraph.lean`: Coordinate splitting $\mathbb{R}^n \simeq \mathbb{R}^{n-1} \times \mathbb{R}$, hyperplane reflections across $\{x_n = \lambda\}$, Lipschitz coercive epigraphs $\Omega_\varphi$, sublevel slices $H_\lambda$, reflected gap and exterior sets $A_\lambda, D_\lambda$, and asymptotic interior balls $B_r(R e_n) \subset \Omega_\varphi$.
- `PaperLib/Analysis/PDE/LogarithmicLaplacian/MaximumPrinciple.lean`: Bounded-domain and unit-ball strong maximum principles for $(-\Delta)^L$ ($n \ge 1$) and $L_\Delta$ ($n \ge 2$), plus the $n = 1$ unit-ball counterexample for $L_\Delta$.
- `PaperLib/Analysis/PDE/LogarithmicLaplacian/Scaling.lean`: Radial inverse-power annulus formulas, logarithmic scaling laws under dilations, and Green-type integration by parts on balls.

## Theorem Correspondence

| Source Reference (`arXiv:2310.10440v1`) | Lean Module & Declaration(s) | Notes |
|:--- |:--- |:--- |
| **Theorem 1.1** (Section 1; proof in Section 2, Eqs. (26)–(35)) | `Papers/arxiv_2310_10440/Monotonicity.lean`: `strictMonoOn_lastCoord_of_isIndefLogLaplacianSol`, `monoOn_lastCoord_of_isIndefLogLaplacianSol` | Strict and weak monotonicity of positive bounded solutions along $x_n$ under conditions (i)–(iii); see `## Formalization Notes` §2–§3 regarding local Lipschitz continuity of $f$ on $[0, +\infty)$ and boundary $C^1$ regularity on $\partial\Omega \cap T_{\lambda_0}$. |
| **Theorem 1.2** (Section 1; proof in Section 3, Eqs. (40)–(41)) | `Papers/arxiv_2310_10440/Monotonicity.lean`: `no_pos_bounded_indefLogLaplacianSol`; `Papers/arxiv_2310_10440/Nonexistence.lean`: `no_pos_bounded_indefLogLaplacianSol_of_mono` | Nonexistence of positive bounded solutions under conditions (i)–(iv) combining Theorem 1.1 with radial quadratic barrier testing on shifted balls $B_1(R e_n) \subset \Omega$ (for all $n \ge 1$); see `## Formalization Notes` §1–§3. |
| **Lemma 2.1** (Section 2, Eqs. (11)–(16)) | `Papers/arxiv_2310_10440/AntisymmetricSMP.lean`: `strong_max_principle_antisymmetric` | Strong maximum principle for antisymmetric functions on sublevel epigraph slices $H_\lambda$ ($n \ge 1$). |
| **Lemma 2.2** (Section 2, Eqs. (17)–(25)) | `Papers/arxiv_2310_10440/BoundaryEstimate.lean`: `eventually_le_neg_logLaplacianPV_div`, `boundary_estimate_logLaplacianPV_ereal`, `boundary_estimate_logLaplacianPV`, `eventually_le_neg_logLaplacian_div`, `boundary_estimate_logLaplacian_ereal`, `boundary_estimate_logLaplacian`, `boundary_estimate_logLaplacian_of_two_le` | Negative asymptotic upper bound on $(-\Delta)^L w_{\lambda_k}(x^k) / \delta_k$ and $L_\Delta w_{\lambda_k}(x^k) / \delta_k$ as $\lambda_k \downarrow \lambda_0$ and $x^k \to x^0 \in \partial\Sigma_{\lambda_0}$; see `## Formalization Notes` §4 regarding the $2 \le n$, vanishing-quotient, and `IsCoboundedUnder` conditions. |
| **Proposition 3.1** (Section 3, Eqs. (36)–(39)) | `Papers/arxiv_2310_10440/Nonexistence.lean`: `unitBall_strong_max_principle`, `unitBall_strong_max_principle_counterexample_dim_one` | Strong maximum principle for $L_\Delta$ on $B_1(R e_n)$ holds for all $n \ge 2$ and fails for $n = 1$ ($\rho_1 = -2\gamma < 0$); see `## Formalization Notes` §1. |
| **Remark 3.2** (Section 3) | `Papers/arxiv_2310_10440/Nonexistence.lean`: `boundedDomain_strong_max_principle`, `unitBall_pv_strong_max_principle` | Strong maximum principle for $L_\Delta$ on bounded open domains under the kernel-balance condition (with dimensional constant $C_n$), and for $(-\Delta)^L$ on unit balls in every dimension $n \ge 1$; see `## Formalization Notes` §1. |

## Mathematical Scope & Verification

- **Axioms**: Every theorem in this formalization is proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry` placeholders.
- **Statement refinements**: Four mathematical and technical refinements made during formalization—concerning the dimension threshold $n \ge 2$ in Proposition 3.1 (together with a formalized counterexample in dimension $n = 1$), local Lipschitz regularity of $f$ up to $0$ for uniform boundedness of $M(\lambda, x)$ near $\partial\Omega$, boundary differentiability at contact points $x^0 \in \partial\Omega \cap T_{\lambda_0}$ in Step 2 of Theorem 1.1, and the $n \ge 2$ / vanishing-quotient / `IsCoboundedUnder` conditions in Lemma 2.2—are documented with exact source references in `## Formalization Notes`.
