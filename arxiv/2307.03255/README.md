# Formalization of *Some remarks on the solution of the cell growth equation* (`arXiv:2307.03255v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. R. Mirotin, *Some remarks on the solution of the cell growth equation* (`arXiv:2307.03255v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms and zero conditional conjecture hypotheses.

## Formalization Notes

The notes below record two minor statement discrepancies encountered when formalizing Section 2 of A. R. Mirotin, *Some remarks on the solution of the cell growth equation* (`arXiv:2307.03255v1`, `main.tex`), together with their repaired Lean 4 statements and smooth probability-density counterexamples in `Papers/arxiv_2307_03255/ExistenceUniqueness.lean`.

---

### 1. Section 2, Theorem 2.1 on $C_{\mathrm{ub}}(\mathbb{R})$ (`arXiv:2307.03255v1`, `main.tex` lines 181–185): Corner Compatibility $n_0(0) = 0$

#### Source statement
In Section 2 (`main.tex`, lines 109–110 and 140), the text sets $n_0(x) = 0$ for $x \le 0$ (and $u_0(x) = n_0(x)$ for $x \in \mathbb{R}_+$, $u_0(x) = 0$ for $x < 0$). Theorem 2.1 (`main.tex`, lines 181–185) then summarizes:

> Let $X = L^p(\mathbb{R})$, $1 \le p < \infty$, or $X = C_{\mathrm{ub}}(\mathbb{R})$. Let $n_0 \in X$ be non-negative. Then formula `(2.9)` presents a non-negative solution $u$ to the initial–boundary value problem `(2.2)`, `(2.3)`, `(2.4)` such that $u(\cdot, t) \in X$ for $t \ge 0$. Moreover, this solution is unique and the estimate `(2.11)` holds.

Here `(2.3)` is $u(x, 0) = n_0(x)$ for $x \ge 0$ and `(2.4)` is $u(0, t) = 0$ for $t \ge 0$.

#### Discrepancy on $C_{\mathrm{ub}}(\mathbb{R})$
On $X = L^p(\mathbb{R})$ ($1 \le p < \infty$), the singleton $\{0\}$ has Lebesgue measure zero, so the zero cutoff `u₀ = lpZeroNonposCLM p n₀` belongs to $L^p(\mathbb{R})$ for every non-negative $n_0 \in L^p(\mathbb{R})$ without any pointwise restriction (`cellGrowth_existence_uniqueness_lp`).

On $X = C_{\mathrm{ub}}(\mathbb{R})$, elements are continuous functions with well-defined pointwise values. Evaluating the initial condition $u(x, 0) = n_0(x)$ ($x \ge 0$) and the boundary condition $u(0, t) = 0$ ($t \ge 0$) simultaneously at $(x, t) = (0, 0)$ forces $n_0(0) = u(0, 0) = 0$; likewise, extending $n_0|_{[0, \infty)}$ by $0$ on $(-\infty, 0)$ yields a continuous function at $x = 0$ if and only if $n_0(0) = 0$.

#### Formalization and counterexample
- **Amended theorems**:
  - `Papers.arxiv_2307_03255.cellGrowth_existence_uniqueness_buc` proves Theorem 2.1 on $C_{\mathrm{ub}}(\mathbb{R})$ for every non-negative $u_0 \in C_{\mathrm{ub}}(\mathbb{R})$ vanishing on $(-\infty, 0]$ (`u₀ ∈ bucSupportIciZeroSubmodule`).
  - `Papers.arxiv_2307_03255.cellGrowth_existence_uniqueness_buc_of_apply_zero` proves Theorem 2.1 for any non-negative $n_0 \in C_{\mathrm{ub}}(\mathbb{R})$ satisfying $n_0(0) = 0$, via the continuous clamping extension `bucZeroNonpos n₀` ($x \mapsto n_0(\max(x, 0))$).
  - For classical solutions $n_0 \in D(A) \cap C_{\mathrm{ub}}(\mathbb{R})$ vanishing on $(-\infty, 0]$, `isTransformedIBVPSolution_bucSolution` and `isCellGrowthIBVPSolution_gaugeTransform_bucSolution` also establish classical pointwise PDE solvability of `(2.2)`–`(2.4)` and `(1.1)`–`(1.3)`.
- **Counterexample (`Papers.arxiv_2307_03255.exists_buc_probDensity_incompatible_at_zero`)**: Exhibits a smooth compactly supported non-negative probability density $n_0 \in C^1_{\mathrm{ub}}(\mathbb{R})$ with $\int_{\mathbb{R}} n_0(x)\,dx = 1$ and $n_0(0) = 75/4 > 0$ for which the half-line zero cutoff $x \mapsto \mathbf{1}_{[0, \infty)}(x) n_0(x)$ is discontinuous at $0$ and no function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies both $u(x, 0) = n_0(x)$ ($x \ge 0$) and $u(0, t) = 0$ ($t \ge 0$).

---

### 2. Section 2, Remark 1 (`arXiv:2307.03255v1`, `main.tex` lines 187–194): Missing $\|u_0\|_X$ Factor in the Dyson–Phillips Remainder Bound

#### Source statement
Remark 1 (`main.tex`, lines 187–194) cites `(13.2.6)` of E. Hille and R. S. Phillips, *Functional Analysis and Semi-Groups* (1957), and writes for the vector-valued solution $u(\cdot, t) = S(t) u_0$ in $X$:

$$\left\|u(\cdot, t) - \sum_{k=0}^n S_k(t) u_0\right\|_X \le \|\mathcal{H}\|_{X \to X}^{n+1} t^{n+1} \frac{e^{t \|\mathcal{H}\|_{X \to X}}}{(n+1)!}.$$

#### Discrepancy for general $\|u_0\|_X \ne 1$
Equation `(13.2.6)` of Hille and Phillips bounds the operator norm $\left\|S(t) - \sum_{k=0}^n S_k(t)\right\|_{X \to X}$. Applying that operator estimate to an initial vector $u_0 \in X$ introduces a factor of $\|u_0\|_X$ on the right-hand side. When $X = L^1(\mathbb{R})$ and $u_0 \ge 0$ is a probability density ($\int_{\mathbb{R}} u_0(x)\,dx = 1$), one has $\|u_0\|_{L^1} = 1$, so the unscaled inequality holds as written. On $X = C_{\mathrm{ub}}(\mathbb{R})$ (or $L^p(\mathbb{R})$ for $1 < p < \infty$), however, a smooth non-negative probability density supported in $(0, \infty)$ with $\int_0^\infty n_0(x)\,dx = 1$ can have $\|n_0\|_X > 1$ and violate the unscaled bound.

#### Formalization and counterexample
- **Amended and unit-mass theorems**:
  - `Papers.arxiv_2307_03255.norm_lpSolution_sub_sum_lpDysonTerm_le` and `Papers.arxiv_2307_03255.norm_bucSolution_sub_sum_bucDysonTerm_le` prove the truncation bound with the factor $\|u_0\|_X$ for all $u_0 \in L^p(\mathbb{R})$ ($1 \le p < \infty$) and all $u_0 \in C_{\mathrm{ub}}(\mathbb{R})$, respectively.
  - `Papers.arxiv_2307_03255.norm_l1Solution_sub_sum_lpDysonTerm_le_of_integral_eq_one` proves the verbatim unscaled inequality on $L^1(\mathbb{R})$ whenever $u_0 \ge 0$ satisfies $\int_{\mathbb{R}} u_0(x)\,dx = 1$.
- **Counterexample (`Papers.arxiv_2307_03255.exists_buc_probDensity_remark_remainder_counterexample`)**: At $g = 1 > 0$, $\mu = 1 > 0$, $b = 1 > 0$, $\alpha = 2 > 1$, exhibits a compactly supported non-negative probability density $n_0 \in C^1_{\mathrm{ub}}(\mathbb{R})$ supported in $[1, 11/10] \subset (0, \infty)$ satisfying $\int_{\mathbb{R}} n_0(x)\,dx = \int_0^\infty n_0(x)\,dx = 1$, $n_0(0) = 0$, and classical IBVP solvability of `(1.1)`–`(1.3)`, together with $t = 1/1000 > 0$, for which at truncation order $n = 0$:
  $$\|\mathcal{H}\|_{C_{\mathrm{ub}} \to C_{\mathrm{ub}}} \, t \, e^{t \|\mathcal{H}\|_{C_{\mathrm{ub}} \to C_{\mathrm{ub}}}} < \|u(\cdot, t) - S_0(t) n_0\|_{C_{\mathrm{ub}}}.$$

## Source & Attribution

- **Title**: *Some remarks on the solution of the cell growth equation*
- **Author(s)**: Adolf Mirotin
- **Copyright**: Copyright © 2023 Adolf Mirotin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03255 (`arXiv:2307.03255v1`); DOI: https://doi.org/10.1098/rspa.2023.0534; *Proceedings of the Royal Society A* **479** (2023), 20230534.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, operator semigroup constructions, Dyson–Phillips series representations, positivity and support invariance results, norm and truncation estimates, existence and uniqueness theorems, and large-time Cesàro and resolvent asymptotics in `arXiv:2307.03255v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Initial–boundary value formulation, exponential gauge change, and whole-line zero extension (`Papers/arxiv_2307_03255/ChangeOfVariables.lean`)**:
   - Classical solutions on $[0, \infty) \times [0, \infty)$ to the pantograph cell growth equation
     $$\frac{\partial n(x, t)}{\partial t} + g \frac{\partial n(x, t)}{\partial x} = b \alpha^2 n(\alpha x, t) - (b + \mu) n(x, t)$$
     with $n(x, 0) = n_0(x)$ and $n(0, t) = 0$ (`IsCellGrowthIBVPSolution`).
   - Equivalence under $n(x, t) = e^{-(b + \mu) t} u(x, t)$ (`gaugeTransform`, `isCellGrowthIBVPSolution_gaugeTransform_iff`) with the transformed problem $\partial_t u = -g \partial_x u + b \alpha^2 u(\alpha x, t)$, $u(x, 0) = n_0(x)$, $u(0, t) = 0$ (`IsTransformedIBVPSolution`).
   - Zero extension across $x = 0$ (`extendZeroNonpos`, `extendSolZeroNonpos`), automatic boundary spatial derivative vanishing $\partial_x^+ u(0, t) = 0$ when $g \ne 0$ (`hasDerivWithinAt_zero_at_boundary_of_isTransformedIBVPSolution`), equivalence with the whole-line Cauchy problem (`IsWholeLineCauchySolution`, `isWholeLineCauchySolution_extendSolZeroNonpos`), and sharpness of the hypotheses $g \ne 0$ and $\alpha \ge 0$ (`not_isWholeLineCauchySolution_extendSolZeroNonpos_zero_growth`, `not_isWholeLineCauchySolution_extendSolZeroNonpos_neg_alpha`).

2. **Bounded perturbation of shift $C_0$-groups, Dyson–Phillips series, existence, uniqueness, and remainder bounds (`Papers/arxiv_2307_03255/ExistenceUniqueness.lean`)**:
   - Canonical Banach-space carriers $X = L^p(\mathbb{R})$ ($1 \le p < \infty$, `MeasureTheory.Lp ℝ p volume`) and $X = C_{\mathrm{ub}}(\mathbb{R})$ (`OperatorSemigroup.BoundedUniformContinuousFun`).
   - Isometric right-shift $C_0$-groups $(S_0(t) f)(x) = f(x - g t)$ with generator $-g \frac{d}{dx}$ (including Footnote 1 characterizing $D(A)$ on $L^p(\mathbb{R})$ via locally absolutely continuous representatives with derivative in $L^p(\mathbb{R})$) and bounded pantograph operators $(\mathcal{H} f)(x) = b \alpha^2 f(\alpha x)$ with exact operator norms $\|\mathcal{H}\|_{L^p \to L^p} = |b| \alpha^{2 - 1/p}$, $\|\mathcal{H}\|_{L^1 \to L^1} = b \alpha$ ($b \ge 0$), and $\|\mathcal{H}\|_{C_{\mathrm{ub}} \to C_{\mathrm{ub}}} = |b| \alpha^2$.
   - Perturbed $C_0$-groups $S(t)$ generated by $G = -g \frac{d}{dx} + \mathcal{H}$, classical and mild Cauchy problem existence and uniqueness, Dyson–Phillips series $S(t) = \sum_{n=0}^\infty S_n(t)$ with recursive Bochner integrals $S_{n+1}(t) = \int_0^t S_0(t - s) \mathcal{H} S_n(s)\,ds$ and bounds $\|S_n(t)\| \le \|\mathcal{H}\|^n t^n / n!$, preservation of non-negativity and $(-\infty, 0]$-vanishing support, exponential growth estimates $\|u(\cdot, t)\|_X \le e^{t \|\mathcal{H}\|} \|u_0\|_X$ (specializing to $e^{b \alpha t} \|u_0\|_{L^1}$ on $L^1(\mathbb{R})$ and $|u(x, t)| \le e^{b \alpha^2 t} \sup_{\mathbb{R}_+} |u_0|$ on $C_{\mathrm{ub}}(\mathbb{R})$), main existence/uniqueness theorems (`cellGrowth_existence_uniqueness_lp`, `cellGrowth_existence_uniqueness_buc`, `cellGrowth_existence_uniqueness_buc_of_apply_zero`), and Dyson–Phillips remainder bounds (`norm_lpSolution_sub_sum_lpDysonTerm_le`, `norm_l1Solution_sub_sum_lpDysonTerm_le_of_integral_eq_one`, `norm_bucSolution_sub_sum_bucDysonTerm_le`).
   - See `## Formalization Notes` for formalization notes on corner compatibility $n_0(0) = 0$ on $C_{\mathrm{ub}}(\mathbb{R})$ and the $\|u_0\|_X$ scaling factor in Remark 1.

3. **Large-time Cesàro and resolvent asymptotics (`Papers/arxiv_2307_03255/Asymptotics.lean`)**:
   - Vector-valued Cesàro averages and Cesàro convergence $C\text{-}\lim_{t \to \infty} f(t) = y$ on $L^1_{\mathrm{loc}}(\mathbb{R}_+, X)$ (`cesaroMean`, `HasCesaroLimit`).
   - Rescaled contraction $C_0$-semigroup $T(t) = e^{-b \alpha t} S(t)$ on $L^1(\mathbb{R})$ with generator $B = G - b \alpha I$ satisfying Arendt et al. condition `(4.5)` (`l1CellGrowthShiftedGenerator_arendt_bound`), Cesàro asymptotics $C\text{-}\lim_{t \to \infty} e^{-b \alpha t} u(\cdot, t) = y$, and Abel resolvent limits $y = \lim_{\lambda \downarrow 0} \lambda R(\lambda, G - b \alpha I) u_0 = \lim_{\lambda \downarrow 0} \lambda R(\lambda + b \alpha, G) u_0$ for $u_0 \in \mathrm{Ker}\, B + \overline{\mathrm{Ran}\, B}$ (`l1_cellGrowth_cesaro_resolvent_asymptotics`), together with mass conservation $\int_{\mathbb{R}} y = \int_{\mathbb{R}} u_0$ (`l1_cellGrowth_asymptotic_integral_eq`).
   - General Banach-space exponential-shift asymptotics (`semigroup_expShift_cesaro_resolvent_asymptotics`) and specializations to $L^p(\mathbb{R})$ (`lp_cellGrowth_cesaro_resolvent_asymptotics`) and $C_{\mathrm{ub}}(\mathbb{R})$ (`buc_cellGrowth_cesaro_resolvent_asymptotics`), plus the non-zero Hall–Wake Dirichlet-series steady-state eigenfunction in $\mathrm{Ker}(G - b \alpha I)$ (`hallWakeEigenfunction`, `hallWakeEigenfunction_mem_ker`, `exists_l1_intended_domain_asymptotics_witness`).

## Reusable Semigroup Infrastructure (`PaperLib/Analysis/Semigroups/`)

- `PaperLib/Analysis/Semigroups/DysonPhillips.lean`: Dyson–Phillips recursive operators `S₀.dysonPhillipsTerm H n t`, factorial bounds, operator-norm series convergence to the bounded-perturbation semigroup, truncation error bounds, closed convex-cone and submodule invariance, bounded perturbations of $C_0$-groups `U.perturb H`, and exponential-shift resolvent identities (`StronglyContinuousSemigroup.generator_expShift_resolvent_eq`, `StronglyContinuousSemigroup.resolvent_expShift_eq`, `StronglyContinuousSemigroup.resolventFun_expShift_eq`).
- `PaperLib/Analysis/Semigroups/TranslationGroup.lean`: Isometric shift $C_0$-groups `lpShiftGroup` on $L^p(\mathbb{R})$ ($1 \le p < \infty$, with locally absolutely continuous generator domain characterization `mem_lpShiftGroup_domain_iff`) and `bucShiftGroup` on $C_{\mathrm{ub}}(\mathbb{R})$ (with $C^1_{\mathrm{ub}}$ generator domain characterization `mem_bucShiftGroup_domain_iff`), together with dilation operators `lpScaleCLM` and `bucScaleCLM` and closed positivity/support cones.

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2307.03255v1`) | Module (`Papers.arxiv_2307_03255`) | Main Declarations |
|:--- |:--- |:--- |
| §1, `(1.1)`–`(1.3)` | `ChangeOfVariables` | `IsCellGrowthIBVPSolution` |
| §2, `(2.1)`–`(2.4)` & zero extension | `ChangeOfVariables` | `gaugeTransform`, `IsTransformedIBVPSolution`, `isCellGrowthIBVPSolution_gaugeTransform_iff`, `extendZeroNonpos`, `extendSolZeroNonpos`, `hasDerivWithinAt_zero_at_boundary_of_isTransformedIBVPSolution`, `IsWholeLineCauchySolution`, `isWholeLineCauchySolution_extendSolZeroNonpos` |
| §2, $\mathcal{H}$, $G = -g\frac{d}{dx} + \mathcal{H}$, Footnote 1 | `ExistenceUniqueness` | `lpPantographOp`, `norm_lpPantographOp`, `norm_l1PantographOp`, `lpCellGrowthGroup`, `mem_lpCellGrowthGroup_domain_iff`, `lpCellGrowthGroup_generator_apply`, `bucPantographOp`, `norm_bucPantographOp`, `bucCellGrowthGroup`, `mem_bucCellGrowthGroup_domain_iff`, `bucCellGrowthGroup_generator_apply` |
| §2, `(2.5)`–`(2.9)` | `ExistenceUniqueness` | `lpSolution`, `isClassicalSolution_lpSolution`, `lpSolution_eq_of_isClassicalSolution`, `isMildSolution_lpSolution`, `lpSolution_eq_of_isMildSolution`, `lpDysonTerm`, `lpDysonTerm_succ_apply`, `norm_lpDysonTerm_le`, `lpCellGrowthGroup_eq_tsum_lpDysonTerm`, `lpSolution_eq_tsum_lpDysonTerm`, `bucSolution`, `bucDysonTerm`, `bucSolution_val_eq_tsum` |
| §2, Positivity & `(2.10)`–`(2.11)`, $L^1$ & $C_{\mathrm{ub}}$ bounds | `ExistenceUniqueness` | `lpSolution_mem_lpNonnegCone`, `lpSolution_mem_lpSupportIciZeroSubmodule`, `norm_lpSolution_le`, `norm_l1Solution_le`, `bucSolution_mem_bucNonnegCone`, `bucSolution_zero_val_eq_zero`, `abs_bucSolution_val_le_exp_mul_sSup_Ici` |
| §2, Theorem 2.1 | `ExistenceUniqueness` | `cellGrowth_existence_uniqueness_lp`, `cellGrowth_existence_uniqueness_buc`, `cellGrowth_existence_uniqueness_buc_of_apply_zero`, `exists_buc_probDensity_incompatible_at_zero` |
| §2, Remark 1 | `ExistenceUniqueness` | `norm_lpSolution_sub_sum_lpDysonTerm_le`, `norm_l1Solution_sub_sum_lpDysonTerm_le_of_integral_eq_one`, `norm_bucSolution_sub_sum_bucDysonTerm_le`, `exists_buc_probDensity_remark_remainder_counterexample` |
| §3, Cesàro convergence & Arendt `(4.5)` | `Asymptotics` | `cesaroMean`, `HasCesaroLimit`, `hasCesaroLimit_realOperator_iff`, `l1CellGrowthRescaledSemigroup`, `l1CellGrowthShiftedGenerator`, `l1CellGrowthShiftedGenerator_arendt_bound` |
| §3, $L^1(\mathbb{R})$ Cesàro & resolvent asymptotics | `Asymptotics` | `l1_cellGrowth_cesaro_resolvent_asymptotics`, `l1_originalCellGrowth_cesaro_asymptotics`, `l1_cellGrowth_asymptotic_integral_eq`, `hallWakeEigenfunction`, `hallWakeEigenfunction_mem_ker`, `exists_l1_intended_domain_asymptotics_witness` |
| §3, Concluding `mutatis mutandis` paragraph | `Asymptotics` | `semigroup_expShift_cesaro_resolvent_asymptotics`, `lp_cellGrowth_cesaro_resolvent_asymptotics`, `buc_cellGrowth_cesaro_resolvent_asymptotics` |
