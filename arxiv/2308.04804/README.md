# Periodic Optimal Control of a Plug Flow Reactor Model with an Isoperimetric Constraint

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`module` system) of:

- **Authors**: Yevgeniia Yevgenieva, Alexander Zuyev, Peter Benner, Andreas Seidel-Morgenstern
- **Title**: *Periodic optimal control of a plug flow reactor model with an isoperimetric constraint*
- **Publication**: *Journal of Optimization Theory and Applications* (2024), DOI: `10.1007/s10957-024-02439-w`
- **Source**: `arXiv:2308.04804` (`main.tex` and `perc1.tikz`)
- **Lean Umbrella**: `Papers.arxiv_2308_04804`

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled LaTeX source `main.tex` (with `perc1.tikz`) for *Periodic optimal control of a plug flow reactor model with an isoperimetric constraint* (`arXiv:2308.04804`, *Journal of Optimization Theory and Applications*, 2024, `DOI: 10.1007/s10957-024-02439-w`) and formal verification in Lean 4. Every discrepancy below is accompanied by a compiling Lean counterexample on the paper's actual PDE/control definitions together with the repaired Lean statement.

---

### 1. Reaction-term sign in the weak integral identities

- **Source location**: `main.tex` (`arXiv:2308.04804v1`), Section 2 (Equation (2.6), lines 130–134) and Section 3 (lines 395–399).
- **Note**: For smooth compactly supported test functions $\varphi \in C_0^\infty(\Omega)$, the compiled source writes
  $$\int_\Omega \left(C_A \frac{\partial \varphi}{\partial t} + v C_A \frac{\partial \varphi}{\partial x} + k C_A^n \varphi\right)\,dx\,dt = 0.$$
  Integrating the PDE $\partial_t C_A + v \partial_x C_A + k C_A^n = 0$ against $\varphi$ changes the sign of the derivative terms via integration by parts while preserving the sign of $+k C_A^n \varphi$, yielding
  $$\int_\Omega \left(C_A \frac{\partial \varphi}{\partial t} + v(t) C_A \frac{\partial \varphi}{\partial x} - k C_A^n \varphi\right)\,dx\,dt = 0.$$
  Because $k > 0$, $C_A > 0$, and non-zero nonnegative test functions exist, the printed `+ k C_A^n \varphi` integral is strictly positive rather than zero.
- **Lean counterexamples**:
  - `Papers.arxiv_2308_04804.PlugFlowReactor.erratum_ii1_printed_sign_disproof` in `Papers/arxiv_2308_04804/SingleInputModel.lean` (constant flow $L = v = k = n = \tau = 1$, $c_0 \equiv 1 \in \mathcal{U}_1$, smooth compactly supported product bump $\varphi$).
  - `Papers.arxiv_2308_04804.PlugFlowReactor.erratum_section3_weak_sign_disproof` in `Papers/arxiv_2308_04804/FlowCharacteristic.lean` (non-constant $1$-periodic flow $v(t) = 1 + \frac{1}{2}\sin(2\pi t) \in [1/2, 3/2]$ with $\int_0^1 v = 1$, $c_0 \equiv 1$, $k = n = 1$).
- **Amended theorems**: `Papers.arxiv_2308_04804.PlugFlowReactor.pfrSol1_weak_eq_zero` (`SingleInputModel.lean`) and `Papers.arxiv_2308_04804.PlugFlowReactor.pfrSol2_weak_eq_zero` (`FlowCharacteristic.lean`).

---

### 2. Sublinear weak-solution non-extinction domain and strict Jensen inequality

- **Source location**: `main.tex` (`arXiv:2308.04804v1`), Section 2, lines 130–134 and Theorem 2.1, part 2 (lines 156, 301–305).
- **Discrepancies**:
  1. Line 130 asserts without qualification that formulas (2.3)–(2.4) define weak solutions $C_A : \Omega \to \mathbb{R}$ for every $C_{A_0} \in \mathcal{U}_\tau$. When $0 < n < 1$, however, if the non-extinction condition $C_{\min} > \left(\frac{v}{k L (1-n)}\right)^{-1/(1-n)}$ (`NonExtinct`) does not hold, the characteristic power base $C_{A_0}(t - x/v)^{-(n-1)} + \frac{k(n-1)}{v} x$ drops below zero before the outlet $x = L$, and the real-power expression fails to satisfy the weak PDE identity.
  2. In the proof of Theorem 2.1, part 2 (lines 301–305; with $0 < n < 1$ from lines 104 and 156 making $\Phi$ strictly convex under `NonExtinct`), line 303 prints strict inequality $<$ in Jensen's inequality for every $C_{A_0}$, even though the admissible steady-state control $C_{A_0}(t) \equiv \overline{C}$ yields equality (strict optimality holds iff $C_{A_0}$ is not a.e. equal to $\overline{C}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2308_04804.PlugFlowReactor.extinct_sol1_sublinear_disproof` in `Papers/arxiv_2308_04804/SingleInputModel.lean` (admissible constant control $c_0 \equiv 1$ with $n = 1/2$, $k = 4$, $v = 1$, $L = 1$: `NonExtinct` fails, the characteristic base $1 - 2x$ is strictly negative on $(1/2, 1]$, and the weak PDE integral over $\Omega$ against a smooth bump supported in $(1/2, 1) \times \mathbb{R}$ is strictly negative).
  - `Papers.arxiv_2308_04804.PlugFlowReactor.erratum_th1_part2_jensen_steady_disproof` in `Papers/arxiv_2308_04804/SingleInputModel.lean` ($L = v = k = \tau = 1$, $n = 1/2$, $c_{\min} = 1$, $c_{\max} = 3$, $\overline{C} = 2$: the steady-state control $c_0 \equiv 2 \in \mathcal{U}_1$ satisfies non-extinction and achieves equality `(1 / 1) ∫₀¹ Φ(2) dt = Φ(2)` rather than `<`).
- **Amended theorems**: `Papers.arxiv_2308_04804.PlugFlowReactor.pfrSol1_weak_eq_zero` (with `NonExtinct` guard), `Papers.arxiv_2308_04804.PlugFlowReactor.th1_part2` (global non-strict optimality under $0 < n < 1$ and non-extinction), and `Papers.arxiv_2308_04804.PlugFlowReactor.th1_part2_strict` (strict optimality iff `c₀` is not a.e. equal to `cBar`) in `SingleInputModel.lean`.

---

### 3. Extra `1 / \tau` factor in the `n = 1` cost display

- **Source location**: `main.tex` (`arXiv:2308.04804v1`), Section 2, Proof of Theorem 2.1, line 296.
- **Note**: Line 296 prints
  $$J = \frac{v}{\tau} e^{-\frac{kL}{v}} \overline{C},$$
  after lines 294–295 compute $e^{-\frac{k}{v}L} \frac{v}{\tau} \int_0^\tau C_{A_0}(t)\,dt$. By (2.5), $\frac{1}{\tau}\int_0^\tau C_{A_0}(t)\,dt = \overline{C}$, so the factor $\frac{1}{\tau}$ is absorbed into $\overline{C}$ and the exact cost is $J = v e^{-\frac{kL}{v}} \overline{C}$ (consistent with (2.7) and with Theorem 3.1, part 1 at line 489 when $v = L/\tau$).
- **Lean counterexample**: `Papers.arxiv_2308_04804.PlugFlowReactor.erratum_th1_one_proof_tau_disproof` in `Papers/arxiv_2308_04804/SingleInputModel.lean` ($L = v = k = n = 1$, $\tau = 2$, $c_{\min} = 1/2$, $c_{\max} = 2$, $\overline{C} = 1$, $c_0 \equiv 1$: `cost1` equals $\exp(-1) > \frac{1}{2}\exp(-1)$).
- **Amended theorems**: `Papers.arxiv_2308_04804.PlugFlowReactor.cost1_one_eq` and `Papers.arxiv_2308_04804.PlugFlowReactor.th1_part1` (`SingleInputModel.lean`).

---

### 4. Unweighted level-set measure in Section 3 (Lemma 3.5)

- **Source location**: `main.tex` (`arXiv:2308.04804v1`), Section 3, Definition 3.3 and Lemma 3.5 (lines 545–557, 623–659; line 628 also writes $\mathcal{U}_\tau$ for $\mathcal{V}_\tau$).
- **Note**: Lemma 3.5 asserts that every admissible pair $(u, v) \in \mathcal{V}_\tau$ belongs to $\mathcal{A}_{\widetilde{C}, \mu_c^+}$ (`InClassAC2`) for some $\widetilde{C} \in (C_{\min}, C_{\max})$, requiring the superlevel set $A^+ \subset [0, \tau)$ to have unweighted Lebesgue measure $\mu(A^+) = \mu_c^+$. When $v(t)$ is time-varying, the isoperimetric molar-feed constraint (3.4) weights $u(t)$ by $v(t)\,dt$ rather than $dt$, so the unweighted Lebesgue measure of $\{t \in [0, \tau) : u(t) \ge \widetilde{C}\}$ need not match $\mu_c^+$. The argument in lines 641–643 bounds $\int_{A_\delta^+} v(t)\,dt \ge \mu(A_\delta^+) v_{\min}$ (in Case `(i)`) and uses unweighted $\mu(A_\delta^+) > \mu_c^+$, which does not hold in general.
- **Lean counterexample**: `Papers.arxiv_2308_04804.PlugFlowReactor.erratum_lem3_5_disproof` in `Papers/arxiv_2308_04804/TimeVaryingControl.lean` ($\tau = L = 2$, $C_{\min} = 1$, $C_{\max} = 3$, $\overline{C} = 2$, $v_{\min} = 1/2$, $v_{\max} = 3/2$, $\overline{v} = 1$, yielding Case `(ii)` with $\kappa > 0$ and $\mu_c^+ = 4/3$: the non-constant admissible pair $(u, v) \in \mathcal{V}_2$ with $u = 3$ on $[0, 1)$, $u = 1$ on $[1, 2)$, and $v(t) = 1 + \frac{1}{4}\sin(2\pi t)$ forces $\mu(A^+) \le 1 < 4/3$ for every $\widetilde{C} \in (1, 3)$).
- **Amended formulation and proof**: Replace the unweighted measure condition $\mu(A^+) = \mu_c^+$ by the $v$-weighted flux condition $\int_{A^+} v(t)\,dt = \nu_+ := \frac{\tau \overline{C}\overline{v} - L C_{\min}}{C_{\max} - C_{\min}}$ (`Papers.arxiv_2308_04804.PlugFlowReactor.InClassAC2Weighted`), proved in full generality by `Papers.arxiv_2308_04804.PlugFlowReactor.exists_weighted_quantile_partition_Ico` (`QuantileSlicing.lean`) and `Papers.arxiv_2308_04804.PlugFlowReactor.lem3_5_weighted_repaired` (`TimeVaryingControl.lean`). Because Case `(i)` and Case `(ii)` optimal bang-bang pairs satisfy $\int_{A^+} v_b = \nu_+$, the repaired comparison `Papers.arxiv_2308_04804.PlugFlowReactor.lem3_4_weighted` recovers Theorem 3.1 (`Papers.arxiv_2308_04804.PlugFlowReactor.th2_part2`) unconditionally.

---

### 5. Steady-state case-study integral prefactor

- **Source location**: `main.tex` (`arXiv:2308.04804v1`), Section 4.1, line 731.
- **Note**: Line 731 writes
  $$J[\overline{C}] = \frac{1}{\tau} \int_0^\tau \Phi(\overline{C})\,v\,dt = 10^{-2} \int_0^{100} \frac{10\,\overline{C}}{10 + \overline{C}}\,dt \approx 9.0909 \cdot 10^{-3}.$$
  With $v = 0.01$ and $\tau = 100$, the prefactor $v/\tau$ is $10^{-4}$, not $10^{-2}$; using $10^{-2}$ yields $10/11$, whereas the true value (matching the quoted decimal $9.0909 \cdot 10^{-3}$) is $1/110$. (Line 716 also writes $C_1(t)$ instead of $C_{\sin}(t)$ in the intermediate sinusoidal integrand before evaluating the correct expression.)
- **Lean counterexample**: `Papers.arxiv_2308_04804.PlugFlowReactor.erratum_case_study_steady_prefactor_disproof` in `Papers/arxiv_2308_04804/CaseStudy.lean`.
- **Amended theorems**: `Papers.arxiv_2308_04804.PlugFlowReactor.cost1_caseSteady_eq` (`= 1 / 110`) and `Papers.arxiv_2308_04804.PlugFlowReactor.cost1_caseSteady_bounds` (`CaseStudy.lean`).

---

### 6. Maximum single-input percentage improvement bound

- **Source location**: `main.tex` (`arXiv:2308.04804v1`), Section 4.2, line 779, compared against (4.3) (line 776) and `perc1.tikz` (line 130).
- **Note**: Line 779 states that performance "can be improved up to $8.26\,\%$" relative to steady state. By (4.3), $P_{C_b, \overline{C}}(\alpha) = \frac{1000\alpha^2}{121 - \alpha^2}$, which is strictly increasing on $[0, 1]$, already exceeds $8.26$ at $\alpha = 0.996$, and has least upper bound $P_{C_b, \overline{C}}(1) = \frac{25}{3} \approx 8.3333$ on $(0, 1)$ (agreeing with the endpoint data point `1  8.33333333333333` plotted in `perc1.tikz` line 130).
- **Lean proof**: `Papers.arxiv_2308_04804.PlugFlowReactor.case1_perc_max_erratum` in `Papers/arxiv_2308_04804/CaseStudy.lean`.

---

### 7. Equal-switching two-input inadmissibility and residence-time collapse (`L = \overline{v}\tau`)

- **Source location**: `main.tex` (`arXiv:2308.04804v1`), Section 4.1 (lines 735–751) and Section 4.2 (lines 759, 795–809).
- **Discrepancies**:
  1. Lines 736–743 pair the `[0, 50)`/`[50, 100)` bang-bang flow $v(t)$ ($v_{\min} = 0.005$, $v_{\max} = 0.015$, satisfying $\int_0^{100} v(t)\,dt = 1 = L$) with the equal-switching concentration $C_b(t)$ ($1.5$ on $[0, 50)$ and $0.5$ on $[50, 100)$), and lines 759 and 796–807 generalize this opposite-phase equal-switching construction to arbitrary amplitudes $\alpha, \beta \in (0, 1)$. For all $\alpha, \beta \in (0, 1)$, however, the isoperimetric molar-feed constraint (3.4) fails:
     $$\frac{1}{100}\int_0^{100} C_b(t) v(t)\,dt = \frac{1 - \alpha\beta}{100} < \frac{1}{100} = \overline{C}\,\overline{v},$$
     so $(C_b, v) \notin \mathcal{V}_{100}$ (at $\alpha = \beta = 1/2$, the average feed is $3/400$ instead of $1/100$, while the PDE cost expression evaluates to $11/1610 \approx 6.8323 \cdot 10^{-3}$).
  2. Consequently, (4.4) and (4.5) evaluate the infeasible equal-switching family rather than admissible controls in $\mathcal{B}_{100}$, and the "up to $100\,\%$" theoretical improvement (line 809) comes from that infeasible family. Under the baseline parameters $L = 1 = \overline{v}\tau$ ($\overline{v} = 0.01$, $\tau = 100$), every optimal admissible pair in $\mathcal{B}_{100}$ lies in Case `(ii)` of Definition 3.2 ($\kappa = \alpha\beta^2 / 50 > 0$) with concentration switching time $50/(1+\beta) < 50$ rather than $50$. Moreover, whenever $L = \overline{v}\tau$, every $(c_B, v_B) \in \mathcal{B}_\tau$ achieves the exact same cost as single-input bang-bang control at constant flow $\overline{v}$ (`J = costValues1 α`), yielding `0%` additional gain over single-input bang-bang control and steady-state improvement strictly below $25/3\,\%$.
- **Lean counterexamples and repaired evaluations**:
  - `Papers.arxiv_2308_04804.PlugFlowReactor.erratum_case2_eq_switching_not_admissible` (`CaseStudy.lean`): proves $\int_0^{100} v_{\mathrm{eq}} = 1$, exact mean feed $(1 - \alpha\beta)/100 < 1/100$, $\neg\,\mathrm{IsAdmissibleCtrl2}$, and evaluates the printed formulas `costValues2` and `percValues2` for all $\alpha, \beta \in (0, 1)$.
  - `Papers.arxiv_2308_04804.PlugFlowReactor.case2_eq_switching_half_values` (`CaseStudy.lean`): specializes to $\alpha = \beta = 1/2$ (`3/400`, `11/1610`, `1000/43%`, `4000/161%`).
  - `Papers.arxiv_2308_04804.PlugFlowReactor.cost2_inClassBTau_eq_cost1_of_L_eq`, `Papers.arxiv_2308_04804.PlugFlowReactor.case2SymmBangPair`, `Papers.arxiv_2308_04804.PlugFlowReactor.case2SymmBangPair_mem_inClassBTau`, `Papers.arxiv_2308_04804.PlugFlowReactor.case2SymmBangPair_mem_isAdmissibleCtrl2`, `Papers.arxiv_2308_04804.PlugFlowReactor.cost2_case2SymmBangPair_eq`, and `Papers.arxiv_2308_04804.PlugFlowReactor.case2_symm_optimal_and_zero_gain` (`CaseStudy.lean`): construct the true optimal admissible pair in $\mathcal{B}_{100}$ and prove the general residence-time cost collapse.

## Source & Attribution

- **Title**: *Periodic optimal control of a plug flow reactor model with an isoperimetric constraint*
- **Author(s)**: Yevgeniia Yevgenieva, Alexander Zuyev, Peter Benner, Andreas Seidel-Morgenstern
- **Copyright**: Copyright © 2023 Yevgeniia Yevgenieva, Alexander Zuyev, Peter Benner, Andreas Seidel-Morgenstern (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04804v1 (`arXiv:2308.04804v1`); DOI: https://doi.org/10.1007/s10957-024-02439-w; Journal of Optimization Theory and Applications, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formal mathematical definitions, PDE characteristic formulas, weak and classical PDE verifications, isoperimetric optimal control theorems, switching non-uniqueness remarks, and parametric/numerical case studies in **Sections 2–4** of `main.tex`, together with the endpoint value from `perc1.tikz` (line 130). Section 5 (*Conclusion and future work*) states open research directions only (non-isothermal and dispersed-flow reactor models) and contains no formal theorems.
- **Discrepancies & Repairs**: Seven mathematical statement discrepancies found in the compiled LaTeX source (weak-PDE reaction signs, sublinear non-extinction domain guard, `1/\tau` proof factor for `n = 1`, unweighted level-set measure in Section 3, steady-state prefactor `10^{-2}`, single-input maximum improvement `8.26%` vs `25/3%`, and equal-switching inadmissibility / zero two-input gain under $L = \overline{v}\tau$) are formally disproved by explicit Lean counterexamples and repaired in `## Formalization Notes`.

## Module Overview & Source Mapping

| Source Section | Module | Summary of Contents |
|:--- |:--- |:--- |
| Shared across §§2–4 | `Papers/arxiv_2308_04804/Kernels.lean` | Closed-form characteristic solution `pfrSol1`, outlet kernels `phiFn` ($\Phi$) and `psiFn` ($\Psi$), non-extinction predicate `NonExtinct`, first/second derivatives, monotonicity and strict concavity/convexity on `[cMin, \infty)`, secant inequalities, periodic integral shift invariance, Weierstrass trigonometric integral, and periodic-extension measurability. |
| Lemma 2.3 & amended Lemma 3.5 | `Papers/arxiv_2308_04804/QuantileSlicing.lean` | Lebesgue quantile slicing (`exists_quantile_partition_Ico`) and positive-flow-weighted quantile slicing (`exists_weighted_quantile_partition_Ico`) partitioning `[0, \tau)` into measurable sets $A^+ \sqcup A^-$ separated a.e. by an interior threshold $\widetilde{C} \in (C_{\min}, C_{\max})$. |
| Weak PDEs (§2 (2.6), §3) | `Papers/arxiv_2308_04804/WeakCharacteristic.lean` | General shear-characteristic weak-solution theorem (`charShearSol`, `integral_charShear_weak_eq_zero`) proving integration by parts over $\Omega = [0, L] \times \mathbb{R}$ via Fubini's theorem and absolute continuity along characteristic flows $V$. |
| Section 2 (lines 95–323) | `Papers/arxiv_2308_04804/SingleInputModel.lean` | Constant-velocity PFR (`pfrSol1_classical_pde`, sign-corrected weak formulation `pfrSol1_weak_eq_zero`, admissible class `IsAdmissibleCtrl`, cost `cost1`), `InClassAC`, bang-bang controls `IsBangBangCtrl`, sinusoidal example `sinusoidalCtrl`, Lemmas 2.2–2.3, Theorem 2.1 (`th1_part1`, `th1_part2`, `th1_part2_strict`, `th1_part3`, `th1_part3_lt_steady`), single-switching non-uniqueness `th1_non_unique_optimal_one_switch`, joint non-vacuity witnesses, and Section 2 counterexamples. |
| Section 3 (lines 324–400, 499–516) | `Papers/arxiv_2308_04804/FlowCharacteristic.lean` | Time-varying flow integral `flowIntegral` and monotone homeomorphism `flowOrderIso` ($V$ and $V^{-1}$), characteristic ODEs (`charCurves_hasDerivAt`), closed-form solution `pfrSol2`, classical `C¹` PDE verification (`pfrSol2_classical_pde`), period preservation `lemma_period`, sign-corrected weak identity `pfrSol2_weak_eq_zero`, and `erratum_section3_weak_sign_disproof`. |
| Section 3 (lines 401–498, 518–681) | `Papers/arxiv_2308_04804/TimeVaryingControl.lean` | Two-input admissible class `IsAdmissibleCtrl2` ($\mathcal{V}_\tau$), cost `cost2` and Lemma 3.3 (`lemma_cost_one`, `lemma_cost_ne_one`), bang-bang class `InClassBTau` ($\mathcal{B}_\tau$, discriminant `kappa2`, Cases `(i)` and `(ii)`, nonemptiness via `oneSwitchPair`), disproof of unweighted Lemma 3.5 (`erratum_lem3_5_disproof`), flow-weighted threshold class `InClassAC2Weighted` and repaired proofs (`lem3_5_weighted_repaired`, `lem3_4_weighted`), Theorem 3.1 (`th2_part1`, `th2_part2`, `th2_part2_lt_steady`), Remark 3.1, and joint non-vacuity witnesses. |
| Section 4 (lines 683–830) | `Papers/arxiv_2308_04804/CaseStudy.lean` | Model parameters ((4.1)), exact evaluations and tight decimal brackets for sinusoidal (`1/10 - 2/\sqrt{483}`), bang-bang (`43/4830`), and steady-state (`1/110`) controls, amplitude curves `costValues1` and `percValues1` (strict monotonicity and least upper bound `25/3`), two-input equal-switching non-admissibility (`erratum_case2_eq_switching_not_admissible`), general residence-time collapse (`cost2_inClassBTau_eq_cost1_of_L_eq`), true optimal pair `case2SymmBangPair` with zero additional two-input gain (`case2_symm_optimal_and_zero_gain`), and boundary degeneracy (`case2_boundary_degenerate`). |

## Building and Checking

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2308_04804'
```
