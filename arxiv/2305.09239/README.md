# Convex Environmental Contours for Non-Stationary Processes (`arXiv:2305.09239`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Åsmund Hausken Sande, *"Convex Environmental Contours for Non-Stationary Processes"* ([`arXiv:2305.09239`](https://arxiv.org/abs/2305.09239), arXiv math.PR, 2023-05-16).

## Source & Attribution

- **Title**: *Convex Environmental Contours for Non-Stationary Processes*
- **Author(s)**: Åsmund Hausken Sande
- **Copyright**: Copyright © 2023 Åsmund Hausken Sande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.09239 (`arXiv:2305.09239v2`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, constructions, lemmas, propositions, theorems, analytical examples, and derivations from the compiled preprint `main.tex` are proved in `namespace Papers.arxiv_2305_09239` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Empirical data analysis, ERA5 spline and generalized additive model fits, Monte-Carlo contour plots (`plots/`), and engineering prose commentary (Sections 4.1, 4.2.2, empirical numerical tables/figures in Sections 6–7, and Section 8 conclusions) lie outside mathematical theorem scope; every analytical calculation, parametric transformation, standardization identity, trend-comparison inequality, and contour existence/uniqueness deduction in those sections is formally proved. Seven statement/numerical discrepancies identified during formalization are documented with machine-checked counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| `ConvexGeometry.lean` | §2 (Prop. 2.1, Eqs. (2.5)–(2.6)), §5 (Eq. (5.7)) | Hyperplanes, half-spaces, failure class $\mathcal{E}(\mathcal{B})$, directional support function $B(\mathcal{B}, u)$, unit-sphere hyperplane separation (+ empty-interior counterexample `horizSegment2D`/`vertSegment2D`), half-space reconstruction, `hullContourSet`, `paddedHullContourSet` |
| `ProcessContours.lean` | §1–§4 (Eq. (2.1)–Prop. 3.3, §4.2.1) | First hitting times, $P_e(\mathcal{B}, \mathcal{E})$, $T_r(\mathcal{B})$, $Q_s(\mathcal{B})$, thresholds $C_e, C_Q, C_T$, valid/proper contour predicates, half-space reductions (+ empty-interior counterexamples), `piecewiseConstProcess` i.i.d. geometric survival, 0-indexed and period-endpoint return-period/quantile contour equivalences, deterministic response cap `detResponseCap` |
| `ContourExistence.lean` | §5 (Lemma 5.1, Theorem 5.2, Prop. 5.4) | $F_b^u(t)$, $\mathcal{T}_u(b)$, $\phi_t^u$, $\phi_t^\infty$, `HasContinuousRunningMax`, Cavalieri tail integral and CDF-maximum equivalence, continuity and limits of $F_b^u(t)$ and $\mathcal{T}_u(b)$, attainability of $C_Q(u)$ and $C_T(u)$ |
| `ThresholdContours.lean` | §2 (Eq. (2.9)), §5 (Props. 5.5–5.7) | Support-threshold equivalences $B(\mathcal{B}, u) \ge C_Q(u)$ and $B(\mathcal{B}, u) \ge C_T(u)$, active threshold/exceedence sets, strict antitonicity of $F_b^u(t)$, uniqueness of proper contours (+ `nonUniqExceedenceMeasure` counterexample under $V \ll \mathrm{Leb}$ alone) |
| `ContourValidity.lean` | §5 (Prop. 5.8, Lemma 5.9) | Sufficient conditions and radial padding for validity of convex-hull contours (+ 1D i.i.d. standard normal negative-threshold counterexample `iidStdNormal1DProcess`), almost-sure finiteness of $\phi_t^\infty$, upper boundedness of $C_Q$ and $C_T$, contour existence |
| `OrnsteinUhlenbeckExample.lean` | §6 | Integral and Gamma-series formulas for the OU mean hitting time `ouMeanHittingTime`, unique inversion, i.i.d. radius $C_e = \Phi^{-1}(1 - \Delta t / t_r)$, asymptotic crossing radius $R^*$ and time $t_r^*$ (Eqs. (6.1)–(6.2)), limit $\lim_{\Delta t \to 0^+} t_r^* = \infty$, strict decrease $\partial t_r^* / \partial \theta < 0$ |
| `OrnsteinUhlenbeckHittingTime.lean` | §6 (`main.tex:884–890`) | `IsItoProcess` representation of `ornsteinUhlenbeckPathwise`, two-sided exit stopping via stopped $C^2$ Itô formula, Mills-ratio limit sending $a \to \infty$, unconditional Ricciardi–Sato directional mean hitting-time identity for general continuous filtered pre-Brownian motions |
| `OrnsteinUhlenbeckContours.lean` | §6 (`main.tex:878–963`) | Large-radius asymptotic ratios, standardized OU invariant law $N(0, 1)$, semigroup invariance and autocorrelation $e^{-\theta t}$, line 903 numerical rate bounds, pathwise negation symmetry, threshold negation symmetry $C_T(u) = C_T(-u)$, continuous 1D OU contour realizations (general and canonical Wiener space) |
| `IIDNormalContours.lean` | §2–§3, §6 (`main.tex:334, 372, 892–898`) | Discrete i.i.d. standard normal exceedence, quantile, and return-period contour realizations, $C_T = C_e$ at $t_r - \Delta t$, period-endpoint hitting bounds at $t_r$, and 0-indexed return-period counterexample `not_isValidReturnPeriodContour_iidStdNormal1DProcess` (`dt = 1`, `tr = 4`, `returnPeriod = 3`) |
| `MultidimOrnsteinUhlenbeck.lean` | §6 (`main.tex:884, 890`) | Directional Brownian projections of filtered independent pre-Brownian motions, $d$-dimensional OU projection identity, unconditional multidimensional Ricciardi–Sato hitting-time mean, sphere-constant threshold $C_T(u) = C_T^{(1)}$ equal to the 1D radius, spherical $(d - 1)$-sphere proper/valid contours (`frontier_closedBall_zero`, `frontier_closedBall_zero_fin_one`) on general and canonical product Wiener space `piGluedWienerProcess` |
| `WeibullCalibration.lean` | §7.2–§7.3 | Three-parameter shifted Weibull PDF/law, CDF and scale antitonicity, scaling and power laws, shape moment ratio, repaired $\Gamma(1 + k'/k)$ moment (+ counterexample to inverted $\Gamma(1 + k/k')$), `chiSqOneLogMoment` and log-normal calibration, bivariate `seaStateMeasure` via `compProd`, directional projection densities and connected support |
| `SeaStateProcess.lean` | §3 (`main.tex:380`), §7 | Exponential 50-year survival limits $(1 - 1/(n+1))^{n+1} \to e^{-1}$ and $(1 - p)^{1/p} \to e^{-1}$, normalized shape $k'$, standardized log-period $N(0, 1)$ law/variance, Cases 1–3 trend survival and directional $(0, 1)$ quantile threshold/support ordering, exact support closure $[0, \infty) \times [\theta, \infty)$, running-maximum Lebesgue density and §5 quantile contour existence/uniqueness |

## Source-to-Lean Correspondence

- **Sections 1–2**: `ConvexGeometry.lean` (`hyperplane`, `lowerHalfSpace`, `upperHalfSpace`, `failureClass`, `dirSupport`, `exists_separating_sphere_of_inter_subset_frontier`, `eq_biInter_lowerHalfSpace_dirSupport`), `ProcessContours.lean` (`firstHittingTime`, `exceedenceProb`, `exceedenceThreshold`, `IsValidExceedenceContour`, `IsProperExceedenceContour`, `exceedenceProb_eq_iSup_sphere`, `piecewiseConstProcess`, `measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess`, `lintegral_firstHittingTime_piecewiseConstProcess`, `lintegral_hittingAfter_piecewiseConstProcess_dt`, `returnPeriod_piecewiseConstProcess_ge_of_exceedenceProb_le`, `isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess`, `isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`), and `ThresholdContours.lean` (`exceedenceThreshold_attained`, `isValidExceedenceContour_iff_exceedenceThreshold_le`, `dirSupport_eq_exceedenceThreshold_of_isProper`, `eq_of_isProperExceedenceContour`, `exists_nonUnique_isProperExceedenceContour_of_absolutelyContinuous`).
- **Section 3**: `ProcessContours.lean` (`returnPeriod`, `survivalProb`, `quantileThreshold`, `returnPeriodThreshold`, `IsValidReturnPeriodContour`, `IsProperReturnPeriodContour`, `IsValidQuantileContour`, `IsProperQuantileContour`, `survivalProb_eq_iInf_sphere`, `returnPeriod_eq_iInf_sphere`, `hittingAfter_dt_iInf_eq_iInf_sphere`, `isValidExceedenceContour_iff_isValidQuantileContour_piecewiseConstProcess`, `isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess`, `isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`) and `SeaStateProcess.lean` (`tendsto_one_sub_rpow_inv_nhdsGT_zero`).
- **Section 4 (and Section 4.2.1)**: `ProcessContours.lean` (`detResponseCap`, `detResponseFailureSet`, `detResponseFailureSet_mem_failureClass`, `detResponse_returnPeriod_le`, `detResponse_returnPeriod_le_of_exists_frontier_max`).
- **Section 5**: `ContourExistence.lean` (Eq. (5.4), Lemma 5.1, Theorem 5.2, Remark 5.3, and Proposition 5.4), `ThresholdContours.lean` (Proposition 5.5, Proposition 5.6, and Proposition 5.7), `ConvexGeometry.lean` (Eq. (5.7)), and `ContourValidity.lean` (Proposition 5.8 and Lemma 5.9).
- **Section 6**: `OrnsteinUhlenbeckExample.lean`, `OrnsteinUhlenbeckHittingTime.lean`, `OrnsteinUhlenbeckContours.lean`, `IIDNormalContours.lean`, and `MultidimOrnsteinUhlenbeck.lean`.
- **Section 7**: `WeibullCalibration.lean` and `SeaStateProcess.lean`.

## Formalization Conventions & Minor Source Notes

- **Discrete-time hitting convention (Sections 1–3, 6)**: Evaluating `piecewiseConstProcess W dt` starting at $t = 0$ yields hitting times in $\{0, \Delta t, 2\Delta t, \dots\}$ with $\mathbb{E}[\tau_{\mathcal{F}}] = \Delta t (1 - p)/p$ (`lintegral_firstHittingTime_piecewiseConstProcess`), so 0-indexed return-period contour validity holds at $\Delta t (1 - p_e) / p_e$ (`isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess`, `isProperReturnPeriodContour_iidNormal`) rather than $\Delta t / p_e$ (`not_isValidReturnPeriodContour_iidStdNormal1DProcess`), whereas recording failure from period endpoints $t \in \{\Delta t, 2\Delta t, \dots\}$ onward (`MeasureTheory.hittingAfter (piecewiseConstProcess W dt) F dt`) yields $\mathbb{E}[\tau_{\mathcal{F}}] = \Delta t / p \ge \Delta t / p_e$ (`lintegral_hittingAfter_piecewiseConstProcess_dt`, `isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`, `le_iInf_hittingAfter_dt_iidNormal`), matching the paper's bound.
- **Minor typographical slips in `main.tex`**: Lines 440, 693, and 708 print $p_s$ for $q_s$; lines 405 and 414–415 in the proof of Proposition 3.3 print $t_r$ and $\ge t_s$ where $t_s$ and $> t_s$ are intended; lines 768 and 783–800 omit the subscripts on $C_Q$ and $C_T$; line 734 parenthetically identifies strict positivity of $f_t^u$ on $\mathcal{U}_t^u$ with connected support (whereas `ThresholdContours.lean` and `SeaStateProcess.lean` assume/prove $0 < f_t^u(b)$ directly on `activeThresholdSet`, avoiding isolated interior zeros in topological support); and line 921 prints $t_s$ where the return period $t_r$ is intended. Real-valued `dirSupport` maps $\emptyset$ to `Real.sSup ∅ = 0`, so half-space intersection reconstruction theorems (`eq_biInter_lowerHalfSpace_dirSupport`, `eq_biInter_lowerHalfSpace_exceedenceThreshold`, `eq_biInter_lowerHalfSpace_quantileThreshold_of_isProper`, `eq_biInter_lowerHalfSpace_returnPeriodThreshold_of_isProper`) take `B.Nonempty`.
- **Discrepancies with formal counterexamples**: See [Formalization Notes](#formalization-notes) for the seven verified mathematical/numerical discrepancies and their repaired theorems.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2305_09239'
lake exe axioms --module 'Papers.arxiv_2305_09239'
```

## Formalization Notes

Formalization target: Åsmund Hausken Sande, *"Convex Environmental Contours for Non-Stationary Processes"*, [`arXiv:2305.09239`](https://arxiv.org/abs/2305.09239) (`main.tex`, single compiled source, 2023-05-16).

Every counterexample, inequality, and repaired theorem below is formalized in `Papers.arxiv_2305_09239` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Empty-Interior Sets in Hyperplane Separation and Failure-Class Extrema
- **Source location**: Section 2, Proposition 2.1 (`main.tex:286–288`), Eq. (2.7) (`main.tex:306–308`), and Section 3, Proposition 3.3 (`main.tex:391–422`).
- **Discrepancy**: Proposition 2.1 states that any two convex sets $\mathcal{B}, \mathcal{F} \subseteq \mathbb{R}^d$ with $\mathcal{B} \cap \mathcal{F} \subseteq \partial\mathcal{B}$ can be separated by a unit-normal hyperplane $\Pi(u, c)$ ($u \in S^{d-1}, c \in \mathbb{R}$), and Eq. (2.7) / Proposition 3.3 deduce that worst-case failure-class extrema over $\mathcal{E}(\mathcal{B})$ reduce to supporting half-spaces $\Pi^+(u, B(\mathcal{B}, u))$ for every compact convex $\mathcal{B} \subset \mathbb{R}^d$. When $\mathrm{int}(\mathcal{B}) = \emptyset$ and $\mathcal{B}$ is closed, $\partial\mathcal{B} = \mathcal{B}$, so $\mathcal{B} \cap \mathcal{F} \subseteq \partial\mathcal{B}$ imposes no separation condition (`Papers.arxiv_2305_09239.univ_mem_failureClass_of_interior_eq_empty`). In particular, $\mathbb{R}^d \in \mathcal{E}(\mathcal{B})$ collapses $T_r(\mathcal{B}) = 0$, $Q_s(\mathcal{B}) = 0$, and $P_e(\mathcal{B}, \mathcal{E}) = 1$, and crossing line segments in $\mathbb{R}^2$ admit no separating hyperplane. Separability and sphere-indexed extrema also require $\mathcal{F} \neq \emptyset$ (for non-degenerate separation) and $d \ge 1$ (so $S^{d-1} \neq \emptyset$).
- **Formalized counterexamples (`ConvexGeometry.lean`, `ProcessContours.lean`)**:
  - `Papers.arxiv_2305_09239.horizSegment2D` and `Papers.arxiv_2305_09239.vertSegment2D` are nonempty compact convex subsets of $\mathbb{R}^2$ (`isCompact_horizSegment2D`, `convex_horizSegment2D`, `nonempty_horizSegment2D`, `isCompact_vertSegment2D`, `convex_vertSegment2D`, `nonempty_vertSegment2D`) satisfying `vertSegment2D_mem_failureClass_horizSegment2D`, yet `Papers.arxiv_2305_09239.not_exists_separating_sphere_horizSegment2D_vertSegment2D` proves no $u \in S^1$ and $c \in \mathbb{R}$ separate them.
  - Because `Papers.arxiv_2305_09239.univ_mem_failureClass_horizSegment2D` holds, `Papers.arxiv_2305_09239.returnPeriod_horizSegment2D_eq_zero`, `Papers.arxiv_2305_09239.survivalProb_horizSegment2D_eq_zero`, and `Papers.arxiv_2305_09239.exceedenceProb_horizSegment2D_eq_one` show all three failure-class extrema collapse unconditionally when $\mathrm{int}(\mathcal{B}) = \emptyset$.
- **Repaired theorems**: `Papers.arxiv_2305_09239.exists_separating_sphere_of_inter_subset_frontier`, `Papers.arxiv_2305_09239.survivalProb_eq_iInf_sphere`, `Papers.arxiv_2305_09239.returnPeriod_eq_iInf_sphere`, and `Papers.arxiv_2305_09239.exceedenceProb_eq_iSup_sphere` add `(interior B).Nonempty` (together with `F.Nonempty` for separation and `[NeZero d]` where $S^{d-1} \neq \emptyset$ is used).

---

### 2. Unpadded Convex-Hull Contour Validity When $C(u) \le \langle u, x \rangle$
- **Source location**: Section 5, Eq. (5.7) and Proposition 5.8 (`main.tex:810–832`).
- **Discrepancy**: Proposition 5.8 states that for any center $x \in \mathbb{R}^d$, $\mathcal{B} = \mathrm{cl}(\mathrm{conv}\{x + (C(u) - \langle u, x \rangle)^+ u : u \in S^{d-1}\})$ defines a valid quantile or return-period contour whenever $C$ is well defined and bounded above. While `main.tex:810` informally suggests choosing $x$ so that $C(u) - \langle u, x \rangle > 0$ on $S^{d-1}$, the proposition omits this assumption. Whenever $C(u) \le \langle u, x \rangle$ for all $u \in S^{d-1}$, the positive part vanishes identically, collapsing $\mathcal{B}$ to $\{x\}$ (`Papers.arxiv_2305_09239.hullContourSet_eq_singleton_of_forall_le`, `Papers.arxiv_2305_09239.interior_hullContourSet_eq_empty_of_forall_le`), so Proposition 5.5 does not apply and validity can fail.
- **Formalized counterexample (`ContourValidity.lean`)**:
  - For the discrete 1D i.i.d. standard Gaussian process `Papers.arxiv_2305_09239.iidStdNormal1DProcess` on `iidStdNormal1DMeasure` (which satisfies `hasContinuousRunningMax_iidStdNormal1DProcess`), at horizon $t_s = 1/2$, survival level $q_s = 1/4$, and center $x = 0$, `Papers.arxiv_2305_09239.quantileThreshold_iidStdNormal1DProcess_neg` shows $C_Q(u) < 0$ for all $u \in S^0$, `hullContourSet_zero_quantileThreshold_iidStdNormal1DProcess` shows `hullContourSet 0 C_Q = {0}`, and `Papers.arxiv_2305_09239.not_isValidQuantileContour_hullContourSet_zero_iidStdNormal1DProcess` disproves validity.
- **Repaired theorems**: `Papers.arxiv_2305_09239.isValidQuantileContour_hullContourSet_of_forall_sub_ge` and `isValidReturnPeriodContour_hullContourSet_of_forall_sub_ge` (uniform gap $C(u) - \langle u, x \rangle \ge r > 0$), `isValidQuantileContour_hullContourSet_of_continuousOn` and `isValidReturnPeriodContour_hullContourSet_of_continuousOn` (continuity on $S^{d-1}$ with $C(u) - \langle u, x \rangle > 0$), and unconditional padded validity `isValidQuantileContour_paddedHullContourSet`, `isValidReturnPeriodContour_paddedHullContourSet`, and `isValidQuantileContour_paddedHullContourSet_iidStdNormal1DProcess` for every positive radial floor $\varepsilon > 0$.

---

### 3. Numerical Decimal-Point Misprint in Estimated Ornstein–Uhlenbeck Rate $\theta$
- **Source location**: Section 6 (`main.tex:903`).
- **Discrepancy**: For empirical $24$-hour autocorrelation $AC_{24} \approx 68\%$ and $\theta = -\log(AC_{24})/24$, the text prints $\theta \approx 0.16\text{ hours}^{-1}$ rather than $\approx 0.016\text{ hours}^{-1}$ (consistent with the subsequent crossing time $t_r^* \approx 130$ years at $\Delta t = 3$ hours on `main.tex:950` and comparison values $\theta \in \{0.01, 0.025\}$ in the Remark on `main.tex:918`).
- **Formalized verification (`OrnsteinUhlenbeckContours.lean`)**: `Papers.arxiv_2305_09239.ou_est_rate_bounds` proves $0.015 < -\log(0.68)/24 < 0.02$, and `Papers.arxiv_2305_09239.ou_est_rate_ne_point_one_six` proves $-\log(0.68)/24 \ne 0.16$.

---

### 4. Inverted Gamma Exponent Ratio in Scaled Weibull Moment Calibration
- **Source location**: Section 7.2 (`main.tex:1032–1035`).
- **Discrepancy**: The display on `main.tex:1032–1035` prints
  $$\mathbb{E}\left[\frac{(H_t - \theta_t)^{k'_t}}{(c_1 + c_2 t)^{k'_t}}\right] = l_t^{k'_t} \Gamma\left(1 + \frac{k_t}{k'_t}\right)$$
  (inverting the shape exponent ratio inside $\Gamma$, in addition to subscripting $\theta_t$ for constant $\theta$), whereas the immediately following spline regression normalization on `main.tex:1038` uses the correct factor $\Gamma(1 + k'_t / k_t)$.
- **Formalized counterexample & repair (`WeibullCalibration.lean`)**: `Papers.arxiv_2305_09239.shiftedWeibull_scaled_rpow_ne_inverted_gamma` proves that at $k = 2, k' = 4, c_1 = 1, c_2 = 0, t = 0, l = 1, \theta = 0$, the expectation equals $2 \ne \sqrt{\pi}/2 = 1^4 \Gamma(1 + 2/4)$, while `Papers.arxiv_2305_09239.integral_scaled_rpow_shiftedWeibullMeasure` and `Papers.arxiv_2305_09239.integral_scaled_rpow_div_gamma_shiftedWeibullMeasure` establish the exact formulas with $\Gamma(1 + k' / k)$.

---

### 5. Joint Density Support of the Bivariate Sea-State Law
- **Source location**: Section 7.3, Remark (`main.tex:1128`).
- **Discrepancy**: The Remark states that the joint density of $W_n = (P_n, H_n)$ has support equal to $\mathbb{R} \times [\theta, \infty)$. Since the conditional log-normal wave-period distribution is supported on $(0, \infty)$ rather than all of $\mathbb{R}$, the joint density `seaStatePDFReal` is strictly positive precisely on the open shifted quadrant $(0, \infty) \times (\theta, \infty)$, so its topological support is $[0, \infty) \times [\theta, \infty)$. Because this open convex quadrant still has connected open-interval directional projections (`Papers.arxiv_2305_09239.isConnected_image_inner_seaStateQuadrant`), the existence and uniqueness conclusions of the Remark remain sound.
- **Formalized verification (`SeaStateProcess.lean`)**: `Papers.arxiv_2305_09239.closure_seaStateQuadrant_eq` and `Papers.arxiv_2305_09239.tsupport_seaStatePDFReal_eq` prove that the closure of `seaStateQuadrant theta` and `tsupport (seaStatePDFReal k lam theta μ σ)` equal `{v | 0 ≤ v 0 ∧ theta ≤ v 1}`, and `Papers.arxiv_2305_09239.closure_seaStateQuadrant_ne` proves this differs from `{v | theta ≤ v 1}`.

---

### 6. Non-Uniqueness of Proper Exceedence Contours Under $V \ll \mathrm{Leb}$ Alone
- **Source location**: Section 2 (`main.tex:244, 318–324`).
- **Discrepancy**: Line 318 states *"if there exists any convex $\mathcal{B}$ such that $B(\mathcal{B}, \cdot) = C_e(\cdot)$ then $\partial\mathcal{B}$ is the unique proper contour"* under only the Section 2 standing hypothesis (`main.tex:244`) that $V_t$ is absolutely continuous with respect to Lebesgue measure on $\mathbb{R}^d$. Without requiring strict positivity of the directional projection density on the active exceedence interval `activeExceedenceSet` (unlike Proposition 5.6 in Section 5, which explicitly adds strict positivity on $\mathcal{U}_t^u$), $\mathbb{P}(\langle u, V \rangle \ge b)$ can plateau at $p_e$, allowing multiple distinct nonempty compact convex sets with nonempty interior to be proper exceedence contours.
- **Formalized counterexample (`ThresholdContours.lean`)**:
  - `Papers.arxiv_2305_09239.nonUniqExceedenceMeasure` on $\mathbb{R}^1$ with Lebesgue density `nonUniqExceedenceDensity` ($\frac{1}{4}\mathbf{1}_{(-3,-2)\cup(-1,1)\cup(2,3)}(v_0)$) is a probability measure satisfying `nonUniqExceedenceMeasure_absolutelyContinuous` (`≪ volume`) and `exceedenceThreshold_nonUniqExceedenceMeasure` ($C_e(\pm 1) = 1$ at $p_e = 1/4$).
  - Both $\mathcal{B}_1 = [-1, 1]$ (`Papers.arxiv_2305_09239.isProperExceedenceContour_closedBall_one_nonUniq`) and $\mathcal{B}_2 = [-2, 2]$ (`Papers.arxiv_2305_09239.isProperExceedenceContour_closedBall_two_nonUniq`) are proper exceedence contours at $p_e = 1/4$, packaged in `Papers.arxiv_2305_09239.exists_nonUnique_isProperExceedenceContour_of_absolutelyContinuous`.
- **Repaired theorems**: `Papers.arxiv_2305_09239.dirSupport_eq_exceedenceThreshold_of_isProper`, `Papers.arxiv_2305_09239.eq_biInter_lowerHalfSpace_exceedenceThreshold_of_isProper`, and `Papers.arxiv_2305_09239.eq_of_isProperExceedenceContour` require a directional density strictly positive on `activeExceedenceSet` (and `B.Nonempty` for the half-space intersection reconstruction).

---

### 7. Return-Period Time-Indexing Discrepancy for Discrete I.I.D. Piecewise-Constant Processes
- **Source location**: Section 2 (`main.tex:330–334`), Section 3 (`main.tex:372`), and Section 6 (`main.tex:892–898`).
- **Discrepancy**: With $\tau_{\mathcal{F}} = \inf\{t : V_t \in \mathcal{F}\}$ (`main.tex:330`) and the discrete i.i.d. interpolation $V_t = W_{\lfloor t / \Delta t \rfloor}$ starting at $t = 0$ (`main.tex:892`, formalized as `piecewiseConstProcess W dt` and `firstHittingTime = MeasureTheory.hittingAfter V F 0`), a realization failing in the initial block $[0, \Delta t)$ hits $\mathcal{F}$ at $t = 0$, so $\tau_{\mathcal{F}}$ takes values in $\{0, \Delta t, 2\Delta t, \dots\} \cup \{\infty\}$ with mean $\mathbb{E}[\tau_{\mathcal{F}}] = \Delta t (1 - p)/p = \Delta t / p - \Delta t$ (`lintegral_firstHittingTime_piecewiseConstProcess`). Consequently, the paper's statements equating exceedence-contour validity at level $p_e$ with return-period contour validity at target $t_r = \Delta t / p_e$ (`main.tex:334, 372`) and identifying $C_T(u) = C_e(u)$ at $p_e = \Delta t / t_r$ (`main.tex:894`) are off by $\Delta t$ under 0-indexed `firstHittingTime`; literal $t_r = \Delta t / p_e$ holds only under period-endpoint hitting $t \ge \Delta t$ (`MeasureTheory.hittingAfter V F dt`).
- **Formalized counterexample (`IIDNormalContours.lean`)**: `Papers.arxiv_2305_09239.not_isValidReturnPeriodContour_iidStdNormal1DProcess` shows on `iidStdNormal1DMeasure` / `iidStdNormal1DProcess` (`dt = 1`, `tr = 4`, `p_e = 1/4`) that `Metric.closedBall 0 (iidNormalContourRadius 1 4)` satisfies `IsValidExceedenceContour` at $1/4$, yet has 0-indexed `returnPeriod = 3 < 4`, refuting `IsValidReturnPeriodContour` at $t_r = 4$.
- **Repaired theorems (`ProcessContours.lean`, `IIDNormalContours.lean`)**:
  - Under 0-indexed `firstHittingTime`: `Papers.arxiv_2305_09239.isValidExceedenceContour_iff_isValidReturnPeriodContour_piecewiseConstProcess` proves exact contour-level equivalence at target $\Delta t (1 - p_e) / p_e$, while `returnPeriodThreshold_iidNormal`, `returnPeriodThreshold_iidNormal_eq_exceedenceThreshold`, `isProperReturnPeriodContour_iidNormal`, and `isValidReturnPeriodContour_iidNormal` establish $C_T(u) = C_e(u) = \Phi^{-1}(1 - \Delta t / t_r)$ and proper/valid return-period contours at shifted target $t_r - \Delta t$.
  - Under period-endpoint hitting (`MeasureTheory.hittingAfter V F dt`): `hittingAfter_dt_iInf_eq_iInf_sphere`, `isValidExceedenceContour_iff_le_iInf_hittingAfter_dt`, `returnPeriod_piecewiseConstProcess_ge_of_exceedenceProb_le`, `lintegral_hittingAfter_dt_upperHalfSpace_iidNormal`, `le_iInf_hittingAfter_dt_iidNormal`, and `returnPeriod_iidNormal_ge` establish exact equivalence and contour bounds at target $t_r = \Delta t / p_e$.
