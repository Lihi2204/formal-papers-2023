# Formalization of *Runge-Kutta methods are stable* (`arXiv:2312.15546v1`)

Lean 4 (`v4.36.0`) formalization of Eitan Tadmor's paper *Runge-Kutta methods are stable*
(`arXiv:2312.15546v1`, 2023-12-24; compiled LaTeX source
`Tadmor_RK_is_stable_2023-12-24_.tex`).

## Source & Attribution

- **Title**: *Runge-Kutta methods are stable*
- **Author(s)**: Eitan Tadmor
- **Copyright**: Copyright © 2023 Eitan Tadmor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.15546 (`arXiv:2312.15546v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in `Papers.«arxiv-2312.15546»` is proved strictly **under standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  axiomatized pillars (including the finite-dimensional Crouzeix–Palencia $(1 + \sqrt{2})$ spectral-set
  bound imported from `PaperLib.Analysis.CrouzeixPalencia.SpectralSet` and the Appendix A
  Ransford–Schwenninger lemma proved directly in `SpectralSetStability.lean`).
- **Compiled source coverage**: Covers all compiled definitions, lemmas, propositions, theorems,
  corollaries, worked examples, and Appendix A up to `\end{document}` in
  `Tadmor_RK_is_stable_2023-12-24_.tex` (excluding the uncompiled `\ifx ... \fi` second-order IBVP
  draft block at lines 1314–1350).
- **Source discrepancies & formalization notes**: Statement discrepancies and adjustments identified
  in the source preprint are formally documented with concrete counterexamples and repaired
  formulations under standard Lean axioms; see [Formalization Notes](#formalization-notes) for details.

## Module Structure

All declarations live in `namespace Papers.«arxiv-2312.15546»` and are re-exported from
[`Papers/arxiv-2312.15546.lean`](Papers/arxiv_2312_15546/):

- [`WeightedSpace.lean`](Papers/arxiv_2312_15546/WeightedSpace.lean) — $H$-weighted inner product $\langle x, y \rangle_H$,
  weighted norm $|x|_H$, induced weighted operator norm $\|A\|_H$, weighted numerical range $W_H(A)$
  and numerical radius $r_H(A)$, similarity transforms $H^{1/2} A H^{-1/2}$ (`sqrtConj`,
  `sqrtConjAlgHom`), and condition-number norm equivalence under $K_H^{-1} I \le H \le K_H I$
  (§1, §3.1–§3.2).
- [`Defs.lean`](Papers/arxiv_2312_15546/Defs.lean) — Semi-bounded ($L^* H + H L \le 2\eta H$) and $H$-negative
  ($L^* H + H L \le 0$) matrices, continuous-time ODE energy estimates (`norm_exp_smul_le_of_semiBounded`,
  `norm_exp_smul_le_of_weightedNegative`), explicit RK polynomials (`taylorRKPoly`, `rkPoly1`–`rkPoly4`),
  linear ODE equivalence for `rk4Trajectory`, regions of absolute stability $\mathscr{A}_s$,
  left semi-discs $B_r^-$, the Imaginary Interval Condition, and model operators (`nilpotentShift`,
  `jordanBlock`, `oneSidedDiff`, `centeredDiffInterior`) (§1, §2).
- [`Limitations.lean`](Papers/arxiv_2312_15546/Limitations.lean) — Failure of spectral stability (`triangular_schur_pow_bound`,
  `not_frobenius_rescaling_printed_order`, `l2_opNorm_inv_diagScale_mul_strictUpper_le`,
  `jordanBlock_pow_unbounded_in_dim`, `oneSidedDiff_strictly_dissipative`,
  `forwardEuler_oneSidedDiff_unstable`, `rk4_oneSidedDiff_spectral_cfl_unstable`), resolvent
  stability (`imaginaryIntervalCondition_of_scalar_power_bounded`, `resolvent_bound_of_pow_l2_opNorm_le`,
  `resolvent_scaled_nilpotentShift_apply`), and strong stability (`strongStability_iff_similarity_contraction`,
  `not_similarity_contraction_one_add_nilpotentShift`) (§1.1–§1.3, §2).
- [`CoerciveStability.lean`](Papers/arxiv_2312_15546/CoerciveStability.lean) — Compactness and convexity of $W_H(A)$,
  exact numerical range $W(\mathbb{J}_0) = \overline{B}_{\cos(\pi/(N+1))}(0)$, Halmos's inequality
  $r_H(G^m) \le r_H(G)^m$, Theorem 3.2 (`coercive_forwardEuler_stability`), Example 3.3 and
  Corollary 3.4 (`forwardEuler_oneSidedDiff_stability`, $\ell^1$ contractivity vs. $\ell^2$ growth),
  Remark 3.5 weak $\beta$-coercivity (`IsWeaklyCoercive`, `isWeaklyCoercive_of_le_neg_mul`), and
  Corollary 3.6 SSP RK$s$ ($s = 2, 3, 4$) stability (`ssp_rk_stability_of_rk1`) along with failure
  on skew-Hermitian centered differences (`centeredDiffInterior_literal_prefactor_counterexample`)
  (§3.1–§3.4).
- [`SpectralSetStability.lean`](Papers/arxiv_2312_15546/SpectralSetStability.lean) — Weighted Crouzeix–Palencia
  $(1+\sqrt{2})$ spectral-set bounds for polynomials and rational functions (`weightedOpNorm_aeval_le_crouzeixPalencia`,
  `weightedOpNorm_aeval_mul_inv_le_crouzeixPalencia`), Theorem 4.2 (`stable_rk_schemes`),
  normal-matrix convex hull identity (`numericalRange_eq_convexHull_spectrum_of_isStarNormal`),
  Kreiss–Scherer semi-disc inscription (`exists_leftSemiDisc_subset_absStabilityRegion_of_iic`),
  Theorem 4.4 (`stable_rk_methods_of_leftSemiDisc`, `stable_rk_methods_of_iic`), semi-bounded
  exponential RK bound (`norm_rkIterate_le_exp_of_semiBounded`), norm CFL, Friedland–Tadmor
  optimality (`numericalRadius_le_of_unitarilyInvariant_of_spectrallyDominant`,
  `weightedNumericalRadius_le_of_weightedUnitaryInvariant_of_spectrallyDominant`), repaired
  Kreiss–Scherer order-$r$ IIC (`kreissSchererIICCoeff`, `imaginaryIntervalCondition_of_exact_strict_ineq`,
  `exact_nonpos_of_imaginaryIntervalCondition`) + counterexamples, explicit semi-discs for RK3
  ($\mathcal{C}_3 = \sqrt{3}$) and RK4 ($\mathcal{C}_4 = 2.61$), and Appendix A
  (`ransford_schwenninger_spectralSet_bound`) (§4, App. A).
- [`PeriodicConstant.lean`](Papers/arxiv_2312_15546/PeriodicConstant.lean) — Periodic translation $\mathbb{E}_N$, circulant
  DFT diagonalization, Lemma 5.1 (`weightedNumericalRange_one_periodicStencilOp_eq_convexHull`,
  `weightedNumericalRange_one_periodicStencilOp_eq_parseval`), Proposition 5.2
  (`coercive_periodicStencil_forwardEuler_stability`), Proposition 5.3
  (`negative_periodicStencil_rk_stability`), Example 5.4 (counterexamples + sharp repair under
  $2a\frac{\Delta t}{\Delta x} \le \mathcal{C}_s$), Example 5.5 (2nd-order, 4th-order, and compact
  finite-element centered differences), and Example 5.6 (Lax–Wendroff FE, RK3, RK4 counterexample +
  sharp repair) (§5.1).
- [`VariableCoeff.lean`](Papers/arxiv_2312_15546/VariableCoeff.lean) — Variable-coefficient periodic stencils
  (`varCoeffStencilOp`, `varCoeffSymbol`), uniform discrete Lax–Nirenberg sharp Gårding inequality
  (`re_varCoeffStencilOp_le_sharpGarding`), Proposition 5.7 (`variableCoeff_rk_stability`,
  `variableCoeff_rk_stability_of_numericalRadius`), and counterexamples to literal Eq. (5.9) and
  Eq. (5.11) (§5.2).
- [`FourierAndIBVP.lean`](Papers/arxiv_2312_15546/FourierAndIBVP.lean) — Periodic Fourier advection operator
  (`fourierAdvectionOp`), counterexamples to the literal $H^1$ symmetrizer and Proposition 5.8,
  normalized Goodman–Hou–Tadmor weighted symmetrizer (`fourierGHTSymmetrizer`) and repaired Fourier
  RK stability (`fourierAdvectionOp_repaired_rk_stability`), Example 5.9 outflow-augmented centered
  IBVP stability (`ibvpOneSidedDiff_rk_stability`, `ibvpOneSidedDiff_rk3_stability`,
  `ibvpOneSidedDiff_rk4_stability`), and the $2 \times 2$ transposed-symmetrizer counterexample for
  Equation (1.4) (`symmetrizer_transposed_order_counterexample`) (§5.2–§5.3).

## Verification

Verified on a clean build of `Papers.«arxiv-2312.15546»` via `lake build`, `lake exe runLinter`,
scoped `lake exe module-system`, and `lake exe axioms --module`.

## Formalization Notes

This section records statement discrepancies and formalization adjustments identified in the
compiled LaTeX source `Tadmor_RK_is_stable_2023-12-24_.tex`
(`arXiv:2312.15546v1`, Eitan Tadmor, *Runge-Kutta methods are stable*, 2023-12-24) during
formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Each item includes a compiled source reference, verified counterexamples or boundary witnesses in
`namespace Papers.«arxiv-2312.15546»` where applicable, and the sharp repaired formulation used in
the formalization.

---

### 1. Symmetrizer multiplication order in Equation (1.4)

- **Source reference**: `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 304 and 312 (Equation (1.4)).
- **Discrepancy**: Lines 304 and 312 print the semi-boundedness and negativity inequalities in the
  order $\mathbb{H}_N \mathbb{L}_N^\top + \mathbb{L}_N \mathbb{H}_N \le 2\eta \mathbb{H}_N$ and
  $\mathbb{H}_N \mathbb{L}_N^\top + \mathbb{L}_N \mathbb{H}_N \le 0$. By contrast, the energy
  derivative identity along $\dot{\mathbf{y}} = \mathbb{L}_N \mathbf{y}$ (line 316, Equation (1.5)),
  the strong coercivity bound (line 763, Equation (3.12)), the proof of Theorem 4.4 (line 896), and
  the initial-boundary value computation (line 1307) use the adjoint order
  $\mathbb{L}_N^* \mathbb{H}_N + \mathbb{H}_N \mathbb{L}_N \le 0$ (whose quadratic form is
  $2\,\mathrm{Re}\,\langle \mathbb{L}_N \mathbf{x}, \mathbf{x} \rangle_{\mathbb{H}_N}$).
- **Lean counterexample**: `Papers.«arxiv-2312.15546».symmetrizer_transposed_order_counterexample`
  (`FourierAndIBVP.lean`) constructs the $2 \times 2$ matrix $L = \mathrm{ibvpOneSidedDiff}\;2\;1\;1$
  and positive-definite $H = \mathrm{diag}(1, 2)$, proving $L^* H + H L \le 0$ whereas neither
  $H L^* + L H \le 0$ nor $H L^\top + L H \le 0$ holds (and symmetrically for $L' = L^*$).
- **Repaired formulation**: `Defs.lean` and all downstream modules use $L^* H + H L \le 2\eta H$ and
  $L^* H + H L \le 0$ (`Papers.«arxiv-2312.15546».semiBounded_iff_re_weightedNumericalRange_le`,
  `Papers.«arxiv-2312.15546».weightedNegative_iff_re_weightedNumericalRange_nonpos`,
  `Papers.«arxiv-2312.15546».norm_exp_smul_le_of_semiBounded`).

---

### 2. Section 2.1 diagonal rescaling, Equation (2.2) small-off-diagonal regime, line 539 dissipativity scaling, and RK4 real-axis stability bound

- **Source references**: `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 478, 489, 492–498 (diagonal
  rescaling and Equations (2.2)–(2.3)), line 539 (strict dissipativity of $\mathbb{D}_N^+$ following
  Equation (2.7)), and lines 560–562 (RK4 spectral CFL bound).
- **Discrepancies & adjustments**:
  1. **Diagonal rescaling conjugation order**: Line 478 (and lines 489, 493) writes
     $\|S_\delta \mathbb{R}_N S_\delta^{-1}\| = \|\{\mathbb{R}_{ij}\delta_\epsilon^{i-j}\}_{j>i}\|
     \le \epsilon$ with $S_\delta = \mathrm{diag}(\delta_\epsilon, \delta_\epsilon^2, \dots,
     \delta_\epsilon^N)$ for a strictly upper triangular matrix $\mathbb{R}_N$ ($j > i$). Because
     $i - j < 0$ above the diagonal, $S_\delta \mathbb{R}_N S_\delta^{-1}$ amplifies strictly upper
     triangular entries by $\delta_\epsilon^{-1}$ when $0 < \delta_\epsilon < 1$. The inverse
     conjugation $S_\delta^{-1} \mathbb{R}_N S_\delta$ produces positive factors
     $\delta_\epsilon^{j-i}$ ($j > i$).
  2. **Small-off-diagonal regime in Equation (2.2)**: Lines 492–493 state
     $\|\mathcal{P}_s^n(\Delta t \mathbb{L}_N)\| \le (2\|\mathbb{R}_N\|_F / (1 - \theta))^{N-1}
     ((1 + \theta)/2)^n$ unconditionally. When $2\|\mathbb{R}_N\|_F < 1 - \theta$ (for instance,
     $\mathbb{R}_N = 0$, $N \ge 2$, and $n = 0$), the rescaling parameter $\delta_\epsilon =
     (1 - \theta)/(2\|\mathbb{R}_N\|_F)$ exceeds $1$ and the printed prefactor drops below $1$
     (vanishing at $\mathbb{R}_N = 0$), whereas $\|G^0\| = \|I\| = 1$. Directly bounding
     $\|\Lambda_{\mathcal{P}} + \mathbb{R}_N\| \le \theta + \|\mathbb{R}_N\|_F \le (1+\theta)/2$
     in that regime gives prefactor $1$, yielding the uniform bound with
     $\max\bigl(1, (2\|\mathbb{R}_N\|_F / (1 - \theta))^{N-1}\bigr)$.
  3. **Omitted $1 / \Delta x$ factor in line 539 strict dissipativity**: Immediately after
     Equation (2.7) ($\mathbb{D}_N^+ = \frac{1}{\Delta x}(-I + \mathbb{J}_0)$), line 539 prints
     $(\mathbb{D}_N^+)^\top + \mathbb{D}_N^+ \le -2\bigl(1 - \cos(\frac{\pi}{N+1})\bigr)\mathbb{I}_N$,
     omitting the scaling factor $1/\Delta x$. The exact bound carries $-2\Delta x^{-1}$ for all
     $\Delta x > 0$, which reduces to the printed inequality whenever $0 < \Delta x \le 1$ (in
     particular for $\Delta x = 1/N$ on $[0, 1]$).
  4. **RK4 real-axis spectral CFL bound**: Lines 560–562 derive the spectral CFL condition
     $0 < a\delta \le R_4 = 2\sqrt{2}$ from $|\mathcal{P}_4(-a\delta)| \le 1$. However,
     $R_4 = 2\sqrt{2}$ is the imaginary-axis interval radius, which lies strictly outside the
     real-axis stability interval of $\mathcal{P}_4$: at $z = -2\sqrt{2}$,
     $|\mathcal{P}_4(-2\sqrt{2})| = |23 - 14\sqrt{2}| / 3 > 1$, and norm instability of
     $\mathcal{P}_4(\Delta t \cdot a \mathbb{D}_N^+)$ already occurs at $a\delta = 2 < 2\sqrt{2}$.
- **Lean counterexamples**:
  - `Papers.«arxiv-2312.15546».not_frobenius_rescaling_printed_order` (`Limitations.lean`) proves
    $1 < \|S_\delta \mathbb{J}_0 S_\delta^{-1}\|$ on the $2 \times 2$ nilpotent shift for every
    $0 < \delta < 1$.
  - `Papers.«arxiv-2312.15546».one_lt_norm_rkPoly4_neg_two_sqrt_two` (`Limitations.lean`) proves
    $1 < |\mathcal{P}_4(-2\sqrt{2})|$, and
    `Papers.«arxiv-2312.15546».rk4_oneSidedDiff_spectral_cfl_unstable` proves uniform spectrum
    $|\lambda| = 1/3$ paired with unbounded power growth of $\mathcal{P}_4(\Delta t \cdot a
    \mathbb{D}_N^+)^m$ at $a \Delta t / \Delta x = 2$.
- **Repaired formulation**: `Papers.«arxiv-2312.15546».l2_opNorm_inv_diagScale_mul_strictUpper_le`
  proves $\|S_\delta^{-1} R S_\delta\| \le \delta \|R\|_F$;
  `Papers.«arxiv-2312.15546».triangular_schur_pow_bound` (`Limitations.lean`) proves Equation (2.2)
  with prefactor $\max\bigl(1, (2\|R\|_F / (1 - \theta))^{N-1}\bigr)$ (and
  `triangular_schur_pow_at_pred` recovers Equation (2.3) directly under $(1 - \theta)/2 \le
  \|R\|_F$); and `oneSidedDiff_strictly_dissipative` / `oneSidedDiff_strictly_dissipative_of_le_one`
  prove both the exact $\Delta x^{-1}$-scaled dissipativity inequality for all $\Delta x > 0$ and
  the literal line 539 bound for $0 < \Delta x \le 1$.

---

### 3. Interior centered-difference prefactor in Equation (3.13)

- **Source reference**: `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 819–828 (Equation (3.13)).
- **Discrepancy**: Line 820 prints $\mathbb{D}_N^0 := \frac{1}{\Delta x}(\mathbb{J}_0 -
  \mathbb{J}_0^\top)$ without the centered-difference factor $\frac{1}{2}$, whereas line 828
  states that $W(\Delta t\, a\,\mathbb{D}_N^0) = [-i R_N, i R_N]$ with $R_N = a \delta
  \cos(\frac{\pi}{N+1})$ ($\delta = \Delta t / \Delta x$; matching the standard $\frac{1}{2\Delta x}$
  scaling as in Example 5.5 and line 1287). With the literal $\frac{1}{\Delta x}$ prefactor, the
  numerical range is $[-2 i R_N, 2 i R_N]$ instead.
- **Lean counterexample**: `Papers.«arxiv-2312.15546».centeredDiffInterior_literal_prefactor_counterexample`
  (`CoerciveStability.lean`) proves for $N = 2$ and every $a, \Delta t, \Delta x > 0$ that
  $i a (\Delta t / \Delta x)$ lies in $W((a\Delta t) \cdot \frac{1}{\Delta x}(\mathbb{J}_0 -
  \mathbb{J}_0^\top))$ but outside $[-i a (\Delta t / \Delta x)\cos(\pi/3),\, i a (\Delta t /
  \Delta x)\cos(\pi/3)]$.
- **Repaired formulation**: `Papers.«arxiv-2312.15546».centeredDiffInterior` (`Defs.lean`) defines
  $\mathbb{D}_N^0 = \frac{1}{2\Delta x}(\mathbb{J}_0 - \mathbb{J}_0^*)$, matching the exact
  numerical-range identity `Papers.«arxiv-2312.15546».numericalRange_centeredDiffInterior_smul`
  (`CoerciveStability.lean`).

---

### 4. Kreiss–Scherer order-$r$ Imaginary Interval Condition (Equations (4.8a)–(4.8b))

- **Source reference**: `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 942–955 (Equations (4.8a)–(4.8b)).
- **Discrepancy**: For $\mathcal{P}_s(z) = \sum_{k=0}^r \frac{z^k}{k!} + \sum_{k=r+1}^s a_k z^k$
  ($r \ge 1$), lines 947–953 omit the $(k!)^{-1}$ normalization converting Taylor coefficients $a_k$
  to the Kreiss–Scherer derivative normalization $P^{(k)}(0) = k!\,a_k$, and state strict `$< 0$`
  for necessity as well as sufficiency. The exact normalized quantity is
  `kreissSchererIICCoeff P r`: $(-1)^{(r+1)/2}((r+1)!\,a_{r+1} - 1)$ for odd $r$, and
  $(-1)^{(r+2)/2}((r+2)!\,a_{r+2} - (r+2)(r+1)!\,a_{r+1} + r + 1)$ for even $r$, where strict
  `< 0` is sufficient for the Imaginary Interval Condition and nonpositivity `≤ 0` is necessary.
- **Lean counterexamples**:
  - `Papers.«arxiv-2312.15546».literal_iic_missing_factorial_counterexample` (`SpectralSetStability.lean`)
    exhibits $r = 1$, $P(z) = 1 + z + \frac{2}{3} z^2$, which satisfies the Imaginary Interval
    Condition while $(-1)^1(a_2 - 1) = 1/3 > 0$.
  - `Papers.«arxiv-2312.15546».literal_iic_non_strict_counterexample` (`SpectralSetStability.lean`)
    exhibits $r = 1$, $P(z) = 1 + z + \frac{1}{2} z^2 + \frac{1}{4} z^3$, which satisfies the
    Imaginary Interval Condition on $[-2, 2]$ while `kreissSchererIICCoeff P 1 = 0`.
- **Repaired formulation**: `Papers.«arxiv-2312.15546».imaginaryIntervalCondition_of_exact_strict_ineq`
  and `Papers.«arxiv-2312.15546».exact_nonpos_of_imaginaryIntervalCondition` (`SpectralSetStability.lean`).

---

### 5. Example 5.4 periodic one-sided difference Runge-Kutta CFL factor

- **Source reference**: `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 1090–1093 (Example 5.4).
- **Discrepancy**: Lines 1090–1093 state for $s = 3, 4$ that $\delta a \le \mathcal{C}_s$ (with
  $\delta = \Delta t / \Delta x$, $a \ge 0$) implies $\delta a (e^{2\pi i j / N} - 1) \in
  B^-_{\mathcal{C}_s}$ for $j = 1, \dots, N$ and secures RK stability. However, at the $\pi$-mode
  ($N = 2$, $j = 1$), $|e^{i\pi} - 1| = 2$, so $|\Delta t\,\widehat{q}(\pi)| = 2\delta a$. Thus
  $\mathcal{C}_s / 2 < \delta a \le \mathcal{C}_s$ violates $B^-_{\mathcal{C}_s}$ containment and
  allows exponential instability.
- **Lean counterexamples**:
  - `Papers.«arxiv-2312.15546».periodicOneSidedDiff_literal_cfl_rk3_counterexample` (`PeriodicConstant.lean`)
    shows for $N = 2$, $\Delta t = \sqrt{3}$, $a = \Delta x = 1$ ($\delta a = \mathcal{C}_3$) that
    $\Delta t\,\widehat{q}(\pi) = -2\sqrt{3} \notin B^-_{\sqrt{3}}$ and iterates grow as
    $(6\sqrt{3} - 7)^m \|u_0\|$ with amplification $> 3$.
  - `Papers.«arxiv-2312.15546».periodicOneSidedDiff_literal_cfl_rk4_counterexample` (`PeriodicConstant.lean`)
    shows for $N = 2$, $\Delta t = 2 \le 2.61 = \mathcal{C}_4$, $a = \Delta x = 1$ that one RK4 step
    amplifies $u_0 = (1, -1)$ by $5 > 1 + \sqrt{2}$.
- **Repaired formulation**: `Papers.«arxiv-2312.15546».periodicOneSidedDiff_rk_stability` (and
  `periodicOneSidedDiff_rk3_stability`, `periodicOneSidedDiff_rk4_stability` in `PeriodicConstant.lean`)
  establishes stability under the sharp CFL condition $2 a \frac{\Delta t}{\Delta x} \le \mathcal{C}_s$.

---

### 6. Example 5.6 periodic Lax–Wendroff RK4 CFL condition

- **Source reference**: `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 1148–1150 (Example 5.6).
- **Discrepancy**: Lines 1148–1150 assert that $2\delta a \le \mathcal{C}_s$ implies
  $\max_j |\Delta t\,\widehat{q}_{\mathrm{LW}}(2\pi j/N)|^2 \le \max_\xi \{4(\delta a
  \sin(\xi/2)\cos(\xi/2))^2 + 4(\delta a \sin(\xi/2))^4\} \le \mathcal{C}_s^2$ and hence stability
  for $s = 3, 4$. Because the dissipative term at $\xi = \pi$ gives $4(\delta a)^4$, the bound
  $4(\delta a)^4 \le \mathcal{C}_s^2$ requires $2(\delta a)^2 \le \mathcal{C}_s$. For $s = 3$
  ($\mathcal{C}_3 = \sqrt{3} < 2$), $2|a|\delta \le \sqrt{3}$ automatically implies
  $2(a\delta)^2 \le 3/2 < \sqrt{3}$, so the RK3 claim holds. For $s = 4$ ($\mathcal{C}_4 = 2.61 > 2$),
  $2|a|\delta \le 2.61$ permits $|a|\delta \in (\sqrt{2.61/2}, 2.61/2]$, where the $\pi$-mode escapes
  $B^-_{2.61}$ and becomes unstable.
- **Lean counterexample**: `Papers.«arxiv-2312.15546».periodicLaxWendroff_rk4_literal_cfl_counterexample`
  (`PeriodicConstant.lean`) takes $N = 2$, $a = \Delta x = 1$, $\Delta t = 13/10$: here
  $2|a|\Delta t/\Delta x = 2.6 \le 2.61$, yet $\Delta t\,\widehat{q}_{\mathrm{LW}}(\pi) = -169/50 \notin
  B^-_{2.61}$ and two RK4 steps amplify $u_0 = (1, -1)$ beyond $(1 + \sqrt{2})\|u_0\|$.
- **Repaired formulation**: `Papers.«arxiv-2312.15546».periodicLaxWendroff_rk_stability` proves
  stability under $\max(2|a|\frac{\Delta t}{\Delta x}, 2(a\frac{\Delta t}{\Delta x})^2) \le
  \mathcal{C}_s$, specialized to `periodicLaxWendroff_rk3_stability` ($2|a|\frac{\Delta t}{\Delta x}
  \le \sqrt{3}$) and `periodicLaxWendroff_rk4_stability` ($|a|\frac{\Delta t}{\Delta x} \le
  \sqrt{2.61/2}$) (`PeriodicConstant.lean`).

---

### 7. Variable-coefficient locality scaling (Eq. (5.9)) and Proposition 5.7 (Eq. (5.11))

- **Source references**: `Tadmor_RK_is_stable_2023-12-24_.tex`, line 1172 (Equation (5.9))
  and lines 1184–1222 (Equation (5.10) and Proposition 5.7, Equations (5.11)–(5.13)).
- **Discrepancies**:
  1. Line 1172 (Equation (5.9)) writes the locality condition with a stray factor
     $\Delta x = 1/N$: $\Delta x \sum_\alpha \alpha^2 |q_\alpha(x)|_{C^2} \le K_q$. Since
     Eq. (5.8) (line 1166) already multiplies $\sum_\alpha \mathrm{diag}(q_\alpha(x_i))
     \mathbb{E}_N^\alpha$ by $\Delta x^{-1} = N$, the extra $\Delta x$ in Eq. (5.9) allows
     $|q_\alpha|_{C^2} \sim N$, under which $Q^* + Q$ diverges as $\Omega(N)$ instead of
     satisfying uniform semi-boundedness (Eq. (5.10)).
  2. Eq. (5.11) (line 1207) prints
     $\mathbf{u}_{n+1} = \mathcal{P}_s(Q(x, \mathbb{E}_N))\mathbf{u}_n$, omitting the time step
     $\Delta t$ inside $\mathcal{P}_s(\cdot)$. (Companion algebraic normalizations along lines
     1184–1221 align $Q^* + Q \le 2\eta I$, the shifted CFL $\Delta t\,r(Q - \eta I) \le
     \mathcal{C}_s$, and the Lipschitz factor $K_{\mathrm{lip}}$ evaluated at radius $C_s + \Delta t\,\eta$
     with Proposition 5.7's proof via Theorem 4.4.)
- **Lean counterexamples**:
  - `Papers.«arxiv-2312.15546».literal_local_stencil_stray_dx_counterexample` (`VariableCoeff.lean`)
    constructs $q_N(\pm 1, x) = \pm \frac{N}{8\pi^2} \sin(2\pi x)$ satisfying purely imaginary
    symbol $\mathrm{Re}\,\widehat{Q}_N = 0$ and the literal $\Delta x$-scaled $C^2$ bound $\le 2$
    for all $N \ge 1$, while $Q_N^* + Q_N \le 2 B I$ fails for every $B \in \mathbb{R}$.
  - `Papers.«arxiv-2312.15546».prop57_missing_dt_in_statement_counterexample` and
    `Papers.«arxiv-2312.15546».prop57_missing_dt_rk3_counterexample` (`VariableCoeff.lean`) exhibit a
    $2 \times 2$ negative-symbol stencil satisfying all hypotheses of Proposition 5.7 (with
    $\Delta t = 1/4$, $\mathcal{C}_3 = \sqrt{3}$) where $\mathcal{P}_3(\Delta t Q)$ contracts by
    $1/3$ while literal $\mathcal{P}_3(Q)$ amplifies by $17/3 > 1 + \sqrt{2}$.
- **Repaired formulation**: `Papers.«arxiv-2312.15546».re_varCoeffStencilOp_le_sharpGarding`
  (without the stray $\Delta x$ factor) and `Papers.«arxiv-2312.15546».variableCoeff_rk_stability` /
  `variableCoeff_rk_stability_of_numericalRadius` (`VariableCoeff.lean`).

---

### 8. Fourier method grid spacing, $H^1$ symmetrizer, and Proposition 5.8

- **Source reference**: `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 1228 and 1239–1267
  (Equations (5.14)–(5.15) and Proposition 5.8).
- **Discrepancies**:
  1. Line 1228 writes $\Delta x = 1/(2N+1)$, whereas line 1239 and Proposition 5.8 evaluate
     $\sin(x_j)$ and Fourier modes $e^{ijk\Delta x}$ on $[0, 2\pi]$ with $\Delta x = 2\pi / (2N+1)$.
  2. Lines 1241–1264 assert that the standard discrete $H^1$ symmetrizer $\mathbb{H}_N = I +
     \mathbb{D}_N^* \mathbb{D}_N$ (corresponding to $|\mathbf{u}|_{H^1}^2 = \sum_{|k|\le N} (1 +
     k^2)|\widehat{u}_k|^2$ in line 1247) satisfies $Q(\mathbb{D}_N^\mathbb{F})^\top \mathbb{H}_N +
     \mathbb{H}_N Q(\mathbb{D}_N^\mathbb{F}) \le \mathbb{H}_N$ and $N^{-2}\mathbb{I} \le
     \mathbb{H}_N \le 4\mathbb{I}$, and Proposition 5.8 asserts $|\mathbf{u}_n|_{\mathbb{H}_N} \le
     (1+\sqrt{2})e^{t_n/2}|\mathbf{u}_0|_{\mathbb{H}_N}$ under $\Delta t \cdot N \le \mathcal{C}_s$.
     Both the literal $H^1$ norm and the $e^{t_n/2}$ rate under $\Delta t \cdot N \le \mathcal{C}_s$
     fail: the Goodman–Hou–Tadmor (1994, Theorem 2.1) symmetrizer requires the trigonometric spatial
     weight $W_N = \mathrm{diag}(\frac{1 + \cos x_j}{2})$ in $\widetilde{H}_N = (1 + N^2)^{-1}(I +
     \mathbb{D}_N^* W_N \mathbb{D}_N)$, which yields $(1 + N^2)^{-1} I \le \widetilde{H}_N \le I$,
     $Q_N^* \widetilde{H}_N + \widetilde{H}_N Q_N \le 3 \widetilde{H}_N$ ($\eta = 3/2$), and
     $r_{\widetilde{H}_N}(Q_N) \le 2\sqrt{1+N^2}$.
- **Lean counterexamples** (`FourierAndIBVP.lean`):
  - `Papers.«arxiv-2312.15546».fourierH1Symmetrizer_fails_semiBounded_one`: at $N = 1$,
    $H_1 = I + \mathbb{D}_1^* \mathbb{D}_1$ fails $Q_1^* H_1 + H_1 Q_1 \le H_1$.
  - `Papers.«arxiv-2312.15546».fourierH1Symmetrizer_fails_upper_bound`: for every $N \ge 2$,
    $I + \mathbb{D}_N^* \mathbb{D}_N \le 4I$ fails.
  - `Papers.«arxiv-2312.15546».fourierSymmetrizer_cond_four_impossible_at_one`: at $N = 1$, no
    positive-definite matrix $H_1$ satisfies $I \le H_1 \le 4I$ together with
    $Q_1^* H_1 + H_1 Q_1 \le H_1$.
  - `Papers.«arxiv-2312.15546».fourierProp58_literal_exp_counterexample`: at $N = 2$ ($2N+1 = 5$)
    and $\Delta t = 4/5$, the CFL condition $\Delta t \cdot N = 8/5 \le \sqrt{3} = \mathcal{C}_3$
    holds, yet an explicit eigenmode of $Q_2$ grows strictly faster than $(1 + \sqrt{2})e^{t_m/2}$
    in every positive-definite $H$-norm and in $\ell^2$.
- **Repaired formulation**: `Papers.«arxiv-2312.15546».fourierGHTSymmetrizer`,
  `fourierGHTSymmetrizer_bounds`, `fourierGHTSymmetrizer_semiBounded`,
  `weightedNumericalRadius_fourierAdvectionOp_le`, and `fourierAdvectionOp_repaired_rk_stability`
  (`FourierAndIBVP.lean`).
