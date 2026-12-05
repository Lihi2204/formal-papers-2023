# On change of slow variables at crossing the separatrices

Lean 4 formalization of Anatoly Neishtadt, *"On change of slow variables at crossing the separatrices"* (`arXiv:2306.05765`), proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record formula discrepancies identified in the compiled LaTeX source `slow_jump.tex` (`arXiv:2306.05765`) during formalization, together with compiling Lean counterexamples and the amended statements used in the formalization.

### 1. Section 4.1 (`slow_jump.tex`, line 562): Omitted $\varepsilon$ in the time-dependent adiabatic invariant jump formula

- **Source location**: Section 4.1, second display equation (`slow_jump.tex`, lines 558–566, specifically line 562).
- **Source formula**:
  $$-\Theta_i \big(\xi_i - \tfrac{1}{2}\big)(b_i - \theta_{i3} b_3)$$
- **Note**: The factor $\varepsilon$ is omitted from this term, leaving an $O(1)$ contribution whereas every other correction term in the expansion carries a factor $\varepsilon$ (or $\varepsilon\ln\varepsilon$). Expanding $S_i(\hat\tau_{3,*} + \hat\tau_{i,*} - \hat\tau_{3,*}) \simeq S_i(\hat\tau_{3,*}) + \Theta_i(\hat\tau_{i,*} - \hat\tau_{3,*})$ (line 554) and substituting `\eqref{tau_3i}` (line 536) yields $-\varepsilon \Theta_i(\xi_i - 1/2)(b_i - \theta_{i3}b_3)$, which also agrees with the corresponding term in the two-DOF slow-fast formula `\eqref{J_sf}` (line 611). Without $\varepsilon$, $2\pi J_+$ fails to converge to $S_i(\hat\tau_{3,*})$ as $\varepsilon \to 0^+$ whenever $\xi_i \neq 1/2$, $\Theta_i \neq 0$, and $b_i \neq \theta_{i3}b_3$.
- **Lean counterexample**: `Papers.arxiv_2306_05765.adiabaticJumpTimeDepMisprint_sub` and `Papers.arxiv_2306_05765.erratum_adiabaticJumpTimeDep_missing_eps_witness` in [`AdiabaticInvariant.lean`](Papers/arxiv_2306_05765/AdiabaticInvariant.lean), instantiated on the $C^3$ asymmetric double-well system `asymmDuffingSystem` at $\tau = 0$, $i = 2$, $\xi_2 = 1/4$ (where $\Theta_2 = 4/3$, $\Theta_3 = 4$, $b_2 = \ln 16$, $b_3 = 2\ln 16$), proving an exact discrepancy of $(1 - \varepsilon)\ln(16)/9 > 0$ for $0 < \varepsilon < 1$ and failure to tend to $S_2(0) = 4/3$ as $\varepsilon \to 0^+$.
- **Formalized statement**: `Papers.arxiv_2306_05765.adiabaticJumpTimeDep` and `Papers.arxiv_2306_05765.adiabaticJumpTimeDep_eq_taylor` (`AdiabaticInvariant.lean`), including the $\varepsilon$ factor and proving $\varepsilon \to 0^+$ convergence in `tendsto_adiabaticJumpTimeDep_zero`.

### 2. Section 4.2 (`slow_jump.tex`, line 577): Misprinted derivative variable in $f_{z,C}$

- **Source location**: Section 4.2 (`slow_jump.tex`, line 577).
- **Source formula**:
  $$f_{z,C} = \left(-\frac{\partial h_C(y,x)}{\partial x},\; \frac{\partial h_C(y,x)}{\partial x}\right)$$
- **Note**: For $z = (y, x)$ under the equations of motion `\eqref{slow-fast}` (line 575: $\dot x = \varepsilon\,\partial H/\partial y$, $\dot y = -\varepsilon\,\partial H/\partial x$), the second component of $f_{z,C}$ is $\partial h_C(y,x)/\partial y$, not $\partial h_C(y,x)/\partial x$. Whenever $\partial_x h_C \neq \partial_y h_C$, the misprinted vector fails to satisfy the identity $(\mathrm{grad}\, S_i \cdot f_{z,C}) = \{S_i, h_C\} = \Theta_i$ (line 599).
- **Lean counterexample**: `Papers.arxiv_2306_05765.erratum_slowFast_fzSaddle_witness` in [`DuffingWitness.lean`](Papers/arxiv_2306_05765/DuffingWitness.lean), instantiated on `slowFastDuffingSystem` ($H(p,q,y,x) = \frac{1}{2}p^2 - \frac{1}{2}(2+y+x)q^2 + \frac{1}{4}q^4 + 2y + x$) at $z = 0$, where $h_C(y,x) = 2y + x$, $(-\partial_x h_C, \partial_x h_C) = (-1, 1) \neq (-1, 2) = f_{z,C}(0)$, and $\langle \nabla S_i, (-1, 1)\rangle = 0 \neq 2\sqrt{2} = \{S_i, h_C\}(0)$.
- **Formalized statement**: `Papers.arxiv_2306_05765.fzC2D` and `Papers.arxiv_2306_05765.slowFastHamSystem_fzSaddle` (`AdiabaticInvariant.lean`), deriving $f_{z,C} = (-\partial_x h_C, \partial_y h_C)$ from `PerturbedHamSystem.hasFDerivAt_saddleEnergy`.

### 3. Section 3.2(b) (`slow_jump.tex`, line 314): Omitted $\varepsilon$ in the definition of $\xi_3$

- **Source location**: Section 3.2(b) (`slow_jump.tex`, line 314).
- **Source formula**: $\xi_3 = h_0 / \Theta_3$.
- **Note**: Because the energy increment per round is $\Delta = \varepsilon\Theta_3$ (line 285), the dimensionless crossing parameter is $\xi_3 = h_0 / (\varepsilon\Theta_3)$, as later used in Section 3.3 (line 381: $h_0 = \varepsilon\Theta_3\xi_3$) and in the cancellation reducing lines 353–355 to lines 362–364 of `\eqref{combined_outer}`. With $\xi_3 = h_0 / \Theta_3$, the identity $-h_0/\Theta_3 + \varepsilon\xi_3 = 0$ fails whenever $\varepsilon \neq 1$.
- **Lean counterexample**: `Papers.arxiv_2306_05765.erratum_xi3_missing_eps_witness` in [`AdiabaticInvariant.lean`](Papers/arxiv_2306_05765/AdiabaticInvariant.lean), instantiated on `asymmDuffingSystem` at $\tau = 0$ ($\Theta_3 = 4$, $h_0 = 1/2$, $\varepsilon = 1/4$), proving a discrepancy of $-(3/16 + (\ln 2)/16) \neq 0$ between the unsimplified and simplified outer expansions.
- **Formalized statement**: `Papers.arxiv_2306_05765.outerCombinedZ₀`, `outerCombinedZ₀Simplified`, and `outerCombinedZ₀_eq_simplified` in [`JumpFormula.lean`](Papers/arxiv_2306_05765/JumpFormula.lean) using $\xi_3 = h_0 / (\varepsilon\Theta_3)$.

### 4. Section 3.2(b) (`slow_jump.tex`, line 299): Duplicate factor $a$ in the trapezoidal bracket

- **Source location**: Section 3.2(b) (`slow_jump.tex`, line 299).
- **Source formula**:
  $$a\frac{f_{z,C}}{\Theta_3}\left[\int_{h_n}^{h_{n+1}}(-2\ln h)\,dh - \varepsilon\Theta_3\left(-\frac{1}{2}\ln h_n - a\ln(h_n + \varepsilon\Theta_1) - \frac{1}{2}\ln h_{n+1}\right)\right]$$
- **Note**: The coefficient $a$ was already factored outside the bracket on line 297, so the middle term inside the bracket should be $-\ln(h_n + \varepsilon\Theta_1)$ rather than $-a\ln(h_n + \varepsilon\Theta_1)$ (compare lines 286 and 291). Whenever $a \neq 1$, the extra factor alters the step difference by $a(a-1)\varepsilon\Theta_3\ln(h_n + \varepsilon\Theta_1)$.
- **Lean counterexample**: `Papers.arxiv_2306_05765.erratum_trap_extra_a_discrepancy` and `Papers.arxiv_2306_05765.erratum_trap_extra_a_witness` in [`DuffingWitness.lean`](Papers/arxiv_2306_05765/DuffingWitness.lean) for $a = 2$, $h_0 = 1/4$, $\varepsilon\Theta_3 = 1/4$.
- **Formalized statement**: `Papers.arxiv_2306_05765.outerDiscreteDeltaZ` and `sum_outerAvgDeltaZ_sub_discrete_eq` in [`AveragedSteps.lean`](Papers/arxiv_2306_05765/AveragedSteps.lean).

### 5. Section 2 (`slow_jump.tex`, line 153): Denominator index $b_1$ instead of $b_i$ in inner $u_{h,1}$

- **Source location**: Section 2 (`slow_jump.tex`, line 153, for domain $G_i$, $i = 1, 2$).
- **Source formula**:
  $$\frac{1}{T}\int_0^T\left(t - \frac{T}{2}\right)f_h\,dt = -\frac{d_i}{-a\ln|h| + b_1} + O(\sqrt{|h|})$$
- **Note**: For $i = 2$, the period denominator is $-a\ln|h| + b_2$ (matching line 117 and line 156 for $F_z$). When $b_1 \neq b_2$ and $d_2 \neq 0$, the difference between the $b_1$- and $b_2$-denominators is asymptotic to $d_2(b_1 - b_2)/(a\ln|h|)^2$, which dominates $O(\sqrt{|h|})$ as $h \to 0^-$.
- **Lean counterexample**: `Papers.arxiv_2306_05765.erratum_innerAvgUh1_blowup` and `Papers.arxiv_2306_05765.erratum_innerAvgUh1_witness` in [`DuffingWitness.lean`](Papers/arxiv_2306_05765/DuffingWitness.lean), together with `Papers.arxiv_2306_05765.erratum_asymmDuffing_b1_ne_b2` in [`AdiabaticInvariant.lean`](Papers/arxiv_2306_05765/AdiabaticInvariant.lean) realizing $b_1 - b_2 = 1 \neq 0$ on `asymmDuffingSystem` at $\tau = 1$ via `tendsto_duffingLoopPeriod_add_log_scaled`.
- **Formalized statement**: `Papers.arxiv_2306_05765.innerAvgUh1` (`PerturbedSystem.lean`) and `approxPeriod_mul_innerAvgUh1` (`AveragedSteps.lean`) using $b_i$.

### Minor typographical notes corrected directly

The following notation/formatting misprints in `slow_jump.tex` were corrected directly without affecting the mathematical statements: omitted subscript $z$ in $f(p,q,z,0)$ inside $F_z$ (line 110); $\hat z_n$ for $\hat z_N$ (lines 238, 393); $h = h_0$ for $h = h_0'$ (line 408); omitted `+` sign between lines 484 and 485 in `\eqref{for_jump_0}`; and omitted closing parenthesis after $\theta_{i3}(1 - \xi_i)$ in `\eqref{z_3i}` (line 505), `\eqref{tau_3i}` (line 535), Section 4.1 (line 561), and `\eqref{J_sf}` (line 610).

## Source & Attribution

- **Title**: *On change of slow variables at crossing the separatrices*
- **Author(s)**: Anatoly Neishtadt
- **Copyright**: Copyright © 2023 Anatoly Neishtadt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05765 (`arXiv:2306.05765`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

All declarations compile in Lean 4 (`v4.36.0`) using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **What is formally proved**:
  - Perturbed one-DOF Hamiltonian phase-space systems `PerturbedHamSystem d` (`PerturbedSystem.lean`), hyperbolic saddle conditions (`IsSaddleAt`), exact unperturbed energy conservation, perturbed relative-energy chain rules (`hasDerivAt_relEnergy`, `hasDerivAt_relEnergy_of_indep`), and $h \to 0^\pm$ limits of the first-order averaging corrections `outerAvgUh1`, `outerAvgUz1`, `innerAvgUh1`, and `innerAvgUz1`.
  - Discrete-vs-integral logarithmic trapezoidal remainder asymptotics via Stirling's formula (`GammaTrapezoid.lean`), proving quantitative $O(1/N)$ convergence for both single-loop (`singleLoopTrapSum`) and figure-eight double-loop (`doubleLoopTrapSum`) sums.
  - Section 3 averaged-ODE and step derivations (`AveragedSteps.lean`, `AveragedWitnesses.lean`): exact integration of the principal averaged ODEs (`outerAvgField_integral_eq`, `innerAvgField_integral_eq`), `HasDerivAt` Step (c) linearizations (`outerAvgZ_linearization`, `innerAvgZ_linearization`), round-by-round Step (b) reductions to `GammaTrapezoid` (`sum_outerAvgDeltaZ_sub_discrete_eq`, `sum_innerAvgDeltaZ_sub_discrete_eq`, `tendsto_outerStepB`, `tendsto_innerStepB`), and explicit smooth globally invertible $a = 1$ `HasDerivAt` trajectory witnesses (`outerAvgTrajectory_witness`, `innerAvgTrajectory_witness`).
  - Section 3 jump formulas and slow-time shift (`JumpFormula.lean`): combined expansions (`outerCombinedZ₀`, `passageDeltaZ`, `innerCombinedZ₀'`), exact algebraic and log-Gamma cancellations (`slowVarJumpRaw_eq_slowVarJump`), the $(N_{\mathrm{out}}, N_{\mathrm{in}}) \to (\infty, \infty)$ asymptotic derivation `tendsto_asymptotic_jump_derivation` of `\eqref{z_3i}` (`slowVarJump`), and slow-time augmentation `PerturbedHamSystem.withSlowTime` specializing to `\eqref{tau_3i}` (`slowTimeShift`).
  - Section 4 adiabatic-invariant jump derivations (`AdiabaticInvariant.lean`): time-dependent one-DOF systems (`timeDepHamSystem`), derivation of the repaired jump formula `adiabaticJumpTimeDep` from `slowTimeShift`, $\varepsilon \to 0^+$ adiabatic convergence (`tendsto_adiabaticJumpTimeDep_zero`), two-DOF slow-fast Hamiltonian systems (`slowFastHamSystem`), exact energy conservation along perturbed slow-fast trajectories (`slowFastHamSystem_H_eq_const`), Fréchet-derivative proof of $f_{z,C} = (-\partial_x h_C, \partial_y h_C)$ (`slowFastHamSystem_fzSaddle`), Poisson-bracket inner-product identities for `\eqref{J_sf}` (`adiabaticJumpSlowFast_eq_slowVarJump`), $2 \times 2$ energy-level Cramer elimination (`cramer_grad2D_inner_eq`), and quantitative Taylor remainder bounds.
  - Concrete $1$- and $2$-DOF double-well Hamiltonian witnesses, homoclinic contour integrals, and canonical symplectic bridges (`DuffingWitness.lean`, `ContourIntegrals.lean`, `SymplecticBridge.lean`): a $C^3$ asymmetric time-dependent system (`asymmDuffingSystem`) and a $2$-DOF slow-fast double-well system (`slowFastDuffingSystem`), verified hyperbolic saddles, explicit $\mathrm{sech}$-type homoclinic separatrices, exact loop areas and positive rates $\Theta_1, \Theta_2, \Theta_3 > 0$, exact improper contour integrals $\int f_h\,dt = -\Theta_i$ and $\int F_z\,dt = A_i$, rigorous proof of the near-separatrix logarithmic period constant $b_0 = \ln 16$ via dominated convergence (`tendsto_duffingLoopPeriod_add_log`), `TauCeti.stdSymplecticForm` bridges for fast and two-DOF slow-fast Hamiltonian trajectories (`slowFastHamSystem_isPerturbedTrajectory_iff_stdSymplectic`), joint intended-domain non-vacuity checks, and formal counterexamples for five source formula discrepancies.
- **Explicit boundaries**:
  - Intermediate averaging and near-separatrix Poincaré-map remainder estimates cited by the paper from Neishtadt (2017) and Neishtadt–Okunev (2022) are outside the derivations proved in the note itself; accordingly, the Section 3 and Section 4 jump derivations in Lean begin from the near-separatrix expansions and discrete round-by-round sums.
  - The graphic file `eight_m_copy` referenced in `slow_jump.tex` is absent from the staged arXiv LaTeX archive; the figure-eight phase portrait is realized analytically by the explicit double-well systems in `DuffingWitness.lean`.

## Module Map

| Source section (`slow_jump.tex`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Sections 1–2 (`\label{ss2.1}`, `\eqref{perturbed}`, `\eqref{e:varchange}`) | [`PerturbedSystem.lean`](Papers/arxiv_2306_05765/PerturbedSystem.lean) | `PerturbedHamSystem`, `IsSaddleAt`, energy chain rules, `approxPeriod`, outer/inner `u_{h,1}`, `u_{z,1}`, `avgVarChange` |
| Section 3.2(b), 3.4(b) (trapezoidal sums) | [`GammaTrapezoid.lean`](Papers/arxiv_2306_05765/GammaTrapezoid.lean) | `sum_range_log_add`, Stirling error bound, `singleLoopTrapSum`, `doubleLoopTrapSum`, $O(1/N)$ limits |
| Section 3.2(a)–(d), 3.4(a)–(d) (averaged steps) | [`AveragedSteps.lean`](Papers/arxiv_2306_05765/AveragedSteps.lean) | `outerAvgField`, `innerAvgField`, `outerStepA`, `innerStepA`, `outerAvgZ_linearization`, Step (b) reductions |
| Section 3.2(a),(c), 3.4(a),(c) (trajectory witnesses) | [`AveragedWitnesses.lean`](Papers/arxiv_2306_05765/AveragedWitnesses.lean) | `outerPeriodAntideriv`, `outerPeriodTimeEquiv`, `outerAvgTrajectory`, `innerAvgTrajectory`, `a = 1` Step (c) witnesses |
| Section 3 (`\label{s_jos}`, `\eqref{z_3i}`, `\eqref{tau_3i}`) | [`JumpFormula.lean`](Papers/arxiv_2306_05765/JumpFormula.lean) | `outerCombinedZ₀`, `passageDeltaZ`, `innerCombinedZ₀'`, `slowVarJump`, `tendsto_asymptotic_jump_derivation`, `withSlowTime`, `slowTimeShift` |
| Sections 1–2, 4.1–4.2 (concrete systems & formalization notes) | [`DuffingWitness.lean`](Papers/arxiv_2306_05765/DuffingWitness.lean) | `asymmDuffingSystem`, `duffingLoopPeriod` ($b_0 = \ln 16$), `slowFastDuffingSystem`, `slowFastPoisson`, formalization notes witnesses |
| Sections 2, 4.2 (separatrix contour integrals) | [`ContourIntegrals.lean`](Papers/arxiv_2306_05765/ContourIntegrals.lean) | `asymmRightOrbit_integral_fh`, `asymmLeftOrbit_integral_fh`, `slowFastHamSystem_Fz_eq`, `slowFastZeroOrbitPos_integral_{fh,Fz}` |
| Section 4 (`\eqref{slow-fast}`, `\eqref{J_sf}`) | [`AdiabaticInvariant.lean`](Papers/arxiv_2306_05765/AdiabaticInvariant.lean) | `timeDepHamSystem`, `adiabaticJumpTimeDep`, `slowFastHamSystem`, `adiabaticJumpSlowFast`, `cramer_grad2D_inner_eq`, joint witnesses |
| Sections 1, 4.2 (`TauCeti.stdSymplecticForm` bridges) | [`SymplecticBridge.lean`](Papers/arxiv_2306_05765/SymplecticBridge.lean) | `perturbedField_zero_eq_stdSymplecticForm`, `slowFastPoisson_eq_stdSymplecticForm`, `slowFastCanonicalH`, `slowFastToSymp`, trajectory equivalence |
| Umbrella re-export | [`../arxiv-2306.05765.lean`](Papers/arxiv_2306_05765/) | Public re-export of all submodules under `Papers.arxiv_2306_05765` |
| Discrepancies & counterexamples | `## Formalization Notes` | Statement discrepancies in `arXiv:2306.05765` with Lean counterexamples and repairs |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2306_05765'
lake exe axioms --module 'Papers.arxiv_2306_05765'
```
