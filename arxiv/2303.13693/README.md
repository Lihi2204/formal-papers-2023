# Convergence of a Simple Discretization of the Finite Hilbert Transformation (`arXiv:2303.13693v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Costabel's paper *Convergence of a simple discretization of the finite Hilbert transformation* (`arXiv:2303.13693v2`, compiled source `Conv1D-v2.tex`).

All theorems and auxiliary constructions in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`.

## Source & Attribution

- **Title**: *Convergence of a simple discretization of the finite Hilbert transformation*
- **Author(s)**: Martin Costabel
- **Copyright**: Copyright © 2023 Martin Costabel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.13693 (`arXiv:2303.13693v2`); DOI: https://doi.org/10.1016/j.camwa.2023.09.004
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all definitions, constructions, lemmas, propositions, theorems, and analytic solution examples in Sections 1–4 of `Conv1D-v2.tex` under standard Lean axioms, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Whole-line and finite Hilbert transforms built from `TauCeti.rieszTransform ℂ (1 : ℝ)` and `Lp ℂ p (volume.restrict (Ioo a b))`.
- Numerical range resolvent bounds and compression using `PaperLib.Analysis.InnerProductSpace.NumericalRange`.
- Constant-density quadrature error using `PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint`.
- Periodic symbol Fourier analysis via `AddCircle.haarAddCircle`, `AddCircle.liftIoc`, and `TauCeti.fourierCoeff_smul_fourierBasis`.

Two empirical figures in Section 4 (`Figure 2` and `Figure 3`, plotting discrete errors and convergence curves for N = 10, 50, 250, 1250 and N = 10 * 3^j) report floating-point experiments rather than formal theorems; Section 4's normalized test setup, exact solutions, and theoretical rate corollaries are formalized in `NumericalExamples.lean`. In addition, Proposition 3.2 (`norm_consistencyError_le`, `norm_consistencyError_le_of_vanish_endpoints`, together with its component bounds `norm_consDiagTerm_le`, `norm_sum_consOffDiagHolderTerm_le`, and `norm_sum_consOffDiagKernelTerm_le`), Theorem 3.3 (`discreteError_l2_convergence_of_vanish_endpoints`, and `discreteError_l2_convergence_alpha_one`), Eq. (3.12) (`consistencyError_l2_boundary_layer_le`), and Theorem 3.4 (`approxError_l2_convergence`) carry the benign asymptotic mesh refinement guard `2 ≤ N` (`h = 1 / N ≤ 1 / 2`), avoiding the degenerate single-panel case `N = 1` where `|log h| = log 1 = 0`.

## Module Map

- [Defs.lean](Papers/arxiv_2303_13693/Defs.lean): Function and sequence Hilbert spaces (`L2Real`, `L2Interval`, `l2Int`, `l2Fin`, `l2Sub`), Cauchy principal value `cauchyPV`, whole-line and finite Hilbert operators (`wholeLineHilbertOp`, `finiteHilbertOp`), midpoint-aligned meshes `MidpointMesh`, discrete Hilbert kernel/matrix `discreteHilbertMatrix`, Toeplitz symbol `toeplitzSymbol`, approximants (`piecewiseConstApprox`, `nystromInterpolant`), and error vectors/functions (`consistencyError`, `discreteError`, `approxError`).
- [NumericalRangeResolvent.lean](Papers/arxiv_2303_13693/NumericalRangeResolvent.lean): Numerical range compression (`numericalRange_isometry_compression`), resolvent bounds `‖(λ Id - B)⁻¹‖ ≤ dist(λ, W(B))⁻¹`, and whole-line Hilbert operator properties (`isSelfAdjoint_wholeLineHilbertOp`, `wholeLineHilbertOp_comp_self`).
- [MellinContour.lean](Papers/arxiv_2303_13693/MellinContour.lean): Mellin transform integrals and rectangular hyperbolic-secant contour evaluation supporting the continuous spectrum proof.
- [ApproxEigenfunctions.lean](Papers/arxiv_2303_13693/ApproxEigenfunctions.lean): Approximate eigenfunction family (`approxEigenfun`) and exact Koppelman–Pincus Mellin/Plancherel quadratic-form asymptotic limits.
- [Stability.lean](Papers/arxiv_2303_13693/Stability.lean): Exact spectrum and closure of numerical range `spectrum ℂ (finiteHilbertOp a b) = [-1, 1]` and exact continuous resolvent identity (Proposition 2.1, continuous half).
- [ToeplitzOperator.lean](Papers/arxiv_2303_13693/ToeplitzOperator.lean): Periodic symbol `toeplitzSymbolLp` on `AddCircle (2 * π)`, exact Fourier coefficients matching `discreteHilbertEntry`, bi-infinite Toeplitz operator `toeplitzHilbertOp` on `ℓ²(ℤ)`, self-adjointness, and spectrum `[-1, 1]`.
- [DiscreteStability.lean](Papers/arxiv_2303_13693/DiscreteStability.lean): Finite Toeplitz compressions `discreteHilbertOp` / `discreteHilbertSubOp`, eigenvalue inclusion in `[-1, 1]`, uniform resolvent estimates, strong convergence of Galerkin projections `gridProj`, Céa's identity `cea_galerkin_error_eq`, and stability converse (Proposition 2.1, discrete half).
- [LpSpectrum.lean](Papers/arxiv_2303_13693/LpSpectrum.lean): Generalized eigenfunctions `genEigenfun`, spectral circle arcs `circleArc`, relation `λ = -i cot(πα)`, and sharp `Lᵖ(a, b)` integrability threshold `1 - 1/p < Re α < 1/p` for `lpEigenfun` (Section 2.2).
- [CotangentMellin.lean](Papers/arxiv_2303_13693/CotangentMellin.lean): Beta/Mellin cotangent and cosecant improper-integral identities supporting the principal-value eigenfunction computations.
- [LpSpectrumPV.lean](Papers/arxiv_2303_13693/LpSpectrumPV.lean): Cauchy principal value formulas `finiteHilbertApply_lpEigenfun` and `finiteHilbertApply_genEigenfun` on `(a, b)`.
- [CauchyIntegral.lean](Papers/arxiv_2303_13693/CauchyIntegral.lean): Cauchy integral `cauchyIntegral`, holomorphicity outside `[a, b]`, `O(|z|⁻¹)` bound, and jump equivalence `jump_relation_iff_sie`.
- [ExactSolutionsLog.lean](Papers/arxiv_2303_13693/ExactSolutionsLog.lean): Logarithmic exact solution family `exactCauchy0`, `exactSol0`, and `exactRhs0`.
- [ExactSolutionsSqrt.lean](Papers/arxiv_2303_13693/ExactSolutionsSqrt.lean): Square-root exact solution family `exactCauchy1`, `exactSol1`, and `exactRhs1`.
- [ExactSolutions.lean](Papers/arxiv_2303_13693/ExactSolutions.lean): Power-function family `exactCauchy2`, `exactSol2`, `exactRhs2`, and unified Section 2.3 exact solutions.
- [ApproxSchemes.lean](Papers/arxiv_2303_13693/ApproxSchemes.lean): Panel geometry, regularized Cauchy principal value splitting `cauchyPV_holder_eq`, Nyström pole residue `tendsto_nystromInterpolant_pole_residue`, punctured Nyström nodal equivalence `nystromInterpolant_node_eq_iff` and punctured limit `tendsto_nystromInterpolant_sub_pole_eq_iff`, and collocation quadrature equivalence `collocation_quadrature_eq_system` (Section 3.1).
- [ConstantResidual.lean](Papers/arxiv_2303_13693/ConstantResidual.lean): Antisymmetry `constPanelResidual_antisymm`, Peano kernel representation `constPanelResidual_eq_peano`, constant-density consistency residual bound `lemma_const` (Lemma 3.1), and boundary-layer localization (Section 3.2).
- [Consistency.lean](Papers/arxiv_2303_13693/Consistency.lean): Decomposition and Hölder bounds `norm_consistencyError_le` and `norm_consistencyError_le_of_vanish_endpoints` (Proposition 3.2, Section 3.2, with `N ≥ 2`).
- [FiniteHilbertBridge.lean](Papers/arxiv_2303_13693/FiniteHilbertBridge.lean): Bridge identifying `finiteHilbertOp` with `finiteHilbertApply` on Hölder/`L²` functions, `L²` boundary traces, and whole-line spectrum `{-1, 1}`.
- [KoppelmanPincusEquiv.lean](Papers/arxiv_2303_13693/KoppelmanPincusEquiv.lean): Explicit unitary equivalence `koppelmanPincusEquiv : L²(a, b) ≃ₗᵢ L²(-1, 1)` built via log-odds pullback, Plancherel Fourier transform, and `tanh` pushforward.
- [KoppelmanPincus.lean](Papers/arxiv_2303_13693/KoppelmanPincus.lean): Diagonalization `finiteHilbertOp_eq_conj_multXiOp`, injectivity and dense range on `[-1, 1]`, and unified `List.TFAE` Proposition 2.1 (`proposition_2_1_tfae`).
- [LpSolvability.lean](Papers/arxiv_2303_13693/LpSolvability.lean): Non-uniqueness for `1 ≤ p < 2` and uniqueness for `p ≥ 2` in Section 2.2.
- [LpSolvabilityConstOne.lean](Papers/arxiv_2303_13693/LpSolvabilityConstOne.lean): Explicit Koppelman–Pincus transform of `1`, non-existence on `[-1, 1]` for `p ≥ 2`, and sharp `Lᵖ` membership criterion `memLp_exactSol2_iff`.
- [LpSolvabilitySharp.lean](Papers/arxiv_2303_13693/LpSolvabilitySharp.lean): Explicit `Lᵖ(a, b)` solvability for `f ≡ 1` when `1 ≤ p < 2` and `finiteHilbertOp` bridge for `exactSol2`.
- [LpSolvabilityLens.lean](Papers/arxiv_2303_13693/LpSolvabilityLens.lean): Sharp non-existence throughout the open `Lᵖ` spectral lens `1/p < Re α < 1 - 1/p` for `2 < p ≤ ∞` (`nonexistence_of_const_one_lens`).
- [Convergence.lean](Papers/arxiv_2303_13693/Convergence.lean): Unified Proposition 2.1 (`proposition_2_1_stability`), discrete error equation (`discreteError_system_eq`), Theorem 3.3 (`discreteError_l2_convergence_of_vanish_endpoints`, `N ≥ 2`), Section 3.4 decompositions (`approxError_l2_sq_le`, `consistencyError_l2_boundary_layer_le`), Theorem 3.4 (`approxError_l2_convergence`, `N ≥ 2`), and the `Lᵖ` / `L∞` bounds (`approxError_eLpNorm_le`, `approxError_eLpNorm_top_le`).
- [NumericalExamples.lean](Papers/arxiv_2303_13693/NumericalExamples.lean): Section 4 test interval `[-0.15, 1.35]`, mesh `N = 10k, M = 15k`, normalized exact solutions `numSol0`, `numSol1`, `numSol2`, convergence rate corollaries, and unconditional joint-hypothesis non-vacuity witnesses (`nonvacuity_convergence_joint_witness`, `nonvacuity_headline_theorems_instantiated`).
- [ErrataCounterexamples.lean](Papers/arxiv_2303_13693/ErrataCounterexamples.lean): Compiling counterexamples and discrepancy witnesses for the Section 1/2.1 vs. Sections 2.2–3.4 kernel orientation mismatch, the Section 2.1 `C_S^{-1}` vs. `C_S` resolvent bound typo, the naive principal-branch `w₁` translation in Section 2.3, and the Section 3.4 `Lᵖ` quadratic Hölder norm typo.

## Formalization Notes

All discrepancies listed below are verified against the compiled source `Conv1D-v2.tex` (`arXiv:2303.13693v2`). Every counterexample and repaired theorem is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Kernel Sign Orientation Mismatch (Section 1 / Section 2.1 vs. Sections 2.2–3.4)

- **Source location**: `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 1 `\eqref{E:SIE}` (line 43), Section 1 `\eqref{E:DDD}` (line 56), and Section 2.1 `\eqref{E:Toep}` (line 147), compared with Section 2.2 , Section 2.3 `\eqref{E:jump}` (line 250), and Section 3.1 `\eqref{E:DDA1D}` (line 310).
- **Discrepancy**: In `\eqref{E:SIE}` (line 43) and `\eqref{E:DDD}` (line 56), the singular integral and discrete system are printed with `(x - y)` and `(x_m^N - x_n^N)` in the denominator, and `\eqref{E:Toep}` (line 147) prints the Toeplitz entry `1 / (i π (m - n))` with symbol `σ_T(τ) = sign(τ) - τ / π` (lines 152–153). By contrast, Sections 2.2–3.4 — including the Cauchy integral `w(z)` (line 245), the jump relations `\eqref{E:jump}` (line 250), the exact solutions `u_0, u_1, u_2` (lines 266–287), the discrete system `\eqref{E:DDA1D}` (line 310), the Nyström equation `\eqref{E:Ny}` (line 319), the collocation equation `\eqref{E:Col}` (lines 333–334), and the consistency error `\eqref{E:cjN}` (lines 360–364) — consistently use the opposite `(y - x)` and `(x_n^N - x_m^N)` orientation (`1 / (i π (n - m))`), matching `λ u - A_Ω u = f` with `(A_Ω u)(x) = (1 / (i π)) p.v. ∫_a^b u(y) / (y - x) dy`.
- **Lean 4 counterexamples (`Papers.arxiv_2303_13693.ErrataCounterexamples`)**:
  - `Papers.arxiv_2303_13693.section1_sie_sign_counterexample` proves that on `(0, 1)` with `λ = 2` and `u_0(x) = -2 π i`, the `(y - x)`-oriented operator `finiteHilbertApply 0 1 (exactSol0 0 1)` satisfies `2 u_0 - A_Ω u_0 = f_0` at `x = 3/4` (`exactSol0_satisfies_sie`), whereas the literal `(x - y)`-oriented integral printed in `\eqref{E:SIE}` (line 43) fails the equality.
  - `Papers.arxiv_2303_13693.section2_lpEigenfun_sie_sign_counterexample` proves that `lpEigenfun 0 1 (1 / 4)` lies in `L¹(0, 1)` and satisfies `(-i I - A_Ω) u = 0` at `x = 1/2` with `(y - x)` orientation, whereas the literal `(x - y)` orientation fails at `x = 1/2`.
  - `Papers.arxiv_2303_13693.section1_ddd_vs_dda1d_counterexample` proves that for `N = 1, M = 2`, the `(x_0 - x_1)` entry from `\eqref{E:DDD}` (line 56) equals `-discreteHilbertMatrix 2 0 1` from `\eqref{E:DDA1D}` (line 310) and is distinct from `discreteHilbertMatrix 2 0 1`.
  - `Papers.arxiv_2303_13693.section2_toep_vs_dda1d_sign_mismatch` proves that the `(0, 1)` entry `1 / (i π (0 - 1))` printed in `\eqref{E:Toep}` (line 147) equals `-discreteHilbertEntry 0 1` and differs from `fourierCoeff toeplitzSymbolLp 1 = discreteHilbertEntry 0 1`.
- **Resolution in formalization**: We uniformly adopt the `(y - x)` / `(x_n^N - x_m^N)` orientation of Sections 2.2–3.4 (`wholeLineHilbertOp`, `finiteHilbertApply`, `discreteHilbertEntry`, `discreteHilbertMatrix`) and pair `toeplitzMultOp` with the symbol `-toeplitzSymbolLp` so that `(toeplitzHilbertOp (lp.single 2 n 1)) m = discreteHilbertEntry m n`.

### 2. Section 2.1 Toeplitz Resolvent Bound Typo (`C_S^{-1}` vs. `C_S`)

- **Source location**: `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1 , lines 185–192 (specifically line 191).
- **Discrepancy**: Given the uniform discrete stability hypothesis `‖(λ Id - T^N)^{-1}‖ ≤ C_S` (line 185) and the limiting bound `‖U‖ ≤ C_S ‖F‖` (line 189), line 191 states that `λ Id - T` is invertible with "the norm of the inverse bounded by `C_S^{-1}`", before concluding `dist(λ, C) ≥ C_S^{-1}` on line 192. The bound on `‖(λ Id - T)^{-1}‖` is `C_S` rather than `C_S^{-1}`: whenever `C_S > 1`, the resolvent norm can exceed `C_S^{-1}` (for instance, at `λ = 3/2`, `dist(3/2, [-1, 1]) = 1/2`, so `C_S = 2` satisfies the discrete stability hypothesis while `‖((3/2) Id - T)^{-1}‖ = 2 > 1/2 = C_S^{-1}`).
- **Lean 4 counterexample (`Papers.arxiv_2303_13693.ErrataCounterexamples`)**:
  - `Papers.arxiv_2303_13693.section2_resolvent_inv_cst_counterexample` proves that for `a = 0`, `b = 1`, `a0 = 1/2 ∈ (0, 1)`, `λ = 3/2`, and `C_S = 2`, the uniform discrete bound `‖(λ Id - T_N)^{-1}‖ ≤ 2` holds for all `N`, whereas `‖(λ Id - T)^{-1}‖ ≤ 2` holds and `¬ (‖(λ Id - T)^{-1}‖ ≤ 2⁻¹)`.
- **Repair**: `Papers.arxiv_2303_13693.isUnit_sub_toeplitzHilbertOp_of_uniform_resolvent_bound` proves the sharp resolvent bound `‖(λ Id - T)^{-1}‖ ≤ C_S`, and `Papers.arxiv_2303_13693.notMem_unitRealInterval_and_inv_bound_of_uniform_resolvent_bound` (together with `proposition_2_1_stability`) proves `λ ∉ [-1, 1]` and `C_S⁻¹ ≤ dist(λ, [-1, 1])`.

### 3. Section 2.3 Holomorphic Square-Root Notation and Argument Typo (`w_1`)

- **Source location**: `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.3 , line 270.
- **Clarification and argument typo**: Line 270 writes `$w_1(x) = \sqrt{(z - a)(z - b)} - z + \frac{a + b}{2}$`, which has a minor dummy-argument typo `w_1(x)` on the left-hand side instead of `w_1(z)` and uses standard informal complex-analysis notation $\sqrt{(z - a)(z - b)}$ ("that has the right branch cut and behavior at infinity") to denote the holomorphic branch on $\mathbb{C} \setminus [a, b]$ with asymptotic behavior $z - \frac{a + b}{2} + O(|z|^{-1})$ at infinity. Translating $\sqrt{(z - a)(z - b)}$ literally via Lean's principal branch `((z - a) * (z - b)) ^ (1 / 2 : ℂ)` instead puts the branch cut along `(-∞, a] ∪ [b, +∞)` and yields linear growth `-2x` along `z = x → -∞`.
- **Lean 4 witness (`Papers.arxiv_2303_13693.ErrataCounterexamples`)**:
  - `Papers.arxiv_2303_13693.exactCauchy1_naive_not_bigO_inv` proves that for all `a, b : ℝ`, the naive principal-branch formula `z ↦ ((z - a) * (z - b)) ^ (1 / 2 : ℂ) - z + (a + b) / 2` is not `O(|z|⁻¹)` along `cobounded ℂ`.
- **Formalization**: `Papers.arxiv_2303_13693.exactCauchy1` realizes the paper's intended holomorphic branch on `ℂ \ [a, b]` as `(z - a) * ((z - b) / (z - a)) ^ (1 / 2 : ℂ) - z + (a + b) / 2`, which is holomorphic on `ℂ \ [a, b]` (`differentiableOn_exactCauchy1`), `O(|z|⁻¹)` as `|z| → ∞` (`isBigO_exactCauchy1_inv`), and has the exact boundary traces `exactCauchy1Plus`, `exactCauchy1Minus` on `(a, b)`.

### 4. Section 3.4 `$L^p$` Remark Quadratic Hölder Norm Typo

- **Source location**: `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 3.4 , unnumbered display at lines 628–629.
- **Discrepancy**: In the `$L^p$` error remark at lines 628–629, the bound is printed as
  `‖e^N‖_{L^p(a, b)} ≤ C (h^α ‖u‖_{C^α([a, b])}^2 + h^{1/p} ‖E^N‖_{ℓ^p(ω^N)})`,
  with a square on the Hölder norm `‖u‖_{C^α}^2` carried over from the unnumbered squared `$L^2$` bound at lines 580–591 rather than the linear `‖u‖_{C^α}` factor. Because `e^N` and `E^N` scale linearly in `u`, a quadratic `‖u‖_{C^α}^2` term cannot hold uniformly for small `u` when `E^N = 0` and `e^N ≠ 0`.
- **Lean 4 counterexample (`Papers.arxiv_2303_13693.ErrataCounterexamples`)**:
  - `Papers.arxiv_2303_13693.section3_4_counterexample_family_solves` constructs for every `t > 0` on `[0, 1]` with `N = M = 1` and `λ = 2` the solution triple `u_t = t * exactSol1 0 1`, `U_t = (t * u_1(1/2))`, `f_t = t * exactRhs1 2 0 1`, satisfying `MidpointMesh 0 1 1 1`, `2 ∉ [-1, 1]`, `HolderOnWith (2 t) (1 / 2) u_t [0, 1]`, the continuous SIE everywhere on `(0, 1)`, the discrete system with `E^1 = 0`, and `t / 8 ≤ ‖e^1‖_{L²(0, 1)}`.
  - `Papers.arxiv_2303_13693.section3_4_lp_quadratic_norm_counterexample` proves that no constant `C : ℝ` satisfies the printed quadratic inequality for `p = 2`, `α = 1/2` across `t > 0`.
- **Repair**: `Papers.arxiv_2303_13693.approxError_eLpNorm_le` (for `1 ≤ p < ∞`) and `Papers.arxiv_2303_13693.approxError_eLpNorm_top_le` (for `p = ∞`) prove the homogeneous linear bound `‖e^N‖_{L^p(a, b)} ≤ (b - a)^{1/p} h^α K + h^{1/p} ‖E^N‖_{ℓ^p}`.
