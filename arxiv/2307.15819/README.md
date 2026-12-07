# Small-Time Controllability for the Nonlinear Schrödinger Equation on $\mathbb{R}^N$ via Bilinear Electromagnetic Fields (`arXiv:2307.15819`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alessandro Duca and Eugenio Pozzoli, *"Small-time controllability for the nonlinear Schrödinger equation on $\mathbb{R}^N$ via bilinear electromagnetic fields"* (`arXiv:2307.15819`, *SIAM Journal on Control and Optimization*, 2024, DOI `10.1137/23m1590305`, source `revised_ale_2.tex`), strictly inside `namespace Papers.arxiv_2307_15819`.

## Formalization Notes

Source checked: `revised_ale_2.tex` (`arXiv:2307.15819`, published as *SIAM J. Control Optim.* 2024, DOI `10.1137/23m1590305`).

During formalization, two literal statements inside Proposition 3 were found to require sharp reformulation in order to hold under general time-dependent controls and nonlinear focusing regimes. Both discrepancies have been formally shown not to hold as stated via counterexample under **standard Lean axioms** (`[propext, Classical.choice, Quot.sound]`) and repaired in the formalization so that all downstream results remain valid and completely proved.

### 1. Duhamel Momentum-Integral Limits in Proposition 3 (eq. (2.4))

- **Location**: `revised_ale_2.tex:296` (Proposition 3) in conjunction with the control concatenation property in Section 6 (`revised_ale_2.tex:640`).
- **Source statement discrepancy**: Equation (2.4) writes the second propagator inside the Duhamel integral with momentum integral limits from $0$ to $t - \tau$:
  $$e^{i(t-\tau)\Delta - i\langle \int_0^{t-\tau} u(s)\,ds, P\rangle}$$
  rather than from $\tau$ to $t$:
  $$e^{i(t-\tau)\Delta - i\langle \int_\tau^t u(s)\,ds, P\rangle}.$$
  The two expressions coincide whenever $u$ is constant on $[0, t]$ (which suffices for the constant-control limits in Sections 3 and 4), but for general piecewise constant concatenated controls $w = v * u$ (Section 6), the literal kernel $\int_0^{t-\tau} u(s)\,ds$ depends on the initial segment $u$ even for times $\tau > T_1$, violating the concatenation identity $\mathcal{R}(T_1 + t, \psi_0, v * u) = \mathcal{R}(t, \mathcal{R}(T_1, \psi_0, u), v)$.
- **Formal refutation (`DuhamelDiscrepancy.lean`)**:
  - `Papers.arxiv_2307_15819.IsLiteralDuhamelSolution`: literal predicate corresponding to eq. (2.4).
  - `Papers.arxiv_2307_15819.hermiteMultiSobolev_one_one_zero_ne_zero`: non-vacuity witness showing the initial datum $\psi_0 = h_0 \in H^1(\mathbb{R}, \mathbb{C})$ is nonzero.
  - `Papers.arxiv_2307_15819.eq24_literal_violates_concatenation`: for $N = 1$, $s = 1 > 1/2$, $p = 1$, $\kappa = 0$, $\psi_0 = h_0$, $u = (1, 0)$, $v_\delta = (0, 1/\delta)$, and $w = v_\delta * u$, constructs unique literal Duhamel solutions $\psi_u$, $\psi_{v_\delta}$, and $\psi_w$ for a sufficiently small $\delta > 0$ and proves $\psi_w(\delta + \delta) \neq \psi_{v_\delta}(\delta)$.
- **Repair (`ControlPropagator.lean`, `WellPosedness.lean`)**: `controlPropagator` integrates the momentum control over $[\tau, t]$ (`controlMomentumIntegral N ctrl τ t`), and `IsNlsMildSolution` uses this exact evolution propagator, under which `isNlsMildSolution_concat` holds for arbitrary interval-integrable controls.

### 2. Initial-Data-Independent Lipschitz Constant in Proposition 3

- **Location**: `revised_ale_2.tex:299–303` (Proposition 3).
- **Source statement discrepancy**: The continuous dependence inequality states that on the maximal common existence interval $[0, T)$, there exists a constant $C = C(u_0, t, N, s, p, \kappa, \vec{h_0}) \ge 0$ (independent of the initial states $\psi_0, \psi_1$) such that
  $$\|\mathcal{R}(\cdot, \psi_0, (u_0, u)) - \mathcal{R}(\cdot, \psi_1, (u_0, u))\|_{C^0([0, T), H^s(\mathbb{R}^N))} \le C \|\psi_0 - \psi_1\|_{H^s(\mathbb{R}^N)}.$$
  For the focusing nonlinearity ($\kappa < 0$), the growth rate in Grönwall's estimate depends superlinearly on the $H^s$ norms of the trajectories along $[0, t]$, so no Lipschitz constant independent of $(\psi_0, \psi_1)$ can hold even at fixed time $t = 1$ among global mild solutions.
- **Formal refutation (`LipschitzDiscrepancy.lean`)**:
  - `Papers.arxiv_2307_15819.solitonState` and `Papers.arxiv_2307_15819.isNlsMildSolution_solitonState`: explicit 1D focusing cubic global standing-wave solitons $\psi_c(t, x) = e^{i c^2 t} \sqrt{2} c \operatorname{sech}(c x)$ (`N = 1`, `s = 1 > 1/2`, `p = 1`, `\kappa = -1`, zero control).
  - `Papers.arxiv_2307_15819.solitonState_one_zero_ne_zero`: non-vacuity witness showing $\psi_1(0) \neq 0$ in $H^1(\mathbb{R}, \mathbb{C})$.
  - `Papers.arxiv_2307_15819.prop_well_lipschitz_data_independent_false`: compares the global soliton pairs $\psi_c$ and $\psi_{c'}$ with $c' = \sqrt{c^2 + \pi}$ as $c \to \infty$, whose initial differences stay uniformly bounded in $H^1$ while their $t = 1$ differences grow linearly in $c$, proving under standard Lean axioms that no initial-data-independent $C \ge 0$ satisfies $\|\psi(1) - \varphi(1)\|_{H^1} \le C \|\psi_0 - \varphi_0\|_{H^1}$ across global mild solutions.
- **Repair (`WellPosedness.lean`, `Persistence.lean`)**: `isNlsMildSolution_lipschitz_of_bound` proves exponential Lipschitz stability $\exp(K t) \|\psi_0 - \varphi_0\|_{H^s}$ on any compact interval $[0, T_0]$ where $\max(\|\psi(t)\|_{H^s}, \|\varphi(t)\|_{H^s}) \le M$, with $K$ depending explicitly on $M$ (as well as $u_0, N, s, p, \kappa$); `exists_isNlsMildSolution_near_solution` establishes local persistence and uniform Lipschitz stability around a fixed mild solution, which is all that Section 6 requires.

## Source & Attribution

- **Title**: *Small-Time Controllability for the Nonlinear Schrödinger Equation on \({\mathbb{R}^N}\) via Bilinear Electromagnetic Fields*
- **Author(s)**: Alessandro Duca, Eugenio Pozzoli
- **Copyright**: Copyright © 2024 Alessandro Duca, Eugenio Pozzoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.15819v2 (`arXiv:2307.15819v2`); DOI: https://doi.org/10.1137/23m1590305; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, and corollary in `revised_ale_2.tex` is formalized with zero `sorry`s under **standard Lean axioms** only (`[propext, Classical.choice, Quot.sound]`, zero external axiomatized theorems).

Two literal statement discrepancies in Proposition 3 (`revised_ale_2.tex:296` and `299-303`) are formally disproved under standard Lean axioms in [`DuhamelDiscrepancy.lean`](Papers/arxiv_2307_15819/DuhamelDiscrepancy.lean) and [`LipschitzDiscrepancy.lean`](Papers/arxiv_2307_15819/LipschitzDiscrepancy.lean) and repaired in [`WellPosedness.lean`](Papers/arxiv_2307_15819/WellPosedness.lean) and [`Persistence.lean`](Papers/arxiv_2307_15819/Persistence.lean); see `## Formalization Notes` for details. Using those sharp repaired well-posedness and persistence statements, all downstream estimates (Sections 3–5), Property `(P_n)` (Section 6), Theorem 1 (`thm:main-result`), and Corollary 2 (`thm:eigenmodes`) are formalized in full generality (`s : ℝ`, `s > N / 2`, `p : ℕ`, `κ : ℝ`), generalizing integer regularity `s ∈ ℕ` to real `s > N / 2`.

## Module Overview

| Module | Source correspondence | Key declarations (`Papers.arxiv_2307_15819.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2307_15819/Defs.lean) | §1.1, §2 (`eq:schro`, `fields`, `eq:preliminaries_1`), §5–6 | `Space`, `StateSpace`, `RealStateSpace`, `electromagneticOp_eq_nlsControlOp`, `hermiteMulti`, `ControlLaw`, `IsPiecewiseConstantOn`, `concatControl`, `freePropagator` |
| [`AlgebraCalc.lean`](Papers/arxiv_2307_15819/AlgebraCalc.lean) | §1.2, §2 (`H^s` algebra, `e^{i\phi}\psi_0`) | `toL2`, `conjState`, `mulState`, `algebraConst`, `nlsNonlin`, `expMulCLM` |
| [`ControlPropagator.lean`](Papers/arxiv_2307_15819/ControlPropagator.lean) | §2, §6 (unitary propagator & concatenation) | `controlPropagator`, `controlPropagator_comp`, `concatControlHalfOpen`, `IsPiecewiseConstantOn.concatHalfOpen` |
| [`WellPosedness.lean`](Papers/arxiv_2307_15819/WellPosedness.lean) | §2 (`prop:well`, repaired), §6 (concatenation) | `IsNlsMildSolution`, `exists_isNlsMildSolution`, `isNlsMildSolution_unique`, `isNlsMildSolution_lipschitz_of_bound`, `isNlsMildSolution_concat` |
| [`MildBootstrap.lean`](Papers/arxiv_2307_15819/MildBootstrap.lean) | §4 (a priori bootstrap & integral estimates) | `exists_isNlsMildSolution_const_of_bound`, `norm_integral_nlsNonlin_sq_le` |
| [`LinearSmallTime.lean`](Papers/arxiv_2307_15819/LinearSmallTime.lean) | §3 (`lemma:main-tool`, `coro:main-tool-bis`, `nuovo1`) | `linearPotentialPropagator`, `tendsto_conj_momentumPropagator`, `tendsto_linearSmallTimeLimit_momentum`, `tendsto_linearSmallTimeLimit_potential`, `tendsto_sup_linearPotentialSmallTimeLimit` |
| [`Saturation.lean`](Papers/arxiv_2307_15819/Saturation.lean) | §5 (`def:hermite`, `lem:density2`, `lem:density`) | `hermiteMultiRealSobolev`, `dense_span_hermiteMultiReal`, `saturationSubspace`, `saturationUnion`, `dense_saturationUnion` |
| [`NonlinearSmallTime.lean`](Papers/arxiv_2307_15819/NonlinearSmallTime.lean) | §4 (`lemma:limit-nonlinear1`) | `tendsto_nonlinearSmallTimeLimit_momentum`, `tendsto_nonlinearSmallTimeLimit_potential` |
| [`Persistence.lean`](Papers/arxiv_2307_15819/Persistence.lean) | §2, §6 (`prop:well` persistence, reachability) | `exists_isNlsMildSolution_of_bound`, `exists_isNlsMildSolution_near_solution`, `IsSmallTimeReachable`, `IsSmallTimeReachable.refl`, `IsSmallTimeReachable.trans`, `IsSmallTimeReachable.of_closure` |
| [`SobolevRestriction.lean`](Papers/arxiv_2307_15819/SobolevRestriction.lean) | §1.2, §6 (`H^s(S)` and eigenmodes `\phi_{\xi,S}`) | `RestrictionStateSpace`, `restrictToSet`, `exists_contDiff_cutoff_of_isBounded`, `eigenmodeState`, `eigenmodePhaseRealState`, `restrictToSet_expMulCLM_eigenmodeState_eq` |
| [`DuhamelDiscrepancy.lean`](Papers/arxiv_2307_15819/DuhamelDiscrepancy.lean) | §2 (`prop:well`, eq. (2.4)), §6 (discrepancy) | `IsLiteralDuhamelSolution`, `hermiteMultiSobolev_one_one_zero_ne_zero`, `eq24_literal_violates_concatenation` |
| [`LipschitzDiscrepancy.lean`](Papers/arxiv_2307_15819/LipschitzDiscrepancy.lean) | §2 (`prop:well`, lines 299–303 discrepancy) | `solitonState`, `isNlsMildSolution_solitonState`, `solitonState_one_zero_ne_zero`, `prop_well_lipschitz_data_independent_false` |
| [`Controllability.lean`](Papers/arxiv_2307_15819/Controllability.lean) | §1.2 (`thm:main-result`, `thm:eigenmodes`), §6 (`(P_n)`) | `isSmallTimeReachable_expMul_of_mem_saturationSubspace`, `smallTime_controllability_realState`, `smallTime_controllability`, `smallTime_eigenmode_controllability`, `smallTime_eigenmode_controllability_of_isBounded`, `smallTime_controllability_nonvacuous` |

## Upstream Carriers Reused

- Complex Bessel potential Sobolev spaces, embeddings, algebra bounds, and Fourier phase propagators from Mathlib (`BesselPotentialSpace`) and `TauCeti` (`TauCeti.Analysis.Sobolev.BesselPotential.*`, `TauCeti.Analysis.SpecialFunctions.Hermite.*`), plus the frequency multiplier `BesselMultiplier` and real-valued Sobolev space `RealBesselSpace` from `PaperLib`.
- Restricted `L^2(S)` maps (`MeasureTheory.LpToLpRestrictCLM`) and quotient Banach spaces (`Submodule.Quotient`) from Mathlib, and smooth compact cutoffs (`IsCompact.exists_contDiff_cutoff`) from `TauCeti`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2307_15819'
```
