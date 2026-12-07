# Formalization of `arXiv:2307.06170v2`: Exponential Stability of Damped Euler–Bernoulli Beam

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Onur Baysal, Alemdar Hasanov, and Alexandre Kawano,
*Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs and dampers*
(`arXiv:2307.06170v2`, Journal of Mathematical Analysis and Applications, 2024).

## Formalization Notes

This document records statement discrepancies identified while formalizing Onur Baysal, Alemdar
Hasanov, and Alexandre Kawano, *Exponential stability of damped Euler-Bernoulli beam controlled by
boundary springs and dampers* (`arXiv:2307.06170v2`,
`Bound-control_paper_F_2_.tex`). Each item below is accompanied by a
compiling disproof or verification theorem and its sharp amended formulation proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 4.2, eq. `(1a1)`: Shear Boundary Condition Sign (`+k_d` vs. `-k_d`)

- **Source location**: `Bound-control_paper_F_2_.tex:407-418` (Eq. `(49)` / source label `(1a1)`, Section 4.2; shear condition at l. `412`).
- **Note**: Eq. `(1a1)` prints the right-endpoint shear boundary condition as
  $$\left(-\left(r(x)u_{xx}\right)_x\right)_{x=\ell} = k_d\, u(\ell, t), \qquad t \in [0, T],$$
  with `+k_d u(\ell, t)` on the right-hand side, and asserts (ll. 417–418) that the exponential decay
  estimate `(20a)` holds for system `(1a1)` with total mechanical energy `(4)`. In contrast, the
  general problem `(1)` (`Bound-control_paper_F_2_.tex:82`) and the integration-by-parts identities
  in Sections 2 and 3 (ll. 168, 221) use the restoring-spring sign `-k_d u(\ell, t)`. With `+k_d`
  the spring acts anti-dissipatively and injects energy at `x = \ell`, allowing exponentially growing
  solutions despite strictly positive bulk viscous damping.
- **Counterexample theorem**:
  `Papers.arxiv_2307_06170.exists_signTypoSpringCantilever_violating_energyDecay`
  (`Papers/arxiv_2307_06170/SpecialCases.lean`), which constructs `ℓ = 1`, `ρ = 1`, `r = 1`,
  `μ = π^4 / 4 - 1 > 0`, `k_r = 0`, `k_d = (π^3 / 4) \coth(π / 2) > 0` satisfying all standing
  hypotheses `(2)` and the smooth regular solution
  `u(x, t) = exp(t) sinh(π x / 2) sin(π x / 2)` of `IsSignTypoSpringCantileverSolution` (`+k_d`)
  whose energy `(4)` satisfies `E(t) = exp(2 t) E(0) > E(0) > 0` for all `t > 0`, falsifying
  `(20a)` for every admissible penalty parameter `0 < λ < min(1 / β₀, μ₀ / (2 ρ₁))` on
  `[0, T]` with `T = max 1 (log M_0 + 1)`.
- **Formalization**: Using the physical restoring sign `-k_d u(\ell, t)` from `(1)`, the sharpened
  exponential energy decay `(20a)` holds for all `k_r, k_d ≥ 0` and total energy `(4)`:
  `Papers.arxiv_2307_06170.beamTotalEnergy_le_exp_decay_spring_cantilever` and
  `Papers.arxiv_2307_06170.exists_penalty_beamTotalEnergy_le_exp_decay_spring_cantilever`
  (`Papers/arxiv_2307_06170/SpecialCases.lean`).

### 2. Section 4.3, Theorem 2, eq. `(20bb)`: Squared Boundary Damper Weights (`k_a^2, k_v^2` vs. `k_a, k_v`)

- **Source location**: `Bound-control_paper_F_2_.tex:450-470` (Theorem 2, Eq. `(63)` / source label `(20bb)`, Section 4.3; penalty bound at l. `467`).
- **Note**: The third line of eq. `(20bb)` states the admissible penalty range as
  $$0 < \lambda < \min\!\left(\frac{1}{\beta_0},\; \frac{\inf_{[0,T]} \left[k_a^2 u_{xt}^2(\ell,t) + k_v^2 u_t^2(\ell,t)\right]}{2m \Vert u_t \Vert_{L^\infty(0,T;L^2(0,\ell))}^2}\right),$$
  with **squared** damper constants `k_a^2, k_v^2` in the numerator. However, the boundary
  dissipation terms in eq. `(25b)` (`Bound-control_paper_F_2_.tex:473-474`) and in the unnumbered
  positivity requirement below it (ll. 478–479) are `-k_a u_{xt}^2(\ell, t) - k_v u_t^2(\ell, t)`,
  which are **linear** in `k_a, k_v`. When `k_a, k_v` are large (e.g., under large mass, stiffness,
  and damper scaling `S = 10^{12}`), the squared-weight numerator `k_a^2 u_{xt}^2(\ell, t) + k_v^2 u_t^2(\ell, t)`
  becomes arbitrarily larger than the linear boundary dissipation
  `k_a u_{xt}^2(\ell, t) + k_v u_t^2(\ell, t)` available to dominate `2 λ m ∫_0^ℓ u_t^2 dx`.
  (Additionally, ensuring the linear boundary infimum stays strictly positive under `(ad-1b)`
  `u_{xt}^2(\ell,t) + u_t^2(\ell,t) > 0` requires both `k_a, k_v > 0` unless an individual trace
  component is separately bounded away from zero; in `(2)` at l. 102 only `k_a + k_v + μ_0 > 0`
  is stated.)
- **Counterexample theorem**:
  `Papers.arxiv_2307_06170.exists_undampedMast_violating_squaredDamperBound`
  (`Papers/arxiv_2307_06170/MastCounterexample.lean`, using verified interval arithmetic in
  `Papers/arxiv_2307_06170/MastBounds.lean`). Taking `ℓ = 1`, `m = EI = 10^{12}`, `μ = 0`,
  `k_r = k_d = 0`, `T = 6 π / (8811 / 2500)`, and a real two-mode cantilever eigenmode
  trajectory at complex wave number `q = 47/25 + (1/10) i` (`z = i q^2`), there exist positive
  boundary dampers `k_a, k_v > 0` and a smooth regular weak solution of `(1bb)` satisfying
  `(ad-1b)` everywhere on `[0, T]` with `E(0) > 0` and `λ = 1` strictly inside the printed
  `(20bb)` range (`beamMastTypoInfBound`), yet strictly exceeding the claimed decay bound `(22b)`
  at `t = T`.
- **Formalization**: Replacing `k_a^2, k_v^2` with linear `k_a, k_v` (`beamMastInfBound`) restores
  Theorem 2 (`22b`):
  `Papers.arxiv_2307_06170.beamTotalEnergy_le_exp_decay_undamped_mast_ae` (general a.e. lower
  bound for `k_a, k_v ≥ 0`),
  `Papers.arxiv_2307_06170.beamTotalEnergy_le_exp_decay_undamped_mast` (continuous-velocity
  `[0, T]` infimum for `k_a, k_v ≥ 0`),
  `Papers.arxiv_2307_06170.exists_penalty_beamTotalEnergy_le_exp_decay_undamped_mast`
  (existential `λ > 0` when `k_a, k_v > 0`), and the smooth non-degenerate witness
  `Papers.arxiv_2307_06170.exists_undampedMast_regularWeakSolution_pos_energy`
  (`Papers/arxiv_2307_06170/SpecialCases.lean`).

### 3. Section 5.2, eq. `(NE1)`: Boundary Combination Mismatch and Endpoint Parameter Note

- **Source location**: `Bound-control_paper_F_2_.tex:528-536, 565-568` (Eq. `(72)` / source label `(NE1)`, Section 5.2).
- **Note**: For the test trajectory `u(x, t) = x^2 exp(-2 t)` with `r(x) = 1 + x`,
  `k_r = 6`, `k_d = 4`, `k_a = 3`, `k_v = 2`, lines 533–534 of `(NE1)` equate
  `-(1 + x) u_{xx}|_{x=1} = 6 u_x(1, t) + 3 u_{xt}(1, t) = -4 exp(-2 t)` and
  `((1 + x) u_{xx})_x|_{x=1} = 4 u(1, t) + 2 u_t(1, t) = 2 exp(-2 t)` (note also the sign
  omission on the shear left-hand side and `t ∈ [0, 2]` vs. `t ∈ [0, 1.5]` in l. 534). In fact,
  both linear boundary feedback combinations vanish identically (`0`) along `u(x, t) = x^2 exp(-2 t)`,
  whereas `-(1 + x) u_{xx}|_{x=1} = -4 exp(-2 t)` and `-((1 + x) u_{xx})_x|_{x=1} = -2 exp(-2 t)`
  reflect nonzero boundary moment/shear terms rather than the homogeneous feedback laws `6 u_x + 3 u_{xt}`
  and `4 u + 2 u_t`. Additionally, in ll. 566–568, the chosen value `λ = 1` sits at the upper
  endpoint `min(1 / β_0, μ_0 / (2 ρ_1)) = min(2, 1) = 1` of the strict inequality `(21)` rather
  than strictly inside `(0, 1)`.
- **Verification theorems**:
  `Papers.arxiv_2307_06170.testProblem_boundary_mismatch` (`Papers/arxiv_2307_06170/SpecialCases.lean`)
  proves `6 u_x(1, t) + 3 u_{xt}(1, t) = 0 ≠ -4 exp(-2 t)` and
  `4 u(1, t) + 2 u_t(1, t) = 0 ≠ 2 exp(-2 t)` for all `t : ℝ`. Meanwhile,
  `Papers.arxiv_2307_06170.exists_testTrajectory_energy_aux_eq` (`Papers/arxiv_2307_06170/Decay.lean`)
  formally verifies the exact benchmark profiles `E(t) = (87 / 5) exp(-4 t) = 17.4 exp(-4 t)` and
  `J(t) = (34 / 5) exp(-4 t) = 6.8 exp(-4 t)`, and
  `Papers.arxiv_2307_06170.exists_variableCoeff_regularWeakSolution_pos_energy` (`Decay.lean`)
  exhibits a genuine non-homogeneous-coefficient (`ρ(x) = 1 + x^2`, `μ(x) = 2 (1 + x^2)`,
  `r(x) = 1 + x`) regular weak solution of `(1)` satisfying all hypotheses of Theorem 1 with
  matched homogeneous boundary conditions.

## Source & Attribution

- **Title**: *Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs and dampers*
- **Author(s)**: Onur Baysal, Alemdar Hasanov, Alexandre Kawano
- **Copyright**: Copyright © 2024 Onur Baysal, Alemdar Hasanov, Alexandre Kawano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06170 (`arXiv:2307.06170v2`); DOI: https://doi.org/10.1016/j.jmaa.2023.128031; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of the paper's compiled mathematical definitions, propositions, lemmas, theorems,
  corollaries, remarks, special cases, non-vacuity witnesses, and numerical benchmark energy/auxiliary
  formulas (`arXiv:2307.06170v2`, `Bound-control_paper_F_2_.tex`)
  are formalized with zero `sorry`. Section 5.1 outlines a Method of Lines Hermite-cubic FEM /
  backward-difference numerical discretization scheme and Section 5.2 displays numerical plots
  (Figs. 1–6) without mathematical theorems; the exact analytical test-trajectory energy/auxiliary
  formulas (`E(t) = 17.4 exp(-4 t)`, `J(t) = 6.8 exp(-4 t)`) and boundary feedback mismatch of
  `(NE1)` are formally proved in Lean.
- **Statement Discrepancies & Repairs (`## Formalization Notes`)**: Three statement typos in the printed
  preprint are documented in [Formalization Notes](#formalization-notes), each backed by an explicit Lean disproof or
  mismatch verification and a sharp amended theorem:
  1. Section 4.2 eq. `(1a1)`: the printed `+k_d u(\ell, t)` sign admits a counterexample to `(20a)` (`exists_signTypoSpringCantilever_violating_energyDecay`); with `-k_d u(\ell, t)`, `(20a)` holds (`beamTotalEnergy_le_exp_decay_spring_cantilever`).
  2. Section 4.3 Theorem 2 eq. `(20bb)`: the squared weights `k_a^2, k_v^2` admit a counterexample to `(22b)` (`exists_undampedMast_violating_squaredDamperBound` via `MastBounds`/`MastCounterexample`); with linear weights `k_a, k_v`, Theorem 2 holds (`beamTotalEnergy_le_exp_decay_undamped_mast`).
  3. Section 5.2 eq. `(NE1)`: homogeneous boundary feedback mismatch on `u(x, t) = x^2 exp(-2 t)` verified (`testProblem_boundary_mismatch`), alongside a joint variable-coefficient regular weak solution witness (`exists_variableCoeff_regularWeakSolution_pos_energy`).

## Module Map

- **Shared Sobolev foundations (`PaperLib`)**:
  - `PaperLib/Analysis/Sobolev/Cantilever.lean` (`PaperLib.Analysis.Sobolev.Cantilever`):
    1D Banach-algebra multiplication on `W^{1,p}(a, b)` and `W^{2,p}(a, b)`, `W^{4,p} → W^{2,p}`
    derivative ladder and `C⁴` constructors, closed clamped-left subspace `Wkp.clampedSubmodule`,
    Taylor integral representation, sharp cantilever trace and Poincaré inequalities, and
    variable-rigidity fourth-order Sobolev integration by parts.
- **Paper formalization (`Papers.arxiv_2307_06170`)**:
  - `Papers/arxiv_2307_06170/Defs.lean`: spatial traces (`beamRightValueL`, `beamRightDerivL`),
    bending-moment operator (`beamBendingMoment`), canonical Bochner continuous time-traces
    (`bochnerIntervalTrace`), energy/dissipation/auxiliary/Lyapunov functionals, decay constants,
    `IsRegularWeakSolution`, and separable smooth trajectory constructors (`separableBeamU`,
    `separableBeamUt`, `separableBeamUtt`).
  - `Papers/arxiv_2307_06170/Energy.lean`: Section 2 energy identities (Proposition 1, Proposition 2,
    Corollary 1), nonnegativity and dissipativity (`E(t) ≤ E(0)`), and auxiliary multiplier
    derivative identity (eq. 12).
  - `Papers/arxiv_2307_06170/AuxBounds.lean`: weighted cross-term and cantilever trace/Poincaré
    estimates and two-sided comparison bounds `-β_0 E(t) ≤ J(t) ≤ β_1 E(t)` (Proposition 3, plus
    sharpened `beamBetaOneCantilever` for eq. 20a).
  - `Papers/arxiv_2307_06170/Decay.lean`: Lyapunov equivalence and weak-derivative Grönwall
    stability, Theorem 1 (`beamTotalEnergy_le_exp_decay`), free cantilever and damped mast
    specializations, exact Section 5.2 benchmark profiles (`17.4 exp(-4 t)`, `6.8 exp(-4 t)`), and
    variable-coefficient non-vacuity witness.
  - `Papers/arxiv_2307_06170/SpecialCases.lean`: Remark 2 decay-rate monotonicity, Section 4.2
    disproof and adjusted formulation, repaired Section 4.3 Theorem 2 (`beamTotalEnergy_le_exp_decay_undamped_mast`)
    with smooth non-degenerate witness, and Section 5.2 boundary-mismatch verification.
  - `Papers/arxiv_2307_06170/MastBounds.lean`: verified rational interval arithmetic (`InBox`,
    `InCBox`) for complex eigenmode parameters at wave number `q = 47/25 + (1/10) i`.
  - `Papers/arxiv_2307_06170/MastCounterexample.lean`: printed squared-damper infimum
    `beamMastTypoInfBound` and counterexample theorem
    `exists_undampedMast_violating_squaredDamperBound` disproving the printed `(20bb)` bound.
  - `## Formalization Notes`: statement discrepancies, counterexamples, and repairs.

## Source Correspondence

| Source label (`Bound-control_paper_F_2_.tex`) | Primary Lean declaration(s) | Status |
|:--- |:--- |:--- |
| System `(1)`, `(2)` (`ll. 77-106`) | `IsRegularWeakSolution`, `beamBendingMoment`, `beamDispTrace`, `beamVelTrace` | Formalized |
| Prop. 1, eqs. `(3)`–`(5)` (`ll. 108-126`) | `beamTotalEnergy_zero_eq`, `beamTotalEnergy_add_viscousDissipation_eq_initial`, `beamTotalEnergy_add_viscousDissipation_eq` | Formalized |
| Prop. 2, eq. `(7)` (`ll. 150-155`) | `hasWeakLineDerivOn_beamTotalEnergy`, `ae_hasDerivAt_beamTotalEnergy`, `hasDerivAt_beamTotalEnergy_of_continuousOn` | Formalized |
| Cor. 1, eqs. `(9)`–`(10)` (`ll. 174-192`) | `beamTotalEnergy_zero_sub_eq_dissipation_sum`, `beamTotalEnergy_le_initial` | Formalized |
| Eqs. `(11)`–`(12)` (`ll. 199-209`) | `hasWeakLineDerivOn_beamAuxFunctional`, `ae_hasDerivAt_beamAuxFunctional`, `beamAuxFunctional_sub_eq_integral` | Formalized |
| Prop. 3, eqs. `(13)`–`(18)`, Remark 1 (`ll. 232-303`) | `beamAuxFunctional_bounds`, `beamAuxFunctional_bounds_of_isRegularWeakSolution`, `beamAuxFunctional_bounds_cantilever` | Formalized |
| Thm. 1, eqs. `(19)`–`(27)` (`ll. 308-328`) | `beamLyapunovFunctional_le_exp_decay`, `beamTotalEnergy_le_exp_decay`, `exists_penalty_beamTotalEnergy_le_exp_decay` | Formalized |
| Remark 2 (`ll. 363-365`) | `beamDecayRate_strictMono_lam`, `beamDecayRate_antitone_betaOne`, `beamDecayRate_antitone_damping` | Formalized |
| Sec. 4.1, eqs. `(1a)`, `(20a)`, `(4a)` (`ll. 375-400`) | `beamStateEnergy_free_cantilever`, `beamTotalEnergy_le_exp_decay_free_cantilever` | Formalized |
| Sec. 4.2, eq. `(1a1)` (`ll. 407-418`) | `exists_signTypoSpringCantilever_violating_energyDecay`, `beamTotalEnergy_le_exp_decay_spring_cantilever` | Repaired (see `## Formalization Notes`) |
| Sec. 4.3, eq. `(1b)` (`ll. 424-449`) | `beamTotalEnergy_le_exp_decay_damped_mast` | Formalized |
| Sec. 4.3 Thm. 2, `(1bb)`, `(ad-1b)`, `(22b)`, `(20bb)` (`ll. 434-470`) | `exists_undampedMast_violating_squaredDamperBound`, `beamTotalEnergy_le_exp_decay_undamped_mast`, `exists_undampedMast_regularWeakSolution_pos_energy` | Repaired (see `## Formalization Notes`) |
| Sec. 5.2 `(NE1)` benchmark (`ll. 528-568`) | `exists_testTrajectory_energy_aux_eq`, `testProblem_boundary_mismatch`, `exists_variableCoeff_regularWeakSolution_pos_energy` | Verified (see `## Formalization Notes`) |

## Build & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2307_06170.SpecialCases --module Papers.arxiv_2307_06170.MastCounterexample
lake exe axioms --module PaperLib.Analysis.Sobolev.Cantilever
```
