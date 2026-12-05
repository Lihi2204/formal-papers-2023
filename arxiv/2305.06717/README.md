# Lean 4 Formalization of *On a generalization of Jacobi's elegantissima*

Formalization in Lean 4 (**under standard Lean axioms**: `propext`, `Classical.choice`, `Quot.sound`) of Luc Haine, *"On a generalization of Jacobi's elegantissima"* (`arXiv:2305.06717`).

## Source & Attribution

- **Title**: *On a generalization of Jacobi's elegantissima*
- **Author(s)**: Luc Haine
- **Copyright**: Copyright © 2023 Luc Haine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.06717 (`arXiv:2305.06717`); DOI: https://doi.org/10.1016/j.physd.2023.133894; Physica D: Nonlinear Phenomena 455C (2023) 133894 (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

Every definition, identity, and theorem across Sections 1–5 of `main.tex` is formalized in Lean 4 **under standard Lean axioms** (zero extra axioms or megatheorems):

- **Section 1 & Section 3 (Lemaître's generalized elegantissima & Jacobi's elegantissima)**: Complete algebraic elliptic integrals, Cayley's arctangent-exponential identity, Lemaître's generalized elegantissima in exact real form (`oscillatoryAscAngle_sub_quarter_period_eq_tsum`) and modulo `2π` (`oscillatoryAscAngle_sub_quarter_period_angle_eq_tsum`), and its specialization to Jacobi's elegantissima (`\label{elegantissima}`, `arcsin_div_four_eq_tsum`).
- **Section 2 (Pendulum phase portrait & imaginary time)**: Newton's pendulum equation, Cauchy ODE uniqueness, conservation of energy and inversion integral, equilibria and doubly asymptotic separatrix motions, oscillatory motions, complementary motions and Appell's complex imaginary-time identity `φ(i t + K √R) - π = ϕ(t)` (`oscillatoryMotionC_imag_sub_pi_eq_complementaryMotion`), and circulatory motions.
- **Section 4 (Circulatory series)**: Greenhill's infinite product, combined imaginary-time identity `\label{picn}`, and the circulatory arctangent series (`\label{lcirc}`, `circulatoryAscAngle_sub_half_period_eq_tsum` and `circulatoryAscAngle_sub_half_period_angle_eq_tsum`).
- **Section 5 (Lemaître's Landen iteration proof)**: Steps 1–4, including Landen period doubling, AGM convergence `R_j → R_∞ = (π / (2 k K'))² R`, separatrix limit and modulo-`2π` regularization, and the Step 4 derivation of generalized elegantissima via opposite-direction circulatory motions (`oscillatoryAscAngle_sub_quarter_period_eq_tsum_via_landen`).
- **Statement note on Section 5, Step 1**: For `j ≥ 2`, the `2^j`-term sum in `\label{dfc}` (`main.tex`, lines 317–319) carries an integer winding offset `(2^{j-1} - 1) · 2π` on `ℝ` (`sum_circulatoryAscAngle_landenIter`), holding verbatim in `Real.Angle` modulo `2π` for all `j ≥ 1` (`sum_circulatoryAscAngle_landenIter_angle`) and on `ℝ` for `j = 1`, as illustrated at `R = 1`, `k = 3 / 5`, `j = 2`, `t = 0` (`sum_circulatoryAscAngle_landenIter_two_ne`). All downstream results are proved in full; see [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers.arxiv_2305_06717`)

- [Papers/arxiv_2305_06717.lean](Papers/arxiv_2305_06717/): Top-level export module importing all four paper modules.
- [PendulumMotions.lean](Papers/arxiv_2305_06717/PendulumMotions.lean): Section 1 algebraic elliptic integrals and Section 2 nonlinear pendulum ODE, equilibria, separatrix, oscillatory, complementary, and circulatory motions, energy characterizations, and least positive periods.
- [LandenIteration.lean](Papers/arxiv_2305_06717/LandenIteration.lean): Ascending-vertical angle conventions and Section 5 Steps 1–4 (Landen decomposition, AGM limit radius `R_∞`, separatrix limit, modulo-`2π` regularization, and circulatory-difference `tsum` rearrangement).
- [ImaginaryTime.lean](Papers/arxiv_2305_06717/ImaginaryTime.lean): Quarter-period shifts, combined Jacobi imaginary transformations, complex arcsine, complex oscillatory motion, and Appell's imaginary-time complementary motion theorem.
- [GeneralizedElegantissima.lean](Papers/arxiv_2305_06717/GeneralizedElegantissima.lean): Cayley arctangent-exponential identity, Section 3 generalized elegantissima and Jacobi's elegantissima, Section 4 circulatory arctangent series, Section 5 Step 4 Landen unification, and concrete non-degenerate witnesses.

### Shared Library Modules (`PaperLib.Analysis.SpecialFunctions.JacobiElliptic`)

- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/Landen.lean`: Real ascending/descending Landen modulus, period, nome, and Jacobi function/amplitude transformations.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ThetaQuotients.lean`: Complex `jacobiQTheta1`–`jacobiQTheta4` and `complexJacobiSn`, `complexJacobiCn`, `complexJacobiDn`.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ThetaIdentities.lean`: Periodicity, parity, and addition formulas for complex Jacobi theta and elliptic functions.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ThetaSystem.lean`: Normalized complex first-order Jacobi elliptic differential system and real-axis restriction.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ComplexDeriv.lean`: Strip holomorphy and complex derivatives of `complexJacobiSn`, `complexJacobiCn`, `complexJacobiDn`.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ImaginaryTransform.lean`: Strip quarter-period shifts and Jacobi's imaginary transformation.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ThetaProducts.lean`: Triple-product infinite expansions for `jacobiQTheta1`–`jacobiQTheta4`.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/InfiniteProduct.lean`: Jacobi's infinite product for `dn + i k sn` and Greenhill's infinite product for `(dn - k' cn) / k`.

## Source Correspondence

| Source label / section | Lean declaration(s) |
| :--- | :--- |
| `\label{K}`, `\label{K'}` (Sec. 1) | `Pendulum.legendreK_eq_integral_inv_sqrt`, `Pendulum.legendreK_compl_eq_integral_inv_sqrt_of_sq_le_one` |
| `\label{elegantissima}` (Sec. 1, Sec. 3) | `Pendulum.arcsin_div_four_eq_tsum`, `Pendulum.two_mul_arcsin_eq_tsum`, `Pendulum.pi_sub_two_mul_arcsin_eq_tsum` |
| `\label{pendule}`, `\label{inversionp}` (Sec. 2) | `Pendulum.IsPendulumSolution`, `Pendulum.newton_pendulum_iff`, `Pendulum.pendulumEnergy_eq_initial`, `Pendulum.pendulum_inversion_integral` |
| `\label{das}` (Sec. 2) | `Pendulum.separatrixPos`, `Pendulum.separatrixNeg`, `Pendulum.isPendulumSolution_separatrixPos`, `Pendulum.isPendulumSolution_separatrixNeg` |
| `\label{alpha}`, `\label{perosc}` (Sec. 2) | `Pendulum.oscillatoryMotion`, `Pendulum.oscillatoryPeriod`, `Pendulum.eq_oscillatoryMotion_of_energy_mem_Ioo`, `Pendulum.isLeast_oscillatoryPeriod` |
| Complementary motion & imaginary time (Sec. 2) | `Pendulum.complementaryMotion`, `Pendulum.complementaryPeriod`, `Pendulum.oscillatoryMotionC_imag_sub_pi_eq_complementaryMotion` |
| `\label{sc}`, `\label{pc}` (Sec. 2) | `Pendulum.circulatoryMotion`, `Pendulum.circulatoryPeriod`, `Pendulum.eq_circulatoryMotion_of_two_mul_lt_energy`, `Pendulum.isLeast_circulatoryPeriod` |
| `\label{ocos}`, `\label{pidn}` (Sec. 3) | `Pendulum.cos_half_oscillatoryAscAngle`, `Pendulum.sin_half_oscillatoryAscAngle`, `Pendulum.complexJacobiSn_sub_legendreK_eq_imaginary`, `Pendulum.complexJacobiDn_sub_legendreK_eq_imaginary` |
| `\label{ojt}`, `\label{legantissima}` (Sec. 3) | `JacobiElliptic.hasProd_complexJacobiDn_add_I_mul_sn`, `Pendulum.oscillatoryAscAngle_sub_quarter_period_eq_tsum`, `Pendulum.oscillatoryAscAngle_sub_quarter_period_angle_eq_tsum` |
| `\label{ccos}`, `\label{lcirc}` (Sec. 4) | `Pendulum.cos_half_circulatoryAscAngle`, `Pendulum.sin_half_circulatoryAscAngle`, `Pendulum.complexJacobiCn_sub_legendreK_eq_imaginary`, `JacobiElliptic.hasProd_complexJacobiDn_sub_cn_div`, `Pendulum.circulatoryAscAngle_sub_half_period_eq_tsum`, `Pendulum.circulatoryAscAngle_sub_half_period_angle_eq_tsum` |
| `\label{dcirc}`, `\label{ifc}` (Sec. 5 Step 1) | `Pendulum.circulatoryAscAngle_mul_div_landenAscModulus`, `Pendulum.circulatoryPeriod_div_landenAscModulus`, `Pendulum.circulatoryPeriod_landenIter`, `Pendulum.sum_circulatoryAscAngle_landenIter`, `Pendulum.sum_circulatoryAscAngle_landenIter_angle`, `Pendulum.sum_circulatoryAscAngle_landenIter_two_ne` |
| `\label{a0b0}`, `\label{rl}` (Sec. 5 Step 2) | `Pendulum.pi_div_two_mul_agm_eq_integral`, `Pendulum.landenIterRadius_div_add_eq_agmB_sq_div`, `Pendulum.landenLimitRadius`, `Pendulum.tendsto_landenIterRadius` |
| `\label{fl}`, regularization (Sec. 5 Step 3) | `Pendulum.tendsto_landenIterModulus`, `Pendulum.tendsto_circulatoryAscAngle_landenIter`, `Pendulum.not_summable_formal_separatrix_series`, `Pendulum.arctan_nome_inv_term_eq_two_pi_sub`, `Pendulum.summable_circulatory_arctan_series` |
| `\label{kR}`, Step 4 (Sec. 5 Step 4) | `Pendulum.circulatoryAscAngle_sub_half_period_eq_oscillatoryAscAngle`, `Pendulum.circulatoryPeriod_eq_oscillatoryPeriod_landenDesc`, `Pendulum.two_mul_legendreK_compl_sqrt_landenDesc`, `Pendulum.ellipticNome_compl_eq_sq_landenDesc`, `Pendulum.tsum_circulatory_sub_eq_tsum_oscillatory_landenDesc`, `Pendulum.oscillatoryAscAngle_sub_quarter_period_eq_tsum_via_landen` |

## Building and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2305_06717'
lake exe axioms --module 'Papers.arxiv_2305_06717'
```

## Formalization Notes

Source: Luc Haine, *"On a generalization of Jacobi's elegantissima"*, `arXiv:2305.06717`, DOI `10.1016/j.physd.2023.133894`, *Physica D: Nonlinear Phenomena* 455C (2023) 133894 (`main.tex`).

### 1. Winding Offset in Iterated Landen Circulatory Sum (Section 5, Step 1)

- **Source location**: `main.tex`, lines 317–319.
- **Compiled statement**: For the iterated Landen moduli and radii `k_j, R_j` (`k_0 = k`, `R_0 = R`, `R_j = R_{j-1} / k_{j-1}`, `k_j = 2 √k_{j-1} / (1 + k_{j-1})`) and `j ≥ 1`, equation `\label{dfc}` writes
  $$\theta(t) = \sum_{n = -2^{j-1}}^{2^{j-1} - 1} \theta_j\!\left(\frac{R_j}{R}(t + n T)\right).$$
- **Formalization note**: Fixing the continuous real-valued branch `θ_j(t) = π + 2 am(t / (k_j √R_j), k_j)` with `θ_j(0) = π` (as used verbatim throughout Sections 3–5, where `θ_j` is real-valued and quasi-periodic via `θ_{j+1}(u + T_{j+1}) = θ_{j+1}(u) + 2π`), iterating the one-step identity `\label{dcirc}`,
  $$\theta\!\left(\frac{R}{R_1} t\right) = \theta_1(t) + \theta_1\!\left(t - \frac{T_1}{2}\right),$$
  from step `j` to `j + 1` produces indices `n` shifted below `-2^{j-1}`. Re-indexing onto the symmetric range `[-2^j, 2^j - 1]` requires shifting the `2^{j-1}` indices in `[-2^{j-1}, 0)` by one full period `+T_{j+1}`. On `ℝ`, each such shift changes the summand by `-2π`, accumulating a net discrepancy of `2^{j-1} · 2π` when passing from `j` to `j + 1` (and `(2^{j-1} - 1) · 2π` in total starting from `j = 1`, where `-1` and `0` already align with `-T₁ / 2` and `0`).
- **Lean declarations (under standard Lean axioms)**:
  - Sharp real-valued identity: `Papers.arxiv_2305_06717.Pendulum.sum_circulatoryAscAngle_landenIter` proves
    $$\sum_{n = -2^{j-1}}^{2^{j-1} - 1} \theta_j\!\left(\frac{R_j}{R}(t + n T)\right) = \theta(t) + (2^{j-1} - 1) \cdot 2\pi$$
    for all `0 < R`, `0 < k < 1`, `j ≥ 1`, and `t : ℝ`.
  - Verbatim identity modulo `2π` (`Real.Angle`): `Papers.arxiv_2305_06717.Pendulum.sum_circulatoryAscAngle_landenIter_angle` proves equation `\label{dfc}` verbatim in `Real.Angle` for every `j ≥ 1`.
  - Standing-assumption counterexample on `ℝ`: `Papers.arxiv_2305_06717.Pendulum.sum_circulatoryAscAngle_landenIter_two_ne` exhibits `R = 1`, `k = 3 / 5 ∈ (0, 1)`, `j = 2 ≥ 1`, and `t = 0` where the `4`-term real sum equals `θ(0) + 2π ≠ θ(0)`.
- **Downstream impact**: None. Step 3 of Section 5 explicitly reduces modulo `2π` (`4 arctan(1/x) = 2π - 4 arctan x`), and Step 4 (`oscillatoryAscAngle_sub_quarter_period_eq_tsum_via_landen`) uses only the `j = 1` relation, where `(2^{1-1} - 1) · 2π = 0`.
