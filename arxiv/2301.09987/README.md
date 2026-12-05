# Chemical Integration of ODEs using Idealized Abstract Solutions

## Formalization Notes

Five algebraic/rate typographical discrepancies in `arXiv:2301.09987v1` are verified with explicit Lean counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes):

1. **Appendix A, `(A.4)`**: `k₁₃` and `k₁₆` are swapped in `ẋ₆, ẋ₈, ẋ₉` (`vkbl_printedDrift_counterexample` vs `massActionDrift_vkblNetwork`).
2. **Chapter 5, `(5.4)`**: `μ ẏ₁` prints `1` instead of `ω_{x₁}` (`linearDecay_printedQsst_counterexample` vs `linearDecay_qsst_repair`).
3. **Appendix F, `\eqref{hopfnetwork}`**: `r₁` is reversed with negative rate `k₁` and `r₉` is printed as `X₂ →[k₉] 2 X₂` with negative rate `k₉` (`hopfPrintedNetwork_counterexample` vs `hopfRepairedNetwork_properties`).
4. **Appendix F, `\eqref{rosslernetwork}`**: `r₂` is printed as a self-loop, `k₃` uses `T₁ + T₃` instead of `T₂ + T₃`, and `r₇`–`r₁₁` invert the signs of `(x₃ - T₃)(x₁ - T₁ - c)` (`rosslerPrintedNetwork_counterexample` vs `rosslerRepairedNetwork_properties`).
5. **Appendix F, `\eqref{lorenznetwork}`**: `X₂ →[1] ∅` is omitted, `k₆` omits `-T₂`, and `r₉` uses source `X₁ + X₃ + Y₃` instead of `X₂ + X₃ + Y₃` (`lorenzPrintedNetwork_counterexample` vs `lorenzRepairedNetwork_properties`).

This file records five equation-level statement discrepancies found in the compiled LaTeX source of Su Hyeong Lee, *Chemical Integration of ODEs using Idealized Abstract Solutions* (`arXiv:2301.09987v1`). Each discrepancy is accompanied by a Lean 4 counterexample verifying the behavior of the printed expression and a sharp amended formulation proved under standard Lean axioms inside `namespace Papers.arxiv_2301_09987`.

---

### 1. VKBL Deterministic Drift Rate-Constant Swap

- **Source location**: Appendix A, `(A.4)` (, `appendix1.tex:69-82`, `arXiv:2301.09987v1`).
- **Printed discrepancy**: In the 16-reaction VKBL network `(A.2)` (, `appendix1.tex:51-62`), channel `r₁₃ : X₆ →[k₁₃] ∅` contributes `-k₁₃ x₆` to `ẋ₆`, and channel `r₁₆ : X₉ →[k₁₆] X₈` contributes `+k₁₆ x₉` to `ẋ₈` and `-k₁₆ x₉` to `ẋ₉`. Equation `(A.4)` swaps `k₁₃` and `k₁₆` across those three coordinates, printing `-k₁₆ x₆` in `ẋ₆`, `+k₁₃ x₉` in `ẋ₈`, and `-k₁₃ x₉` in `ẋ₉`.
- **Standing coincidence and divergence**: At the standard rate parameters `(A.3)` (, `k₁₃ = k₁₆ = 1`), the printed system and exact mass-action RREs agree (`vkbl_drift_eq_printed_standard`, and generally `vkbl_drift_eq_printed_of_eq` whenever `k₁₃ = k₁₆`), whereas for `k₁₃ ≠ k₁₆` they disagree even on positive state vectors with positive rates.
- **Lean declarations (`PolynomializationModels.lean`)**:
  - Printed ODE drift: `vkblPrintedDrift`
  - Counterexample: `vkbl_printedDrift_counterexample` (with positive rates `k₁₃ = 2, k₁₆ = 1` and `x = (1, …, 1)`)
  - Exact RREs of `(A.2)`: `massActionDrift_vkblNetwork`

---

### 2. Omitted Fast-Scale Constant `ω_{x₁}` in Linear-Decay QSST System

- **Source location**: Chapter 5 (`chapter6.tex`), `(5.4)` (, `chapter6.tex:33-38`, `arXiv:2301.09987v1`).
- **Printed discrepancy**: Under Definition `Ψ_QSST` (, `chapter2.tex:157-172`), applying `Ψ_QSST` to linear decay `ẋ₁ = -1` (`(5.1)`, ) with scaling parameter `ω_{x₁} > 0` and positive multiplier `p₁(x₁, y₁)` gives `ẋ₁ = -ω_{x₁}⁻¹ x₁ p₁(x₁, y₁) y₁` and `μ ẏ₁ = ω_{x₁} - x₁ p₁(x₁, y₁) y₁`. Equation `(5.4)` prints `μ ẏ₁ = 1 - x₁ p₁(x₁, y₁) y₁` while keeping `-ω_{x₁}⁻¹` in `ẋ₁`.
- **Effect**: When `ω_{x₁} = p₁ = 1` (the parameter specialization in `(5.5)`, ), both systems coincide; whenever `ω_{x₁} ≠ 1`, setting the printed fast derivative to zero yields `x₁ p₁ y₁ = 1`, which gives reduced slow drift `-ω_{x₁}⁻¹ ≠ -1` instead of `-1`.
- **Lean declarations (`PolynomializationModels.lean`)**:
  - Printed drift: `linearDecayPrintedQsstDrift`
  - Counterexample: `linearDecay_printedQsst_counterexample` (at `ω_{x₁} = 2, μ = 1, p₁ ≡ 1, x₁ = 1`)
  - Adjusted formulation: `linearDecay_qsst_repair` (via `qsstPolyField ![-1] Finset.univ μ (fun _ ↦ ω_x1) 1`)

---

### 3. Hopf Bifurcation Reaction Reversal and Negative Linear Rates

- **Source location**: Appendix F, `\eqref{hopfnetwork}` (`appendix4andhalf.tex:255-275`, `arXiv:2301.09987v1`).
- **Printed discrepancy**: In the shifted Hopf ODEs `\eqref{f1}`–`\eqref{f2}` (`appendix4andhalf.tex:227-236`), the diagonal linear coefficients of `x₁` in `ẋ₁` and `x₂` in `ẋ₂` are `ξ - 3 T₁² - T₂²` and `ξ - 3 T₂² - T₁²`. Across the standing parameter box `ξ, ζ ∈ [-10, 10]`, `T₁ = T₂ = 6`, both coefficients are strictly negative (`≤ -134 < 0`) and diagonal (non-cross-negative). Equation `\eqref{hopfnetwork}` nonetheless prints:
  - `r₁ : ∅ →[k₁] X₁` with `k₁ = ξ - 3 T₁² - T₂²` (which uses a negative rate on the standing box and corresponds to the constant monomial rather than `x₁`), instead of `X₁ →[3 T₁² + T₂² - ξ] ∅`;
  - `r₉ : X₂ →[k₉] 2 X₂` with `k₉ = ξ - 3 T₂² - T₁²` (negative rate on the standing box), instead of `X₂ →[3 T₂² + T₁² - ξ] ∅`.
- **Lean declarations (`BifurcationsAndAttractors.lean`)**:
  - Printed network: `hopfPrintedNetwork`
  - Counterexample: `hopfPrintedNetwork_counterexample` (showing `¬ HasPosRates` and RRE mismatch at `(ξ, ζ, T₁, T₂, μ) = (10, 1, 6, 6, 10⁻⁶)`)
  - Repaired network and standing-box proof: `hopfRepairedNetwork`, `hopfRepairedNetwork_properties`, `hopfRepairedNetwork_standingBox` (verifying `IsLeeReactionNetwork`, `HasPosRates`, and exact agreement with `qsstPolyField (shiftedHopfPoly ξ ζ T₁ T₂)` across `ξ, ζ ∈ [-10, 10]`, `T₁ = T₂ = 6`, `μ > 0`).

---

### 4. Rössler Attractor Network Self-Loop, Shift Swap, and Sign Inversion

- **Source location**: Appendix F, `\eqref{rosslernetwork}` (`appendix4andhalf.tex:277-294`, `arXiv:2301.09987v1`).
- **Printed discrepancy**: For `a, b, c, T₁, T₂, T₃, μ > 0`, the affine shift `x ← x - T` of `\eqref{rosslerode}` yields `ẋ₁ = (T₂ + T₃) - x₂ - x₃`, `ẋ₂ = x₁ + a x₂ - (T₁ + a T₂)`, and `ẋ₃ = (b + T₃(T₁ + c)) + x₁ x₃ - (T₁ + c) x₃ - T₃ x₁`. Relative to canonical QSST inversion, `\eqref{rosslernetwork}` exhibits three discrepancies:
  1. `r₂` is printed as the trivial self-loop `X₁ + X₃ + Y₁ →[1] X₁ + X₃ + Y₁` (`¬ IsLoopless`, zero contribution to the RREs) instead of `X₁ + X₃ + Y₁ →[1] X₃ + Y₁`.
  2. `r₃ : ∅ →[k₃] X₁` prints `k₃ = T₁ + T₃` instead of `T₂ + T₃`.
  3. Reactions `r₇`–`r₁₁` invert the signs of `(x₃ - T₃)(x₁ - T₁ - c)` (`∅ →[b] X₃`, `X₁ + X₃ →[1] X₁`, `X₃ →[T₁+c] 2 X₃`, `X₁ →[T₃] X₁ + X₃`, and `X₃ + Y₃ →[T₃(T₁+c)] Y₃`), realizing `b - (x₃ - T₃)(x₁ - T₁ - c)` rather than `b + (x₃ - T₃)(x₁ - T₁ - c)`. The repaired canonical QSST inversion replaces `r₇`–`r₁₁` with the four reactions `∅ →[b + T₃(T₁ + c)] X₃`, `X₁ + X₃ →[1] X₁ + 2 X₃`, `X₃ →[T₁ + c] ∅`, and `X₁ + X₃ + Y₃ →[T₃] X₁ + Y₃`, reducing the network from 17 to 16 reactions.
- **Lean declarations (`BifurcationsAndAttractors.lean`)**:
  - Printed network: `rosslerPrintedNetwork`
  - Counterexample: `rosslerPrintedNetwork_counterexample` (exhibiting both the self-loop failure `¬ IsLoopless` and coordinate-3 RRE mismatch at `(a, b, c, T₁, T₂, T₃, μ) = (1/5, 1/5, 8, 10, 10, 10, 10⁻⁶)`)
  - Repaired network and verification: `rosslerRepairedNetwork`, `rosslerRepairedNetwork_properties`.

---

### 5. Lorenz Attractor Network Omitted Decay, Rate Misprint, and Wrong Source Complex

- **Source location**: Appendix F, `\eqref{lorenznetwork}` (`appendix4andhalf.tex:296-313`, `arXiv:2301.09987v1`) and Appendix D (`appendix4.tex:53`).
- **Printed discrepancy**: For `x ← x - T` with `T₁ = T₂ = T` (omitting `Y₁` as noted in `appendix4.tex:53`, since `ẋ₁ = σ(x₂ - x₁)` then has no cross-negative terms), `\eqref{lorenznetwork}` exhibits three discrepancies:
  1. The diagonal linear decay channel `X₂ →[1] ∅` (representing `-x₂` in `ẋ₂`) is omitted.
  2. `r₆ : X₂ + Y₂ →[k₆] Y₂` prints `k₆ = ρ T₁ + T₁ T₃` instead of `T₁(ρ + T₃) - T₂` (`T(ρ + T₃ - 1)` when `T₁ = T₂ = T`), omitting the `-T₂` contribution from `-(x₂ - T₂)`.
  3. `r₉` is printed as `X₁ + X₃ + Y₃ →[T₁] X₂ + Y₃` (consuming `X₁` and `X₃` while producing `X₂`, altering `ẋ₁`, `ẋ₂`, and `ẋ₃`) instead of `X₂ + X₃ + Y₃ →[T₁] X₂ + Y₃` (representing the cross-negative term `-T₁ x₂` in `ẋ₃`).
- **Amended condition**: With `T₁ = T₂ = T > 0`, `σ, β, μ > 0`, `T₃ ≥ 0`, and `ρ + T₃ > 1`, adding `X₂ →[1] ∅`, setting `k₆ = T(ρ + T₃ - 1)`, and correcting `r₉` yields a 16-reaction loopless network with strictly positive rates matching `qsstPolyField` on `shiftedLorenzPoly`. (When `T₁ < T₂`, `ẋ₁` additionally contains the negative constant `σ(T₁ - T₂)`, which is cross-negative and requires adjoining `Y₁`.)
- **Lean declarations (`BifurcationsAndAttractors.lean`)**:
  - Printed network: `lorenzPrintedNetwork`
  - Counterexample: `lorenzPrintedNetwork_counterexample` (verifying both `X₁` and `X₂` drift mismatches at classical Lorenz shift parameters `(σ, ρ, β, T₁, T₂, T₃, μ) = (10, 28, 8/3, 19, 19, 1, 10⁻⁶)`)
  - Repaired network and verification: `lorenzRepairedNetwork`, `lorenzRepairedNetwork_properties`.

## Source & Attribution

- **Title**: *Chemical Integration of ODEs using Idealized Abstract Solutions*
- **Author(s)**: Su Hyeong Lee
- **Copyright**: Copyright © 2023 Su Hyeong Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.09987 (`arXiv:2301.09987v1`); arXiv q-bio.MN, math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 declarations reside inside `namespace Papers.arxiv_2301_09987` and are completely proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Compiled TeX structure**: In `ociamthesismain.tex`, `chapter3.tex` is entirely commented out and `appendix6.tex` is absent, shifting compiled chapter numbers relative to raw filenames (`chapter4.tex` = Chapter 3, `chapter5.tex` = Chapter 4, `chapter6.tex` = Chapter 5, `chapter7.tex` = Chapter 6, `conclusions.tex` = Chapter 7, `appendix1.tex` = Appendix A, `appendix2.tex` = Appendices B–C, `appendix3.tex`–`appendix4.tex` = Appendix D, `appendix4andhalf.tex` = Appendices E–F, `appendix5.tex` = Appendix G).
- **Formalized mathematics**: Every mathematical definition, algebraic identity, transformation theorem, constructive polynomialization/quadraticization bound, Tikhonov and QSST asymptotic theorem, AutoGillespie compression identity, discrete `{0, 1}²` pseudo-propensity calculation, reaction network model, and five-step ODE-to-network application in the compiled LaTeX is formalized.
- **Simulation figures, Table 4.1, and prose chapters**: The `.jpg` plots and Table 4.1 present stochastic Gillespie simulation runs, empirical escape-time/volume statistics, and MATLAB Nelder–Mead (`fminsearch`) optimization experiments, while Chapters 1, 7 (`conclusions.tex`), and Appendix G (`appendix5.tex`) provide narrative motivation and future-work discussion without standalone mathematical definitions or theorem statements.

## Canonical Upstream Carriers Reused

- **Mass-action reaction networks (`PaperLib.Analysis.ODE.MassAction`)**: `ODE.MassActionNetwork`, `HasDistinctComplexes`, `IsLoopless`, `HasPosRates`, `massActionDrift`, `massActionDriftPoly`, `massActionFlux`, `stoichiometricMatrix`.
- **Nonautonomous ODE flows (`PaperLib.Analysis.ODE.NonautonomousFlow`)**: `ODE.nonautFlow`, `ODE.continuousOn_nonautFlow`, `ODE.nonautFlow_init`, `ODE.hasDerivWithinAt_nonautFlow`, `ODE.eq_nonautFlow_of_hasDerivAt`.
- **Grönwall comparison (`TauCeti.Analysis.ODE.ScalarComparison`)**: `TauCeti.eq_zero_on_interval_of_deriv_le_mul`.
- **Mathlib**: `MvPolynomial`, `Sym2`, Fréchet/1D derivatives, and Lagrange-remainder Taylor theorem (`taylor_mean_remainder_lagrange_iteratedDeriv`).

## Module Map

| File | Source Chapters / Appendices | Key Declarations & Theorems |
|:--- |:--- |:--- |
| [Papers/arxiv_2301_09987.lean](Papers/arxiv_2301_09987/) | All compiled files | Root `public import` umbrella and overview. |
| [ReactionNetworks.lean](Papers/arxiv_2301_09987/ReactionNetworks.lean) | Ch. 2 (–) | `IsLeeReactionNetwork`, `IsLeeReactionNetworkWithNull`, `reactionOrder`, `reactionSet_determines_complexes_and_species`, `twoReactionExampleNetwork`, `PolyVectorField`, `IsCrossNegativeMonomial`, `restrictCoordZero`, `IsKineticPolyField`, `crossNegativePart`, `kineticPart`, `isKineticPolyField_kineticPart`. |
| [CanonicalInversion.lean](Papers/arxiv_2301_09987/CanonicalInversion.lean) | Ch. 2 (–) | `canonicalInversion`, `nonKineticCanonicalInversion`, `networkCanonicalInversion`, `card_inversionReaction_le`, `isKineticPolyField_iff_exists_posRates_network`. |
| [KineticTransformations.lean](Papers/arxiv_2301_09987/KineticTransformations.lean) | Ch. 2 (–), Ch. 5, App. B, App. D | `qsstPolyField`, `isKineticPolyField_qsstPolyField`, `qsstEquilibrium`, `qsstSlowDrift_eval_equilibrium`, `qsstFrozenFastSol`, `qsst_fast_blowup_at_extinction`, `kowalskiPolyField`, `isKineticPolyField_kowalskiPolyField`, `kowalski_lift_hasDerivAt`, `kowalski_invariant_product`, `kowalski_extinction_invariant`, `qsst_fastDrift_pos_at_zero`. |
| [TikhonovQsst.lean](Papers/arxiv_2301_09987/TikhonovQsst.lean) | Ch. 2, App. B | `tikhonov_fast_layer_bound`, `tikhonov_slow_perturbation_bound`, `tikhonov_asymptotic_equivalence`, `qsst_fast_nonneg_along_solution`, `qsst_asymptotic_equivalence`, `qsst_linearDecay_asymptotic_witness`. |
| [Quadraticization.lean](Papers/arxiv_2301_09987/Quadraticization.lean) | Ch. 3 (`chapter4.tex:1-184`), App. B (§B.2–B.3) | `autonomizeField`, `riccatiPolyField`, `isQuadraticPolyField_iff_exists_riccati`, `kernerCosExpPoly`, `kernerCosExpPoly_invariant_and_proj`, `quadraticizeStep`, `iteratedQuadraticize`, `iteratedQuadraticize_trajectory_equiv`, `iteratedQuadraticize_quadratic_and_equiv`, `wilhelmBimolecularNetwork`, `wilhelmQssaReducedDrift`, `exampleB31_qssa_matches_trimolecular`. |
| [AutoGillespie.lean](Papers/arxiv_2301_09987/AutoGillespie.lean) | Ch. 3 (§3.4), App. C (`appendix2.tex`), App. E (`appendix4andhalf.tex`) | `coordZeroIndicator`, `isCrossNegativeMonomial_iff_neg_and_survives`, `totalProductionPropensity`, `totalConsumptionPropensity`, `autoGillespie_pseudoChannel_card`, `autoGillespie_finset_pseudoChannel_card_le`, `growthTendency`, `sum_growthTendency_four_states`, `pseudoStateWeight_true_true`, `sum_pseudoStateWeight_eq_four`, `weightedPseudoPropensityFlow`. |
| [PolynomializationModels.lean](Papers/arxiv_2301_09987/PolynomializationModels.lean) | Ch. 4 (`chapter5.tex`), Ch. 5 (`chapter6.tex`), App. A (`appendix1.tex`), App. D (`appendix3.tex`) | `reversibleTwoReactionNetwork`, `vkblNetwork`, `massActionDrift_vkblNetwork`, `vkbl_printedDrift_counterexample`, `model1Equilibrium_enclosure_and_sign`, `model2_nec_trajectory_identity`, `model2_steadyState_iff`, `model2Formulations_properties`, `isKineticPolyField_oneDimPolyField_iff`, `existsUnique_model3Equilibrium`, `linearDecayKowalski_properties`, `linearDecayQsst_properties`, `linearDecay_printedQsst_counterexample`, `linearDecay_qsst_repair`, `taylorCubicCanonical_properties`, `taylorCubicTrimolecular_properties`, `taylorCubicBimolecular_invariant_manifolds`, `taylorCubicQssa_slowDrift`. |
| [BifurcationsAndAttractors.lean](Papers/arxiv_2301_09987/BifurcationsAndAttractors.lean) | Ch. 6 (`chapter7.tex`), App. D (`appendix4.tex`), App. F (`appendix4andhalf.tex`) | `translateField`, `affineConjugateField`, `hopfDrift`, `hopf_subcritical_dichotomy`, `hopfLimitCycle_properties`, `hopfPrintedNetwork_counterexample`, `hopfRepairedNetwork_standingBox`, `pendulumHamiltonian_const_on_Icc`, `shiftedPendulumTaylorPoly_error_le`, `tendsto_shiftedPendulumTaylorPoly_eval`, `rosslerPrintedNetwork_counterexample`, `rosslerRepairedNetwork_properties`, `lorenzDrift_divergence`, `lorenzPrintedNetwork_counterexample`, `lorenzRepairedNetwork_properties`. |
