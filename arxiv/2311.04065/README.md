# Formalization of `arXiv:2311.04065v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihai Halic, *"A Study of the One-Dimensional Heat-Conduction Equation with Radiation"*, `arXiv:2311.04065v2`.

## Source & Attribution

- **Title**: *A Study of the One-Dimensional Heat-Conduction Equation with Radiation*
- **Author(s)**: Mihai Halic
- **Copyright**: Copyright © 2023 Mihai Halic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.04065 (`arXiv:2311.04065`, `arXiv:2311.04065v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, corollaries, and procedures in Sections 2–6 of `heat-arxiv.tex` (`arXiv:2311.04065v2`) are formalized inside `namespace Papers.arxiv_2311_04065` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms or external `megatheorem`s.

- **Explicit parameter regimes**: Several envelope theorems require standing parameter bounds that are implicit or introduced later in Section 7.1 (line 1429) of the preprint:
  - *Section 3.4 backward Runge–Kutta shooting (`GlobalUpper.lean`)*: the lower shooting bound `yRKMinus_le_yHeat_le_yRKPlus` requires `1 ≤ ∫ z in (-1)..t⁻¹, (√2 B √(heatPoly z + deltaUpperBound B t))⁻¹`, ensuring the lower trajectory remains in `[-1, T]` on `[0, 1]` (satisfied for `1 ≤ B` and the Section 3.4 / Section 7 numerical tables).
  - *Proposition 5.1 (`EnvelopesMinorant.lean`)*: `yTildeMinus_le_yHeat` requires `hlam : 1 < (3 / 2) * √2 * bTildeMinus B t` (implied by `1 ≤ B` via `one_lt_lambdaMinus_of_one_le_B`), failing for small `B` (`exists_small_B_lambdaMinus_le_one`).
  - *Proposition 5.2 (`EnvelopesMinorant.lean`)*: `yPartialMinus_le_yHeat` is formalized for `t ∈ (0, 2 / 3)` (`epsPartialMinus` exceeds `1` when `t > 2 / 3`, witnessed by `one_lt_epsPartialMinus_witness`) and `hlam : 1 < (3 / 2) * √2 * bPartialMinus B t` (implied by `1 ≤ B` via `one_lt_lambdaPartialMinus_of_one_le_B`), on the boundary layer `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]` (`uHeat b t x ∈ [√t, 1]`).
  - *Proposition 5.3 (`Envelopes.lean`, `EnvelopesMajorant*.lean`) and Section 6 partial transfers (`ZeroAmbient.lean`)*: `yHeat_le_yPartialPlus`, `uHeat_le_t_mul_yPartialPlus`, and `uHeat_partial_enclosure` are proved for `1 ≤ B` (matching Section 7.1, line 1429; small-`B` breakdown is witnessed at `B = 1 / 2, t = 1 / 10` by `prop_partialPlus_small_B_witness`) and the full boundary-layer interval `t ∈ (0, 2 / 3)` (matching Proposition 5.2 and covering all Section 7 benchmark parameter tables) on the boundary layer `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]` (`uHeat b t x ∈ [√t, 1]`).
- **Boundary of numerical illustrations**: Section 7 presents a MAPLE algorithm listing and empirical numerical tables/plots illustrating the envelopes; those computational scripts and empirical table/plot values lie outside theorem formalization, while the analytical formulas and parameter bounds underlying them (Sections 2–6) are proved across the Section 7 parameter range.
- **Statement discrepancies**: Nine statement discrepancies in `arXiv:2311.04065v2` are accompanied by compiling counterexamples and proved sharp repairs, documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Comparison.lean` | Sec 2.5 (Propositions 2.4–2.5), Equations (3.1), (3.3) | `IsHeatBVP`, `IsHeatSolution`, `IsZeroAmbientHeatBVP`, `secondOrderBVP_comparison_le`, `firstOrderIVP_backward_comparison_le`, `le_of_sq_deriv_le` |
| `Transcendental.lean` | Sec 2.1–2.3 (Lemma 2.1, Remark 2.2, Equations (2.4)–(2.9), (2.11)) | `tanhFixedPt`, `transSol`, `transSolLower`, `transSolUpper`, `transSolLowerLarge`, `transSolUpperLarge`, `transSolBiquad`, `genTransLower`, `genTransUpper`, `transSolLower_lt_transSolUpper`, `biquad_printed_numerator_neg_witness` |
| `DeformedODE.lean` | Sec 2.4 (Proposition 2.3, Equation (2.12)), Sec 4.1 (Equations (4.3)–(4.4)) | `zDeformed`, `yDeformed`, `deformedSlope`, `deformedAccel`, `hasDerivAt_yDeformed`, `hasDerivAt_deriv_yDeformed`, `yDeformed_one_one_eq_tanh`, `deformedAccel_sub_five_mul`, `exists_tB_pos_z1_eq_T` |
| `Residue.lean` | Sec 4.2 (Lemma 4.2), Sec 5 sign bounds | `residueFunc`, `epsTildeMinus`, `epsTildePlus`, `lemma_es_lower`, `lemma_es_upper`, `residueFunc_global_min_nonneg`, `epsPartialPlus`, `residueFunc_partial_min_nonneg` |
| `ResiduePerturbed.lean` | Sec 4.2 (Lemma 4.2, perturbed parameters) | `lemma_es_perturbed_lower`, `lemma_es_perturbed_upper`, `exists_root_residueFunc_perturbed_mem_Ioo` |
| `ExactSolutions.lean` | Sec 3.1, Sec 6.1 separation-of-variables BVPs | `heatDelta`, `yHeat`, `yHeat_isHeatBVP`, `yHeat_unique`, `uHeat`, `uHeat_isHeatSolution`, `uZeroGamma`, `zeroShootPos`, `uZero`, `uZero_isZeroAmbientHeatBVP` |
| `ShootingSolutions.lean` | Sec 3.4 backward IVPs | `heatShootPos`, `heatShootZero`, ODE and monotonicity properties |
| `UpperEnvelope.lean` | Sec 3.1–3.3 (Lemma 3.1, Proposition 3.2, Equation (3.9)) | `vanishingExp`, `tildeQPlus`, `yTildePlus`, `yHeat_le_yTildePlus`, `deltaUpperBound`, `heatDelta_le_deltaUpperBound`, `deriv_yHeat_at_one_bounds` |
| `GlobalUpper.lean` | Sec 3.4–3.5 (Corollary 3.3, Definition 3.4, Corollary 3.5) | `yRKPlus`, `yRKMinus`, `yRK`, `yRKMinus_le_yHeat_le_yRKPlus`, `rkError_at_zero_not_O_exp_neg_three`, `HasBoundaryLayer`, `boundaryLayer_variation_ratio_gt_half` |
| `EnvelopesMinorant.lean` | Sec 5.1 (Propositions 5.1–5.2) | `slopeFactorM`, `qFactor`, `yTildeMinus`, `yTildeMinus_le_yHeat`, `one_lt_lambdaMinus_of_one_le_B`, `exists_small_B_lambdaMinus_le_one`, `yPartialMinus`, `yPartialMinus_le_yHeat`, `one_lt_epsPartialMinus_witness` |
| `EnvelopesMajorantIterates.lean` | Sec 5.2.1 (Equation (5.1)) | `qZeroPlus`, `epsZeroPlus`, `cZeroPlus`, `epsPlus`, `qOnePlus`, `cOnePlus`, `qTwoPlus`, `cTwoPlus`, `yPartialPlus`, `partialPlus_firstIterate_bounds` |
| `EnvelopesMajorantBounds.lean` | Sec 5.2.1 (Proposition 5.3) | `tanhFixedPt_gt_of_967`, `qOnePlus_le_77`, `qTwoPlus_ge_hull`, `qTwoPlus_bounds` |
| `EnvelopesMajorantParams.lean` | Sec 5.2.1 (Proposition 5.3) | `nineteen_twentieths_lt_cTwoPlus_mul_epsPlus`, `partialPlus_param_bounds_half` |
| `EnvelopesMajorantResidue.lean` | Sec 5.2.1 (Proposition 5.3 residue sign) | `residueFunc_partialPlus_nonpos_half` |
| `EnvelopesMajorantSlope.lean` | Sec 5.2.1 (Proposition 5.3 entry slope) | `partialPlus_slope_at_sqrt_le_half` |
| `EnvelopesMajorantCertsTwoThirds.lean` | Sec 5.2.1 (Proposition 5.3 on `[1 / 2, 2 / 3)` certificates) | `epsPlus_tight_two_thirds`, `qOnePlus_global_bounds_two_thirds`, `sqrt_t_bounds_two_thirds` |
| `EnvelopesMajorantTwoThirds.lean` | Sec 5.2.1 (Proposition 5.3 on `[1 / 2, 2 / 3)`) | `yHeat_le_yPartialPlus_two_thirds` |
| `Envelopes.lean` | Sec 5.2.1 (Proposition 5.3) | `yHeat_le_yPartialPlus`, `prop_partialPlus_small_B_witness` |
| `ZeroAmbient.lean` | Sec 6 (Proposition 6.1, Equations (6.1)–(6.2), Procedure 6.2) | `uHeat_le_t_mul_yTildePlus`, `uHeat_le_t_mul_yPartialPlus`, `uHeat_partial_enclosure`, `uZeroPlus`, `tendsto_t_mul_yTildePlus_zero`, `uZero_lt_uZeroPlus`, `uZeroPlus_sub_uZero_max_at_one`, `zeroGammaApprox`, `tendsto_zeroGammaApprox`, `wZeroGamma`, `uZero_lt_wZeroGamma_lt_uZeroPlus`, `zeroGammaExp`, `zeroShootPos_pos_at_one_iff`, `zeroShootIVP_lt_uZero_of_gt` |

## Verification

Verified on frozen `HEAD` under Lean `v4.36.0` via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2311_04065`, and `lake exe axioms --module Papers.arxiv_2311_04065` (confirming only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Mihai Halic, *"A Study of the One-Dimensional Heat-Conduction Equation with Radiation"* (`arXiv:2311.04065v2`, `heat-arxiv.tex`), nine statement discrepancies in the compiled preprint were identified, witnessed on genuine carriers under the paper's standing assumptions, and repaired cleanly in Lean 4 under standard Lean axioms.

### 1. Reversed Ordering in Remark 2.2(i)

- **Compiled location**: `heat-arxiv.tex`, Remark 2.2(i) (line 435).
- **Discrepancy**: The remark states `c_+(ζ, Λ) ≤ c ≤ c_-(ζ, Λ)`, reversing the direction of the bracket. Note that the subscript convention is indeed that `c_-` yields the lower envelope and `c_+` yields the upper envelope for `y_heat`, which makes `c_- < c_+` as hyperbolic parameters.
- **Counterexample & repair (`Papers/arxiv_2311_04065/Transcendental.lean`)**:
  - `transSolLower_lt_transSolUpper` proves `transSolLower ζ Λ < transSolUpper ζ Λ` for all `1 < Λ` and `1 < ζ`.
  - `transSolLower_le_transSol` and `transSol_le_transSolUpper` establish the corrected ordering `c_-(ζ, Λ) ≤ c(ζ, Λ) ≤ c_+(ζ, Λ)`.

### 2. Sign Typo in the Biquadratic Numerator (Equation (2.8))

- **Compiled location**: `heat-arxiv.tex`, Section 2.2.3, Equation (2.8) (line 409).
- **Discrepancy**: Solving `(ζ - 1)/Λ = (ζ - c²)(1 - ρ Λ² c²)` gives the quadratic numerator `2(1 + ζ(Λ - 1))/Λ`, whereas line 409 prints `1 - ζ(Λ - 1)`. When `Λ > 1` and `ζ > 1` are moderately large, `1 - ζ(Λ - 1)` becomes negative, making the formula inside the square root invalid.
- **Counterexample & repair (`Papers/arxiv_2311_04065/Transcendental.lean`)**:
  - `biquad_printed_numerator_neg_witness` exhibits `ζ = 3 > 1` and `Λ = 7/5 ∈ (1, 3/2)` where `1 - ζ(Λ - 1) = -1/5 < 0` while `1 + ζ(Λ - 1) = 11/5 > 0`.
  - `transSolBiquad` uses the corrected numerator `1 + ζ(Λ - 1)`, and `transSolBiquad_lt_transSol` / `transSol_lt_transSolBiquad` prove `c_{0.35}(ζ, Λ) < c(ζ, Λ) < c_{0.05}(ζ, Λ)` for `0 < Λ < 3/2` and `1 < ζ < 1/(1 - Λ)` (interpreted as `1 < ζ` when `1 ≤ Λ`).

### 3. Left-Endpoint Exponent Typo `z₁ = T` in Proposition 2.3

- **Compiled location**: `heat-arxiv.tex`, Proposition 2.3 (line 517).
- **Discrepancy**: The final sentence states that `y(0) = 1` holds precisely when Equation (2.9) holds with `z₀ = 1` and `z₁ = T`. Since `z(x) = y(x)^{3/2}`, the right-endpoint value is `z₁ = z(1) = T^{3/2}` (as written later in Equation (4.2), line 1005), and `T^{3/2} ≠ T` for `T > 1`.
- **Counterexample & repair (`Papers/arxiv_2311_04065/DeformedODE.lean`)**:
  - `exists_tB_pos_z1_eq_T` and `yDeformed_at_zero_ne_one_of_z1_eq_T` exhibit `T = 4`, `ε = 1/2`, `C = 1`, and `t_B = log(14/5)/(3 √2) > 0` satisfying Equation (2.9) with `z₁ = T`, for which `1 < yDeformed t_B 1 (1/2) 4 0`.
  - `yDeformed_at_zero_eq_one_iff` proves the sharp equivalence `y(0) = 1` iff Equation (2.9) holds with `z₁ = T^{3/2}`.

### 4. Exponential Error Decay Rate in Corollary 3.3 (Section 3.4)

- **Compiled location**: `heat-arxiv.tex`, Section 3.4, Corollary 3.3 (lines 779–783).
- **Discrepancy**: Corollary 3.3 asserts that the maximal Runge–Kutta shooting error `y_{RK+}(0) - y_{RK-}(0)` is `O(exp(-3 B))` as `B → ∞` (for fixed `t ∈ (0, 1)`), deducing this from `√Δ = O(B⁻¹ exp(-3 B))`. However, integrating the backward IVPs from `x = 1` down to `x = 0` introduces an inverse-derivative amplification factor along `z ∈ [1, T]`: when `t` is close to `1` (so `T = t⁻¹` is close to `1`), the shooting discrepancy `y_{RK+}(0) - y_{RK-}(0)` grows faster than `M exp(-3 B)` for arbitrarily large `M` as `B → ∞`.
- **Counterexample & repair (`Papers/arxiv_2311_04065/GlobalUpper.lean`, `Papers/arxiv_2311_04065/UpperEnvelope.lean`)**:
  - `rkError_at_zero_not_O_exp_neg_three` proves at `t = 99/100` that for every `M > 0` there exists `B ≥ 1` with `M exp(-3 B) < yRKPlus B (99/100) 0 - yRKMinus B (99/100) 0` (within the regime where `y_{RK-}` stays well-defined on `[0, 1]`).
  - `deltaUpperBound_le` (`UpperEnvelope.lean`) and `rkError_max_at_zero` / `yRKMinus_le_yHeat_le_yRKPlus` (`GlobalUpper.lean`) formalize the valid exponential bound on `Δ` (`O(B⁻² exp(-6 B))`), the two-sided enclosure `y_{RK-} ≤ y_{heat}, y_{RK} ≤ y_{RK+}`, and the monotonicity showing the maximum error on `[0, 1]` occurs at `x = 0`.

### 5. Endpoint of Maximal Error in Proposition 6.1

- **Compiled location**: `heat-arxiv.tex`, Section 6.1, Proposition 6.1 (line 1300).
- **Discrepancy**: The text states that the largest deviation `ũ_{0+}(x) - u₀(x)` on `[0, 1]` is attained at `x = 0`, immediately before displaying `(1 + (3 √2 / (2 √5)) b)^{-2/3}`, which is the value at `x = 1`. In fact, `ũ_{0+}(0) = u₀(0) = 1` so the error vanishes at `x = 0`, whereas `u₀(1) = 0` and `x ↦ ũ_{0+}(x) - u₀(x)` is strictly increasing on `[0, 1]`. (This mirrors the reversed `x ↦ 1 - x` change of variables between `y_heat` and `u_heat`.)
- **Counterexample & repair (`Papers/arxiv_2311_04065/ZeroAmbient.lean`)**:
  - `uZeroPlus_sub_uZero_at_zero_erratum` proves `uZeroPlus b 0 - uZero b 0 = 0 < uZeroPlus b 1 - uZero b 1` for every `b > 0`.
  - `uZeroPlus_sub_uZero_strictMonoOn` and `uZeroPlus_sub_uZero_max_at_one` establish strict monotonicity on `[0, 1]` and that the unique global maximum on `[0, 1]` is attained at `x = 1` and equals `uZeroPlus b 1`.

### 6. Endpoint of Sign Change in Procedure 6.2

- **Compiled location**: `heat-arxiv.tex`, Section 6.1, prose following Procedure 6.2 (line 1373).
- **Discrepancy**: For a lower-bound shooting trial `w_{0,r}` solving the initial-value problem in Equation (6.2) with `w_{0,r}(0) = 1`, the text states `"for lower bound, the value of w_{0,r} at x=0 should be negative"`. Because `w_{0,r}(0) = 1 > 0` by definition of the IVP and `w_{0,r}` is strictly decreasing, the sign test distinguishing lower-bound parameters (`γ > γ₀`) from upper-bound parameters (`γ < γ₀`) occurs at `x = 1`, not `x = 0`.
- **Counterexample & repair (`Papers/arxiv_2311_04065/ZeroAmbient.lean`)**:
  - `procedure_6_2_at_zero_erratum` proves that for every `b > 0` and `γ > uZeroGamma b`, any extended solution `w` of `w' = -(√2 b / √5) √(|w|⁵ + γ)` with `w(0) = 1` satisfies `¬ w 0 < 0` and crosses below zero at `x = 1` (`w 1 < 0`).
  - `zeroShootPos_pos_at_one_iff` and `zeroShootIVP_lt_uZero_of_gt` formalize the exact crossing criterion at `x = 1` (`0 < zeroShootPos b γ 1 ↔ γ < uZeroGamma b`, and `w < uZero` on `(0, x₀]` whenever `uZeroGamma b < γ`).

### 7. Small-`B` Parameter Breakdown in Proposition 5.1

- **Compiled location**: `heat-arxiv.tex`, Section 5.1.1, Proposition 5.1 (lines 1142–1150).
- **Discrepancy**: Proposition 5.1 is stated unconditionally for all `b > 0` and `t ∈ (0, 1)`, whereas the hyperbolic lower-bound construction `\tilde C_- = C_-(\tilde q_-, \tilde ε_-)` from Section 2.3 requires `L_- = (3 / 2) √2 \tilde B_- > 1` so that the fixed point `c₀(L_-)` is positive. When `B` is sufficiently small, `L_- ≤ 1`, which collapses `c₀(L_-) = 0` and `\tilde C_- = 0`.
- **Counterexample & repair (`Papers/arxiv_2311_04065/EnvelopesMinorant.lean`)**:
  - `exists_small_B_lambdaMinus_le_one` proves at `B = 1 / 10` and `t = 1 / 2` that `(3 / 2) √2 bTildeMinus (1 / 10) (1 / 2) ≤ 1`.
  - `one_lt_lambdaMinus_of_one_le_B` establishes `1 < (3 / 2) √2 bTildeMinus B t` whenever `1 ≤ B` and `t ∈ (0, 1)`, and `yTildeMinus_le_yHeat` proves the global minorant inequality `yTildeMinus B t x ≤ yHeat B t⁻¹ x` for all `x ∈ [0, 1]` under `1 < (3 / 2) √2 bTildeMinus B t`.

### 8. Omitted `t < 2 / 3` and Small-`B` Bounds in Proposition 5.2

- **Compiled location**: `heat-arxiv.tex`, Section 5.1.2, Proposition 5.2 (lines 1182–1191).
- **Discrepancy**: Proposition 5.2 omits explicit range bounds on `t` and `B` (tacitly inheriting the boundary-layer condition `t ≤ 2 / 3` from line 864 and large-`B` regime). In particular, `ε_- = ε̃_+(t) = 1 - (4 / 5) t³ + ((8 - 3 t) / 5) t⁴` exceeds `1` whenever `t > 2 / 3`, leaving the `0 < ε < 1` parameter regime used in Section 2.3 and Section 4.1, and `C_-` requires `(3 / 2) √2 B_- > 1`.
- **Counterexample & repair (`Papers/arxiv_2311_04065/EnvelopesMinorant.lean`)**:
  - `one_lt_epsPartialMinus_witness` proves `1 < epsPartialMinus (4 / 5)` at `t = 4 / 5 ∈ (2 / 3, 1)`.
  - `one_lt_lambdaPartialMinus_of_one_le_B` proves `1 < (3 / 2) √2 bPartialMinus B t` for `1 ≤ B` and `t ∈ (0, 2 / 3)`, and `yPartialMinus_le_yHeat` proves the deformed ODE on `(-∞, 1]` and `yPartialMinus B t x ≤ yHeat B t⁻¹ x` across the boundary-layer locus `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]` under `0 < B`, `t ∈ (0, 2 / 3)`, and `1 < (3 / 2) √2 bPartialMinus B t`.

### 9. Omitted `1 ≤ B` Hypothesis in Section 5.2 and Proposition 5.3

- **Compiled location**: `heat-arxiv.tex`, Section 5.2.1 (lines 1221–1279, Proposition 5.3), compared with Section 7.1 (line 1429).
- **Discrepancy**: Section 5.2 defines `C_{0+} = c₀((3 / 2) √2 B)` and defines `ε_+` as the root of `R(T, q_{0+}, C_{0+}, ε_+) = 0` without stating a lower bound on `B` until Section 7.1 (line 1429: `"The value of B is supposed to be at least 1"`). For `B < 1`, `C_{0+}` can drop below `1 / 2`, leaving `R(T, q_{0+}, C_{0+}, ε)` strictly positive across the target `ε`-bracket `[1 + (2 / 5) t³, 1 + (13 / 20) t³]`. (Note also that line 1262 specifies gradient step coefficient `1 / (20 B²)` in `q_{2+}`, whereas line 1485 in the Section 7.1 MAPLE code writes `1 / 15`; the formalization follows line 1262.)
- **Counterexample & repair (`Papers/arxiv_2311_04065/Envelopes.lean`)**:
  - `prop_partialPlus_small_B_witness` proves at `B = 1 / 2` and `t = 1 / 10` that `cZeroPlus (1 / 2) < 1 / 2` and `20 < residueFunc (1 / 10)⁻¹ (qZeroPlus (1 / 10)) (cZeroPlus (1 / 2)) ε` for every `ε ∈ [1 + (2 / 5) * (1 / 10)³, 1 + (13 / 20) * (1 / 10)³]`.
  - `yHeat_le_yPartialPlus` establishes Proposition 5.3 on the boundary-layer locus `yHeat B t⁻¹ x ∈ [√(t⁻¹), t⁻¹]` for all `1 ≤ B` and `t ∈ (0, 2 / 3)`.
