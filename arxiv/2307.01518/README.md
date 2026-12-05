# Exponential Stability of Euler-Bernoulli Beam Under Boundary Controls (`arXiv:2307.01518v1`)

Lean 4 formalization of the energy identities, Lyapunov equivalence estimates, and uniform exponential stability theorem for a non-homogeneous Euler-Bernoulli beam with rotational spring and angular-velocity damper boundary feedback controls.

## Formalization Notes

The main theorem statements in `AH-arXiv-Decay2023_F3_.tex` (`arXiv:2307.01518v1`) hold as stated. The notes below document minor typographical misprints in intermediate formulas and proof steps in the compiled preprint, together with how they are handled in the formalization.

1. **Notation variants in Section 2 (`AH-arXiv-Decay2023_F3_.tex`, lines 162, 205, 210, 263)**:
   - Equation `(2)` (line 162) and the intermediate energy identity (line 205) write `ρ_S` for the mass per unit length `m(x) = ρ(x) S(x)`.
   - Line 210 in the proof of `Theorem-1` writes `r(x) u_{xx}` instead of `r(x) u_{xx}^2`; the final statement `(3)`–`(5)` uses `r(x) u_{xx}^2`.
   - Line 263 in `Corollary-1` (`(8)`) writes `u_{x τ}^2(ℓ, t)` for the dummy integration variable `u_{x τ}^2(ℓ, τ)`.
   - All formalized statements (`energy_identity`, `energy_dissipative`) use the exact mathematical expressions `m(x)`, `r(x) u_{xx}(x, t)^2`, and `u_{x τ}(ℓ, τ)^2`.

2. **Typographical indices in Section 3 proofs (`AH-arXiv-Decay2023_F3_.tex`, lines 299, 338, 363, 411, 440, 454–460)**:
   - Line 299 in the proof of `Lemma-2` writes `-k_a^- u_x(ℓ, t) u_{xt}(ℓ, t)` at the right endpoint `x = ℓ` instead of `-k_a^+ u_x(ℓ, t) u_{xt}(ℓ, t)`.
   - Line 338 in the proof of `Lemma-3` writes `ρ_1` instead of `m_1`, and line 363 writes `\int_0^{\tilde{x}}` instead of `\int_{\tilde{x}}^\ell` in the upper limit of the right-endpoint slope bound.
   - Line 411 (`(19)`) in `Theorem-2` writes `γ_0 > 0` for the viscous damping constant `γ > 0` appearing in `(21)`.
   - Line 440 in the proof of `Theorem-2` repeats `-k_a^- u_{xt}^2(ℓ, t) - k_a^+ u_{xt}^2(ℓ, t)` instead of `-k_a^- u_{xt}^2(0, t) - k_a^+ u_{xt}^2(ℓ, t)`.
   - Lines 454 and 456 write `γ_1` for `β_1`, and line 460 writes `ℒ(t) ≤ e^{-σ t} ℰ(0)` omitting the equivalence factor `1 + β_1 λ` from `ℒ(0) ≤ (1 + β_1 λ) ℰ(0)`; dividing `ℒ(t) ≤ (1 + β_1 λ) e^{-σ t} ℰ(0)` by `1 - β_0 λ > 0` yields the exact stated bound `(20)` with `M = (1 + β_1 λ) / (1 - β_0 λ)`.
   - Additionally, `Theorem-2` (`exponential_stability`) holds without requiring `ℰ(0) > 0`, as both sides vanish identically when `ℰ(0) = 0`.

3. **Constant-coefficient simplification `(26)` and physical constants `(27)` in Section 4 (`AH-arXiv-Decay2023_F3_.tex`, lines 488, 505–506)**:
   - Equation `(26)` (line 488) writes `(ℓ / (2 r)) (k_a^- + k_a^+)` instead of `(ℓ / r) (k_a^- + k_a^+)` when expanding `(ℓ² / 2) √(m / r) · (1 / √(m r)) · (2 / ℓ) (k_a^- + k_a^+)` from `(12)`; `betaOne_uniformBeam` proves the exact identity `β_1 = β_0 (1 + ℓ² √(m / r) γ) + (ℓ / r) (k_a^- + k_a^+)`.
   - For the rectangular cross-section parameters in `(27)` (`b = 1.7 × 10⁻³`, `h = 0.89 × 10⁻³`, `ρ = 1.42 × 10³`, `E = 3.1 × 10⁹`), lines 505–506 display rounded two-decimal approximations (`S = 1.51 × 10⁻⁶`, `I = 0.1 × 10⁻¹²`, `m = 2.14 × 10⁻³`, `r = 0.31 × 10⁻³`) and `μ = 0.22` (corresponding to `γ = 100` rather than `γ ∈ [0.01, 10]`). In `rectangularBeam` and `repettoBeam`, the exact unrounded algebraic formulas `S = b h`, `I = b h³ / 12`, `m = ρ S`, `r = E I`, and `μ = γ m` are used.

## Source & Attribution

- **Title**: *Exponential stability of Euler-Bernoulli beam under boundary controls in rotation and angular velocity* (compiled preprint `AH-arXiv-Decay2023_F3_.tex`; arXiv metadata record lists the earlier draft title *An inverse problem for unknown shear force in atomic force microscopy rectangular cantilever*)
- **Author(s)**: Alemdar Hasanov (arXiv metadata record also lists Onur Baysal, Alexandre Kawano, and Ping Wu)
- **Copyright**: Copyright © 2023 Alemdar Hasanov (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2307.01518 (`arXiv:2307.01518v1`); arXiv `math.OC` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Scope**:
  - Formalizes all analytical results of Sections 1–3 (`Theorem-1`, `Remark-1`, `Remark-2`, `Lemma-1`, `Corollary-1`, `Lemma-2`, `Lemma-3`, `Remark-3`, `Theorem-2`, `Remark-4`) and the symbolic uniform/rectangular beam specializations of Section 4 (`(25)`–`(27)`) for regular space-time solutions `u ∈ C⁴(ℝ × ℝ)` satisfying the initial-boundary value problem `(1)` on `[0, ℓ] × [0, T]`.
  - Well-posedness / existence of regular weak solutions (cited in the preprint from Hasanov–Romanov, 2021) is captured via the explicit solution predicate `IsBeamSolution`, and non-vacuity is verified constructively by exhibiting a non-degenerate damped beam with `γ, k_r⁻, k_a⁻, k_r⁺, k_a⁺ > 0` and a closed-form damped fundamental mode `u(x, t) = e^{-t} sin x` with strictly positive initial energy `ℰ(0) > 0`.
  - Decimal numerical approximations in `Table 1` and plots in `Fig. 1` (`fig1a.pdf`, `fig1b.pdf`) are represented via the exact symbolic parameter formulas `(26)`–`(27)`.

## Module Overview

- `Papers/arxiv_2307_01518.lean`: Top-level export module importing all paper components.
- `Papers/arxiv_2307_01518/EulerBernoulliBeam.lean`: Beam parameters `(1)`–`(2)`, regular solution predicate `IsBeamSolution`, total energy `ℰ(t)` `(4)`–`(5)`, auxiliary functional `𝒥(t)` `(9)`, Lyapunov functional `ℒ(t)` `(18)`, equivalence constants `β₀, β₁` `(12)`, decay parameters `M, σ` `(21)`, and parametric integral / Schwarz mixed-derivative lemmas.
- `Papers/arxiv_2307_01518/EnergyDissipation.lean`: Spatial integration by parts for `(r(x) u_{xx})_{xx}`, energy decay rate `dℰ(t)/dt` (`Lemma-1`, `(7)`), integral energy balance (`Theorem-1`, `(3)`), energy dissipation `ℰ(t) ≤ ℰ(0)` (`Corollary-1`, `(8)`), and boundary spring energy non-negativity (`Remark-1`, `Remark-2`).
- `Papers/arxiv_2307_01518/LyapunovBounds.lean`: Time derivative `d𝒥(t)/dt` (`Lemma-2`, `(10)`), one-dimensional Poincaré inequality `(14)`, boundary slope estimates `(17)`, and two-sided energy equivalence `-β₀ ℰ(t) ≤ 𝒥(t) ≤ β₁ ℰ(t)` (`Lemma-3`, `(11)`).
- `Papers/arxiv_2307_01518/ExponentialStability.lean`: Lyapunov equivalence `(1 - β₀ λ) ℰ(t) ≤ ℒ(t) ≤ (1 + β₁ λ) ℰ(t)`, differential decay inequality `(23)`–`(24)`, uniform exponential decay `ℰ(t) ≤ M e^{-σ t} ℰ(0)` (`Theorem-2`, `(20)`–`(21)`), and parameter monotonicity (`Remark-1`, `Remark-4`).
- `Papers/arxiv_2307_01518/Examples.lean`: Uniform constant-coefficient beam specialization `(25)`–`(26)`, rectangular cross-section beam parameterization `(27)`, and the closed-form damped fundamental mode witness.

## Statement Correspondence

| Source Reference (`arXiv:2307.01518v1`) | Lean Declaration (`Papers.arxiv_2307_01518`) |
|:--- |:--- |
| Problem `(1)` & conditions `(2)` | `EulerBernoulliBeam`, `IsBeamSolution` |
| Total & initial energy `(4)`–`(5)` | `totalEnergy`, `initialEnergy` |
| `Theorem-1` (`(3)`) | `energy_identity` |
| `Remark-1`, `Remark-2` | `rigid_motion_boundary_energy_nonneg`, `totalEnergy_mono_kr` |
| `Lemma-1` (`(7)`) | `energy_deriv` |
| `Corollary-1` (`(8)`) | `energy_dissipative` |
| Auxiliary functional `(9)` & `Lemma-2` (`(10)`) | `auxFunctional`, `auxFunctional_deriv` |
| Poincaré `(14)` & boundary slopes `(17)` | `integral_sq_le_fourth_pow_second_deriv`, `deriv_zero_sq_le_mul_integral_second_deriv`, `deriv_right_sq_le_mul_integral_second_deriv` |
| `Lemma-3` (`(11)`–`(12)`) & `Remark-3` | `betaZero`, `betaOne`, `auxFunctional_bounds`, `auxFunctional_lower_bound`, `auxFunctional_upper_bound` |
| Lyapunov functional `(18)` & `Theorem-2` (`(20)`–`(21)`) | `lyapunovFunctional`, `decayAmplitude`, `decayRate`, `exponential_stability` |
| `Remark-4` | `betaOne_mono_damping`, `decayRate_anti_betaOne` |
| Uniform & rectangular beam `(25)`–`(27)` | `uniformBeam`, `betaOne_uniformBeam`, `rectangularBeam`, `repettoBeam`, `dampedFundamentalMode_isBeamSolution` |
