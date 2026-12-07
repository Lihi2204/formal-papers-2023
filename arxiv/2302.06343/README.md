# A Formal Geometric Blow-up Method for Pattern Forming Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Jelbart and Christian Kuehn, *A Formal Geometric Blow-up Method for Pattern Forming Systems* (`arXiv:2302.06343v1`, submitted 2023-02-13).

## Formalization Notes

The notes below record compiled-source statement and intermediate-calculation discrepancies encountered while formalizing `arXiv_version.tex` (`arXiv:2302.06343v1`, submitted 2023-02-13), together with the corresponding compiling Lean counterexamples on genuine carriers and the amended statements proved in `namespace Papers.arxiv_2302_06343`.

---

### 1. Assumption 3(ii) (`arXiv_version.tex` L302, `arXiv:2302.06343v1`): Critical Wave-Number Exclusion `ξ ≠ ξ_c` vs. `|ξ| ≠ |ξ_c|`

- **Printed statement**: Item (ii) of Assumption 3 (`arXiv_version.tex` L302) states that at `μ = 0`, `Re λ₁(±ξ_c, 0) = 0` and `Re λ₁(ξ, 0) < 0` for all `ξ ≠ ξ_c`.
- **Discrepancy and counterexample**: Whenever `ξ_c ≠ 0` (which holds for every Turing and Turing–Hopf bifurcation, including `ξ_c = 1` in `(M1)` Swift–Hohenberg and `(M3)` Kuramoto–Sivashinsky), `-ξ_c ≠ ξ_c`, so specializing `∀ ξ ≠ ξ_c, Re λ₁(ξ, 0) < 0` at `ξ = -ξ_c` yields `Re λ₁(-ξ_c, 0) < 0`, contradicting `Re λ₁(-ξ_c, 0) = 0`. This contradiction is formalized in `Papers.arxiv_2302_06343.not_literal_assumption3_ii_of_ne_zero` (`Defs.lean`).
- **Formalization**: `HasSpectralBifurcationAtZero` and `HasConservedSpectralBifurcationAtZero` (`Defs.lean`) state the off-critical decay condition as `∀ ξ : ℝ, |ξ| ≠ |ξ_c| → (lam1 ξ 0).re < 0`, which reduces to `ξ ≠ 0` when `ξ_c = 0` and excludes both `±ξ_c` when `ξ_c ≠ 0` (`isDynamicBifurcationType_swiftHohenberg`, `isDynamicBifurcationType_brusselator`, `isDynamicBifurcationType_ks`, `isConservedStaticLongWaveBifurcation_kolmogorovLeadingEig`).

---

### 2. Section 3.2, Eq. (16) (`arXiv_version.tex` L517) and Eq. (17) (L526) vs. L530 (`arXiv:2302.06343v1`): Brusselator Autocatalytic Term `ũ^2` vs. `ũ^2 ṽ`

- **Printed statement**: Equations (16) (L517) and (17) (L526) write the first reaction term as `a - (b + 1) ũ + ũ^2`, while L530 states that `(ũ*, ṽ*) = (a, b / a)` is the unique spatially homogeneous steady state.
- **Discrepancy and counterexample**: Evaluating `a - (b + 1) ũ + ũ^2` at `ũ = a` gives `a (a - b)`, which is nonzero whenever `a ≠ 0` and `b ≠ a`, and in particular equals `-a (a^2 - a + 1) ≠ 0` at the Hopf bifurcation value `b_c = 1 + a^2`. This is formalized in `Papers.arxiv_2302_06343.brusselator_printed_u_sq_not_steady` (`Brusselator.lean`).
- **Formalization**: Using the standard Brusselator autocatalytic term `ũ^2 ṽ` gives `(ũ*, ṽ*) = (a, b / a)` as the unique homogeneous steady state for `a ≠ 0` (`brusselator_standard_unique_steady`) and yields the paper's translated PDE Eq. (18) identically (`brusselator_translation_algebra`, `brusselatorPDE` in `Brusselator.lean`).

---

### 3. Section 3.2 (`arXiv_version.tex` L581, `arXiv:2302.06343v1`): Brusselator Neutral Wave-Number Slope

- **Printed statement**: Line 581 states that for `0 < μ = δ^2 ≪ 1`, the unstable band is bounded by `ξ_±(δ) = ± ((1 + a^2) / (d₁ + d₂)) δ + O(δ^2)`.
- **Discrepancy and counterexample**: Because `σ(ξ, (1 + a^2)(1 + δ^2)) = -(1 + a^2) δ^2 + (d₁ + d₂) ξ^2`, the zeros of `Re λ₁(ξ, δ^2) = -σ / 2` are `ξ_±(δ) = ± √((1 + a^2) / (d₁ + d₂)) δ` (with no higher-order terms), whose linear slope `√((1 + a^2) / (d₁ + d₂))` differs from `(1 + a^2) / (d₁ + d₂)` whenever `d₁, d₂ > 0`, `δ > 0`, and `1 + a^2 ≠ d₁ + d₂`. Both the exact root characterization and the slope inequality are proved in `Papers.arxiv_2302_06343.brusselatorNeutralPlus_eq` (`Brusselator.lean`).
- **Formalization**: `brusselatorNeutralPlus` and `brusselatorNeutralMinus` use `√((1 + a^2) / (d₁ + d₂)) * δ` in the proofs of `isStaticBifurcationType_brusselator` and `isDynamicBifurcationType_brusselator` (`Brusselator.lean`).

---

### 4. Section 5.2 (`arXiv_version.tex` L1696, L1708, L1737, `arXiv:2302.06343v1`): Intermediate Expansion Steps in the Proof of Theorem 5.5

- **Printed statements**:
  1. Line 1696 writes `(1 + a^2) / a^2` for the coefficient of `(ψ₁^(0))^2` in `N^(1)`.
  2. Line 1708 writes `(1 + i a)^3 / (3 a^3)` as the prefactor of `V = (-2 i a, 1 + 2 i a)^T` in the order-`1` solution `ψ^(1)`.
  3. Line 1737 omits the cubic reaction term `(ψ₁^(0))^2 ψ₂^(0)` from `N^(2)`.
- **Discrepancies and counterexamples**:
  1. Expanding `brusselatorReaction a (r u) (r v) (r^2 μ̄)` in powers of `r` gives `(1 + a^2) / a` at `O(r^2)`, which differs from `(1 + a^2) / a^2` for every `a ≠ 0`, `a ≠ 1` (`Papers.arxiv_2302_06343.brusselator_nonlin1_printed_coeff_ne` in `BrusselatorModulation.lean`).
  2. Substituting `V_printed = ((1 + i a)^3 / (3 a^3)) (-2 i a, 1 + 2 i a)^T` into `(2 i a I - M) V = N^(1,2)` fails for every `a ≠ 0` (`Papers.arxiv_2302_06343.brusselator_printed_V_fails_order1` in `BrusselatorModulation.lean`).
  3. Omitting `(ψ₁^(0))^2 ψ₂^(0)` from `N^(2)` shifts the `e^{i a t}` cubic coefficient (after pairing with `φ*`) away from `c₃` (Eq. (23)) by `3 / 2 - i / (2 a) ≠ 0` for every `a ≠ 0` (`Papers.arxiv_2302_06343.brusselator_omitted_cubic_ne_c3` in `BrusselatorModulation.lean`).
- **Formalization**: `brusselatorNonlin1`, `brusselatorV` (with prefactor `(1 + i a)^2 / (3 a^3)`), `solvesMatchingEqn_brusselator_order1`, `brusselatorNonlin2` (retaining `(ψ₁^(0))^2 ψ₂^(0)` as verified by `brusselator_nonlin_expansion_order3`), and `thm_modulation_equations_b` (`BrusselatorModulation.lean`) establish the exact global complex Ginzburg–Landau modulation equation of Theorem 5.5 with the paper's stated coefficients `c₁, c₂, c₃` (Eq. (23)).

---

### 5. Section 5.3, Order-`1` Matching Equation (`arXiv_version.tex` L1937, L1956, `arXiv:2302.06343v1`): Order-`1` Convective Resonance in Coupled Kuramoto–Sivashinsky

- **Printed statement**: The order-`1` matching equation in Section 5.3 (L1937) writes the `ν = 1` equation as `(∂_t - L^(0)) ψ^(1) = L^(1) ψ^(0) + N^(1)`, and L1956 states a doubly `2π`-periodic quadratic harmonic solution `ψ^(1)` before introducing the co-moving wave-train coordinates on L1992–2001.
- **Discrepancy and counterexample**: Because `L₁^(1) = -∂_{x̄} - 4 ∂_{x̄} ∂_x - 4 ∂_{x̄} ∂_x^3` acts on `e^{i(x - t)}` as `(-1 + 4 - 4) ∂_{x̄} = -∂_{x̄}`, the term `L₁^(1) ψ₁^(0)` has a nonzero `(1, -1)` resonant harmonic `-∂_{x̄} A₁(x̄, t̄) e^{i(x - t)} + c.c.` whenever `∂_{x̄} A₁(x̄, t̄) ≠ 0`. By 2D Fredholm orthogonality (`ks_order0_adjoint_orthogonality`), no smooth doubly `2π`-periodic `ψ^(1)` solves this order-`1` equation when `∂_{x̄} A₁(x̄, t̄) ≠ 0`, proved in `Papers.arxiv_2302_06343.not_exists_periodic_ks_order1_of_deriv_ne_zero` (`KuramotoSivashinsky.lean`).
- **Formalization**: `ksPsi1Quad` solves the quadratic order-`1` equation `(∂_t - L^(0)) ψ_quad^(1) = N^(1)(ψ^(0))` (`ks_order1_quad_eq`), while the `O(r)` convective transport `L^(1) ψ^(0)` is retained in the composite `O(r) + O(r^2)` solvability condition (`thm_modulation_equations_ks_composite`) and absorbed by the co-moving coordinates `x̄_L = x̄ - t̄`, `x̄_R = x̄ + t̄` (`thm_modulation_equations_ks_comoving` in `KuramotoSivashinskyModulation.lean`).

---

### 6. Section 5.3 (`arXiv_version.tex` L1993–1995, `arXiv:2302.06343v1`): Sign of `∂_ξ ω(1)` vs. Group Velocity

- **Printed statement**: Line 1993 defines `ω(ξ) = i - ξ - 2 i ξ^2 + i ξ^4`, and L1995 writes `c = ∂_ξ ω(ξ_c) = ∂_ξ ω(1) = 1`.
- **Discrepancy and counterexample**: Differentiating `ω(ξ) = i - ξ - 2 i ξ^2 + i ξ^4` at `ξ = 1` gives `∂_ξ ω(1) = -1 - 4 i + 4 i = -1 ≠ 1`, whereas `-Im λ₁(ξ, 0) = ξ` has derivative `+1`. Both identities are proved in `Papers.arxiv_2302_06343.ks_dispersion_group_velocity` (`KuramotoSivashinsky.lean`).
- **Formalization**: `ks_dispersion_group_velocity` records both `deriv ksOmega 1 = -1` and `deriv (fun ξ : ℝ ↦ -(ksEig1 ξ 0).im) 1 = 1`, and `thm_modulation_equations_ks_comoving` verifies directly that `A₁(x̄, t̄) = A_L(x̄ - t̄, t̄)` and `A₂(x̄, t̄) = A_R(x̄ + t̄, t̄)` eliminate the `∓ ∂_{x̄} A_j` transport terms.

---

### 7. Section 5.3, Theorem 5.8 (`arXiv_version.tex` L1845–1890, L1976, L1988–1991, `arXiv:2302.06343v1`): Polarized Cross-Term Factors and Complex Conjugation of `(γ₁, γ₂)` in the Second Equation

- **Printed statement**: Line 1976 writes the `O(r^3)` nonlinear cross-term without the polarized factor of `2` on `ψ₁^(0) ψ₁^(1)` and `ψ₂^(0) ψ₂^(1)` (leading to `i (v₂ + η₂)` on L1988 rather than `-i (2 v₂ + η₂)`), and the coupled complex Ginzburg–Landau equations of Theorem 5.8 (L1845–1890) write identical cubic coefficients `(γ₁, γ₂)` in both equations.
- **Discrepancy and counterexamples**: Expanding `(r ψ_j^(0) + r^2 ψ_j^(1))^2` produces `2 r^3 ψ_j^(0) ψ_j^(1)`, giving `γ₁ = -i (2 v₂ + η₂) = 550 / 873 + (8 / 97) i` (`ksGamma1_eq`) and `γ₂ = -i (v₃ + 2 η₃) = 54 / 85 + (4 / 85) i` (`ksGamma2_eq`) in the `(1, -1)` equation for `A₁` / `A_L`. Because `v₄ = -conj η₂`, `η₄ = -conj v₂`, and `η₃ = -conj v₃`, the `(1, 1)` Fourier solvability condition for `A₂` / `A_R` yields the complex conjugates `conj γ₁ = -i (v₄ + 2 η₄) = 550 / 873 - (8 / 97) i` and `conj γ₂ = -i (2 v₃ + η₃) = 54 / 85 - (4 / 85) i` (`ksGamma1_conj_eq`, `ksGamma2_conj_eq`), which satisfy `γ₁ ≠ conj γ₁` and `γ₂ ≠ conj γ₂` (`ksGamma1_ne_conj`, `ksGamma2_ne_conj`; the same conjugation asymmetry holds for `v₂ + η₂` vs. `v₄ + η₄`, `ksPrintedGamma1_ne_conj`). Whenever `A₁(x̄, t̄) = 0` and `A₂(x̄, t̄) ≠ 0`, exact `(1, 1)` Fourier solvability refutes the unconjugated `γ₁` equation (`Papers.arxiv_2302_06343.not_unconjugated_ks_eq2` in `KuramotoSivashinskyModulation.lean`).
- **Formalization**: `IsKSCompositeModulation`, `thm_modulation_equations_ks_composite`, `IsKSComovingModulation`, `thm_modulation_equations_ks_comoving`, and `ksComoving_chartK1`–`ksComoving_chartK3` (`KuramotoSivashinskyModulation.lean`) use `(ksGamma1, ksGamma2)` in the first equation and `(starRingEnd ℂ ksGamma1, starRingEnd ℂ ksGamma2)` in the second equation, verified non-vacuous on explicit traveling-wave solutions (`exists_nonzero_ks_modulation`).

---

### 8. Section 3.4, Eq. (29) (`arXiv_version.tex` L773) and Eq. (30) (L791, `arXiv:2302.06343v1`): Kolmogorov Body Force `R cos y e_x` vs. `R sin y e_x`

- **Printed statement**: Equations (29) (L773) and (30) (L791) write the external forcing as `(R cos y, 0)^T`, while L798 states the laminar Kolmogorov steady state `U* = (R sin y, 0)^T`, `p* = const`.
- **Discrepancy and counterexample**: Since `∂_y^2 (R sin y) = -R sin y`, substituting `U* = (R sin y, 0)` and constant pressure `p*` into the horizontal momentum equation with forcing `R cos y` leaves `-R sin y + R cos y`, which equals `R ≠ 0` at `y = 0` for every `R ≠ 0` (`Papers.arxiv_2302_06343.kolmogorov_printed_cos_forcing_not_steady` in `NavierStokes.lean`).
- **Formalization**: Under the standard Kolmogorov forcing `R sin y e_x`, `U* = (R sin y, 0)` is an exact divergence-free zero-`y`-mean steady state (`kolmogorov_sin_forcing_steady`) and perturbations around `U*` satisfy the paper's perturbed system Eq. (31) and its accompanying incompressibility and zero-mean constraints if and only if the total flow solves the forced Navier–Stokes system (`kolmogorov_dynamic_perturbation_iff` in `NavierStokes.lean`).

---

### 9. Section 3.4 (`arXiv_version.tex` L884 and L920, `arXiv:2302.06343v1`): Kolmogorov Neutral Curve Slope and Static Cahn–Hilliard Linear Diffusion Coefficient

- **Printed statements**: Line 884 writes the neutral wave-number asymptotics for `R' = δ^2 ≪ 1` as `ξ_±(δ) = ± √(2 / 3) δ + O(δ^2)`, and the static Cahn–Hilliard modulation equation of Section 3.4 (L920) writes the static Cahn–Hilliard linear operator as `-3 ∂_X^4 A - 3 ∂_X^2 A`.
- **Discrepancy and counterexamples**: At `R' = 0` (`R_c = √2`), the paper's leading Orr–Sommerfeld eigenvalue expansion (L870–871) has coefficients `R' (R' + 2√2) / (2 (R' + √2)^2) ξ^2 = (δ^2 / √2 + O(δ^4)) ξ^2` and `-(R' + √2)^2 (1 + (R' + √2)^2 / 4) ξ^4 = (-3 + O(δ^2)) ξ^4`. Consequently, `ξ_+(δ) / δ → √(√2 / 3) ≠ √(2 / 3)` as `δ → 0⁺` (`Papers.arxiv_2302_06343.kolmogorovNeutralPlus_slope_ne_printed`), and rescaling `Re λ₁(δ ξ, δ^2) / δ^4` as `δ → 0⁺` yields `-3 ξ^4 + √2 ξ^2` (corresponding to `-3 ∂_X^4 A - √2 ∂_X^2 A`, consistent with the dynamic Cahn–Hilliard equation of Theorem 5.11 at `R̄ = 1`, `ε = 0`), which differs from `-3 ξ^4 + 3 ξ^2` for every `ξ ≠ 0` (`Papers.arxiv_2302_06343.cahnHilliard_static_linear_coeff_ne_printed` in `NavierStokes.lean`).
- **Formalization**: `kolmogorovNeutralPlus`, `isConservedStaticLongWaveBifurcation_kolmogorovLeadingEig`, `isConservedDynamicLongWaveBifurcation_kolmogorov`, and `cahnHilliard_static_linear_coeff_ne_printed` (`NavierStokes.lean`) establish the exact neutral curves and the `-3 ξ^4 + √2 ξ^2` static dispersion limit matching Theorem 5.11.

---

### 10. Section 5.4 (`arXiv_version.tex` L2234 and L2250–2251, Eq. (87), `arXiv:2302.06343v1`): Order-`0` and Order-`3` Intermediate Pressure Equations in the Proof of Theorem 5.11

- **Printed statements**:
  1. Line 2234 writes `p^(0)(x̄, y, t̄) = 2√2 sin y ∂_{x̄} A(x̄, t̄) + C₂(x̄, t̄)`.
  2. The order-`3` pressure equation in the proof of Theorem 5.11 (L2250–2251, compiled as Eq. (87)) writes `-v^(0) ∂_{x̄} v^(2) - 3 v^(2) ∂_{x̄} v^(1) - v^(3) ∂_{x̄} v^(0)` in place of the `-v̄ ∂_y v̄` Cauchy product and `-2 u^(1) ∂_{x̄} v^(1)` in place of `-u^(1) ∂_{x̄} v^(1)`.
- **Discrepancies and counterexamples**:
  1. With `v^(0) = A` and `u^(0) = -√2 A cos y`, the vertical momentum balance `Q₂^(0) = 0` requires `∂_y p^(0) = -2√2 sin y ∂_{x̄} A`, whereas `∂_y (2√2 sin y ∂_{x̄} A + C₂) = 2√2 cos y ∂_{x̄} A`, which fails at `y = 0` whenever `∂_{x̄} A ≠ 0` (`Papers.arxiv_2302_06343.ns_p0_printed_sin_fails` in `NavierStokesModulation.lean`).
  2. Because `∫_{-π}^{π} v^(j) ∂_y v^(3-j) dy = 0` by periodicity and `∫_{-π}^{π} u^(1) ∂_{x̄} v^(1) dy = 0`, Eq. (87) (L2250–2251) has the same `y`-average as `Q₂^(3) = 0` (so Theorem 5.11's global Cahn–Hilliard equation is unaffected), but pointwise on a smooth `2π`-periodic zero-`y`-mean hierarchy lifted from the stationary Cahn–Hilliard kink `A(x̄, t̄) = 3 tanh x̄` at `R̄ = 3√2`, `∂_y p^(3)` disagrees with the printed right-hand side of Eq. (87) by `27√2 ≠ 0` at `(0, π / 2, 0)` (`Papers.arxiv_2302_06343.ns_p3_printed_eq_ne_exact` in `NavierStokesModulation.lean`).
- **Formalization**: `blownUpNS_order0` proves `p^(0) = 2√2 cos y ∂_{x̄} A + C₂`, and `nsResidualQ2`, `thm_modulation_equations_ns`, and `exists_blownUpNSHierarchy_of_cahnHilliard` (`NavierStokesModulation.lean`) derive and lift the dynamic Cahn–Hilliard equation from the exact polynomial hierarchy of `SatisfiesBlownUpNSEqns`.

## Source & Attribution

- **Title**: *A Formal Geometric Blow-up Method for Pattern Forming Systems*
- **Author(s)**: Samuel Jelbart, Christian Kuehn
- **Copyright**: Copyright © 2023 Samuel Jelbart, Christian Kuehn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.06343 (`arXiv:2302.06343v1`, submitted 2023-02-13); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2302_06343` and verify under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

- **Formalized content**: Every compiled mathematical definition, assumption, lemma, theorem, chart specialization, Fredholm solvability reduction, entry-chart linear dispersion analysis, and model problem `(M1)`–`(M4)` across Sections 2, 3, 4, 5, and Appendix A of `arXiv:2302.06343v1`, stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.CoordinateSpace`, `TauCeti.coordinateDeriv`, `MultiIndex`, `Metric.sphere`, `PowerSeries ℝ`, and `intervalIntegral`).
- **Informal commentary outside formal scope**: Sections 1 (Introduction) and 6 (Summary & Outlook) are expository discussions without mathematical theorems, and Remark 4.4 (brief heuristic scaling remark for anisotropic Newell–Whitehead rolls) is a two-equation prose remark without proved claims. Consistent with the paper's stated scope as a formal asymptotic and geometric blow-up derivation (rather than a rigorous infinite-dimensional Fenichel/center-manifold persistence proof), the formalization establishes exact chain-rule pullbacks, formal power-series identities, order-by-order matching solvability equivalences, ODE uniqueness in blow-up charts, and asymptotic residual vanishing as `r → 0`.
- **Statement and calculation notes**: Several typographical and algebraic discrepancies in `arXiv:2302.06343v1` (such as `|ξ| ≠ |ξ_c|` in Assumption 3(ii), standard autocatalytic `ũ^2 ṽ` kinetics and intermediate expansion steps in the Brusselator, order-`1` convective resonance and complex conjugation of `(γ₁, γ₂)` in the second coupled Kuramoto–Sivashinsky modulation equation, and standard `R sin y e_x` Kolmogorov forcing and intermediate pressure equations in Navier–Stokes) are paired with compiling counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Module | Main mathematical content |
|:--- |:--- |:--- |
| Sections 2 & 3 (general framework) | `Papers/arxiv_2302_06343/Defs.lean` | Multi-index partial derivatives and plane waves on `TauCeti.CoordinateSpace n`, `LinearDiffOp`, `PatternPDE`, `staticSubsystem`, linearized spectra, Cross–Hohenberg classification (`BifurcationType`, `IsStaticBifurcationType`, `IsDynamicBifurcationType`, `eq_zero_of_isStaticBifurcationType_of_two_le`, `IsConservedStaticLongWaveBifurcation`), and Assumption 3(ii) discrepancy witness |
| Section 4.1 (Step (I): Geometric blow-up) | `Papers/arxiv_2302_06343/BlowUp.lean` | Weighted blow-up map `blowUpMap` on `Metric.sphere (0 : CoordinateSpace 2) 1`, static invariant slice (Remark 4.3), directional charts `K₁`, `K₂`, `K₃`, mutual-inverse transition maps `kappa12`/`kappa21`/`kappa23`/`kappa32`, explicit chart ODE solutions (`r1Sol`, `eps1Sol`, `mu2Sol`, `r3Sol`, `eps3Sol`) with Picard–Lindelöf uniqueness, and desingularized PDE pullbacks |
| Section 4.2 & Appendix A (Step (II): Multiple scales) | `Papers/arxiv_2302_06343/MultipleScales.lean` | Multi-scale differential operators `multiScaleDiffOp` (Lemma 4.7), formal `PowerSeries ℝ` binomial and Cauchy product identities (`coeff_prod_binomialSeries`, `coeff_sum_multiScaleOpSeries_mul_X_pow`), analytical two-scale chain rule (`multiIndexDeriv_comp_twoScale`, `apply_comp_twoScale_self`), matching hierarchy `SolvesMatchingEqn`, and `r → 0` residual vanishing |
| Sections 3.1 & 5.1 (`(M1)` Swift–Hohenberg) | `Papers/arxiv_2302_06343/SwiftHohenberg.lean` | Dynamic Turing bifurcation (`isDynamicBifurcationType_swiftHohenberg`), `2π`-periodic self-adjoint Fredholm orthogonality, Theorem 5.1 (`thm_modulation_equations_sh`) deriving the real Ginzburg–Landau modulation equation, chart `K₁`/`K₂`/`K₃` specializations, Remark 5.2 autonomous reduction (`isAutonomousChartK1SH_iff`), Remark 5.4 spectral gap, and joint non-vacuity witness |
| Section 3.2 & Section 5.2 part 1 (`(M2)` Brusselator) | `Papers/arxiv_2302_06343/Brusselator.lean` | Arbitrary-dimension (`n ≥ 1`) translated Brusselator `brusselatorPDE`, steady-state algebra, Turing instability exclusion (`brusselator_kappa_pos_at_hopf`), dynamic Hopf bifurcation (`isDynamicBifurcationType_brusselator`), critical/adjoint eigenvectors, and `2π / a`-periodic Fredholm orthogonality |
| Section 5.2 part 2 (`(M2)` Modulation equations) | `Papers/arxiv_2302_06343/BrusselatorModulation.lean` | Complex Ginzburg–Landau coefficients `brusselatorC1`–`brusselatorC3`, orders `ν = 0, 1, 2`, Theorem 5.5 (`thm_modulation_equations_b`) four-way solvability equivalence, chart `K₁`/`K₂`/`K₃` equations, Remark 5.7 uniform spectral gap, and Stuart–Landau non-vacuity witness |
| Section 3.3 & Section 5.3 part 1 (`(M3)` Kuramoto–Sivashinsky) | `Papers/arxiv_2302_06343/KuramotoSivashinsky.lean` | Coupled Kuramoto–Sivashinsky `kuramotoSivashinskyPDE`, dynamic Turing–Hopf bifurcation (`isDynamicBifurcationType_ks`), multi-scale operators, 2D Fredholm orthogonality, order-`1` periodic obstruction (`not_exists_periodic_ks_order1_of_deriv_ne_zero`), and dispersion group velocity |
| Section 5.3 part 2 (`(M3)` Modulation equations) | `Papers/arxiv_2302_06343/KuramotoSivashinskyModulation.lean` | Quadratic order-`1` particular solution `ksPsi1Quad`, exact cubic coefficients `ksGamma1 = 550/873 + (8/97)i` and `ksGamma2 = 54/85 + (4/85)i`, Theorem 5.8 composite and co-moving coupled complex Ginzburg–Landau systems (`thm_modulation_equations_ks_composite`, `thm_modulation_equations_ks_comoving`), invariant single-wave subspaces, charts `K₁`/`K₂`/`K₃`, Remark 5.10 spectral gap, and traveling-wave witness |
| Section 3.4 (`(M4)` Kolmogorov Navier–Stokes) | `Papers/arxiv_2302_06343/NavierStokes.lean` | Planar incompressible Kolmogorov Navier–Stokes system, forcing reduction (`kolmogorov_dynamic_perturbation_iff`), Orr–Sommerfeld `O(ξ^6)` eigenvalue expansion (`exists_kolmogorov_eigExpansion`, `kolmogorov_eigExpansion_unique`), and conserved static and dynamic long-wave bifurcations (`isConservedStaticLongWaveBifurcation_kolmogorovLeadingEig`, `IsConservedDynamicLongWaveBifurcation`, `isConservedDynamicLongWaveBifurcation_kolmogorov`) |
| Section 5.4 (`(M4)` Cahn–Hilliard modulation) | `Papers/arxiv_2302_06343/NavierStokesModulation.lean` | Blown-up Navier–Stokes equivalence (`isPerturbedKolmogorovNS_iff_satisfiesBlownUpNSEqns`), polynomial residual hierarchy (`ν = 0, 1, 2, 3`), Theorem 5.11 (`thm_modulation_equations_ns`) deriving the dynamic Cahn–Hilliard equation plus smooth converse lift (`exists_blownUpNSHierarchy_of_cahnHilliard`), charts `K₁`/`K₂`/`K₃`, and Remark 5.12 marginal stability (`not_exists_spectralGap_chartK1Dispersion`) |
