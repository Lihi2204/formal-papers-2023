# Formalization of `arXiv:2309.14553v2`

Lean 4 formalization of **Inverse non-linear problem of the long wave run-up on coast** by Alexei Rybkin, Efim Pelinovsky, Oleksandr Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, and Daniel Abramowicz (`arXiv:2309.14553v2`, November 2024; compiled source `final.tex`).

## Formalization Notes

The notes below record three algebraic and typographical discrepancies identified during the Lean 4 formalization of Alexei Rybkin, Efim Pelinovsky, Oleksandr Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, and Daniel Abramowicz, *"Inverse non-linear problem of the long wave run-up on coast"*, `arXiv:2309.14553v2` (November 2024; compiled source `final.tex`). Each item is paired with a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2309_14553/ErrataCounterexamples.lean) and the corrected formal statement in the corresponding module.

### 1. Frequency Exponent in the Fourier Cosine Transform (`Section 4`, Eqs. (4.6)–(4.8) and (4.11))

- **Source location**: `final.tex`, lines 253–254 (Eq. `(4.6)`), Eqs. `(4.7)`–`(4.8)`, and lines 285–291 (Eq. `(4.11)`).
- **Printed statement**: The preprint sets $g(k) = k^{1 + \frac{1}{2m}} [\widehat{\mathcal{H}}_{1/m} \widehat{\psi}_0(\lambda)](2k)$ and writes the direct transform relation in Eqs. `(4.8)` and `(4.11)` with weight $k^{1 + \frac{1}{2m}}$.
- **Note**: In Eq. `(4.6)` (`final.tex`, lines 253–254), the integrand carries the factor $k^{1 + \frac{2}{m}}$, which is also required when applying the inverse Hankel transform in Eq. `(4.11)` (`final.tex`, lines 285–291) so that $k^{1 + \frac{2}{m}} \cdot k^{-\frac{1}{m}} = k^{1 + \frac{1}{m}}$ matches the Hankel inversion weight. For every $m > 0$ and every $k > 0$ with $k \neq 1$, $k^{1 + 1/(2m)} \neq k^{1 + 2/m}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2309_14553.erratum_cosine_exponent_mismatch` and `Papers.arxiv_2309_14553.erratum_cosine_exponent_mismatch_concrete` (`m = 1`, `k = 2`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2309_14553/ErrataCounterexamples.lean).
  - Amended statement: `Papers.arxiv_2309_14553.shorelineEnergyLimit_eq_fourierCosine_modifiedHankel` in [`ShorelineEquation.lean`](Papers/arxiv_2309_14553/ShorelineEquation.lean).

### 2. Left-Hand Side Argument Scaling in the Shoreline Equation (`Section 4`, Eqs. (4.15), (4.17), (4.20)–(4.21))

- **Source location**: `final.tex`, Section 4, Eqs. `(4.15)`, `(4.17)`, `(4.20)`–`(4.21)`, and Section 5, Eq. `(5.1)` (line 366).
- **Printed statement**: After substituting $\lambda = \sigma^2$ into $\widehat{\psi}_0(\lambda)$, Eq. `(4.17)` is printed as
  $$\psi_0(\sigma^2) = \frac{2\Gamma\!\left(\frac{m+1}{m}\right)}{\Gamma\!\left(\frac{1}{m} + \frac{1}{2}\right)\sqrt{\pi}} \sigma^{-\frac{4}{m}} \left[\mathcal{A}_{1/2 - 1/m} \psi\!\left(\frac{qr}{\pi}, 0\right)\right](\sigma^2).$$
- **Note**: Eq. `(4.3)` defines $\widehat{\psi}_0(\lambda) = \psi_0(\lambda^2)$. Evaluating at $\lambda = \sigma^2$ therefore produces $\widehat{\psi}_0(\sigma^2) = \psi_0((\sigma^2)^2) = \psi_0(\sigma^4)$ on the left-hand side alongside $[\mathcal{A}_{1/2 - 1/m} \dots](\sigma^2)$ on the right-hand side. For $m = 2$ ($q = \pi\sqrt{6}$), shoreline energy $\psi(\tau, 0) = \tau^2$, and initial profile $\psi_0(s) = 2s$, the corrected identity $\psi_0(\sigma^4) = \sigma^{-2} \int_0^{\sigma^2} (\sqrt{6} r)^2\,\mathrm{d}r = 2\sigma^4$ holds for all $\sigma > 0$, whereas $\psi_0(\sigma^2)$ at $\sigma = 2$ gives $8 \neq 32$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2309_14553.erratum_shoreline_scaling_mismatch` in [`ErrataCounterexamples.lean`](Papers/arxiv_2309_14553/ErrataCounterexamples.lean).
  - Amended statements: `Papers.arxiv_2309_14553.the_shoreline_equation` (`ψ₀(σ^4)`), `Papers.arxiv_2309_14553.the_shoreline_equation_sq` (`ψ₀(s^2)`), `Papers.arxiv_2309_14553.shoreline_equation_plane_beach`, and `Papers.arxiv_2309_14553.shoreline_equation_parabolic_bay` in [`InverseShoreline.lean`](Papers/arxiv_2309_14553/InverseShoreline.lean) and [`ShorelineEquation.lean`](Papers/arxiv_2309_14553/ShorelineEquation.lean).

### 3. Kernel Exponents and Weight Factor in the Inverted Abel Integral (`Section 4`, Eq. (4.19); `Section 5`, Eq. (5.3))

- **Source location**: `final.tex`, line 348 (Section 4, Eq. `(4.19)`) and line 380 (Section 5, Eq. `(5.3)`).
- **Printed statement**: Eq. `(4.19)` writes $[\mathcal{A}_{\frac{m+2}{2m}} s^{\frac{2}{m}} \psi_0(s)](r)$ without the factor $s$ inside the argument, and expanding it for $m > 2$ in Eq. `(5.3)` yields
  $$\psi\!\left(\frac{qr}{\pi}, 0\right) = C(m)\frac{\mathrm{d}}{\mathrm{d}r}\left(\int_0^r \left(\psi_0(s) s^{\frac{2}{m}} (r + s)^{\frac{2+m}{2m}}\right)(r - s)^{\frac{2+m}{2m}}\,\mathrm{d}s\right).$$
- **Note**: By the definition of the Abel-type operator $[\mathcal{A}_\alpha f](r) = \int_0^r \frac{f(s)\,\mathrm{d}s}{(r^2 - s^2)^\alpha}$ in Eq. `(4.16)` (`final.tex`, line 326) with $\alpha = \frac{m+2}{2m}$, and with $s^{\frac{2}{m}}\psi_0(s)$ from Eq. `(4.19)` (`final.tex`, line 348), the integrand carries a factor of $s$ and negative exponents $-\frac{2+m}{2m}$ on both $(r + s)$ and $(r - s)$, namely $s \cdot s^{\frac{2}{m}} (r + s)^{-\frac{2+m}{2m}} (r - s)^{-\frac{2+m}{2m}}$. At $m = 4$, $r = 1$, and $\psi_0(s) = 1$, the true and printed integrands differ at $s = 1/2$, and their integrals over $(0, 1)$ satisfy $\int_0^1 \text{printed} \le \frac{19}{42} < \frac{17}{30} \le \int_0^1 \text{true}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2309_14553.erratum_convolution_kernel_sign_mismatch` in [`ErrataCounterexamples.lean`](Papers/arxiv_2309_14553/ErrataCounterexamples.lean).
  - Amended statements: `Papers.arxiv_2309_14553.shoreline_eq_inverse_abel_of_two_lt` in [`ShorelineEquation.lean`](Papers/arxiv_2309_14553/ShorelineEquation.lean) and `Papers.arxiv_2309_14553.abelOperator_eq_half_posConvolution`, `Papers.arxiv_2309_14553.posSupportInf_le_of_two_lt`, and `Papers.arxiv_2309_14553.posSupportInf_eq_of_two_lt` in [`SupportRecovery.lean`](Papers/arxiv_2309_14553/SupportRecovery.lean).

## Source & Attribution

- **Title**: *Inverse non-linear problem of the long wave run-up on coast*
- **Author(s)**: Alexei Rybkin, Efim Pelinovsky, Oleksandr Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz
- **Copyright**: Copyright © 2023 Alexei Rybkin, Efim Pelinovsky, Oleksandr Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14553 (`arXiv:2309.14553v2`); arXiv physics.flu-dyn (submitted September 2023, revised November 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All analytical definitions, PDE reductions, integral transform identities, direct and inverse shoreline equations, plane-beach (`m = ∞`) and parabolic-bay (`m = 2`) specializations, and support-infimum recovery results from Sections 2–5 of `final.tex` are formalized. Section 6 (*Numerical Computations*, Figures 2–8) consists of numerical simulation plots and lies outside the scope of deductive proof. Three algebraic and typographical discrepancies in the preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source section(s) | Main declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2309_14553/ShallowWater.lean`](Papers/arxiv_2309_14553/ShallowWater.lean) | Sections 2–4 (`Eqs. (2.1)–(2.4)`, `(3.1)–(3.4)`, `(4.10)`) | `bayCoeff`, `IsPowerBaySWESolution`, `IsPlaneBeachSWESolution`, `IsDimensionalPowerBaySWESolution`, `isDimensionalPowerBaySWESolution_of_isPowerBaySWESolution`, `IsShorelineCurve`, `shoreline_velocity_eq_deriv`, `cgSigma`, `cgPsi`, `cgTau`, `hodographX`, `hodographT`, `nonBreakingJacobian`, `cg_linearizes_swe`, `cg_second_order_pde`, `cg_initial_condition`, `cg_shoreline_energy`, `cg_shoreline_energy_of_swe` |
| [`Papers/arxiv_2309_14553/IntegralOperators.lean`](Papers/arxiv_2309_14553/IntegralOperators.lean) | Section 4 (`Eqs. (4.4)–(4.5)`, `(4.7)`, `(4.16)`, `(4.18)`) | `modifiedHankelTransform`, `abs_modifiedHankelTransform_le`, `modifiedHankelTransform_involutive_of_neg_half_le`, `fourierCosineTransform`, `fourierCosineTransform_involutive`, `abelOperator`, `abelOperator_const`, `inverseAbelOperator`, `inverseAbelOperator_abelOperator` |
| [`Papers/arxiv_2309_14553/ShorelineEquation.lean`](Papers/arxiv_2309_14553/ShorelineEquation.lean) | Section 4 (`Eqs. (4.1)–(4.3)`, `(4.6)–(4.8)`, `(4.11)`, `(4.19)–(4.21)`) | `bayFreqScale`, `hodographHankelSol`, `hodographHankelSol_solves_pde`, `shorelineEnergyLimit`, `tendsto_hodographHankelSol_zero`, `shorelineEnergyLimit_eq_fourierCosine_modifiedHankel`, `shoreline_eq_inverse_abel_of_two_lt`, `shorelinePrefactor`, `tendsto_shorelinePrefactor_atTop`, `shoreline_equation_plane_beach`, `shoreline_equation_parabolic_bay` |
| [`Papers/arxiv_2309_14553/InverseShoreline.lean`](Papers/arxiv_2309_14553/InverseShoreline.lean) | Sections 4–5 (`Eqs. (4.13)–(4.15)`, `(4.17)`, `(5.1)–(5.3)`) | `inverse_hankel_from_shoreline`, `the_shoreline_equation`, `the_shoreline_equation_sq`, `posSupportInf_comp_sq`, `posSupportInf_eq_sq_posSupportInf_comp_sq`, `end_to_end_support_recovery_of_two_lt`, `end_to_end_support_recovery_of_m_eq_two` |
| [`Papers/arxiv_2309_14553/SupportRecovery.lean`](Papers/arxiv_2309_14553/SupportRecovery.lean) | Section 5 (`Eqs. (5.1)–(5.3)`) | `posSupport`, `posSupportInf`, `posSupportInf_eq_initialZeroLen_of_continuousOn`, `posSupportInf_eq_of_m_eq_two`, `abelOperator_eq_half_posConvolution`, `initialZeroLen_rpow_neg_eq_zero`, `eqOn_zero_Ioo_of_abelOperator_eqOn_zero`, `posSupportInf_le_of_two_lt`, `le_posSupportInf_of_two_lt`, `posSupportInf_eq_of_two_lt`, `posSupportInf_eta0_eq_posSupportInf_psi0` |
| [`Papers/arxiv_2309_14553/ErrataCounterexamples.lean`](Papers/arxiv_2309_14553/ErrataCounterexamples.lean) | Sections 4–5 (`Eqs. (4.6)–(4.8)`, `(4.11)`, `(4.15)`, `(4.17)`, `(4.19)`, `(5.3)`) | `erratum_cosine_exponent_mismatch`, `erratum_cosine_exponent_mismatch_concrete`, `erratum_shoreline_scaling_mismatch`, `erratum_convolution_kernel_sign_mismatch` |
| [`Papers/arxiv_2309_14553.lean`](Papers/arxiv_2309_14553/) | Top-level export | Re-exports all modules above in `Papers.arxiv_2309_14553` |
