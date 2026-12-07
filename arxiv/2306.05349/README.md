# Relativistic BGK Model for Gas Mixtures (`arXiv:2306.05349`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Byung-Hoon Hwang, Myeong-Su Lee, and Seok-Bae Yun, *"Relativistic BGK model for gas mixtures"*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

The items below record four mathematical discrepancies observed in the compiled TeX source `main.tex` (`arXiv:2306.05349`, dated 2023-06-08) of Byung-Hoon Hwang, Myeong-Su Lee, and Seok-Bae Yun, *"Relativistic BGK model for gas mixtures"*. Each entry includes a compiling Lean counterexample satisfying all standing assumptions of the paper together with its repaired counterpart proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2306_05349/Errata.lean) (and [`Preliminaries.lean`](Papers/arxiv_2306_05349/Preliminaries.lean)).

### 1. Lorentz Rest-Frame Boost Matrix (Equation (4.7)) (`main.tex` lines 362–370, 377)

- **Source statement**: In the proof of Proposition 4.1 (2), the matrix $\Lambda$ in Equation (4.7) is written with spatial-time column entries $-\widetilde{U}^j$ (missing a factor of $c^{-1}$) and spatial-spatial entries $\delta_{jk} + (\widetilde{U}^0 - 1)\widetilde{U}^j \widetilde{U}^k / \lvert\widetilde{U}\rvert^2$ (missing $c^{-1}$ on $\widetilde{U}^0$ in $(\widetilde{U}^0/c - 1) = (\widetilde{U}^0 - c)/c$), and line 377 states that $\Lambda$ preserves the Minkowski inner product.
- **Note**: Whenever $c \neq 1$ and $\widetilde{U} \neq 0$, this matrix fails to preserve the Minkowski pairing (and additionally divides by $\lvert\widetilde{U}\rvert^2$ at $\widetilde{U} = 0$). Replacing $\widetilde{U}^0 - 1$ by $(\widetilde{U}^0 - c)/c$ (equivalently $\frac{\widetilde{U}^0/c - 1}{\lvert\widetilde{U}\rvert^2} = \frac{1}{c(\widetilde{U}^0 + c)}$ via $(\widetilde{U}^0)^2 - c^2 = \lvert\widetilde{U}\rvert^2$) and restoring $c^{-1}$ in the first column yields a globally smooth Lorentz boost mapping $\widetilde{U}$ to $(c, 0)$.
- **Formalization**:
  - Counterexample: `erratum_lorentzTransform_not_invariant` (`Errata.lean`) with $c = 2$, $U = (\sqrt{13}, 3 e_0)$, $m_0 = 1$, $p = (2, 0)$ (showing `paperLorentzTransform c U` changes the Minkowski square of $(1,0)$ from $1$ to $-23/4$ and of $p$ from $4$ to $-23$).
  - Amended formulation: `restBoost`, `restBoost_self`, `minkowskiInner_restBoost`, and `boostMomFDeriv_det` (`Preliminaries.lean`).

### 2. Kronecker Factor `(2 - \delta_{ij})` in Unrestricted Double Sums (`main.tex` lines 469–470, 798)

- **Source statement**: Line 469 (and similarly line 798) rewrites the squared norm $\left(\sum_{i=1}^N \frac{m_i}{\tau_i} n_i U_i^\mu\right)\left(\sum_{j=1}^N \frac{m_j}{\tau_j} n_j U_{j\mu}\right)$ as $\sum_{i,j=1}^N (2 - \delta_{ij}) \frac{m_i m_j}{\tau_i \tau_j} n_i n_j U_i^\mu U_{j\mu}$, and line 470 similarly applies $(2 - \delta_{ij})$ to $\sum_{i,j=1}^N (2 - \delta_{ij}) \frac{m_i m_j}{\tau_i \tau_j} n_i n_j$ before equating its square root to $\sum_{i=1}^N \frac{m_i}{\tau_i} n_i$.
- **Note**: In an unrestricted double sum over all ordered pairs $(i, j) \in \{1, \dots, N\}^2$, each unordered pair $\{i, j\}$ with $i \neq j$ already appears twice ($(i, j)$ and $(j, i)$), so multiplying by $(2 - \delta_{ij})$ counts every off-diagonal term four times instead of twice whenever $N \ge 2$ and $n_i > 0$.
- **Formalization**:
  - Counterexample: `erratum_doubleSum_factor_ne` (`Errata.lean`) for a two-species Gaussian mixture ($N = 2$, $m = [1, 2]$, $\tau = [1, 3]$, $c = 2$), proving strict inequality in both expressions.
  - Amended formulation: `minkowskiInner_equilibriumMomentumSum_eq_doubleSum` (`Errata.lean`) with coefficient $1$ in the unrestricted sum over $(i, j)$.

### 3. Newtonian-Limit Jüttner Exponent Remainder Order (`main.tex` lines 990–992)

- **Source statement**: On line 985, multiplying $1 + \frac{\varepsilon^2}{2}\lvert v - U^{\mathrm{nr}}\rvert^2 + \mathcal{O}(\varepsilon^4)$ by $-m_i c^2 \widetilde{\beta}$ yields exponent remainder $\mathcal{O}(\varepsilon^2)$, whereas lines 990–991 write $\exp\left(-\varepsilon^2 m_i c^2 \widetilde{\beta} \frac{\lvert v - U^{\mathrm{nr}}\rvert^2}{2} + \mathcal{O}(\varepsilon^4)\right)$.
- **Note**: Since $\widetilde{\beta} = \Theta(\varepsilon^{-2})$ (`tendsto_scaled_dimlessBeta_inv`), multiplying an $\mathcal{O}(\varepsilon^4)$ expansion remainder by $m_i c^2 \widetilde{\beta}$ yields a leading remainder of exact order $\varepsilon^2$, not $\mathcal{O}(\varepsilon^4)$. Note that this $\mathcal{O}(\varepsilon^2)$ remainder still vanishes as $\varepsilon \to 0^+$, so the main pointwise convergence proposition (`tendsto_juttnerDimless_classicalMaxwellian`) remains valid.
- **Formalization**:
  - Counterexample: `erratum_exponent_remainder_not_O_eps_pow_four` (`Errata.lean`) for an isotropic single-species Gaussian ($c = 1, m = [1], \tau = [1], v_0 = e_0$), proving `juttnerExponentError ε / ε² → 1 / (8 T^{nr}) > 0` as $\varepsilon \to 0^+$ and giving a counterexample to $\mathcal{O}(\varepsilon^4)$.
  - Amended formulation: `juttnerExponentError_isBigO_eps_sq` (`Errata.lean`), establishing the $\mathcal{O}(\varepsilon^2)$ bound for arbitrary multi-species mixtures with finite third moments.

### 4. Spurious Mass Factor `m_i` in the Denominator of `T^{\mathrm{nr}}` (`main.tex` lines 1031, 1040)

- **Source statement**: When solving for $(\varepsilon^2 c^2 \widetilde{\beta})^{-1}$ from the asymptotic expansion of Proposition 4.1 (2), lines 1031 and 1040 write $\frac{3}{2} \sum_{i=1}^N \nu_i m_i \int_{\mathbb{R}^3} \overline{f}_i \, dv$ (and $\frac{3}{2} \sum_{i=1}^N \nu_i m_i n_i^{\mathrm{nr}}$) in the denominator before equating the expression to $T^{\mathrm{nr}} + \mathcal{O}(\varepsilon^2)$.
- **Note**: In Equation (6.3) (line 732), line 996, and line 1025 of `main.tex`, the denominator of $T^{\mathrm{nr}}$ is $\frac{3}{2} \sum_{i=1}^N \nu_i n_i^{\mathrm{nr}}$ without $m_i$. Whenever the species masses are not identically equal to $1$, inserting $m_i$ in the denominator produces a different limit that disagrees with $T^{\mathrm{nr}}$.
- **Formalization**:
  - Counterexample: `erratum_wrongEqTempNR_ne` (`Errata.lean`) for a single-species Gaussian with $m = [2]$, showing `paperWrongEqTempNR = (1 / 2) * classicalEqTempNR ≠ classicalEqTempNR` and proving that `(ε² c² dimlessBeta ε)⁻¹` does not converge to `paperWrongEqTempNR`.
  - Amended formulation: `tendsto_scaled_dimlessBeta_inv` (`NewtonianLimit.lean`), proving `(ε² c² dimlessBeta ε)⁻¹ → classicalEqTempNR ν m f̄`.

## Source & Attribution

- **Title**: *Relativistic BGK model for gas mixtures*
- **Author(s)**: Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae Yun
- **Copyright**: Copyright © 2023 Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05349 (`arXiv:2306.05349v1`); arXiv math.AP (2023, dated 2023-06-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Notes

- **Formalized coverage**: Every formalizable mathematical definition, proposition, lemma, and theorem across Sections 2, 4, 5, and 6 of `main.tex` is formalized in `Papers/arxiv_2306_05349/` (`namespace Papers.arxiv_2306_05349`) under standard Lean axioms. Section 1 (Introduction) and Section 3 (review of known properties of the relativistic Boltzmann collision operator $Q_i$) contain no new proofs.
- **Canonical shared carriers**: Momentum space uses `EuclideanSpace ℝ (Fin 3)` (`Mom`) and 4-vectors use `ℝ × EuclideanSpace ℝ (Fin 3)` (`Vec4`), bridged to `TauCeti.lorentzForm`, `TauCeti.minkowskiNormSq`, and `TauCeti.futureCone` (`TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent`). Modified Bessel functions of the second kind `Real.besselK` and their recurrence, Turán/log-derivative inequalities, and large-argument two-term asymptotics are imported directly from `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.*`.
- **Analytic regularity hypotheses**:
  - Following Proposition 4.1 (`main.tex` line 325), momentum distributions $f_i : \mathbb{R}^3 \to \mathbb{R}$ are assumed Lebesgue-integrable, almost-everywhere nonnegative, and not almost-everywhere zero.
  - Spacetime PDE conservation laws (`spacetimeDiv_particleFourFlow_eq_zero`, `spacetimeDiv_totalEnergyMomentumRow_eq_zero`) and the spacetime H-theorem (`spacetimeDiv_entropyFourFlow_nonneg`) are formulated pointwise at `(t₀, x₀)` with explicit energy/entropy integrability and locally dominated time/spatial derivative bounds justifying differentiation under the momentum integral (plus almost-everywhere positivity and integrability of $\widetilde{Q}_i \ln f_i$ for the H-theorem).
  - The Newtonian limit (Section 6) assumes integrable second moments `‖v‖² f̄_i` (as used in the classical kinetic temperature $T_i^{\text{nr}}$ and Taylor remainders); the repaired $\mathcal{O}(\varepsilon^2)$ Jüttner exponent bound (`juttnerExponentError_isBigO_eps_sq` in `Errata.lean`) additionally assumes finite third moments `‖v‖³ f̄_i`.
- **Minor typographical adjustments & compiled-source notes**: Routine typographical slips in `main.tex` (such as writing $Q_i$ instead of $\widetilde{Q}_i$ on line 531, or $g_{si}$ vs. $g_{s_i}$) are aligned silently with the paper's definitions. Four substantive mathematical discrepancies in compiled formulas or proof steps are recorded in `## Formalization Notes` and proved with concrete counterexamples and amended theorems in `Errata.lean` (and `restBoost` in `Preliminaries.lean`).
- **Joint non-vacuity**: Concrete two-species Gaussian mixture witnesses (`gaussianMixture_witness`, `properties_gaussian_witness`, `properties_equilibrium_pde_witness`, `newtonianLimit_gaussian_witness`) verify that all standing hypotheses and main-theorem hypotheses are jointly consistent on non-degenerate multi-species distributions.

## Section-to-Module Mapping

| Source section / result | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 2 (Minkowski pairing, mass shell, $N_i^\mu$, $T^{\mu\nu}$, Eckart frame, $S^\mu$, timelike Cauchy–Schwarz, Lorentz boost) | `Preliminaries.lean` | `minkowskiInner`, `minkowskiInner_eq_neg_lorentzForm`, `energy`, `fourMomentum`, `minkowskiInner_fourMomentum_ge`, `minkowskiInner_fourMomentum_gt_iff`, `particleFourFlow`, `energyMomentumTensor`, `eckartDensity`, `eckartFourVelocity`, `entropyFourFlow`, `restBoost`, `minkowskiInner_restBoost`, `boostMomFDeriv_det`, `integral_inv_energy_smul_comp_boostMomentum`, `integral_juttner_smul_fourMomentum` |
| Section 4, Proposition 4.1 (1)–(3) | `JuttnerWellDefined.lean` | `juttnerAttractor`, `juttnerCanonical`, `marleRelaxationOp`, `ConservationConstraints`, `prop_JF_head`, `prop_JF_beta_eq`, `prop_JF_U` |
| Section 4, Proposition 4.2 | `JuttnerWellDefined.lean` | `juttnerM`, `juttnerMtilde`, `juttnerRatio`, `juttnerRatio_eq_besselK`, `strictAntiOn_juttnerRatio`, `existsUnique_equilibriumBeta`, `prop_JF2`, `equilibriumBeta` |
| Section 4, Theorem 4.1, Equation (4.15), and multi-species quotient | `JuttnerWellDefined.lean` | `equilibriumU`, `equilibriumMu`, `equilibriumJuttner`, `conservationConstraints_equilibriumJuttner`, `juttnerAttractor_eq_equilibriumJuttner`, `existsUnique_juttner_equilibrium`, `singleSpeciesJuttner_eq_besselK`, `multiSpeciesJuttner_eq_quotient` |
| Section 5 Theorem (1): Conservation laws | `Properties.lean` | `spacetimeDiv`, `energyMomentumRow`, `totalEnergyMomentumRow`, `relaxationOp_integral_eq_zero`, `sum_fourMomentum_relaxationOp_integral_eq_zero`, `spacetimeDiv_particleFourFlow_eq_zero`, `spacetimeDiv_totalEnergyMomentumRow_eq_zero` |
| Section 5 Theorem (2): Equilibria | `Properties.lean` | `eq_equilibriumJuttner_of_marleRelaxationOp_ae_zero`, `eckart_eq_of_equilibria`, `inv_eckartDensity_mul_integral_of_equilibria`, `speciesBeta`, `speciesBeta_eq_equilibriumBeta_of_equilibria`, `species_temperature_eq_of_equilibria`, `equilibria_of_marleRelaxationOp_ae_zero` |
| Section 5 Theorem (3): H-theorem | `Properties.lean` | `sum_integral_marleRelaxationOp_mul_log_juttner_eq_zero`, `sum_integral_marleRelaxationOp_mul_log_nonpos`, `sum_integral_marleRelaxationOp_mul_log_div_nonpos`, `spacetimeDiv_entropyFourFlow_nonneg` |
| Section 5 Theorem (4): Indifferentiability principle | `Properties.lean` | `totalDist`, `totalParticleFourFlow_eq_single`, `equilibriumU_eq_eckartFourVelocity_totalDist`, `equilibriumU_eq_single`, `equilibriumBeta_eq_single`, `sum_equilibriumJuttner_eq_single`, `sum_marleRelaxationOp_eq_single`, `totalDist_solves_single_marle` |
| Section 6, Lemma 6.1 & rescaled PDE | `NewtonianLimit.lean` | `dimlessGamma`, `rescaledDist`, `dimlessMomentumSum`, `dimlessU`, `dimlessBeta`, `juttnerDimless`, `lemma_dimensionless_J_U`, `lemma_dimensionless_J`, `marle_pde_rescaled_iff` |
| Section 6, Lemma 6.2 | `NewtonianLimit.lean` | `exists_besselK_two_div_one_sub_two_term_le`, `tendsto_dimlessBeta_atTop`, `exists_dimlessBeta_inv_le_const_mul_sq` |
| Section 6, Proposition 6.1 (Newtonian limit $\overline{\mathcal{J}}_i \to \mathcal{M}_i$) | `NewtonianLimit.lean` | `classicalDensityNR`, `classicalBulkVelNR`, `classicalTempNR`, `classicalEqVelNR`, `classicalEqTempNR`, `classicalMaxwellian`, `tendsto_scaled_dimlessBeta_inv`, `tendsto_juttnerDimless_classicalMaxwellian`, `tendsto_dimless_marle_rhs` |
| Compiled-source discrepancies & amended statements | `Errata.lean` | `erratum_lorentzTransform_not_invariant`, `erratum_doubleSum_factor_ne`, `minkowskiInner_equilibriumMomentumSum_eq_doubleSum`, `erratum_exponent_remainder_not_O_eps_pow_four`, `juttnerExponentError_isBigO_eps_sq`, `erratum_wrongEqTempNR_ne` |
