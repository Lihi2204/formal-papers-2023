# Rényi Entropy of Zeta-Urns (`arXiv:2307.14472v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Rényi Entropy of Zeta-Urns*
- **Author(s)**: Piotr Bialas, Zdzislaw Burda, Desmond A. Johnston
- **Copyright**: Copyright © 2023 Piotr Bialas, Zdzislaw Burda, Desmond A. Johnston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.14472 (`arXiv:2307.14472v3`); DOI: https://doi.org/10.1103/PhysRevE.108.064108; arXiv cond-mat.stat-mech (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all sound definitions, finite-volume identities, thermodynamic limits, critical-point expansions, Rényi entropy/divergence singularity classifications, and diversity-maximization results of `arXiv:2307.14472v3` **under standard Lean axioms**, with local repairs for minor discrepancies and explicit standard-Lean-axioms refutations for two asymptotic claims in the source preprint that do not hold under its standing hypotheses (whose strictly dependent statements are omitted). All standing finite-volume and fluid-phase hypotheses are jointly inhabited on concrete parameters by `Papers.arxiv_2307_14472.standing_hypotheses_nonvacuity`.

## Refuted Source Claims

Two asymptotic claims in `arXiv:2307.14472v3` do not hold under the paper's standing hypotheses and are formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) rather than assumed or conditionally patched (see the Formalization Notes section below for derivations and true asymptotics):

- `Eq. (428)` / `Eq. (logs)` (`main.tex:428, 437, 671-678`, `arXiv:2307.14472v3`): claimed logarithmic divergence of $\partial_r^2 \phi(3, r)$ as $r \to r_{\mathrm{c}}(3)^+$, formally refuted by `Papers.arxiv_2307_14472.not_tendsto_deriv_two_thermoPotential_three_atTop`, `Papers.arxiv_2307_14472.not_tendsto_deriv_two_thermoPotential_three_atBot`, and `Papers.arxiv_2307_14472.eq_428_eq_logs_paper_disproof`. True leading behavior is proved in `Papers.arxiv_2307_14472.tendsto_deriv_two_thermoPotential_r_three_mul_neg_log` ($\partial_r^2 \phi(3, r) \to 0$, `tendsto_deriv_two_thermoPotential_r_three_zero`) and `Papers.arxiv_2307_14472.tendsto_deriv_three_thermoPotential_r_three_atBot` ($\partial_r^3 \phi(3, r) \to -\infty$). Downstream results not formalized (depend on refuted `Eq. (428)` / `Eq. (logs)`): the claimed logarithmic divergence of $\partial_r^2 \phi(3, r)$ (`main.tex:428, 437, 675-678`) and the inherited logarithmic divergence of $\partial_r^2 h_\lambda(\beta, r)$ at $\beta = 3$ or $\lambda \beta = 3$ (`main.tex:456-458`).

- `Eq. (470)` (`main.tex:469-473`, `arXiv:2307.14472v3`): claimed $(r - r_{\mathrm{c}})^x \log(r - r_{\mathrm{c}})$ dominant scaling of $\partial_r^2 h_1(\beta, r)$ for $\beta \in (2, 3)$, formally refuted by `Papers.arxiv_2307_14472.eq_470_paper_disproof` (disproving ratio convergence to any `c : ℝ`, including `c = 0`, as well as `=O` dominance). True dominant scaling is proved in `Papers.arxiv_2307_14472.tendsto_deriv_two_renyiDensity_one_div_two_three` ($\partial_r^2 h_1(\beta, r) \sim -\beta E x r_{\mathrm{c}}'(\beta) (r - r_{\mathrm{c}})^{x - 1}$), giving a finite jump at $\beta = 5/2$ (`Papers.arxiv_2307_14472.tendsto_deriv_two_renyiDensity_one_five_halves`) and $-\infty$ divergence for $\beta \in (5/2, 3)$ (`Papers.arxiv_2307_14472.tendsto_deriv_two_renyiDensity_one_atBot`). Downstream results not formalized (depend on refuted `Eq. (470)`): the claimed $(r - r_{\mathrm{c}})^x \log(r - r_{\mathrm{c}})$ leading scaling of $\partial_r^2 h_1(\beta, r)$ (`main.tex:469-473`) and any boundedness inference at $r_{\mathrm{c}}(\beta)^+$ for $\beta \in [5/2, 3)$.

## Formalization Notes

### 1. Asymptotic Refutation: $\partial_r^2 \phi(3, r)$ at $r_{\mathrm{c}}(3)^+$ (`Eq. (428)` / `Eq. (logs)`, `main.tex:428, 437, 671-678`, `arXiv:2307.14472v3`)

* **Source claim**: `main.tex:428`, `main.tex:437`, and `Eq. (logs)` (`main.tex:671-678`) assert that for $\beta = 3$ as $r \to r_{\mathrm{c}}(3)^+$,
  $$\partial_r^2 \phi(3, r) = -d_1 + D + D \log(r - r_{\mathrm{c}}) + o(\log(r - r_{\mathrm{c}})) \qquad (+c_2 \log(r - r_{\mathrm{c}})),$$
  diverging logarithmically at the critical point.
* **Actual asymptotics**: From $\mathrm{Li}_1(e^{-\alpha}) = -\log(1 - e^{-\alpha}) \sim -\log \alpha$ and the saddle-point relation $\partial_r^2 \phi(3, r) = -(r \, \partial_\alpha r(\alpha))^{-1}$ (`Papers.arxiv_2307_14472.hasDerivAt_deriv_thermoPotential_r_fluid`), the factor $\log \alpha$ enters the *denominator* of $\partial_r \alpha / \partial r$:
  - `Papers.arxiv_2307_14472.tendsto_deriv_two_thermoPotential_r_three_mul_neg_log`: `(-Real.log (r - critR 3)) * deriv (deriv (thermoPotential 3)) r → -((riemannZeta 2).re) ^ 3 / ((riemannZeta 3).re) ^ 2` as `r → critR 3⁺`.
  - `Papers.arxiv_2307_14472.tendsto_deriv_two_thermoPotential_r_three_zero`: `deriv (deriv (thermoPotential 3)) r → 0` as `r → critR 3⁺` (so $\partial_r^2 \phi(3, r)$ is continuous at $r_{\mathrm{c}}(3)$).
  - `Papers.arxiv_2307_14472.tendsto_deriv_three_thermoPotential_r_three_mul` and `tendsto_deriv_three_thermoPotential_r_three_atBot`: the third derivative diverges as `((r - critR 3) * (-Real.log (r - critR 3)) ^ 2) * deriv^[3] (thermoPotential 3) r → -ζ(2)^3 / ζ(3)^2` (`atBot`).
* **Formal refutations (standard Lean axioms)**:
  `Papers.arxiv_2307_14472.not_tendsto_deriv_two_thermoPotential_three_atTop`, `Papers.arxiv_2307_14472.not_tendsto_deriv_two_thermoPotential_three_atBot`, and `Papers.arxiv_2307_14472.eq_428_eq_logs_paper_disproof` (for all `d₁, D : ℝ` with `D ≠ 0`).

### 2. Asymptotic Refutation: $\partial_r^2 h_1(\beta, r)$ for $\beta \in (2, 3)$ (`Eq. (470)`, `main.tex:469-473`, `arXiv:2307.14472v3`)

* **Source claim**: `Eq. (470)` (`main.tex:469-473`) states that for the Shannon entropy density $h_1(\beta, r)$ with $\beta \in (2, 3)$ and $x = (3 - \beta)/(\beta - 2) > 0$,
  $$\partial_r^2 h_1(\beta, r) \sim (r - r_{\mathrm{c}})^x \log(r - r_{\mathrm{c}}) \qquad (r \to r_{\mathrm{c}}(\beta)^+).$$
* **Actual asymptotics**: Because $r_{\mathrm{c}}(\beta) = \zeta(\beta)/\zeta(\beta - 1)$ depends strictly on $\beta$ (`deriv critR β > 0`), differentiating $\partial_r^2 \phi(\beta, r) \sim -E(\beta)(r - r_{\mathrm{c}}(\beta))^{x(\beta)}$ with respect to $\beta$ yields a dominant $(r - r_{\mathrm{c}}(\beta))^{x - 1}$ contribution from differentiating $r_{\mathrm{c}}(\beta)$:
  - `Papers.arxiv_2307_14472.tendsto_deriv_two_renyiDensity_one_div_two_three`: `deriv (deriv (renyiDensity 1 β)) r / (r - critR β) ^ (critExponent β - 1) → -β * critE β * critExponent β * deriv critR β < 0` as `r → critR β⁺` for every `β ∈ (2, 3)`.
  - At $\beta = 5/2$ ($x = 1$), $\partial_r^2 h_1(5/2, r)$ has a finite negative jump (`Papers.arxiv_2307_14472.tendsto_deriv_two_renyiDensity_one_five_halves`), and for $\beta \in (5/2, 3)$ ($x < 1$), $\partial_r^2 h_1(\beta, r) \to -\infty$ (`Papers.arxiv_2307_14472.tendsto_deriv_two_renyiDensity_one_atBot`), whereas $(r - r_{\mathrm{c}})^x \log(r - r_{\mathrm{c}}) \to 0$.
* **Formal refutation (standard Lean axioms)**:
  `Papers.arxiv_2307_14472.eq_470_paper_disproof` (disproves ratio convergence to any `c : ℝ` and `=O` dominance against `(r - critR β) ^ critExponent β * Real.log (r - critR β)` for all `β ∈ (2, 3)`).

### 3. Formula Correction: Missing factor $\beta$ in Shannon entropy density and stationarity (`Eq. (h1)`, `main.tex:252`, and `Eq. (hphi11)`, `main.tex:549`, `arXiv:2307.14472v3`)

* **Discrepancy**: `Eq. (h1)` (`main.tex:252`) writes $h_1(\beta, r) = \phi(\beta, r) - \partial_\beta \phi(\beta, r)$ and `Eq. (hphi11)` (`main.tex:549`) writes $\partial_r h_1(\beta, r) = \partial_r \phi(\beta, r) - \partial_{\beta r}^2 \phi(\beta, r) = 0$. Differentiating $(\phi(\lambda \beta, r) - \lambda \phi(\beta, r))/(1 - \lambda)$ at $\lambda = 1$ yields a factor of $\beta$ from the chain rule on $\phi(\lambda \beta, r)$.
* **Counterexamples**: `Papers.arxiv_2307_14472.eq_h1_paper_counterexample` and `Papers.arxiv_2307_14472.eq_hphi11_paper_counterexample` (at `β = 2`, `r = 1/2`).
* **Repaired statements**: `renyiDensity_one`, `tendsto_renyiDensity_nhdsNE_one`, `tendsto_zetaUrnRenyi_one_div`, `hasDerivAt_renyiDensity_one_r`, and `eq_hphi11_of_isMaxOn` incorporate the exact `β * ∂_β φ(β, r)` and `β * ∂_r ∂_β φ(β, r)` terms.

### 4. Formula Correction: Inverted factor $(\beta - 2)$ in second-derivative prefactor (`main.tex:622`, `arXiv:2307.14472v3`)

* **Discrepancy**: In the Appendix (`main.tex:619-622`), differentiating $\partial_r \phi(\beta, r) = \mu_{\mathrm{c}} - D (r - r_{\mathrm{c}})^{1/(\beta - 2)} + \cdots$ gives $\partial_r^2 \phi(\beta, r) = -E (r - r_{\mathrm{c}})^{(3-\beta)/(\beta-2)} + \cdots$, where `main.tex:622` writes $E = (\beta - 2) D$ instead of $E = D / (\beta - 2)$.
* **Counterexample**: `Papers.arxiv_2307_14472.eq_622_paper_counterexample` (at `β = 5/2`).
* **Repaired statement**: `critE β = critD β / (β - 2)`, verified in `tendsto_deriv_two_thermoPotential_r_div_two_three` and `tendsto_deriv_three_thermoPotential_r_five_halves`.

### 5. Inverse-temperature parameter scope (`β ≥ 0` vs. `β < 0`)

* In physical applications ($\beta = 1/T \ge 0$), `h_∞(β, r) = φ(β, r)` (`Papers.arxiv_2307_14472.renyiDensity_top_of_nonneg`) and `max_r h_λ(β, r)` decreases with `β ≥ 0` (`Papers.arxiv_2307_14472.maxRenyiDensity_antitoneOn_beta`). For negative inverse temperatures `β < 0`, the min-entropy density includes the maximal-energy term `β * maxEnergyDensity r` (`Papers.arxiv_2307_14472.renyiDensity_top_of_neg`, `Papers.arxiv_2307_14472.tendsto_zetaUrnRenyi_top_div_of_neg`), `β = 0` uniquely maximizes `h_λ` (`Papers.arxiv_2307_14472.not_antitone_maxRenyiDensity_beta`), and `h_∞(-1, 1/2) < h_∞(-1, 3/5)` (`Papers.arxiv_2307_14472.renyiDensity_top_neg_one_half_lt_three_fifths`), ruling out `r = 1/2` as a maximizer.
* At `r = critR β`, `h_1(β, ·)` is `C^1` for `β ≤ 3` (`Papers.arxiv_2307_14472.hasDerivAt_renyiDensity_one_r`, as in Fig. 1 for `β = 5/2`) and fails differentiability for `β > 3` (`Papers.arxiv_2307_14472.not_differentiableAt_renyiDensity_one_critR_of_gt_three`).

## Module Architecture

### Reusable Library Addition (`PaperLib`)

* `PaperLib.Analysis.SpecialFunctions.PolylogIntegerSingularity`: integer-weight DLMF 25.12.12 singular expansion `Complex.polylog_exp_eq_harmonic_add_tsum_of_re_neg`, `Real.polylog_exp_neg_sub_partial_isBigO`, and explicit $n = 2, 3, 4+$ asymptotics built over `Complex.zetaSeriesWithoutPole` and `PaperLib.Analysis.SpecialFunctions.PolylogSingularity`.

### Paper Formalization (`Papers.arxiv_2307_14472`)

* `Papers.arxiv_2307_14472.Model`: micro-states `ZetaUrnState S N` (`Composition S` of length `N`), cardinality `(S - 1).choose (N - 1)`, energy `zetaUrnEnergy`, weights `powerLawWeight`, partition function `zetaUrnZ` bridged to `MeasureTheory.gibbsPartition`, convexity of `log Z`, Gibbs PMF `zetaUrnPMF` bridged to `MeasureTheory.gibbsMeasure`, and `zetaUrnFreeEnergy`.
* `Papers.arxiv_2307_14472.FiniteEntropy`: finite-volume Rényi entropy `zetaUrnRenyi` (bridged to `InformationTheory.pmfRenyiEntropyReal`), `Eqs. (HZ)` and `(HF)`, Hill numbers `zetaUrnHill`, Leinster--Cobbold `leinsterCobboldHill` (`Z = I`), `zetaUrnTsallis`, `zetaUrnGiniSimpson`, finite-volume monotonicity, and Rényi divergence `zetaUrnRenyiDiv` (`Eq. (delta)`, quadratic heat-capacity expansion).
* `Papers.arxiv_2307_14472.GeneratingFn`: `generatingFun` (`K_β(α)`), `critR` (`r_c(β)`), and `rMap` (`-1 / K_β'(α)`), monotonicity, derivatives, boundary limits, and exact image `(critR β, 1)`.
* `Papers.arxiv_2307_14472.SaddleAlpha`: joint `C^∞` smoothness on `ℝ × (0, ∞)` and implicit-function construction/regularity of `saddleAlpha β r`.
* `Papers.arxiv_2307_14472.ThermoPotential`: `thermoPotential` (`φ(β, r)`), closed form `φ(0, r) = Real.binEntropy r`, variational upper bound, `β`-convexity, `r`-concavity, global continuity of `critR`, and radial `C^1` / fluid `C^∞` regularity.
* `Papers.arxiv_2307_14472.BetaRegularity`: global `C^1` regularity of `β ↦ thermoPotential β r` across the phase boundary and strict negativity `∂_β φ(β, r) < 0`.
* `Papers.arxiv_2307_14472.RenyiDensity`: `maxEnergyDensity`, `β → ±∞` limits of `φ`, `renyiDensity` (`h_λ`), `renyiDivDensity` (`δ_λ`), order limits `λ → 0⁺, 1, ∞`, and `eq_h1_paper_counterexample`.
* `Papers.arxiv_2307_14472.ThermodynamicLimit`: rigorous `(1 / S) log Z_{S, N S}(β) → φ(β, r)` (`Eq. (phi)`) via tilted weights and truncated Chebyshev--pigeonhole bounds, Rényi entropy/divergence thermodynamic limits for all `λ : ℝ≥0∞` (including Griffiths' lemma at `λ = 1` and `maxEnergyDensity` for `λ = ∞, β < 0`), nonnegativity, and `renyiDensity` monotonicity.
* `Papers.arxiv_2307_14472.CriticalPhi`: critical asymptotics of `φ(β, r)` across `β ∈ (2, 3)`, `β = 3` (refuting logarithmic divergence in `Eqs. (428), (logs)` and proving `∂_r^3 φ(3, r) → -∞`), `β > 3` jump and subleading `(r - r_c)^{β - 3}` / `(r - r_c)^{n - 3} log(r - r_c)` singularities, and global `¬ ContDiffAt ℝ ∞` at `critR β` for all `β > 2`.
* `Papers.arxiv_2307_14472.EntropySingularities`: secondary critical point `secondaryCritR` (`Fig. 2`), radial derivatives `Eqs. (hphi1), (hphi2), (hphi11)` (`eq_hphi11_paper_counterexample`), 4-case `(a)-(d)` classification for `h_λ` and `δ_λ`, and the dominant `(r - r_c)^{x - 1}` singularity of `∂_r^2 h_1` refuting `Eq. (470)` (`eq_470_paper_disproof`).
* `Papers.arxiv_2307_14472.DiversityMax`: `r → 0⁺, 1⁻` boundary vanishing, interior maximizer existence `maxRenyiDensity`, stationary equations, order/`β ≥ 0` monotonicity, maximizer shifts (`1/2 < r*` and Fig. 1 phase crossings for `β = 5/2`), negative-`β` witnesses, and `standing_hypotheses_nonvacuity`.
* `Papers.arxiv_2307_14472`: root umbrella module re-exporting the full formalization.
