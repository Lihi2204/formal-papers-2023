# HWI Inequalities in Discrete Spaces via Couplings (`arXiv:2312.01368`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Thomas A. Courtade and Max Fathi, *"HWI inequalities in discrete spaces via couplings"*, `arXiv:2312.01368v1` (`main.tex`).

1. **Time-domain boundary `t > 0` in the Ornstein–Uhlenbeck reverse transport-entropy inequality (`main.tex` line 158, Equation (5))**:
   - **Compiled statement**: Equation (5) states
     $$H(X_t \mid Z) \le \frac{e^{-2t}}{2(1 - e^{-2t})} W_2(X, Z)^2, \quad t \ge 0.$$
   - **Note**: At `t = 0`, `1 - e^{-2t} = 0`, so the denominator `2(1 - e^{-2t})` vanishes (which in real division totalizes to `0`), whereas for any `ν ≠ γ` (for example `ν = 𝒩(1, 1)` in dimension `d = 1`), `H(X_0 | Z) = H(ν | γ) = 1/2 > 0`.
   - **Counterexample and formalization**: `Papers.arxiv_2312_01368.erratum_rev_TE_OU_zero_time` (`Papers/arxiv_2312_01368/GaussianHWI.lean`) exhibits `d = 1`, `t = 0`, `ν = 𝒩(1, 1)` where the totalized right-hand side is `0` while `H(X_0 | Z) = 1/2`. Restricting to `0 < t` repairs Equation (5) (`Papers.arxiv_2312_01368.klDiv_ouFlow_le_wassersteinEDist_sq`).

2. **Direction of the `I / N` threshold in the hypercube transport–information remark (`main.tex` line 211)**:
   - **Compiled statement**: Following Theorem 3.1, the text states that `W_1^2 \le N I` *"does imply [`I \ge 4 W_1`] when `I / N` is not too large"*.
   - **Note**: Combining `W_1^2 \le N I` (`W_1 \ge 0`) gives `4 W_1 \le 4 \sqrt{N I}`, which is bounded above by `I` if and only if `16 N I \le I^2`, i.e., `I / N \ge 16` (or `I = W_1 = 0`), rather than `I / N` being small.
   - **Counterexample and formalization**: `Papers.arxiv_2312_01368.erratum_transport_info_small_ratio` (`Papers/arxiv_2312_01368/HypercubeHWI.lean`) verifies that at `N = 16`, `W_1 = 4`, `I = 1`, one has `W_1^2 = 16 \le N I` and `16 I \le N` (`I / N = 1/16`), yet `I = 1 < 16 = 4 W_1`. The repaired sufficiency condition `16 N \le I` is proved in `Papers.arxiv_2312_01368.hypercube_transport_info_regime`.

3. **Omitted positivity and integrability hypotheses in the Bessel log-ratio expectation lemma (`main.tex` lines 281–284, Lemma 4.2)**:
   - **Compiled statement**: Lemma 4.2 states that for a symmetric, unimodal integer-valued random variable `M`,
     $$\mathbb{E}\left[\log \frac{I_M(t)}{I_{M-d}(t)}\right] \le \frac{d + d^2}{2t}.$$
   - **Discrepancies**:
     - Without `0 < t`, at `t = -1`, `d = 2`, and `M = 0` (`P = δ_0`), all remaining hypotheses hold while `\log(I_0(-1)/I_{-2}(-1)) = \log(I_0(1)/I_2(1)) > 0 > -3 = \frac{2 + 2^2}{2(-1)}` (`Papers.arxiv_2312_01368.erratum_cor_bessel_false_neg_time`).
     - Without `0 ≤ d`, at `t = 1`, `d = -1`, and `M = 0` (`P = δ_0`), `\log(I_0(1)/I_1(1)) > 0 = \frac{-1 + (-1)^2}{2 \cdot 1}` (`Papers.arxiv_2312_01368.erratum_cor_bessel_false_neg_shift`); for general `d : ℤ`, the sharp numerator is `|d| + d^2` (`Papers.arxiv_2312_01368.expectation_log_besselI_div_le_abs`).
     - Without integrability (guaranteed, e.g., by finite first moment `Integrable (fun m : ℤ ↦ (m : ℝ)) μ` via `Papers.arxiv_2312_01368.integrable_log_besselI_div_of_integrable_intCast`), there exists a symmetric unimodal probability measure `μ` on `ℤ` with weights proportional to `((|m| + 2) \log^2(|m| + 2))^{-1}` for which `m \mapsto \log(I_m(1) / I_{m - 1}(1))` is not `μ`-integrable (`Papers.arxiv_2312_01368.erratum_cor_bessel_exists_not_integrable`).
   - **Formalization**: Formalized in `Papers.arxiv_2312_01368.integral_log_besselI_div_le` and `Papers.arxiv_2312_01368.expectation_log_besselI_div_le` under `0 < t`, `0 ≤ d`, and integrability (and in `Papers.arxiv_2312_01368.expectation_log_besselI_div_le_abs` for all `d : ℤ` with numerator `|d| + d^2`).

4. **Full-support positivity hypotheses in real-valued `hypercube_hwi_inequality` (Theorem 3.1) and `discrete_torus_hwi_inequality` (Theorem 4.1), plus unconditional `ℝ≥0∞` formulations**:
   - **Paper convention**: In Sections 3 and 4.1, the discrete Fisher information `I(ν | μ)` is implicitly treated as `+∞` when `ν` does not have full support (since `log ρ(x)` diverges when `ρ(x) = 0`).
   - **Formalization**: In Lean, `hypercubeFisherInfo` and `torusFisherInfo` are `ℝ`-valued functions defined using `Real.log`, which totalizes `Real.log 0 = 0` rather than `+∞`. On measures without full support, the totalized inequalities can fail (for example, for `Measure.dirac 0` on `ZMod 2`). Accordingly, `Papers.arxiv_2312_01368.hypercube_hwi_inequality` (`Papers/arxiv_2312_01368/HypercubeHWI.lean`) includes the full-support positivity hypothesis `hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}`, and `Papers.arxiv_2312_01368.discrete_torus_hwi_inequality` (`Papers/arxiv_2312_01368/DiscreteTorus.lean`) includes `hν : ∀ x : ZMod N, 0 < ν.real {x}`. Alongside these real-valued theorems, the extended-nonnegative (`ℝ≥0∞`) Fisher informations `hypercubeFisherInfoENNReal` and `torusFisherInfoENNReal` assign `⊤` off full support, yielding the unconditional inequalities `Papers.arxiv_2312_01368.hypercube_modified_log_sobolev_ennreal`, `Papers.arxiv_2312_01368.hypercube_hwi_inequality_ennreal`, `Papers.arxiv_2312_01368.torusFisherInfoENNReal_torusSrwFlow_le`, and `Papers.arxiv_2312_01368.discrete_torus_hwi_inequality_ennreal` for all probability measures without any positivity assumption.

5. **Finite-Fisher-information hypothesis in real-valued `gaussian_hwi_inequality` (Section 2, Equation (2)), plus unconditional `ℝ≥0∞` formulations**:
   - **Paper convention**: In Section 2 (`main.tex` line 129), `I(ν | γ)` is set to `+∞` if `ν` is not absolutely continuous with respect to `γ` or if the density `ρ` is not weakly differentiable.
   - **Formalization**: In Lean, `gaussianRelFisherInfo d ν` is `ℝ≥0∞`-valued (evaluating to `⊤` off the finite-Fisher weak-gradient domain). Since `ENNReal.toReal ⊤ = 0`, the real-valued inequality `Papers.arxiv_2312_01368.gaussian_hwi_inequality` (`Papers/arxiv_2312_01368/GaussianHWI.lean`) includes `hI : gaussianRelFisherInfo d ν ≠ ⊤`, while `Papers.arxiv_2312_01368.gaussian_hwi_inequality_ennreal` and `Papers.arxiv_2312_01368.gaussian_log_sobolev_ennreal` hold in `ℝ≥0∞` unconditionally for every probability measure `ν` without any finiteness assumption.

## Source & Attribution

- **Title**: *HWI inequalities in discrete spaces via couplings*
- **Author(s)**: Thomas A. Courtade, Max Fathi
- **Copyright**: Copyright © 2023 Thomas A. Courtade, Max Fathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01368 (`arXiv:2312.01368v1`, submitted 2023-12-03); published in *Electronic Communications in Probability* (2024), DOI: https://doi.org/10.1214/24-ecp595
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes all mathematical definitions, intermediate estimates, lemmas, and main HWI theorems from compiled `main.tex` (`arXiv:2312.01368`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gaussian HWI Inequality & Coupling–Dissipation Scheme (`Section 2`)**:
   - Standard Gaussian measure `stdGaussianMeasure d` on `EuclideanSpace ℝ (Fin d)`, Kullback–Leibler divergence `InformationTheory.klDiv`, weak-gradient relative Fisher information `gaussianRelFisherInfo d` (with Stampacchia's theorem `HasWeakGradient.ae_eq_zero_of_eq_zero`), and $L^2$ Wasserstein distance `TauCeti.wassersteinEDist 2`.
   - Ornstein–Uhlenbeck semigroup `ouFlow d t`, Mehler invariance (`ouFlow_stdGaussianMeasure`), semigroup property (`ouFlow_add`), finite second moment for measures with finite relative Fisher information (`integrable_norm_sq_of_gaussianRelFisherInfo_ne_top`), unconditional Bakry–Émery exponential decay of relative Fisher information (`gaussianRelFisherInfo_ouFlow_le_ennreal`, `gaussianRelFisherInfo_ouFlow_le`), unconditional finiteness of relative entropy (`klDiv_ne_top_of_gaussianRelFisherInfo_ne_top`), and the unconditional de Bruijn entropy production identity (`deBruijn_ouFlow`).
   - Relative entropy between shifted Gaussians (`klDiv_gaussianShiftMeasure`), reverse transport–entropy bound (`klDiv_ouFlow_le_wassersteinEDist_sq` for `0 < t`), unconditional Gaussian HWI inequality (`gaussian_hwi_inequality` for finite Fisher information and `gaussian_hwi_inequality_ennreal` in `ℝ≥0∞` without any finiteness assumption, combining `deBruijn_ouFlow`, `gaussianRelFisherInfo_ouFlow_le`, `toReal_klDiv_ouFlow_le`, and Talagrand's `T₂` inequality from `PaperLib.InformationTheory.KullbackLeibler.Talagrand`), Gaussian logarithmic Sobolev corollaries (`gaussian_log_sobolev_of_hwi` and `gaussian_log_sobolev_ennreal`), joint non-vacuity witness (`nonvacuity_gaussian_hwi`), and the abstract coupling–dissipation roadmap (`hwi_of_dissipation_and_coupling`, `gaussian_hwi_from_roadmap`).
2. **Discrete Hypercube `{0, 1}^N` (`Section 3`)**:
   - Uniform probability measure `hypercubeUniformMeasure N` on `Fin N → Bool`, coordinate flip `flipCoord` (connected to `SimpleGraph.hypercubeGraph N`), discrete modified Fisher information `hypercubeFisherInfo N` and its dimension additivity (`hypercubeFisherInfo_add`), continuous-time simple random walk heat flow `hypercubeFlow N t` (parametrized with unit coordinate flip rate so transition flip probability is `(1 - e^{-2t}) / 2`), entropy dissipation (`hasDerivAt_klDiv_hypercubeFlow`), exponential Fisher decay (`hypercubeFisherInfo_flow_le`), and the Bobkov–Tetali modified logarithmic Sobolev inequality (`hypercube_modified_log_sobolev` and extended-nonnegative `hypercube_modified_log_sobolev_ennreal`).
   - Hamming metric `instMetricSpaceHypercube`, $L^1$ Wasserstein distance `hypercubeW1 N` and its additivity on product measures (`hypercubeW1_prod`), synchronous coordinate coupling and Bernoulli KL divergence `hypercubePhi t`, **Theorem 3.1** (`hypercube_hwi_inequality` and unconditional extended-nonnegative `hypercube_hwi_inequality_ennreal`), strict improvement over the modified logarithmic Sobolev inequality via Young's inequality (`hypercube_hwi_improves_mlsi`, `hypercube_hwi_strictly_improves_mlsi`), and the transport–information admissibility regime (`hypercube_transport_info_regime`).
3. **Discrete Torus `ℤ / Nℤ` (`Section 4.1`)**:
   - Amos's lower bound on the modified Bessel function ratio `I_{ν + 1}(t) / I_ν(t)` (`sqrt_one_add_div_sq_sub_div_le_besselI_div`), the telescoped logarithmic Bessel ratio bound (`besselI_log_ratio_ge`), **Lemma 4.2** (`integral_log_besselI_div_le`, `expectation_log_besselI_div_le`, and all-shift `expectation_log_besselI_div_le_abs`), and the shifted 1D continuous-time simple random walk KL divergence bound (`klDiv_contSrw1DMeasure_le`).
   - Uniform measure `torusUniformMeasure N` on `ZMod N` (`[NeZero N]`), discrete Fisher information `torusFisherInfo N`, cycle graph distance `torusDist N` (connected to `SimpleGraph.cycleGraph N`), modified transport cost `torusTransportCostSq N` / `torusWc N`, comparison inequalities (`wassersteinEDist_one_le_torusTransportCostSq`, `wassersteinEDist_two_sq_le_torusTransportCostSq`, `torusTransportCostSq_le_two_mul_wassersteinEDist_two_sq`, `torusTransportCostSq_le_add_one_mul_wassersteinEDist_one`), modulo-`N` projection of the 1D random walk (`torusSrwPointLaw`, `torusSrwFlow`), data-processing Bessel KL bound (`toReal_klDiv_torusSrwPointLaw_le`), entropy dissipation (`hasDerivAt_toReal_klDiv_torusSrwFlow`), Fisher information monotonicity (`torusFisherInfo_torusSrwFlow_le`, `torusFisherInfoENNReal_torusSrwFlow_le`), and **Theorem 4.1** (`discrete_torus_hwi_inequality` and unconditional extended-nonnegative `discrete_torus_hwi_inequality_ennreal`).

*(Note: Comments `%`-excluded from compilation in `main.tex` lines 324–394 are outside the compiled document scope.)*

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2312_01368/WeakGradient.lean` | Section 2: Standard Gaussian measure, weak gradients, Stampacchia's theorem, and weak-gradient relative Fisher information |
| `Papers/arxiv_2312_01368/GaussianFlow.lean` | Section 2: Ornstein–Uhlenbeck semigroup `ouFlow`, Mehler invariance, semigroup property, and finite second moment bound |
| `Papers/arxiv_2312_01368/GaussianFisherDecay.lean` | Section 2: Unconditional Bakry–Émery exponential decay of relative Fisher information along `ouFlow` |
| `Papers/arxiv_2312_01368/GaussianFlowEntropy.lean` | Section 2: Entropy/Fisher monotonicity along `ouFlow`, Gaussian smoothing dilation bridge, and differential entropy formula |
| `Papers/arxiv_2312_01368/GaussianDeBruijn.lean` | Section 2: Unconditional finiteness of `klDiv` from finite Fisher information and de Bruijn entropy production identity |
| `Papers/arxiv_2312_01368/GaussianHWI.lean` | Section 2: Shifted Gaussian KL, reverse TE bound, unconditional Gaussian HWI inequality (Equation (2)), LSI corollary, and Section 2.2 roadmap |
| `Papers/arxiv_2312_01368/HypercubeFlow.lean` | Section 3: Hypercube uniform measure, discrete Fisher information and dimension additivity, heat flow, entropy dissipation, exponential Fisher decay, and Bobkov–Tetali MLSI |
| `Papers/arxiv_2312_01368/HypercubeHWI.lean` | Section 3: Hamming `W_1` distance and product additivity, synchronous coupling, Theorem 3.1 HWI inequality (real and `ℝ≥0∞`), Young MLSI improvement, and witness |
| `Papers/arxiv_2312_01368/BesselRatio.lean` | Section 4.1: Amos's modified Bessel ratio bound, auxiliary calculus, and telescoped logarithmic Bessel ratio inequality (Equation (6)) |
| `Papers/arxiv_2312_01368/SymmetricUnimodalBessel.lean` | Section 4.1: Symmetric unimodal integer expectation bound (Lemma 4.2), 1D SRW KL divergence bound, and counterexamples |
| `Papers/arxiv_2312_01368/TorusTransport.lean` | Section 4.1: Discrete torus `ZMod N` uniform measure, relative entropy, discrete Fisher information, cycle graph metric, and `W_c` comparison bounds |
| `Papers/arxiv_2312_01368/DiscreteTorus.lean` | Section 4.1: Toroidal simple random walk flow, data-processing Bessel KL bound, Fisher monotonicity, Theorem 4.1 (real and `ℝ≥0∞`), and witness |
| `## Formalization Notes` | Statement discrepancies and Lean counterexample references |
