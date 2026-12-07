# Limit Theorems for Random Motzkin Paths Near Boundary (`arXiv:2304.00924v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Włodzimierz Bryc and Yizao Wang, *"Limit theorems for random Motzkin paths near boundary"*, `arXiv:2304.00924v3`, published in *Bernoulli* (2024), DOI [`10.3150/23-bej1669`](https://doi.org/10.3150/23-bej1669).

## Formalization Notes

Formalization notes for the bundled v3 manuscript `NegBin-2022-v9.7-arx.tex` (Bryc and Wang, *Limit theorems for random Motzkin paths near boundary*, `arXiv:2304.00924v3`, *Bernoulli*, 2024).

### 1. Unshifted vs. Shifted Reversed Boundary Process in Theorem 1.1

- **Manuscript formulation**: In `NegBin-2022-v9.7-arx.tex`, under `σ > 0`, `∑_{n ≥ 0} n α_n < ∞`, `∑_{n ≥ 0} n β_n < ∞`, and `(α, β)` nonnegative and nontrivial, Theorem 1.1 defines the reversed boundary process without a shift as `γ_{L-k}^{(L)}` for `0 ≤ k ≤ L`, and states `(γ^{(L)}, γ_{L-·}^{(L)}) ⇒ (X, X')`, where `X'` is the discrete 3-dimensional Bessel chain with initial law `Pr(X'_0 = n) = C_{\vec{β}}^{-1} (n + 1) β_n`.
- **Sanity-check counterexample**: `erratum_thm_uni_shiftedReversed_zero_ne_bessel` in `Papers/arxiv-2304.00924/CorollaryGeom.lean` instantiates `σ = 1` and `β = Pi.single 1 1` and proves that the shifted reversed process `\tilde{γ}_k^{(L)} := γ_{L-k}^{(L)} - γ_L^{(L)}` satisfies `Pr_L(\tilde{γ}_0^{(L)} = 0) = 1` for every `L : ℕ`, whereas `(motzkinBesselChainLaw 1 β).real {x | x 0 = 0} = 0`—confirming why the v3 manuscript uses the unshifted definition `γ_{L-k}^{(L)}`.
- **Formalization**: `tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment` and `tendstoInDistribution_motzkinBoundary_shifted_of_finiteFirstMoment_subtype` in `Papers/arxiv-2304.00924/TheoremUni.lean` formalize both `(γ^{(L)}, γ_{L-·}^{(L)}) ⇒ (X, X')` and the shifted form `(γ^{(L)}, \tilde{γ}^{(L)}) ⇒ (X, X' - X'_0)`.

### 2. Single-Step Increments vs. Cumulative Walk in Theorem 1.5

- **Manuscript formulation**: Under `σ > 0`, `ρ₁ ≥ 1`, and `∑_{m ≥ 0} m α_m ρ₁^m < ∞`, Theorem 1.5 in `NegBin-2022-v9.7-arx.tex` states `(γ^{(L)}, {γ_{L-k}^{(L)} - γ_{L+1-k}^{(L)}}_{k ≥ 1}) ⇒ ({Z_k}_{k ≥ 0}, {ξ_k}_{k ≥ 1})`, where `{ξ_k}_{k ≥ 1}` are i.i.d. random variables supported on `{-1, 0, 1}`.
- **Sanity-check counterexample**: `erratum_thm_rho_shiftedWalk_two_ne_xi` in `Papers/arxiv-2304.00924/CorollaryGeom.lean` instantiates `σ = 1`, `ρ₁ = 2`, `α = Pi.single 0 1` at `k = 2` and proves `(motzkinXiSeqLaw 1 2).real {ω | ω 2 = 2} = 0`, whereas the cumulative walk `γ_{L-2}^{(L)} - γ_L^{(L)}` satisfies `Pr_L(γ_{L-2}^{(L)} - γ_L^{(L)} = 2) → (2⁻¹ / (2 + 2⁻¹ + 1))^2 = 1/49 > 0`—confirming why Theorem 1.5 uses single-step increments.
- **Formalization**: `tendstoInDistribution_motzkinBoundary_steps_of_geom` and `tendstoInDistribution_motzkinBoundary_walk_of_geom` in `Papers/arxiv-2304.00924/TheoremRho.lean` prove both the single-step limit `{ξ_k}_{k ≥ 1}` and the cumulative-walk pushforward `{∑_{j=1}^k ξ_j}_{k ≥ 1}`.

### 3. Eigenvalue Factor `s_j / ρ₁ + σ + ρ₁ / s_j` in Section 4

- **Manuscript formulation**: In Section 4 of `NegBin-2022-v9.7-arx.tex`, applying `M_{1/s_j}` to `W_{ρ₁}(1)` produces the factor `s_j / ρ₁ + σ + ρ₁ / s_j`, matching `(ρ₁ + ρ₁⁻¹ + σ) * 𝔼[s_j^{ξ_j}]`.
- **Sanity-check counterexample**: `erratum_eq_s_inv_factor_counterexample` in `Papers/arxiv-2304.00924/CorollaryGeom.lean` verifies at `σ = 1`, `ρ₁ = 2`, `s₁ = 2` that `(ρ₁ + ρ₁⁻¹ + σ) * 𝔼[s₁^{ξ₁}] = 3 ≠ 21/4 = (s₁ * ρ₁)⁻¹ + σ + ρ₁ * s₁`.
- **Formalization**: `TheoremRho.lean` computes the exact factor `s_j * ρ₁⁻¹ + σ + ρ₁ * s_j⁻¹` from `tridiagOp_geom` (`Defs.lean`) and `prod_motzkinXi_mgf_eq_integral_motzkinXiSeqLaw` (`MarkovMatrix.lean`).

### 4. Support Hypothesis and Minor Proof-Text Typos in Lemma A.1

- **Manuscript formulation**: Lemma A.1 in `NegBin-2022-v9.7-arx.tex` assumes `supp(μ) ⊂ [-2, R]` (`R ≥ 2`) and `R ∈ supp(μ)`, which directly covers Section 4's application to `μ = μ_{ρ₁}` with `R = ρ₁ + 1 / ρ₁` (`ρ₁ ≥ 1`).
- **Sanity-check counterexample**: `erratum_lemma_A_1_support_counterexample` in `Papers/arxiv-2304.00924/CorollaryGeom.lean` proves for `ρ₁ = 2` (`R = 5/2 ≥ 2`) that `9/4 ∈ [-2, 5/2]` yet `9/4 ∉ (motzkinMuRho 2).support`, confirming that `supp(μ_{ρ₁}) ⊊ [-2, ρ₁ + ρ₁⁻¹]` for `ρ₁ > 1`.
- **Formalization & proof-text notes**: `tendsto_integral_div_integral_of_support_subset` in `Papers/arxiv-2304.00924/Appendix.lean` proves the ratio convergence under `μ.support ⊆ Set.Icc (-2) R` and `R ∈ μ.support` (and `lemma_A_1_exact_support` specializes to `μ.support = Set.Icc (-2) R`). Minor proof-text typos in the proof of Lemma A.1 in Appendix A of `NegBin-2022-v9.7-arx.tex` (referencing Lemma 4.2's ratio display instead of Lemma A.1's display, writing the integral over `[-2, 2]` in the numerator rewrite, and writing `(2 + σ - δ)^L` in the second bound) do not affect the statement and are cleanly avoided in the formalized proof.

## Source & Attribution

- **Title**: *Limit theorems for random Motzkin paths near boundary*
- **Author(s)**: Wlodzimierz Bryc, Yizao Wang
- **Copyright**: Copyright © 2023 Wlodzimierz Bryc, Yizao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.00924 (`arXiv:2304.00924v3`); DOI: https://doi.org/10.3150/23-bej1669; Bernoulli
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, and proof argument in `NegBin-2022-v9.7-arx.tex` (`arXiv:2304.00924v3`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Notes on exact correspondence:
- The source TeX uses the unshifted reversed process `γ_{L-k}^{(L)}` in Theorem 1.1 and single-step increments in Theorem 1.5; both the unshifted/single-step limits and the shifted/cumulative-walk pushforward forms are formalized cleanly alongside compiling sanity-check counterexamples.
- The KPZ scaling limit display in Section 1.4 cites a forthcoming separate manuscript (Bryc–Wesołowski 2023, *in preparation*) as background physics motivation and is not a result proved or claimed in this paper.

## Module Architecture

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2304_00924.Defs` | Sec. 1.1–1.3, Sec. 3–4 | `motzkinStepWeight₃`, `motzkinPathWeight₃`, `MotzkinPathSpace`, `motzkinPathMeasure`, `motzkinForwardPath`, `motzkinReversedPath`, `motzkinShiftedReversedPath`, `motzkinReversedStep`, `motzkinPKernel`, `motzkinQKernel`, `motzkinBesselChainLaw`, `motzkinQChainLaw`, `motzkinXiPMF`, `motzkinXiSeqLaw`, `tridiagOp`, `integral_motzkinPathMeasure_split_eq` |
| `Papers.arxiv_2304_00924.Appendix` | App. A (`Lemma A.1`), Sec. 3 (`Lemma 3.2`) | `tendsto_integral_div_integral_of_support_subset`, `lemma_A_1_exact_support`, `tendsto_integral_div_integral_semicircleReal`, `tendsto_semicircle_ratio` |
| `Papers.arxiv_2304_00924.Viennot` | `Figure 1`, Sec. 2 (`Prop. 2.1`), Sec. 3 (`Lemma 3.1`) | `fig1MotzkinPath`, `motzkinPathWeight₃_fig1MotzkinPath`, `integral_orthogonal_mul_pow_eq_motzkinWeightSum₃`, `integral_orthogonal_series_mul_pow_eq_motzkinNormConst`, `intervalIntegral_chebyshev_S_mul_add_pow`, `motzkinGeneratingM`, `integral_endpoints_zpow_eq_div_motzkinGeneratingM` |
| `Papers.arxiv_2304_00924.MarkovMatrix` | Sec. 1.4 (`Cor. 1.8`), Sec. 3–4 | `listFoldr_tridiagOp_chebyshev_eq_integral_markovChainLaw`, `listFoldr_tridiagOp_one_eq_integral_besselChainLaw`, `prod_motzkinXi_mgf_eq_integral_motzkinXiSeqLaw`, `motzkinInitAlphaRhoNormConst_geom`, `motzkinInitAlphaRhoPMF_toMeasure_geom_eq_add_geometricMeasure` |
| `Papers.arxiv_2304_00924.GeometricMeasure` | Sec. 4 (`μ_ρ`, `Lemma 4.1`, `Lemma 4.2`) | `motzkinMuRho`, `isProbabilityMeasure_motzkinMuRho`, `tendsto_motzkinMuRho_ratio`, `iterate_tridiagOp_geom_eq_integral_motzkinMuRho` |
| `Papers.arxiv_2304_00924.TheoremUni` | Sec. 1.2 (`Thm. 1.1`, `Remark 1.2`), Sec. 3 | `isProbabilityMeasure_motzkinConstPathMeasure`, `tendstoInDistribution_motzkinBoundary_of_finiteFirstMoment`, `tendstoInDistribution_motzkinBoundary_shifted_of_finiteFirstMoment_subtype`, `tendsto_endpoint_prob_sigma_zero_even` |
| `Papers.arxiv_2304_00924.TheoremRho` | Sec. 1.3 (`Thm. 1.5`), Sec. 4 | `isProbabilityMeasure_motzkinPathMeasure_geom`, `tendsto_endpoint_zpow_zero_of_geom`, `tendsto_endpoint_le_real_zero_of_geom`, `tendstoInDistribution_motzkinBoundary_steps_of_geom`, `tendstoInDistribution_motzkinBoundary_walk_of_geom` |
| `Papers.arxiv_2304_00924.CorollaryGeom` | Sec. 1.3–1.4 (`Cor. 1.8`), non-vacuity & formalization notes | `isProbabilityMeasure_motzkinPathMeasure_twoGeom`, `tendstoInDistribution_motzkinForward_of_twoGeom`, `not_isTightMeasureSet_endpoint_of_geom`, joint witnesses, formalization notes counterexamples |
| `Papers.arxiv_2304_00924` | Top-level export | Re-exports all eight submodules above |

All formalizations are built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Combinatorics.MotzkinPath` and `Combinatorics.motzkinWeightSum` (`PaperLib.Combinatorics.LatticePath.Motzkin`)
- `TauCeti.Probability.semicircleReal` and `TauCeti.Probability.markovChainLaw`
- `PaperLib.Probability.GeneratingFunction.MultivariateConvergence`
- `PaperLib.Probability.Process.DiscreteWeakConvergence`
- `MeasureTheory.TendstoInDistribution`, `MeasureTheory.IsTightMeasureSet`, and `ProbabilityTheory.geometricMeasure`

## Verification

Build, lint, module-system compliance, and axiom audits are run via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2304_00924'
lake exe axioms --module 'Papers.arxiv_2304_00924'
```
