# Distributed Conjugate Gradient Method via Conjugate Direction Tracking (`arXiv:2309.12235v1`)

Lean 4 formalization of Ola Shorinwa and Mac Schwager, *Distributed Conjugate Gradient Method via
Conjugate Direction Tracking* (`arXiv:2309.12235v1`).

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source of Ola Shorinwa and Mac Schwager,
*Distributed Conjugate Gradient Method via Conjugate Direction Tracking* (`arXiv:2309.12235v1`,
`root.tex` and included sections). Every discrepancy is accompanied
by a compiling Lean 4 counterexample on canonical carriers satisfying all standing and local
assumptions of the paper, together with a proved amended formulation under standard Lean axioms.

---

### 1. Matrix Spectral Norm vs. Frobenius Norm in Lemma 1

- **Source location (`arXiv:2309.12235v1`)**: `sections/convergence_analysis.tex`, Lemma 1
  (eq. (33)); `sections/appendix.tex`, Appendix A (lines 36–45).
- **Note**: In Appendix A (`lines 39–43`), the gradient difference step is bounded in the
  matrix spectral norm `‖·‖₂` by
  `‖g^{(k+1)} - g^{(k)}‖₂ ≤ L ‖x^{(k+1)} - x^{(k)}‖₂`, and equation (33) states the third
  sequence bound for `‖z̃^{(k+1)}‖₂` with coefficient `λ L (λ + 1)` on `‖x̃^{(k)}‖₂` and zero
  terms when `x̃^{(0)} ≠ 0`, `z̃^{(0)} = 0`, `β = 0`. Because each row `i` of `g(X)` is
  `∇f_i(x_i)` for a distinct agent objective `f_i`, the spectral norm of `g(Y) - g(X)` can exceed
  `L ‖Y - X‖₂` by up to a factor of `√N` (whereas the bound holds without dimension loss in the
  Frobenius norm `‖·‖_F`).
- **Lean counterexamples (`Papers.arxiv_2309_12235.ErrataSpectralBound`)**:
  - `spectralNorm_lemma1_bound3_counterexample_N8`: constructs an `8`-agent, `9`-dimensional
    strongly convex `(1 + 1/100)`-smooth coercive quadratic instance on the connected complete
    graph `⊤ : SimpleGraph (Fin 8)` with doubly-stochastic mixing matrix
    `W = (1 - 1/20) • avgMatrix 8 + (1/20) • 1` (`λ = 1/20 < 1`), uniform step sizes `α = 1/10`
    (`r_α = 1`), and `β = 0` for which the spectral-norm third bound fails strictly at `k = 0`.
  - `spectralNorm_lemma1_bound3_counterexample`: extends the construction to `N = 16`, `n = 9` in
    the small-gain parameter regime (`λ_z < 1` and `ρ_xz ρ_zx < 1`), showing strict failure of
    the spectral-norm third bound at both `k = 0` and `k = 1`.
- **Amended formalization (`Papers.arxiv_2309_12235.Algorithm`)**:
  - `frobenius_norm_gradMatrix_sub_le` (in `Preliminaries.lean`) and the amended Lemma 1 bounds
    `consensusViolation_dcGradIter_succ_x_norm_le`, `consensusViolation_dcGradIter_succ_s_norm_le`,
    `consensusViolation_dcGradIter_succ_z_norm_le_zero`, and
    `consensusViolation_dcGradIter_succ_z_norm_le_succ` establish the exact bounds in Frobenius
    norm (`‖·‖`), and Theorem 1 (`dcGradIter_agreement_spectralNorm`) recovers convergence in
    `Matrix.spectralNorm` via `Matrix.spectralNorm_le_frobenius_norm`.

---

### 2. Non-Vanishing of `s̃^{(k)}` Under Local Gradient Heterogeneity (Theorem 1)

- **Source location (`arXiv:2309.12235v1`)**: `sections/convergence_analysis.tex`, Theorem 1
  (eq. (34): `lim_{k → ∞} ‖s̃^{(k)}‖₂ = 0`); `sections/appendix.tex`,
  Appendix B (proof of Theorem 1).
- **Note**: Theorem 1 asserts `lim_{k → ∞} ‖s̃^{(k)}‖₂ = 0` alongside primal consensus
  `x_i^{(k)} → x^⋆` and global stationarity `∇f(x^⋆) = 0`. However, at a consensus stationary
  point `x^⋆`, the update `s_i^{(k+1)} = -∇f_i(x_i^{(k+1)}) + b s_i^{(k)}` (`0 ≤ b < 1`) drives
  each agent's local direction `s_i^{(k)}` to `-(1 - b)⁻¹ ∇f_i(x^⋆)`. Whenever local objectives
  have nonzero heterogeneous gradients `∇f_i(x^⋆)` at the global minimizer `x^⋆` (the generic
  distributed regime noted in `sections/distributed_algorithm.tex`, line 44), `s̃^{(k)}` converges
  to the nonzero vector `-((1 - b)⁻¹ • gradMatrix f (replicateRowVec N x^⋆))`.
- **Lean counterexamples (`Papers.arxiv_2309_12235.ErrataAgreementAndSteps`)**:
  - `not_tendsto_consensusViolation_s_avgMatrix`: exhibits the two-agent `1`-smooth coercive
    quadratic problem `f₀(x) = (x - 1)² / 2`, `f₁(x) = (x + 1)² / 2` on `⊤ : SimpleGraph (Fin 2)`
    with `W = avgMatrix 2`, `β = 0`, any positive step-size sequence `α k > 0`, and `X₀ = 0`, where
    `(st k).x = 0` is optimal for all `k` yet `‖consensusViolation (st k).s‖ = √2` for every `k`.
  - `inconsistent_agreement_claims_heterogeneous` and `inconsistent_agreement_claims_metropolis`:
    prove that on `hetQuadObj` for *any* mixing matrix `W` (in particular
    `metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2` with `0 < λ = 1/3 < 1`), *any* step sizes
    `α`, *any* uniform `|b| < 1`, and *any* initial point `X₀`, primal consensus and
    average-gradient stationarity imply `consensusViolation (st k).s 0 0 → 1 / (1 - b) ≠ 0`.
- **Amended formalization (`Papers.arxiv_2309_12235.Convergence`)**:
  - `dcGradIter_agreement_frobenius` and `dcGradIter_agreement_spectralNorm` prove convergence to
    `0` of `consensusViolation x`, `consensusViolation z`, `rowMean (diag α * z)`,
    `rowMean (diag β * s)`, `rowMean z`, `rowMean s`, `rowMean (gradMatrix f x)`,
    `s_{k+1} - s_k`, and `gradient (globalObj f) (rowMeanVec x)`.
  - `dcGradIter_tendsto_unique_minimizer` proves `(st k).s → -((1 - b)⁻¹ • gradMatrix f X^⋆)`,
    and `dcGradIter_tendsto_consensusViolation_s_zero_iff` proves that
    `‖consensusViolation (st k).s‖ → 0` holds if and only if `∀ i, gradient (f i) x^⋆ = 0`.

---

### 3. Omitted Step-Size Small-Gain Bounds and Sign of `a₁` (Theorems 1 & 2)

- **Source location (`arXiv:2309.12235v1`)**: `sections/convergence_analysis.tex`, Theorem 1
  and Theorem 2; `sections/appendix.tex`, Appendix B (lines 181–217, 237–348).
- **Note**:
  1. Theorems 1 and 2 state convergence without explicit upper bounds on the uncoordinated step
     sizes `α_i^{(k)}`, whereas Appendix B introduces small-gain conditions (`λ_z < 1`,
     `ρ_{xz} ρ_{zx} < 1`, `a₁ < 0`) during the proof. Without an upper bound on `α`, `DC-Grad`
     can diverge exponentially.
  2. In Appendix B (`lines 208–217`), the denominators of `μ_{zr}` and `μ_{zc}` are printed as
     `ρ_{zx} ρ_{xz}` instead of `1 - ρ_{zx} ρ_{xz}`.
  3. In Appendix B (`lines 231, 290–293, 318, 337`), bounding the descent inner product
     `⟨g(x̄^{(k)}), x̄^{(k+1)} - x̄^{(k)}⟩` by `+‖ḡ^{(k)}‖ ‖\overline{α^{(k)} ⋅ z^{(k)}}‖`
     produces a strictly positive quadratic coefficient
     `a₁ = ½ (1 + 1 / (√N β_max) + L) + r_β μ_{sr} + L μ_{xr} > 0`, making `a₁ < 0`
     unsatisfiable as printed.
- **Lean counterexamples (`Papers.arxiv_2309_12235.ErrataAgreementAndSteps`)**:
  - `appendix_a1_formula_pos`: proves that the printed formula for `a₁` is strictly positive
    across the entire small-gain parameter regime (`0 < N`, `0 ≤ λ < 1`, `0 < L`, `0 < α_max`,
    `0 < β_max`, `λ_s < 1`, `λ_z < 1`, `ρ_{xz} ρ_{zx} < 1`).
  - `not_converges_large_stepsize`: exhibits a `2`-agent `1`-smooth coercive quadratic problem
    `homQuadObj` on `metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2` (`λ = 1/3`) with `β = 0` and
    constant step size `α = 3`, where `(st k).x = (-2)^k • X₀`, `aggObj homQuadObj (st k).x = ½ · 4^k → +∞`,
    and `‖rowMean (gradMatrix homQuadObj (st k).x)‖ = √2 · 2^k → +∞`.
- **Amended formalization (`Papers.arxiv_2309_12235.SmallGainSeq`, `SmallGainLyapunov`)**:
  - `smallGain_solve_two` proves the corrected small-gain elimination with denominator `1 - ρ₁ ρ₃`.
  - Using the signed identity `rowMean (gradMatrix f x) = -rowMean z + b • rowMean z`,
    `lyapunovQuadCoeff` captures the true descent coefficient `-1 / ᾱ_max + b / ᾱ_min + L / 2 + …`,
    `IsAdmissibleStep` packages the exact step-size and small-gain conditions, and
    `exists_admissible_stepScale` proves that for *any* arbitrary positive uncoordinated profile
    `α₀ : Fin N → ℝ` (`∀ i, 0 < α₀ i`), all sufficiently small scalings `η • α₀` satisfy
    `smallGainLoop < 1` and `lyapunovQuadCoeff < 0`.

---

### 4. Stationarity Bias Under Agent-Heterogeneous Non-Decaying `β_i` (Theorems 1 & 2)

- **Source location (`arXiv:2309.12235v1`)**: `sections/distributed_algorithm.tex` (line 23,
  `β = diag(β_1, …, β_N)`); `sections/convergence_analysis.tex`, Theorem 1
  and Theorem 2.
- **Note**: Allowing agent-dependent non-decaying momentum parameters `β_i` couples the
  steady-state local directions via `s_i^⋆ = -(1 - β_i)⁻¹ ∇f_i(x^⋆)`. Under the dynamic average
  consensus invariant `z̄^{(k)} = s̄^{(k)}`, consensus at `x` and `z̄^{(k)} → 0` force the weighted
  stationarity condition `∑_i (1 - β_i)⁻¹ ∇f_i(x) = 0` rather than `∑_i ∇f_i(x) = 0`.
- **Lean counterexamples (`Papers.arxiv_2309_12235.ErrataAgreementAndSteps`)**:
  - `heterogeneous_beta_inconsistent_agreement`: on `hetQuadObj` (`x^⋆ = 0`) with constant
    `β = (1/10, 3/10)` (which satisfies the paper's `β_max (1 + r_β) = 3/4 < 1`), primal
    consensus and average-gradient stationarity force `rowMeanVec (st k).s 0 → -10/63 ≠ 0`.
  - `heterogeneous_beta_fixedPoint_bias`: proves that on `hetQuadObj` with
    `W = metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2` and `β = (1/10, 3/10)`, every
    DAC-invariant consensus fixed point `⟨replicateRowVec 2 x, S, 0⟩` of `dcGradStep` satisfies
    `x 0 = -1/8 ≠ 0`, achieving suboptimal objective value `65/128 > 1/2 = globalObj hetQuadObj 0`.
- **Amended formalization (`Papers.arxiv_2309_12235.SmallGainLyapunov`, `Convergence`)**:
  - `IsAdmissibleStep` restricts the momentum parameter to be both agent-uniform and
    time-invariant (`∀ k i, β k i = b` with `0 ≤ b < 1`), rather than adaptive
    conjugate-gradient updates `β_i^{(k)}`. Under this restriction, `dcGradStep_fixedPoint`
    characterizes the exact consensus fixed points at global critical points `x^⋆` and
    Theorems 1–2 establish unbiased convergence to global optimality.

## Source & Attribution

- **Title**: *Distributed Conjugate Gradient Method via Conjugate Direction Tracking*
- **Author(s)**: Ola Shorinwa, Mac Schwager
- **Copyright**: Copyright © 2023 Ola Shorinwa, Mac Schwager (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12235 (`arXiv:2309.12235v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Axioms and completeness**: All mathematical definitions, algorithms, intermediate lemmas, and
  main theorems of `arXiv:2309.12235v1` (Sections II–IV and Appendices A–C) are formalized and
  proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`). All declarations in `Papers/arxiv_2309_12235/` are isolated inside
  `namespace Papers.arxiv_2309_12235`.
- **Numerical simulations**: Section V (`simulations.tex`) consists of empirical floating-point
  runtime and message-overhead benchmarks; its numerical tables and plots are outside formal
  theorem scope, while the analytical properties of the Huber loss (`huberLoss`,
  `convexOn_huberLoss`, `abs_deriv_huberLoss_sub_le`, `tendsto_huberLoss_cocompact`) are
  formalized in `Preliminaries.lean`.
- **Statement discrepancies and repairs**: Four mathematical discrepancies and omitted step-size/momentum
  hypotheses in `arXiv:2309.12235v1` are documented in `## Formalization Notes`, witnessed by
  compiling counterexamples on canonical carriers in `ErrataAgreementAndSteps.lean` and
  `ErrataSpectralBound.lean`, and repaired in the main convergence theorems.

## Module Structure & Source Correspondence

| Module | Source Section (`arXiv:2309.12235v1`) | Main Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2309_12235/Preliminaries.lean) | Sections II–III, V (`preliminaries.tex`, `problem.tex`, `simulations.tex`) | `rowVec`, `ofRowVecs`, `replicateRowVec`, `avgMatrix`, `rowMean`, `rowMeanVec`, `consensusViolation`, `diagMean`, `diagViolation`, `IsConjugate`, `IsLSmooth`, `IsCoercive`, `globalObj`, `aggObj`, `gradMatrix`, `IsCompatibleMixingMatrix`, `IsMixingMatrix`, `IsMixingMatrix.tendsto_pow_avgMatrix`, `metropolisWeights`, `isMixingMatrix_metropolisWeights`, `laplacianWeights`, `isMixingMatrix_laplacianWeights`, `betaHS`, `betaFR`, `betaPR`, `betaPRPlus`, `huberLoss` |
| [`SmallGainSeq.lean`](Papers/arxiv_2309_12235/SmallGainSeq.lean) | Appendices B–C (`appendix.tex`, lines 142–217, 331–356) | `l2PartialNorm`, `l2PartialNorm_add_le`, `sum_mul_le_l2PartialNorm_mul`, `tendsto_zero_of_l2PartialNorm_bdd`, `l2PartialNorm_le_of_contraction`, `smallGain_solve_two`, `le_quadratic_root_of_nonneg`, `tendsto_zero_of_quadratic_l2_bound` |
| [`Algorithm.lean`](Papers/arxiv_2309_12235/Algorithm.lean) | Sections III–IV & Appendix A (`distributed_algorithm.tex`, `convergence_analysis.tex`, `appendix.tex`) | `VanillaState`, `vanillaIter`, `vanillaIter_one_x_ne_replicateRowVec`, `vanillaIter_non_fixed_point_witness`, `DCGradState`, `dcGradInit`, `dcGradStep`, `dcGradIter`, `rowVec_dcGradIter_succ_x_of_isCompatible`, `rowVec_dcGradIter_succ_z_of_isCompatible`, `dcGradStep_fixedPoint`, `rowMean_dcGradIter_z_eq_s`, `consensusViolation_dcGradIter_succ_x_norm_le`, `consensusViolation_dcGradIter_succ_s_norm_le`, `consensusViolation_dcGradIter_succ_z_norm_le_zero`, `consensusViolation_dcGradIter_succ_z_norm_le_succ` |
| [`SmallGainLyapunov.lean`](Papers/arxiv_2309_12235/SmallGainLyapunov.lean) | Section IV & Appendix B (`convergence_analysis.tex`, `appendix.tex`) | `gammaLam`, `rhoXZ`, `rhoXD`, `smallGainLoop`, `muXD`, `muZD`, `lyapunovQuadCoeff`, `IsAdmissibleStep`, `exists_admissible_stepScale`, `dcGradIter_l2PartialNorm_consensus_bounds`, `dcGradIter_lyapunov_quadratic_bound`, `dcGradIter_l2PartialNorm_bdd` |
| [`Convergence.lean`](Papers/arxiv_2309_12235/Convergence.lean) | Section IV & Appendices B–C (`convergence_analysis.tex`, `appendix.tex`) | `dcGradIter_agreement_frobenius`, `dcGradIter_agreement_spectralNorm`, `dcGradIter_agreement_perAgent`, `dcGradIter_agreement_constStep`, `dcGradIter_bounded_rowMeanVec`, `dcGradIter_objective_convergence`, `dcGradIter_exists_subseq_minimizer`, `dcGradIter_tendsto_unique_minimizer`, `dcGradIter_tendsto_consensusViolation_s_zero_iff`, `dcGradIter_non_vacuity_witness` |
| [`ErrataAgreementAndSteps.lean`](Papers/arxiv_2309_12235/ErrataAgreementAndSteps.lean) | Section IV & Appendix B (`## Formalization Notes` Items 2–4) | `appendix_a1_formula_pos`, `hetQuadObj`, `not_tendsto_consensusViolation_s_avgMatrix`, `inconsistent_agreement_claims_heterogeneous`, `inconsistent_agreement_claims_metropolis`, `homQuadObj`, `not_converges_large_stepsize`, `hetBetaVec`, `heterogeneous_beta_inconsistent_agreement`, `heterogeneous_beta_fixedPoint_bias` |
| [`ErrataSpectralBound.lean`](Papers/arxiv_2309_12235/ErrataSpectralBound.lean) | Section IV & Appendix A (`## Formalization Notes` Item 1) | `spectralNorm_lemma1_bound3_counterexample_N8`, `spectralNorm_lemma1_bound3_counterexample` |
| [`../arxiv_2309_12235.lean`](Papers/arxiv_2309_12235/) | Root umbrella module | Re-exports all seven modules above |
