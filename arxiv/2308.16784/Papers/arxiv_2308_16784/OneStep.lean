module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuigen Liu, Sebastian Reich, and Xin T. Tong, "Dropout ensemble Kalman inversion for high
dimensional inverse problems", arXiv:2308.16784, https://arxiv.org/abs/2308.16784 (published in
SIAM J. Numer. Anal., 2025, https://doi.org/10.1137/23m159860x). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2308_16784.EnsembleCollapse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2308_16784.LinearizationError
import Papers.arxiv_2308_16784.MatrixAnalysis
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# One-Step Analysis for Dropout Ensemble Kalman Inversion

Formalization of the convergence parameters, canonical dropout mask space and filtration, and the
repaired one-step expected descent inequality (Lemma 3.2 and Appendix A.2) from Shuigen Liu,
Sebastian Reich, and Xin T. Tong, *Dropout ensemble Kalman inversion for high dimensional inverse
problems* (`arXiv:2308.16784`, SIAM J. Numer. Anal., 2025).

## Main declarations

- Convergence parameters and canonical dropout probability space:
  `Papers.arxiv_2308_16784.beta0`, `Papers.arxiv_2308_16784.beta0_def`,
  `Papers.arxiv_2308_16784.beta0_nonneg`, `Papers.arxiv_2308_16784.beta0_pos`,
  `Papers.arxiv_2308_16784.deltaN`, `Papers.arxiv_2308_16784.deltaN_def`,
  `Papers.arxiv_2308_16784.deltaN_nonneg`, `Papers.arxiv_2308_16784.deltaN_mono`,
  `Papers.arxiv_2308_16784.deltaCollapse`, `Papers.arxiv_2308_16784.deltaCollapse_def`,
  `Papers.arxiv_2308_16784.deltaCollapse_pos`, `Papers.arxiv_2308_16784.deltaCollapse_lt_one`,
  `Papers.arxiv_2308_16784.constC1`, `Papers.arxiv_2308_16784.constC1_def`,
  `Papers.arxiv_2308_16784.constC1_nonneg`, `Papers.arxiv_2308_16784.betaRate`,
  `Papers.arxiv_2308_16784.betaRate_def`, `Papers.arxiv_2308_16784.betaRate_pos`,
  `Papers.arxiv_2308_16784.betaRate_lt_one`,
  `Papers.arxiv_2308_16784.deltaCollapse_lt_one_sub_betaRate`,
  `Papers.arxiv_2308_16784.warmupSteps`, `Papers.arxiv_2308_16784.warmupSteps_def`,
  `Papers.arxiv_2308_16784.constC1_mul_delta_pow_le_beta0`,
  `Papers.arxiv_2308_16784.constC2`, `Papers.arxiv_2308_16784.constC2_def`,
  `Papers.arxiv_2308_16784.constC2_nonneg`, `Papers.arxiv_2308_16784.dekiMaskSpace`,
  `Papers.arxiv_2308_16784.dekiMaskSpace_def`, `Papers.arxiv_2308_16784.dekiFiltration`,
  `Papers.arxiv_2308_16784.dekiFiltration_def`,
  `Papers.arxiv_2308_16784.ae_dekiMaskSpace_abs_le_one`,
  `Papers.arxiv_2308_16784.loss_dekiMeanSeq_aeStrong_integrable`.
- Repaired one-step analysis (Lemma 3.2):
  `Papers.arxiv_2308_16784.one_step_gaussNewton_expected_descent`,
  `Papers.arxiv_2308_16784.one_step_expected_loss_le`,
  `Papers.arxiv_2308_16784.condExp_loss_dekiMeanSeq_succ_le`.

## Source correspondence

From `DEKI.tex` (`arXiv:2308.16784`):
- Section 3.3 (`\label{eq:Ada_step}`, lines 465–545)
  and Appendix A.2 (`\label{app:onestep}`,
  lines 861–982).

## Formalization Notes

- Lemma 3.2 (`\label{lem:onestep}`, lines 493–508): the proof uses `M`-Lipschitzness of `H`
  (`∀ u, ‖fderiv ℝ H u‖ ≤ M`), whereas Assumptions 3.1 (`\label{asm:main}`, lines 262–289) impose
  `M` only on the truncated linearizations `H_n`. `one_step_expected_loss_le` and
  `condExp_loss_dekiMeanSeq_succ_le` establish the repaired statement under
  `∀ u, ‖fderiv ℝ H u‖ ≤ M` (see `not_lem_onestep_without_lipschitz` in `OneStepCounterexample.lean`
  for the counterexample without `M`-Lipschitzness).
- Proof of Lemma 3.2 (line 954): `\tilde{h}_n \le \mu \|\tilde{C}_n^{uu}\|^{-1}` reverses the
  inequality implied by `\|\tilde{C}_n^{uu}\| \le \|C_n^{uu}\|`, whereas line 961 uses
  `\tilde{h}_n \|\tilde{C}_n^{uu}\|^{3/2} \le \mu \|\tilde{C}_n^{uu}\|^{1/2}`, which holds.
-/

@[expose] public section

namespace Papers.arxiv_2308_16784

open Filter MeasureTheory Finset ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace unitInterval

/-! ### 1. Convergence Parameters, Warm-up Threshold, and Canonical Mask Space -/

section Parameters

/-- One-step Gauss–Newton contraction constant `β₀`. -/
noncomputable def beta0 {d_u : ℕ} [NeZero d_u] (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M c μ : ℝ) (p : unitInterval) : ℝ :=
  c * (p : ℝ) * (1 - (p : ℝ)) * (condUpperBound C₀ hC₀ hr γ M)⁻¹ *
    (Finset.univ.inf' Finset.univ_nonempty
      fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) *
    (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2))

lemma beta0_def {d_u : ℕ} [NeZero d_u] (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M c μ : ℝ) (p : unitInterval) :
    beta0 C₀ hC₀ hr γ M c μ p =
      c * (p : ℝ) * (1 - (p : ℝ)) * (condUpperBound C₀ hC₀ hr γ M)⁻¹ *
        (Finset.univ.inf' Finset.univ_nonempty
          fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) *
        (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2)) := rfl

/-- Nonnegativity of `beta0` when `0 ≤ c` and `0 ≤ μ`. -/
theorem beta0_nonneg {d_u : ℕ} [NeZero d_u] (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M : ℝ) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (p : unitInterval) : 0 ≤ beta0 C₀ hC₀ hr γ M c μ p := by
  rw [beta0_def]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hK : 0 < condUpperBound C₀ hC₀ hr γ M := condUpperBound_pos C₀ hC₀ hr γ M
  have hP : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
      fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun s _ ↦ (projMatrix_diag_mem_Icc _ s).1
  positivity

/-- Strict positivity of `beta0` under `0 < c`, `0 < μ`, `p ∈ (0, 1)`, and positive minimum
projector diagonal. -/
theorem beta0_pos {d_u : ℕ} [NeZero d_u] {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ}
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M : ℝ) {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hP : 0 < Finset.univ.inf' Finset.univ_nonempty
      fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) :
    0 < beta0 C₀ hC₀ hr γ M c μ p := by
  rw [beta0_def]
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hK : 0 < condUpperBound C₀ hC₀ hr γ M := condUpperBound_pos C₀ hC₀ hr γ M
  positivity

/-- Linearization residual constant `Δ_n` as a function of `‖C_n‖`. -/
noncomputable def deltaN (J : ℕ) (Hbound M L μ Cnorm : ℝ) : ℝ :=
  let C : ℝ := ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound
  2 * C * μ * (M + L * Real.sqrt μ) * Real.sqrt Cnorm + L * C ^ 2 * μ ^ 2 * Cnorm

lemma deltaN_def (J : ℕ) (Hbound M L μ Cnorm : ℝ) :
    deltaN J Hbound M L μ Cnorm =
      2 * (((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound) * μ * (M + L * Real.sqrt μ) *
        Real.sqrt Cnorm +
      L * (((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound) ^ 2 * μ ^ 2 * Cnorm := rfl

/-- Nonnegativity of `deltaN` under standard parameter sign assumptions. -/
theorem deltaN_nonneg {J : ℕ} (hJ : 2 ≤ J) {Hbound M L μ Cnorm : ℝ} (hH : 0 ≤ Hbound)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hC : 0 ≤ Cnorm) :
    0 ≤ deltaN J Hbound M L μ Cnorm := by
  rw [deltaN_def]
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  positivity

/-- Monotonicity of `deltaN` in the covariance operator norm argument `Cnorm`. -/
theorem deltaN_mono {J : ℕ} (hJ : 2 ≤ J) {Hbound M L μ C₁ C₂ : ℝ} (hH : 0 ≤ Hbound)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hC₁₂ : C₁ ≤ C₂) :
    deltaN J Hbound M L μ C₁ ≤ deltaN J Hbound M L μ C₂ := by
  rw [deltaN_def, deltaN_def]
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have hsqrt : Real.sqrt C₁ ≤ Real.sqrt C₂ := Real.sqrt_le_sqrt hC₁₂
  gcongr

/-- Ensemble covariance collapse contraction factor `δ = (1 + γ² θ)⁻¹`. -/
noncomputable def deltaCollapse (γ θ : ℝ) : ℝ := (1 + γ ^ 2 * θ)⁻¹

lemma deltaCollapse_def (γ θ : ℝ) : deltaCollapse γ θ = (1 + γ ^ 2 * θ)⁻¹ := rfl

/-- Strict positivity of `deltaCollapse γ θ` for `0 ≤ θ`. -/
theorem deltaCollapse_pos (γ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : 0 < deltaCollapse γ θ := by
  rw [deltaCollapse_def]; positivity

/-- `deltaCollapse γ θ < 1` whenever `γ ≠ 0` and `0 < θ`. -/
theorem deltaCollapse_lt_one {γ θ : ℝ} (hγ : γ ≠ 0) (hθ : 0 < θ) :
    deltaCollapse γ θ < 1 := by
  rw [deltaCollapse_def]
  have hpos : 0 < γ ^ 2 * θ := mul_pos (sq_pos_of_ne_zero hγ) hθ
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Initial linearization error constant `C₁ = Δ₀`. -/
noncomputable def constC1 (J : ℕ) (Hbound M L μ C0norm : ℝ) : ℝ :=
  deltaN J Hbound M L μ C0norm

lemma constC1_def (J : ℕ) (Hbound M L μ C0norm : ℝ) :
    constC1 J Hbound M L μ C0norm = deltaN J Hbound M L μ C0norm := rfl

/-- Nonnegativity of `constC1`. -/
theorem constC1_nonneg {J : ℕ} (hJ : 2 ≤ J) {Hbound M L μ C0norm : ℝ} (hH : 0 ≤ Hbound)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hC : 0 ≤ C0norm) :
    0 ≤ constC1 J Hbound M L μ C0norm :=
  deltaN_nonneg hJ hH hM hL hμ hC

/-- Effective exponential convergence rate `β = min β₀ (γ² θ / (2 (1 + γ² θ)))`. -/
noncomputable def betaRate {d_u : ℕ} [NeZero d_u] (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M c θ μ : ℝ) (p : unitInterval) : ℝ :=
  min (beta0 C₀ hC₀ hr γ M c μ p) (γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ)))

lemma betaRate_def {d_u : ℕ} [NeZero d_u] (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M c θ μ : ℝ) (p : unitInterval) :
    betaRate C₀ hC₀ hr γ M c θ μ p =
      min (beta0 C₀ hC₀ hr γ M c μ p) (γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ))) := rfl

/-- Strict positivity of `betaRate` under positivity of `γ`, `θ`, and `beta0`. -/
theorem betaRate_pos {d_u : ℕ} [NeZero d_u] {C₀ : Matrix (Fin d_u) (Fin d_u) ℝ}
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) {γ M c θ μ : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hθ : 0 < θ) (hμ : 0 < μ) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hP : 0 < Finset.univ.inf' Finset.univ_nonempty
      fun s ↦ projMatrix (LinearMap.range C₀.toEuclideanLin) s s) :
    0 < betaRate C₀ hC₀ hr γ M c θ μ p :=
  lt_min (beta0_pos hC₀ hr γ M hc hμ hp0 hp1 hP) (by positivity)

/-- Upper bound `betaRate < 1` for `0 ≤ θ`. -/
theorem betaRate_lt_one {d_u : ℕ} [NeZero d_u] (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) (γ M c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (μ : ℝ)
    (p : unitInterval) : betaRate C₀ hC₀ hr γ M c θ μ p < 1 := by
  rw [betaRate_def]
  have hhalf : γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- Spectral gap inequality `deltaCollapse γ θ < 1 - betaRate ...` needed to sum the
linearization error series. -/
theorem deltaCollapse_lt_one_sub_betaRate {d_u : ℕ} [NeZero d_u] (C₀ : Matrix (Fin d_u) (Fin d_u) ℝ)
    (hC₀ : C₀.PosSemidef) (hr : 0 < C₀.rank) {γ : ℝ} (hγ : γ ≠ 0) (M c : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (μ : ℝ) (p : unitInterval) :
    deltaCollapse γ θ < 1 - betaRate C₀ hC₀ hr γ M c θ μ p := by
  have hle : betaRate C₀ hC₀ hr γ M c θ μ p ≤ γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ)) :=
    min_le_right _ _
  have hid : 1 - deltaCollapse γ θ = γ ^ 2 * θ / (1 + γ ^ 2 * θ) := by
    rw [deltaCollapse_def]
    have hden : (1 + γ ^ 2 * θ) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hpos : 0 < γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ)) := by positivity
  have hhalf : γ ^ 2 * θ / (2 * (1 + γ ^ 2 * θ)) < γ ^ 2 * θ / (1 + γ ^ 2 * θ) := by
    have h1 : 0 < γ ^ 2 * θ := mul_pos (sq_pos_of_ne_zero hγ) hθ
    have h2 : 0 < 1 + γ ^ 2 * θ := by positivity
    rw [div_lt_div_iff₀ (by positivity) h2]
    nlinarith
  linarith

/-- Explicit warm-up step threshold `n₀ = ⌈log(β₀⁻¹ C₁) / log(δ⁻¹)⌉₊`. -/
noncomputable def warmupSteps (β₀ C₁ δ : ℝ) : ℕ :=
  Int.toNat ⌈Real.log (β₀⁻¹ * C₁) / Real.log δ⁻¹⌉

lemma warmupSteps_def (β₀ C₁ δ : ℝ) :
    warmupSteps β₀ C₁ δ = Int.toNat ⌈Real.log (β₀⁻¹ * C₁) / Real.log δ⁻¹⌉ := rfl

/-- Warm-up threshold property: for `n ≥ warmupSteps β₀ C₁ δ`, `C₁ * δ ^ n ≤ β₀`. -/
theorem constC1_mul_delta_pow_le_beta0 {β₀ C₁ δ : ℝ} (hβ : 0 < β₀) (hC₁ : 0 ≤ C₁)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {n : ℕ} (hn : warmupSteps β₀ C₁ δ ≤ n) :
    C₁ * δ ^ n ≤ β₀ := by
  rcases eq_or_lt_of_le hC₁ with rfl | hC₁_pos
  · simpa using hβ.le
  · have hδinv_gt : 1 < δ⁻¹ := (one_lt_inv₀ hδ₀).mpr hδ₁
    have hlog_pos : 0 < Real.log δ⁻¹ := Real.log_pos hδinv_gt
    have hn_real : Real.log (β₀⁻¹ * C₁) / Real.log δ⁻¹ ≤ (n : ℝ) := by
      have hceil : ⌈Real.log (β₀⁻¹ * C₁) / Real.log δ⁻¹⌉ ≤ (n : ℤ) := by
        have h1 : Int.toNat ⌈Real.log (β₀⁻¹ * C₁) / Real.log δ⁻¹⌉ ≤ n := hn
        omega
      exact (Int.le_ceil _).trans (by exact_mod_cast hceil)
    have hmul : Real.log (β₀⁻¹ * C₁) ≤ (n : ℝ) * Real.log δ⁻¹ :=
      (div_le_iff₀ hlog_pos).mp hn_real
    have hexp : β₀⁻¹ * C₁ ≤ (δ⁻¹) ^ n := by
      have harg : 0 < β₀⁻¹ * C₁ := by positivity
      calc β₀⁻¹ * C₁ = Real.exp (Real.log (β₀⁻¹ * C₁)) := (Real.exp_log harg).symm
        _ ≤ Real.exp ((n : ℝ) * Real.log δ⁻¹) := Real.exp_le_exp.mpr hmul
        _ = (δ⁻¹) ^ n := by
            rw [← Real.rpow_natCast δ⁻¹ n, Real.rpow_def_of_pos (by positivity), mul_comm]
    calc C₁ * δ ^ n = β₀ * (β₀⁻¹ * C₁) * δ ^ n := by
          rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
      _ ≤ β₀ * ((δ⁻¹) ^ n) * δ ^ n := by gcongr
      _ = β₀ * ((δ⁻¹ * δ) ^ n) := by rw [mul_assoc, ← mul_pow]
      _ = β₀ := by rw [inv_mul_cancel₀ hδ₀.ne', one_pow, mul_one]

/-- Additive steady-state bias constant `C₂ = (1 - β) ^ n₀ * C₁ * l_min / (1 - β - δ)`. -/
noncomputable def constC2 (β δ C₁ lMin : ℝ) (n₀ : ℕ) : ℝ :=
  (1 - β) ^ n₀ * C₁ * lMin / (1 - β - δ)

lemma constC2_def (β δ C₁ lMin : ℝ) (n₀ : ℕ) :
    constC2 β δ C₁ lMin n₀ = (1 - β) ^ n₀ * C₁ * lMin / (1 - β - δ) := rfl

/-- Nonnegativity of `constC2` under `β ≤ 1`, `δ < 1 - β`, `0 ≤ C₁`, and `0 ≤ lMin`. -/
theorem constC2_nonneg {β δ C₁ lMin : ℝ} (hβ : β ≤ 1) (hgap : δ < 1 - β) (hC₁ : 0 ≤ C₁)
    (hl : 0 ≤ lMin) (n₀ : ℕ) : 0 ≤ constC2 β δ C₁ lMin n₀ := by
  rw [constC2_def]
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ
  have h2 : 0 < 1 - β - δ := sub_pos.mpr hgap
  positivity

/-- Canonical probability measure on sequential dropout masks `ℕ → Fin d_u → ℝ` with i.i.d.
`bernoulliMaskMeasure d_u p` coordinates. -/
noncomputable def dekiMaskSpace (d_u : ℕ) (p : unitInterval) : Measure (ℕ → Fin d_u → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMaskMeasure d_u p)

lemma dekiMaskSpace_def (d_u : ℕ) (p : unitInterval) :
    dekiMaskSpace d_u p = Measure.infinitePi (fun _ : ℕ ↦ bernoulliMaskMeasure d_u p) := rfl

/-- `dekiMaskSpace d_u p` is a probability measure. -/
instance instIsProbabilityMeasureDekiMaskSpace (d_u : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (dekiMaskSpace d_u p) := by
  rw [dekiMaskSpace_def]; infer_instance

/-- Canonical filtration `ℱ_n = σ(ρ_0, ..., ρ_{n-1})` on `ℕ → Fin d_u → ℝ`. -/
def dekiFiltration (d_u : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin d_u → ℝ)) where
  seq n := MeasurableSpace.comap (fun (ρ : ℕ → Fin d_u → ℝ) (k : Fin n) ↦ ρ k.1)
    (MeasurableSpace.pi : MeasurableSpace (Fin n → Fin d_u → ℝ))
  mono' m n hmn := by
    let proj : (Fin n → Fin d_u → ℝ) → (Fin m → Fin d_u → ℝ) :=
      fun f k ↦ f ⟨k.1, lt_of_lt_of_le k.2 hmn⟩
    have hproj : Measurable proj := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
    have h1 : @Measurable (ℕ → Fin d_u → ℝ) (Fin n → Fin d_u → ℝ)
        (MeasurableSpace.comap (fun (ρ : ℕ → Fin d_u → ℝ) (k : Fin n) ↦ ρ k.1)
          (MeasurableSpace.pi : MeasurableSpace (Fin n → Fin d_u → ℝ)))
        MeasurableSpace.pi (fun ρ k ↦ ρ k.1) :=
      @Measurable.of_comap_le _ _ _ MeasurableSpace.pi _ le_rfl
    exact (hproj.comp h1).comap_le
  le' n := (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1).comap_le

lemma dekiFiltration_def (d_u : ℕ) (n : ℕ) :
    dekiFiltration d_u n =
      MeasurableSpace.comap (fun (ρ : ℕ → Fin d_u → ℝ) (k : Fin n) ↦ ρ k.1)
        (MeasurableSpace.pi : MeasurableSpace (Fin n → Fin d_u → ℝ)) := rfl

end Parameters

/-! ### 2. Measurability, Integrability, and Repaired One-Step Analysis (Lemma 3.2) -/

section OneStep

private noncomputable def maskCodeToVec (d_u : ℕ) (b : Fin d_u → Bool) : Fin d_u → ℝ :=
  fun s ↦ if b s then 1 else 0

private noncomputable def zeroOneMaskFinset (d_u : ℕ) : Finset (Fin d_u → ℝ) :=
  Finset.univ.image (maskCodeToVec d_u)

private lemma ae_mem_zeroOneMaskFinset (d_u : ℕ) (p : unitInterval) :
    ∀ᵐ ρ ∂(bernoulliMaskMeasure d_u p), ρ ∈ zeroOneMaskFinset d_u := by
  filter_upwards [ae_mem_zero_one_bernoulliMaskMeasure d_u p] with ρ hρ
  classical
  refine Finset.mem_image.mpr ⟨fun s ↦ decide (ρ s = 1), Finset.mem_univ _, ?_⟩
  ext s
  rcases hρ s with hs | hs <;> simp [maskCodeToVec, hs]

private lemma integrable_of_bernoulliMaskMeasure {d_u : ℕ} (p : unitInterval)
    (f : (Fin d_u → ℝ) → ℝ) : Integrable f (bernoulliMaskMeasure d_u p) := by
  classical
  let S := zeroOneMaskFinset d_u
  let f₀ : (Fin d_u → ℝ) → ℝ := fun ρ ↦ ∑ x ∈ S, Set.indicator {x} (fun _ ↦ f x) ρ
  have hf₀_int : Integrable f₀ (bernoulliMaskMeasure d_u p) :=
    integrable_finsetSum S fun x _ ↦
      (integrable_const (f x)).indicator (measurableSet_singleton x)
  refine hf₀_int.congr ?_
  filter_upwards [ae_mem_zeroOneMaskFinset d_u p] with ρ hρ
  dsimp [f₀]
  refine (Finset.sum_eq_single_of_mem ρ hρ fun y _ hy ↦ ?_).trans (by simp)
  exact Set.indicator_of_notMem (by simp [hy.symm]) _

private noncomputable def prefixFinset (n d_u : ℕ) : Finset (Fin n → Fin d_u → ℝ) :=
  Finset.univ.image (fun c : Fin n → Fin d_u → Bool ↦ fun k ↦ maskCodeToVec d_u (c k))

private noncomputable def prefixExtend {d_u : ℕ} (n : ℕ) (y : Fin n → Fin d_u → ℝ) :
    ℕ → Fin d_u → ℝ :=
  fun k ↦ if hk : k < n then y ⟨k, hk⟩ else 0

private lemma map_eval_dekiMaskSpace (d_u : ℕ) (p : unitInterval) (k : ℕ) :
    (dekiMaskSpace d_u p).map (fun (ω : ℕ → Fin d_u → ℝ) ↦ ω k) = bernoulliMaskMeasure d_u p := by
  rw [dekiMaskSpace_def, Measure.infinitePi_map_eval]

private lemma qmp_eval_dekiMaskSpace (d_u : ℕ) (p : unitInterval) (k : ℕ) :
    QuasiMeasurePreserving (fun ω : ℕ → Fin d_u → ℝ ↦ ω k)
      (dekiMaskSpace d_u p) (bernoulliMaskMeasure d_u p) := by
  have hmap := map_eval_dekiMaskSpace d_u p k
  have hk : Measurable (fun ω : ℕ → Fin d_u → ℝ ↦ ω k) := measurable_pi_apply k
  have hqmp := hk.quasiMeasurePreserving (dekiMaskSpace d_u p)
  rwa [hmap] at hqmp

private lemma ae_prefix_mem_prefixFinset (d_u : ℕ) (p : unitInterval) (n : ℕ) :
    ∀ᵐ ω ∂(dekiMaskSpace d_u p), (fun k : Fin n ↦ ω k.1) ∈ prefixFinset n d_u := by
  classical
  have hcoord : ∀ k : Fin n, ∀ᵐ ω ∂(dekiMaskSpace d_u p), ω k.1 ∈ zeroOneMaskFinset d_u :=
    fun k ↦ (qmp_eval_dekiMaskSpace d_u p k.1).ae (ae_mem_zeroOneMaskFinset d_u p)
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with ω hω
  refine Finset.mem_image.mpr ⟨fun k s ↦ decide (ω k.1 s = 1), Finset.mem_univ _, ?_⟩
  ext k s
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hω k)
  have h01 : ω k.1 s = 0 ∨ ω k.1 s = 1 := by
    have hs := congrFun hb s
    by_cases hbs : b s <;> simp [maskCodeToVec, hbs] at hs <;> simp [hs]
  rcases h01 with h_zero | h_one
  · simp [maskCodeToVec, h_zero]
  · simp [maskCodeToVec, h_one]

private lemma ae_eval_mem_zeroOneMaskFinset (d_u : ℕ) (p : unitInterval) (n : ℕ) :
    ∀ᵐ ω ∂(dekiMaskSpace d_u p), ω n ∈ zeroOneMaskFinset d_u :=
  (qmp_eval_dekiMaskSpace d_u p n).ae (ae_mem_zeroOneMaskFinset d_u p)

/-- Almost-sure `|ω k s| ≤ 1` bound for coordinates of `dekiMaskSpace d_u p`. -/
lemma ae_dekiMaskSpace_abs_le_one (d_u : ℕ) (p : unitInterval) (k : ℕ) :
    ∀ᵐ ω ∂(dekiMaskSpace d_u p), ∀ s : Fin d_u, |ω k s| ≤ 1 :=
  (qmp_eval_dekiMaskSpace d_u p k).ae (ae_abs_le_one_bernoulliMaskMeasure d_u p)

private lemma aeStrong_and_integrable_of_prefix {d_u : ℕ} (p : unitInterval) (n : ℕ)
    (g : (Fin n → Fin d_u → ℝ) → ℝ) :
    AEStronglyMeasurable[dekiFiltration d_u n] (fun ω ↦ g (fun k : Fin n ↦ ω k.1))
        (dekiMaskSpace d_u p) ∧
      Integrable (fun ω ↦ g (fun k : Fin n ↦ ω k.1)) (dekiMaskSpace d_u p) := by
  classical
  let S := prefixFinset n d_u
  let g₀ : (Fin n → Fin d_u → ℝ) → ℝ := fun y ↦ ∑ z ∈ S, Set.indicator {z} (fun _ ↦ g z) y
  have hg₀_meas : StronglyMeasurable g₀ :=
    Finset.stronglyMeasurable_fun_sum S fun y _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton y)
  have hπ_meas : Measurable[dekiFiltration d_u n]
      (fun (ω : ℕ → Fin d_u → ℝ) (k : Fin n) ↦ ω k.1) := by
    rw [dekiFiltration_def]
    exact Measurable.of_comap_le le_rfl
  have hg₀_comp_meas : StronglyMeasurable[dekiFiltration d_u n]
      (fun ω ↦ g₀ (fun k : Fin n ↦ ω k.1)) := hg₀_meas.comp_measurable hπ_meas
  have hae : (fun ω ↦ g (fun k : Fin n ↦ ω k.1)) =ᵐ[dekiMaskSpace d_u p]
      fun ω ↦ g₀ (fun k : Fin n ↦ ω k.1) := by
    filter_upwards [ae_prefix_mem_prefixFinset d_u p n] with ω hω
    dsimp [g₀]
    have hsum := Finset.sum_eq_single_of_mem (fun k : Fin n ↦ ω k.1) hω
      (f := fun z ↦ Set.indicator {z} (fun _ ↦ g z) (fun k : Fin n ↦ ω k.1))
      fun y _ hy ↦ Set.indicator_of_notMem (by simp [hy.symm]) _
    have hind : Set.indicator {fun k : Fin n ↦ ω k.1} (fun _ ↦ g (fun k : Fin n ↦ ω k.1))
        (fun k : Fin n ↦ ω k.1) = g (fun k : Fin n ↦ ω k.1) := by simp
    exact hind.symm.trans hsum.symm
  have hg₀_int : Integrable (fun ω ↦ g₀ (fun k : Fin n ↦ ω k.1)) (dekiMaskSpace d_u p) := by
    refine integrable_finsetSum S fun y _ ↦ ?_
    have hmeas : MeasurableSet {z : ℕ → Fin d_u → ℝ | (fun k : Fin n ↦ z k.1) ∈ ({y} : Set _)} :=
      (hπ_meas.mono ((dekiFiltration d_u).le n) le_rfl) (measurableSet_singleton y)
    have heq : (fun ω : ℕ → Fin d_u → ℝ ↦ Set.indicator {y} (fun _ ↦ g y) (fun k ↦ ω k.1)) =
        Set.indicator {z | (fun k : Fin n ↦ z k.1) ∈ ({y} : Set _)} (fun _ ↦ g y) := by
      ext ω; simp [Set.indicator]
    rw [heq]
    exact (integrable_const (g y)).indicator hmeas
  exact ⟨hg₀_comp_meas.aestronglyMeasurable.congr hae.symm, hg₀_int.congr hae.symm⟩

/-- Adaptedness and integrability of `ω ↦ loss H z (dekiMeanSeq ... ω n) - lMin` with respect to
`dekiFiltration d_u n` and `dekiMaskSpace d_u p`. -/
lemma loss_dekiMeanSeq_aeStrong_integrable {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (z : EuclideanSpace ℝ (Fin d_z))
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ μ : ℝ) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (p : unitInterval) (lMin : ℝ) (n : ℕ) :
    AEStronglyMeasurable[dekiFiltration d_u n]
        (fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin)
        (dekiMaskSpace d_u p) ∧
      Integrable (fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin)
        (dekiMaskSpace d_u p) := by
  let g : (Fin n → Fin d_u → ℝ) → ℝ :=
    fun y ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ (prefixExtend n y) n) - lMin
  have hfac : (fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin) =
      fun ω ↦ g (fun k : Fin n ↦ ω k.1) := by
    ext ω
    dsimp [g]
    rw [dekiMeanSeq_eq_of_prefix H z Hlin θ μ uBar₀ τ₀
      (ρ₁ := ω) (ρ₂ := prefixExtend n (fun k : Fin n ↦ ω k.1))
      fun k hk ↦ by simp [prefixExtend, hk]]
  rw [hfac]
  exact aeStrong_and_integrable_of_prefix p n g

private lemma condExp_loss_dekiMeanSeq_succ_eq_integral {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (z : EuclideanSpace ℝ (Fin d_z))
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ μ : ℝ) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (p : unitInterval) (lMin : ℝ) (n : ℕ) :
    let ν := dekiMaskSpace d_u p
    let τ := dekiDevSeq Hlin θ τ₀ n
    ν[fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω (n + 1)) - lMin |
        dekiFiltration d_u n] =ᵐ[ν]
      fun ω ↦ ∫ ρₙ, (loss H z (dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹)
        (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) τ ρₙ) - lMin) ∂(bernoulliMaskMeasure d_u p) := by
  classical
  intro ν τ
  let X : (ℕ → Fin d_u → ℝ) → (Fin n → Fin d_u → ℝ) := fun ω k ↦ ω k.1
  let Y : (ℕ → Fin d_u → ℝ) → (Fin d_u → ℝ) := fun ω ↦ ω n
  let stepFn : (Fin n → Fin d_u → ℝ) × (Fin d_u → ℝ) → ℝ := fun q ↦
    loss H z (dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹)
      (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ (prefixExtend n q.1) n) τ q.2) - lMin
  let Sprod := prefixFinset n d_u ×ˢ zeroOneMaskFinset d_u
  let stepFn₀ : (Fin n → Fin d_u → ℝ) × (Fin d_u → ℝ) → ℝ :=
    fun q ↦ ∑ q' ∈ Sprod, Set.indicator {q'} (fun _ ↦ stepFn q') q
  have hstep₀_meas : StronglyMeasurable stepFn₀ :=
    Finset.stronglyMeasurable_fun_sum Sprod fun q _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton q)
  have hX_meas : Measurable[dekiFiltration d_u n] X := by
    rw [dekiFiltration_def]
    exact Measurable.of_comap_le le_rfl
  have hY_meas : Measurable Y := measurable_pi_apply n
  have hind : Indep (MeasurableSpace.comap Y MeasurableSpace.pi) (dekiFiltration d_u n) ν := by
    have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Fin d_u → ℝ) ↦ ω i) ν :=
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ bernoulliMaskMeasure d_u p)
    have hind_fun : IndepFun Y X ν :=
      (hi.indepFun_prefix (fun i ↦ measurable_pi_apply i) n).symm
    rw [dekiFiltration_def]
    exact hind_fun
  have hmapY : ν.map Y = bernoulliMaskMeasure d_u p := by
    dsimp [ν]
    rw [dekiMaskSpace_def, Measure.infinitePi_map_eval]
  have hsucc_eq : (fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω (n + 1)) - lMin) =
      fun ω ↦ stepFn (X ω, Y ω) := by
    ext ω
    rw [dekiMeanSeq_succ]
    dsimp [stepFn, X, Y, τ]
    rw [dekiMeanSeq_eq_of_prefix H z Hlin θ μ uBar₀ τ₀
      (ρ₁ := ω) (ρ₂ := prefixExtend n (X ω)) fun k hk ↦ by simp [prefixExtend, X, hk]]
  have hae_step : (fun ω ↦ stepFn (X ω, Y ω)) =ᵐ[ν] fun ω ↦ stepFn₀ (X ω, Y ω) := by
    filter_upwards [ae_prefix_mem_prefixFinset d_u p n,
      ae_eval_mem_zeroOneMaskFinset d_u p n] with ω hXω hYω
    dsimp [stepFn₀]
    have hmem : (X ω, Y ω) ∈ Sprod := Finset.mem_product.mpr ⟨hXω, hYω⟩
    have hsum := Finset.sum_eq_single_of_mem (X ω, Y ω) hmem
      (f := fun q ↦ Set.indicator {q} (fun _ ↦ stepFn q) (X ω, Y ω))
      fun q _ hq ↦ Set.indicator_of_notMem (by simp [hq.symm]) _
    have hind : Set.indicator {(X ω, Y ω)} (fun _ ↦ stepFn (X ω, Y ω)) (X ω, Y ω) =
        stepFn (X ω, Y ω) := by simp
    exact hind.symm.trans hsum.symm
  have hstep₀_int : Integrable (fun ω ↦ stepFn₀ (X ω, Y ω)) ν := by
    refine integrable_finsetSum Sprod fun q _ ↦ ?_
    have hXY : Measurable (fun ω ↦ (X ω, Y ω)) :=
      (hX_meas.mono ((dekiFiltration d_u).le n) le_rfl).prodMk hY_meas
    have hmeas : MeasurableSet {ω | (X ω, Y ω) ∈ ({q} : Set _)} :=
      hXY (measurableSet_singleton q)
    have heq : (fun ω ↦ Set.indicator {q} (fun _ ↦ stepFn q) (X ω, Y ω)) =
        Set.indicator {ω | (X ω, Y ω) ∈ ({q} : Set _)} (fun _ ↦ stepFn q) := by
      ext ω; simp [Set.indicator]
    rw [heq]
    exact (integrable_const (stepFn q)).indicator hmeas
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((dekiFiltration d_u).le n) hX_meas hY_meas hind hstep₀_meas hstep₀_int
  rw [hsucc_eq]
  refine (condExp_congr_ae hae_step).trans (hce.trans ?_)
  rw [hmapY]
  filter_upwards [ae_prefix_mem_prefixFinset d_u p n] with ω hXω
  have heq_mean : dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ (prefixExtend n (X ω)) n =
      dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n :=
    (dekiMeanSeq_eq_of_prefix H z Hlin θ μ uBar₀ τ₀
      (ρ₁ := ω) (ρ₂ := prefixExtend n (X ω)) fun k hk ↦ by simp [prefixExtend, X, hk]).symm
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_zeroOneMaskFinset d_u p] with ρₙ hρₙ
  dsimp [stepFn₀]
  have hmem : (X ω, ρₙ) ∈ Sprod := Finset.mem_product.mpr ⟨hXω, hρₙ⟩
  refine (Finset.sum_eq_single_of_mem (X ω, ρₙ) hmem fun q _ hq ↦ ?_).trans (by
    simp [stepFn, heq_mean])
  exact Set.indicator_of_notMem (by simp [hq.symm]) _

private lemma real_inner_toLp_mulVec_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, WithLp.toLp 2 (A *ᵥ y.ofLp)⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_symm_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (x y : Fin d → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  calc (A *ᵥ x) ⬝ᵥ y = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [hA]
    _ = x ⬝ᵥ (A *ᵥ y) := dotProduct_transpose_mulVec A x y

private lemma gaussNewton_quad_identity {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (hH : Differentiable ℝ H)
    (z : EuclideanSpace ℝ (Fin d_z)) {hTilde L : ℝ} (hh : 0 ≤ hTilde) (hL : 0 ≤ L)
    {τ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hstep : L * hTilde * ‖empCov τ τ‖ ≤ 1)
    {ρ : Fin d_u → ℝ} (hρ : ∀ s, |ρ s| ≤ 1) (uBar : EuclideanSpace ℝ (Fin d_u)) :
    let C := dropCovUU τ ρ
    let G := jacMatrix H uBar
    let B := hTilde • (G * C * Gᵀ)
    let uGN := gaussNewtonStep H z hTilde uBar τ ρ
    let r := z - H uBar
    ⟪gradient (loss H z) uBar, uGN - uBar⟫_ℝ + (L / 2) * ‖uGN - uBar‖ ^ 2 ≤
      - ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹ - (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2)) *ᵥ r.ofLp)⟫_ℝ := by
  intro C G B uGN r
  have hC_psd : C.PosSemidef := posSemidef_dropCovUU hJ τ ρ
  have hCt : Cᵀ = C := by simp only [C, dropCovUU_def]; exact empCov_transpose _ _
  have hB_psd : B.PosSemidef := by
    have hGCG : (G * C * Gᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC_psd.mul_mul_conjTranspose_same G
    exact hGCG.smul hh
  have hGN_diff : uGN - uBar =
      WithLp.toLp 2 ((hTilde • C * Gᵀ * (1 + B)⁻¹) *ᵥ r.ofLp) := by
    have hform := gaussNewtonStep_eq_devMatrix_form hJ H z hTilde uBar τ ρ
    dsimp only at hform
    let T := devMatrix (fun j ↦ dropVec ρ (τ j))
    have hTTt : T * Tᵀ = C := by
      dsimp [T, C, dropCovUU_def]
      exact (empCov_eq_devMatrix_mul_transpose hJ _).symm
    have hTY : T * (G * T)ᵀ = C * Gᵀ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hTTt]
    have hYY : (G * T) * (G * T)ᵀ = G * C * Gᵀ := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc G T, ← Matrix.mul_assoc T, hTTt, Matrix.mul_assoc]
    dsimp only [uGN]
    rw [hform, add_sub_cancel_left]
    change WithLp.toLp 2 ((hTilde • (T * (G * T)ᵀ) * (1 + hTilde • ((G * T) * (G * T)ᵀ))⁻¹) *ᵥ
        (z - H uBar).ofLp) = _
    rw [hTY, hYY]
    simp only [B, Matrix.smul_mul, r]
  have hgrad : gradient (loss H z) uBar = - WithLp.toLp 2 (Gᵀ *ᵥ r.ofLp) := by
    rw [gradient_loss_eq (hH uBar)]
    ext s
    have hsub : H uBar - z = -r := (neg_sub z (H uBar)).symm
    change ((jacMatrix H uBar)ᵀ *ᵥ (H uBar - z).ofLp) s = -(Gᵀ *ᵥ r.ofLp) s
    simp only [hsub, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply, G]
  have hterm1 : ⟪gradient (loss H z) uBar, uGN - uBar⟫_ℝ =
      - ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹) *ᵥ r.ofLp)⟫_ℝ := by
    rw [hgrad, hGN_diff, inner_neg_left, neg_inj,
      real_inner_toLp_mulVec_left (B * (1 + B)⁻¹) r r,
      PiLp.inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    have hdot_eq : ∑ i : Fin d_u,
        inner ℝ ((Gᵀ *ᵥ r.ofLp) i) (((hTilde • C * Gᵀ * (1 + B)⁻¹) *ᵥ r.ofLp) i) =
        (Gᵀ *ᵥ r.ofLp) ⬝ᵥ ((hTilde • C * Gᵀ * (1 + B)⁻¹) *ᵥ r.ofLp) := by
      simp [dotProduct, mul_comm]
    rw [hdot_eq, dotProduct_transpose_mulVec G r.ofLp]
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mulVec_mulVec, r]
  have hCsq : C * C ≤ ‖C‖ • C := by
    have hcont : ContinuousOn id (spectrum ℝ C) := C.finite_real_spectrum.continuousOn id
    have h2 : cfc (fun x : ℝ ↦ x ^ 2) C = C * C := by
      rw [cfc_pow_id C 2 hC_psd.isHermitian.isSelfAdjoint, sq]
    have h1 : cfc (fun x : ℝ ↦ ‖C‖ * x) C = ‖C‖ • C := by
      calc cfc (fun x : ℝ ↦ ‖C‖ * x) C
          = ‖C‖ • cfc (fun x : ℝ ↦ x) C := cfc_const_mul ‖C‖ (fun x : ℝ ↦ x) C hcont
        _ = ‖C‖ • C := by rw [cfc_id' ℝ C hC_psd.isHermitian.isSelfAdjoint]
    rw [← h2, ← h1]
    refine cfc_le_cfc_of_le_on_spectrum fun x hx ↦ ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hC_psd.nonneg hx
    have hx_le : x ≤ ‖C‖ := by
      rw [hC_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.trans_le
          ((norm_le_pi_norm _ i).trans_eq
            (Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hC_psd.isHermitian).symm))
    simpa [sq] using mul_le_mul_of_nonneg_right hx_le hx0
  let w : Fin d_z → ℝ := (1 + B)⁻¹ *ᵥ r.ofLp
  let v : Fin d_u → ℝ := Gᵀ *ᵥ w
  have huGN_norm : ‖uGN - uBar‖ ^ 2 ≤ hTilde * ‖C‖ * (w ⬝ᵥ (B *ᵥ w)) := by
    have heq : (uGN - uBar).ofLp = (hTilde • C) *ᵥ v := by
      rw [hGN_diff, WithLp.ofLp_toLp]
      simp only [v, w, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hnorm_sq : ‖uGN - uBar‖ ^ 2 = hTilde ^ 2 * (v ⬝ᵥ ((C * C) *ᵥ v)) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hdot : ∑ s : Fin d_u, ‖(uGN - uBar).ofLp s‖ ^ 2 =
          (uGN - uBar).ofLp ⬝ᵥ (uGN - uBar).ofLp := by
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hdot, heq, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_symm_mulVec hCt, Matrix.mulVec_mulVec]
      ring
    have hquad : v ⬝ᵥ ((C * C) *ᵥ v) ≤ ‖C‖ * (v ⬝ᵥ (C *ᵥ v)) := by
      have hnonneg : 0 ≤ v ⬝ᵥ ((‖C‖ • C - C * C) *ᵥ v) := by
        have hpsd := (Matrix.le_iff.mp hCsq).dotProduct_mulVec_nonneg v
        rwa [star_trivial] at hpsd
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        at hnonneg
      linarith
    have hvCw : hTilde * (v ⬝ᵥ (C *ᵥ v)) = w ⬝ᵥ (B *ᵥ w) := by
      simp only [B, v, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      calc (Gᵀ *ᵥ w) ⬝ᵥ (C *ᵥ (Gᵀ *ᵥ w))
          = w ⬝ᵥ (G *ᵥ (C *ᵥ (Gᵀ *ᵥ w))) := dotProduct_transpose_mulVec G w _
        _ = w ⬝ᵥ ((G * C * Gᵀ) *ᵥ w) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    calc ‖uGN - uBar‖ ^ 2
        = hTilde ^ 2 * (v ⬝ᵥ ((C * C) *ᵥ v)) := hnorm_sq
      _ ≤ hTilde ^ 2 * (‖C‖ * (v ⬝ᵥ (C *ᵥ v))) :=
          mul_le_mul_of_nonneg_left hquad (sq_nonneg hTilde)
      _ = hTilde * ‖C‖ * (hTilde * (v ⬝ᵥ (C *ᵥ v))) := by ring
      _ = hTilde * ‖C‖ * (w ⬝ᵥ (B *ᵥ w)) := by rw [hvCw]
  have h1B_pd : (1 + B).PosDef := by
    simpa only [one_smul] using posDef_one_add_smul_of_posSemidef hB_psd zero_le_one
  have hinv_symm : ((1 + B)⁻¹)ᵀ = (1 + B)⁻¹ := h1B_pd.inv.isHermitian.eq
  have hcomm : (1 + B)⁻¹ * B = B * (1 + B)⁻¹ := by
    let _ : Invertible (1 + B) := h1B_pd.isUnit.invertible
    have hc : (1 + B) * B = B * (1 + B) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    calc (1 + B)⁻¹ * B
        = (1 + B)⁻¹ * (B * (1 + B) * (1 + B)⁻¹) := by
            rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = (1 + B)⁻¹ * ((1 + B) * B) * (1 + B)⁻¹ := by rw [← hc]; simp only [Matrix.mul_assoc]
      _ = B * (1 + B)⁻¹ := by
            rw [← Matrix.mul_assoc (1 + B)⁻¹, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hhw : ⟪r, WithLp.toLp 2 ((B * ((1 + B)⁻¹) ^ 2) *ᵥ r.ofLp)⟫_ℝ = w ⬝ᵥ (B *ᵥ w) := by
    have hmat : (1 + B)⁻¹ * B * (1 + B)⁻¹ = B * ((1 + B)⁻¹) ^ 2 := by
      rw [hcomm, Matrix.mul_assoc, sq]
    rw [real_inner_toLp_mulVec_left, ← hmat, Matrix.mul_assoc]
    calc r.ofLp ⬝ᵥ ((1 + B)⁻¹ * (B * (1 + B)⁻¹)) *ᵥ r.ofLp
        = r.ofLp ⬝ᵥ (1 + B)⁻¹ *ᵥ ((B * (1 + B)⁻¹) *ᵥ r.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = ((1 + B)⁻¹ *ᵥ r.ofLp) ⬝ᵥ ((B * (1 + B)⁻¹) *ᵥ r.ofLp) :=
          (dotProduct_symm_mulVec hinv_symm r.ofLp _).symm
      _ = w ⬝ᵥ (B *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
  have hwBw : w ⬝ᵥ (B *ᵥ w) = ⟪r, WithLp.toLp 2 ((B * ((1 + B)⁻¹) ^ 2) *ᵥ r.ofLp)⟫_ℝ := hhw.symm
  have hwBw_nonneg : 0 ≤ w ⬝ᵥ (B *ᵥ w) := by
    have h := hB_psd.dotProduct_mulVec_nonneg w
    rwa [star_trivial] at h
  have hstep_drop : L * (hTilde * ‖C‖) ≤ 1 := by
    calc L * (hTilde * ‖C‖) ≤ L * (hTilde * ‖empCov τ τ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (l2_opNorm_dropCovUU_le τ hρ) hh) hL
      _ = L * hTilde * ‖empCov τ τ‖ := by ring
      _ ≤ 1 := hstep
  have hterm2 : (L / 2) * ‖uGN - uBar‖ ^ 2 ≤
      (1 / 2 : ℝ) * ⟪r, WithLp.toLp 2 ((B * ((1 + B)⁻¹) ^ 2) *ᵥ r.ofLp)⟫_ℝ := by
    calc (L / 2) * ‖uGN - uBar‖ ^ 2
        ≤ (L / 2) * (hTilde * ‖C‖ * (w ⬝ᵥ (B *ᵥ w))) :=
          mul_le_mul_of_nonneg_left huGN_norm (by positivity)
      _ = (1 / 2 : ℝ) * (L * (hTilde * ‖C‖)) * (w ⬝ᵥ (B *ᵥ w)) := by ring
      _ ≤ (1 / 2 : ℝ) * 1 * (w ⬝ᵥ (B *ᵥ w)) := by gcongr
      _ = (1 / 2 : ℝ) * ⟪r, WithLp.toLp 2 ((B * ((1 + B)⁻¹) ^ 2) *ᵥ r.ofLp)⟫_ℝ := by
          rw [mul_one, hwBw]
  have hcomb : - ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹) *ᵥ r.ofLp)⟫_ℝ +
      (1 / 2 : ℝ) * ⟪r, WithLp.toLp 2 ((B * ((1 + B)⁻¹) ^ 2) *ᵥ r.ofLp)⟫_ℝ =
      - ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹ - (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2)) *ᵥ r.ofLp)⟫_ℝ := by
    rw [real_inner_toLp_mulVec_left, real_inner_toLp_mulVec_left, real_inner_toLp_mulVec_left,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  linarith

private lemma psi_lower_on_Icc {a x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    ((1 + 2 * a) / (2 * (1 + a) ^ 2)) * x ≤
      x * (1 + x)⁻¹ - (1 / 2 : ℝ) * (x * ((1 + x)⁻¹) ^ 2) := by
  have ha0 : 0 ≤ a := hx0.trans hxa
  have hx1 : 0 < 1 + x := by positivity
  have ha1 : 0 < 1 + a := by positivity
  have hid : x * (1 + x)⁻¹ - (1 / 2 : ℝ) * (x * ((1 + x)⁻¹) ^ 2) =
      x * (1 + 2 * x) / (2 * (1 + x) ^ 2) := by
    field_simp [hx1.ne']
    ring
  rw [hid]
  have hdiff : x * (1 + 2 * x) / (2 * (1 + x) ^ 2) - ((1 + 2 * a) / (2 * (1 + a) ^ 2)) * x =
      x * (a - x) * (a + x + 2 * a * x) / (2 * (1 + x) ^ 2 * (1 + a) ^ 2) := by
    field_simp [hx1.ne', ha1.ne']
    ring
  have hnonneg : 0 ≤ x * (a - x) * (a + x + 2 * a * x) / (2 * (1 + x) ^ 2 * (1 + a) ^ 2) := by
    have h1 : 0 ≤ a - x := sub_nonneg.mpr hxa
    positivity
  linarith

/-- Expected one-step Gauss–Newton quadratic descent bound under Bernoulli coordinate dropout. -/
theorem one_step_gaussNewton_expected_descent {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (hH : Differentiable ℝ H)
    (z : EuclideanSpace ℝ (Fin d_z)) {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ}
    {γ M θ μ L lMin c : ℝ} (hHlin : HasBoundedLinearizations Hlin γ M)
    (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M) (hPL : SatisfiesPL (loss H z) lMin c)
    (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2) (hμ₀ : 0 ≤ μ) (hμL : μ ≤ L⁻¹) (hL : 0 < L)
    (p : unitInterval) (uBar : EuclideanSpace ℝ (Fin d_u))
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hr : 0 < (empCov τ₀ τ₀).rank) (n : ℕ) :
    let τ := dekiDevSeq Hlin θ τ₀ n
    let hTilde := μ * ‖empCov τ τ‖⁻¹
    ∫ ρ, (⟪gradient (loss H z) uBar, gaussNewtonStep H z hTilde uBar τ ρ - uBar⟫_ℝ +
        (L / 2) * ‖gaussNewtonStep H z hTilde uBar τ ρ - uBar‖ ^ 2)
        ∂(bernoulliMaskMeasure d_u p) ≤
      - (2 * beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M c μ p *
          (loss H z uBar - lMin)) := by
  intro τ hTilde
  have hC₀_ne : empCov τ₀ τ₀ ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hr
    exact lt_irrefl 0 hr
  have hCn_pos : 0 < ‖empCov τ τ‖ := l2_opNorm_empCov_dekiDevSeq_pos hJ Hlin hθ₀ hC₀_ne n
  have hh_nonneg : 0 ≤ hTilde := mul_nonneg hμ₀ (inv_nonneg.mpr (norm_nonneg _))
  have hstep_le : L * hTilde * ‖empCov τ τ‖ ≤ 1 := by
    have hcanc : hTilde * ‖empCov τ τ‖ = μ := by
      dsimp [hTilde]
      rw [mul_assoc, inv_mul_cancel₀ hCn_pos.ne', mul_one]
    rw [mul_assoc, hcanc]
    exact (mul_le_mul_of_nonneg_left hμL hL.le).trans_eq (mul_inv_cancel₀ hL.ne')
  let G := jacMatrix H uBar
  let r := z - H uBar
  let α : ℝ := (1 + 2 * (μ * M ^ 2)) / (2 * (1 + μ * M ^ 2) ^ 2)
  have hα_nonneg : 0 ≤ α := by positivity
  let lhsFn : (Fin d_u → ℝ) → ℝ := fun ρ ↦
    ⟪gradient (loss H z) uBar, gaussNewtonStep H z hTilde uBar τ ρ - uBar⟫_ℝ +
      (L / 2) * ‖gaussNewtonStep H z hTilde uBar τ ρ - uBar‖ ^ 2
  let rhsFn : (Fin d_u → ℝ) → ℝ := fun ρ ↦
    -(α * hTilde) * ⟪r, WithLp.toLp 2 ((G * dropCovUU τ ρ * Gᵀ) *ᵥ r.ofLp)⟫_ℝ
  have hpt : ∀ᵐ ρ ∂(bernoulliMaskMeasure d_u p), lhsFn ρ ≤ rhsFn ρ := by
    filter_upwards [ae_abs_le_one_bernoulliMaskMeasure d_u p] with ρ hρ
    let C := dropCovUU τ ρ
    let B := hTilde • (G * C * Gᵀ)
    have hC_psd : C.PosSemidef := posSemidef_dropCovUU hJ τ ρ
    have hB_psd : B.PosSemidef := by
      have hGCG : (G * C * Gᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hC_psd.mul_mul_conjTranspose_same G
      exact hGCG.smul hh_nonneg
    have hGnorm : ‖G‖ ≤ M := by
      rw [show G = jacMatrix H uBar from rfl, l2_opNorm_jacMatrix]
      exact hLip uBar
    have hGtnorm : ‖Gᵀ‖ ≤ M := by
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    have hCnorm : hTilde * ‖C‖ ≤ μ := by
      calc hTilde * ‖C‖ ≤ hTilde * ‖empCov τ τ‖ :=
            mul_le_mul_of_nonneg_left (l2_opNorm_dropCovUU_le τ hρ) hh_nonneg
        _ = μ := by dsimp [hTilde]; rw [mul_assoc, inv_mul_cancel₀ hCn_pos.ne', mul_one]
    have hBnorm : ‖B‖ ≤ μ * M ^ 2 := by
      have hM0 : 0 ≤ M := (norm_nonneg G).trans hGnorm
      calc ‖B‖ = hTilde * ‖G * C * Gᵀ‖ := by
            rw [show B = hTilde • (G * C * Gᵀ) from rfl, norm_smul,
              Real.norm_of_nonneg hh_nonneg]
        _ ≤ hTilde * (‖G‖ * ‖C‖ * ‖Gᵀ‖) :=
            mul_le_mul_of_nonneg_left
              ((Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)))
              hh_nonneg
        _ ≤ hTilde * (M * ‖C‖ * M) := by gcongr
        _ = (hTilde * ‖C‖) * M ^ 2 := by ring
        _ ≤ μ * M ^ 2 := mul_le_mul_of_nonneg_right hCnorm (sq_nonneg M)
    have hloew : α • B ≤ B * (1 + B)⁻¹ - (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2) := by
      have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) :=
        B.finite_real_spectrum.continuousOn f
      have hidB : cfc (fun x : ℝ ↦ α * x) B = α • B := by
        calc cfc (fun x : ℝ ↦ α * x) B
            = α • cfc (fun x : ℝ ↦ x) B := cfc_const_mul α (fun x : ℝ ↦ x) B (hcont id)
          _ = α • B := by rw [cfc_id' ℝ B hB_psd.isHermitian.isSelfAdjoint]
      have hsubB : B * (1 + B)⁻¹ - (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2) =
          cfc (fun x : ℝ ↦ x * (1 + x)⁻¹ - (1 / 2 : ℝ) * (x * ((1 + x)⁻¹) ^ 2)) B := by
        rw [← cfc_psi1_eq hB_psd, ← cfc_psi2_eq hB_psd,
          ← cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ ↦ x * ((1 + x)⁻¹) ^ 2) B (hcont _),
          ← cfc_sub (fun x : ℝ ↦ x * (1 + x)⁻¹) _ B (hcont _) (hcont _)]
      rw [← hidB, hsubB]
      refine cfc_le_cfc_of_le_on_spectrum fun x hx ↦ ?_
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB_psd.nonneg hx
      have hxB : x ≤ ‖B‖ := by
        rw [hB_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact (le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.trans_le
            ((norm_le_pi_norm _ i).trans_eq
              (Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hB_psd.isHermitian).symm))
      exact psi_lower_on_Icc hx0 (hxB.trans hBnorm)
    have hquad_le : α * ⟪r, WithLp.toLp 2 (B *ᵥ r.ofLp)⟫_ℝ ≤
        ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹ - (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2)) *ᵥ r.ofLp)⟫_ℝ := by
      have hpsd := (Matrix.le_iff.mp hloew).dotProduct_mulVec_nonneg r.ofLp
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul] at hpsd
      simp only [real_inner_toLp_mulVec_left]
      linarith
    have hgn := gaussNewton_quad_identity hJ hH z hh_nonneg hL.le hstep_le hρ uBar
    have hB_eq : ⟪r, WithLp.toLp 2 (B *ᵥ r.ofLp)⟫_ℝ =
        hTilde * ⟪r, WithLp.toLp 2 ((G * C * Gᵀ) *ᵥ r.ofLp)⟫_ℝ := by
      dsimp [B]
      rw [real_inner_toLp_mulVec_left, real_inner_toLp_mulVec_left, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    dsimp [lhsFn, rhsFn]
    have hgn' : lhsFn ρ ≤
        - ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹ - (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2)) *ᵥ r.ofLp)⟫_ℝ :=
      hgn
    have hneg_quad : - ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹ -
        (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2)) *ᵥ r.ofLp)⟫_ℝ ≤
        - (α * ⟪r, WithLp.toLp 2 (B *ᵥ r.ofLp)⟫_ℝ) := neg_le_neg hquad_le
    calc lhsFn ρ ≤ - ⟪r, WithLp.toLp 2 ((B * (1 + B)⁻¹ -
            (1 / 2 : ℝ) • (B * ((1 + B)⁻¹) ^ 2)) *ᵥ r.ofLp)⟫_ℝ := hgn'
      _ ≤ -(α * ⟪r, WithLp.toLp 2 (B *ᵥ r.ofLp)⟫_ℝ) := hneg_quad
      _ = rhsFn ρ := by rw [hB_eq]; ring
  have hintL : Integrable lhsFn (bernoulliMaskMeasure d_u p) :=
    integrable_of_bernoulliMaskMeasure p lhsFn
  have hintR : Integrable rhsFn (bernoulliMaskMeasure d_u p) :=
    integrable_of_bernoulliMaskMeasure p rhsFn
  have hint_le : ∫ ρ, lhsFn ρ ∂(bernoulliMaskMeasure d_u p) ≤
      ∫ ρ, rhsFn ρ ∂(bernoulliMaskMeasure d_u p) :=
    integral_mono_ae hintL hintR hpt
  let C₀ := empCov τ₀ τ₀
  let V₀ := LinearMap.range C₀.toEuclideanLin
  let K := condUpperBound C₀ (posSemidef_empCov_self hJ τ₀) hr γ M
  let Pmin := Finset.univ.inf' Finset.univ_nonempty fun s ↦ projMatrix V₀ s s
  let cMin := K⁻¹ * ‖empCov τ τ‖ * Pmin
  have hdiag : ∀ s : Fin d_u, cMin ≤ empCov τ τ s s := fun s ↦
    (min_diag_empCov_dekiDevSeq_ge hJ hHlin hθ₀ hθM hr n).trans
      (Finset.inf'_le (fun t ↦ empCov τ τ t t) (Finset.mem_univ s))
  have hquad_exp := le_integral_quadForm_dropCovUU hJ τ p G r hdiag
  have hgrad_sq : c * (loss H z uBar - lMin) ≤ ‖WithLp.toLp 2 (Gᵀ *ᵥ r.ofLp)‖ ^ 2 := by
    have hgrad_eq : gradient (loss H z) uBar = - WithLp.toLp 2 (Gᵀ *ᵥ r.ofLp) := by
      rw [gradient_loss_eq (hH uBar)]
      ext s
      have hsub : H uBar - z = -r := (neg_sub z (H uBar)).symm
      change ((jacMatrix H uBar)ᵀ *ᵥ (H uBar - z).ofLp) s = -(Gᵀ *ᵥ r.ofLp) s
      simp only [hsub, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply, G]
    rw [← norm_neg, ← hgrad_eq]
    exact hPL.2.2.2 uBar
  have hp_nonneg : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
  have hPmin_nonneg : 0 ≤ Pmin :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun s _ ↦ (projMatrix_diag_mem_Icc V₀ s).1
  have hcMin_nonneg : 0 ≤ cMin :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (condUpperBound_pos _ _ hr γ M).le) (norm_nonneg _))
      hPmin_nonneg
  have hquad_pl : (p : ℝ) * (1 - (p : ℝ)) * cMin * (c * (loss H z uBar - lMin)) ≤
      ∫ ρ, ⟪r, WithLp.toLp 2 ((G * dropCovUU τ ρ * Gᵀ) *ᵥ r.ofLp)⟫_ℝ
        ∂(bernoulliMaskMeasure d_u p) :=
    (mul_le_mul_of_nonneg_left hgrad_sq (mul_nonneg hp_nonneg hcMin_nonneg)).trans hquad_exp
  have hrhs_eq : ∫ ρ, rhsFn ρ ∂(bernoulliMaskMeasure d_u p) =
      -(α * hTilde) * ∫ ρ, ⟪r, WithLp.toLp 2 ((G * dropCovUU τ ρ * Gᵀ) *ᵥ r.ofLp)⟫_ℝ
        ∂(bernoulliMaskMeasure d_u p) := by
    dsimp [rhsFn]
    exact integral_const_mul _ _
  have hfactor : -(α * hTilde) * ((p : ℝ) * (1 - (p : ℝ)) * cMin * (c * (loss H z uBar - lMin))) =
      - (2 * beta0 C₀ (posSemidef_empCov_self hJ τ₀) hr γ M c μ p * (loss H z uBar - lMin)) := by
    have hcanc : hTilde * ‖empCov τ τ‖ = μ := by
      dsimp [hTilde]
      rw [mul_assoc, inv_mul_cancel₀ hCn_pos.ne', mul_one]
    have hden1 : 0 < 1 + μ * M ^ 2 := by positivity
    rw [beta0_def]
    calc -(α * hTilde) * ((p : ℝ) * (1 - (p : ℝ)) * (K⁻¹ * ‖empCov τ τ‖ * Pmin) *
            (c * (loss H z uBar - lMin)))
        = -(α * (hTilde * ‖empCov τ τ‖) * (p : ℝ) * (1 - (p : ℝ)) * K⁻¹ * Pmin * c *
            (loss H z uBar - lMin)) := by ring
      _ = -(α * μ * (p : ℝ) * (1 - (p : ℝ)) * K⁻¹ * Pmin * c *
            (loss H z uBar - lMin)) := by rw [hcanc]
      _ = - (2 * (c * (p : ℝ) * (1 - (p : ℝ)) * K⁻¹ * Pmin *
            (μ * (1 + 2 * μ * M ^ 2) / (4 * (1 + μ * M ^ 2) ^ 2))) *
            (loss H z uBar - lMin)) := by
          dsimp [α]
          field_simp [hden1.ne']
          ring
  refine hint_le.trans ?_
  rw [hrhs_eq]
  have hmul_le := mul_le_mul_of_nonpos_left hquad_pl
    (neg_nonpos.mpr (mul_nonneg hα_nonneg hh_nonneg))
  exact hmul_le.trans_eq hfactor

private lemma mul_sqrt_eq_rpow_three_halves_self {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  calc x * Real.sqrt x
      = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add' hx (by norm_num)).symm
    _ = x ^ ((3 : ℝ) / 2) := by norm_num

private lemma gradient_loss_norm_le {d_u d_z : ℕ}
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} {M : ℝ}
    (hH : Differentiable ℝ H) (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M)
    (z : EuclideanSpace ℝ (Fin d_z)) (u : EuclideanSpace ℝ (Fin d_u)) :
    ‖gradient (loss H z) u‖ ≤ M * ‖z - H u‖ := by
  rw [gradient_loss_eq (hH u)]
  have hnorm : ‖(jacMatrix H u)ᵀ‖ ≤ M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
      l2_opNorm_jacMatrix]
    exact hLip u
  calc ‖WithLp.toLp 2 ((jacMatrix H u)ᵀ *ᵥ (H u - z).ofLp)‖
      ≤ ‖(jacMatrix H u)ᵀ‖ * ‖H u - z‖ := Matrix.l2_opNorm_mulVec _ _
    _ = ‖(jacMatrix H u)ᵀ‖ * ‖z - H u‖ := by rw [norm_sub_rev]
    _ ≤ M * ‖z - H u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

private lemma one_step_residual_bound {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} {Hbound M L μ : ℝ}
    (hHess : HasBoundedHessian H Hbound) (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M)
    (hL : 0 < L) (hμ : 0 ≤ μ) (z : EuclideanSpace ℝ (Fin d_z))
    (uBar : EuclideanSpace ℝ (Fin d_u)) {τ : Fin J → EuclideanSpace ℝ (Fin d_u)}
    (hτ : ∑ j : Fin J, τ j = 0) (hC_pos : 0 < ‖empCov τ τ‖)
    {ρ : Fin d_u → ℝ} (hρ : ∀ s, |ρ s| ≤ 1) :
    let hTilde := μ * ‖empCov τ τ‖⁻¹
    let u₁ := dekiMeanStep H z hTilde uBar τ ρ
    let uGN := gaussNewtonStep H z hTilde uBar τ ρ
    ⟪gradient (loss H z) uBar + L • (uGN - uBar), u₁ - uGN⟫_ℝ + (L / 2) * ‖u₁ - uGN‖ ^ 2 ≤
      deltaN J Hbound M L μ ‖empCov τ τ‖ * loss H z uBar := by
  intro hTilde u₁ uGN
  have hdiff : Differentiable ℝ H := hHess.1.differentiable (by decide)
  have hh_nonneg : 0 ≤ hTilde := mul_nonneg hμ (inv_nonneg.mpr (norm_nonneg _))
  have hgrad_norm : ‖gradient (loss H z) uBar‖ ≤ M * ‖z - H uBar‖ :=
    gradient_loss_norm_le hdiff hLip z uBar
  have hgn_norm : ‖uGN - uBar‖ ≤ Real.sqrt μ * ‖z - H uBar‖ :=
    norm_gaussNewtonStep_sub_le hJ H z hμ uBar τ hρ
  have hlin_err := norm_dekiMeanStep_sub_gaussNewtonStep_le hJ z hh_nonneg hHess uBar hτ ρ
  let C_err : ℝ := ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound
  have hC_err_nonneg : 0 ≤ C_err := by
    have hH0 : 0 < Hbound := hHess.2.1
    have hJ1 : (0 : ℝ) ≤ (J : ℝ) - 1 := by
      have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
      linarith
    positivity
  have hdrop_norm : ‖dropCovUU τ ρ‖ ≤ ‖empCov τ τ‖ := l2_opNorm_dropCovUU_le τ hρ
  have hstep_drop : hTilde * ‖dropCovUU τ ρ‖ ^ ((3 : ℝ) / 2) ≤ μ * Real.sqrt ‖empCov τ τ‖ := by
    rw [← mul_sqrt_eq_rpow_three_halves_self (norm_nonneg _)]
    calc hTilde * (‖dropCovUU τ ρ‖ * Real.sqrt ‖dropCovUU τ ρ‖)
        = (hTilde * ‖dropCovUU τ ρ‖) * Real.sqrt ‖dropCovUU τ ρ‖ := by ring
      _ ≤ (hTilde * ‖empCov τ τ‖) * Real.sqrt ‖empCov τ τ‖ := by gcongr
      _ = (μ * (‖empCov τ τ‖⁻¹ * ‖empCov τ τ‖)) * Real.sqrt ‖empCov τ τ‖ := by
            dsimp [hTilde]; ring
      _ = μ * Real.sqrt ‖empCov τ τ‖ := by rw [inv_mul_cancel₀ hC_pos.ne', mul_one]
  have hu_diff : ‖u₁ - uGN‖ ≤ C_err * μ * Real.sqrt ‖empCov τ τ‖ * ‖z - H uBar‖ := by
    calc ‖u₁ - uGN‖
        ≤ ((J : ℝ) - 1) ^ ((3 : ℝ) / 2) * Hbound * hTilde *
            ‖dropCovUU τ ρ‖ ^ ((3 : ℝ) / 2) * ‖z - H uBar‖ := hlin_err
      _ = C_err * (hTilde * ‖dropCovUU τ ρ‖ ^ ((3 : ℝ) / 2)) * ‖z - H uBar‖ := by
          dsimp [C_err]; ring
      _ ≤ C_err * (μ * Real.sqrt ‖empCov τ τ‖) * ‖z - H uBar‖ := by gcongr
      _ = C_err * μ * Real.sqrt ‖empCov τ τ‖ * ‖z - H uBar‖ := by ring
  have hu_diff_sq : ‖u₁ - uGN‖ ^ 2 ≤
      C_err ^ 2 * μ ^ 2 * ‖empCov τ τ‖ * ‖z - H uBar‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hu_diff 2
    calc ‖u₁ - uGN‖ ^ 2
        ≤ (C_err * μ * Real.sqrt ‖empCov τ τ‖ * ‖z - H uBar‖) ^ 2 := hsq
      _ = C_err ^ 2 * μ ^ 2 * (Real.sqrt ‖empCov τ τ‖) ^ 2 * ‖z - H uBar‖ ^ 2 := by ring
      _ = C_err ^ 2 * μ ^ 2 * ‖empCov τ τ‖ * ‖z - H uBar‖ ^ 2 := by
          rw [Real.sq_sqrt (norm_nonneg _)]
  have hinner_le : ⟪gradient (loss H z) uBar + L • (uGN - uBar), u₁ - uGN⟫_ℝ ≤
      (M + L * Real.sqrt μ) * (C_err * μ * Real.sqrt ‖empCov τ τ‖) * ‖z - H uBar‖ ^ 2 := by
    have h1 : ⟪gradient (loss H z) uBar + L • (uGN - uBar), u₁ - uGN⟫_ℝ ≤
        ‖gradient (loss H z) uBar + L • (uGN - uBar)‖ * ‖u₁ - uGN‖ := real_inner_le_norm _ _
    have h2 : ‖gradient (loss H z) uBar + L • (uGN - uBar)‖ ≤
        (M + L * Real.sqrt μ) * ‖z - H uBar‖ := by
      calc ‖gradient (loss H z) uBar + L • (uGN - uBar)‖
          ≤ ‖gradient (loss H z) uBar‖ + ‖L • (uGN - uBar)‖ := norm_add_le _ _
        _ = ‖gradient (loss H z) uBar‖ + L * ‖uGN - uBar‖ := by
            rw [norm_smul, Real.norm_of_nonneg hL.le]
        _ ≤ M * ‖z - H uBar‖ + L * (Real.sqrt μ * ‖z - H uBar‖) :=
            add_le_add hgrad_norm (mul_le_mul_of_nonneg_left hgn_norm hL.le)
        _ = (M + L * Real.sqrt μ) * ‖z - H uBar‖ := by ring
    have h2_nonneg : 0 ≤ (M + L * Real.sqrt μ) * ‖z - H uBar‖ :=
      (norm_nonneg _).trans h2
    calc ⟪gradient (loss H z) uBar + L • (uGN - uBar), u₁ - uGN⟫_ℝ
        ≤ ‖gradient (loss H z) uBar + L • (uGN - uBar)‖ * ‖u₁ - uGN‖ := h1
      _ ≤ ((M + L * Real.sqrt μ) * ‖z - H uBar‖) *
            (C_err * μ * Real.sqrt ‖empCov τ τ‖ * ‖z - H uBar‖) :=
          mul_le_mul h2 hu_diff (norm_nonneg _) h2_nonneg
      _ = (M + L * Real.sqrt μ) * (C_err * μ * Real.sqrt ‖empCov τ τ‖) * ‖z - H uBar‖ ^ 2 := by
          ring
  have hloss : deltaN J Hbound M L μ ‖empCov τ τ‖ * loss H z uBar =
      (C_err * μ * (M + L * Real.sqrt μ) * Real.sqrt ‖empCov τ τ‖ +
        (L / 2) * C_err ^ 2 * μ ^ 2 * ‖empCov τ τ‖) * ‖z - H uBar‖ ^ 2 := by
    rw [deltaN_def, loss_def]
    dsimp [C_err]
    ring
  rw [hloss]
  have hterm2 : (L / 2) * ‖u₁ - uGN‖ ^ 2 ≤
      (L / 2) * (C_err ^ 2 * μ ^ 2 * ‖empCov τ τ‖ * ‖z - H uBar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hu_diff_sq (by positivity)
  linarith

private lemma descent_split_identity {d_u : ℕ} (L : ℝ)
    (g uBar u₁ uGN : EuclideanSpace ℝ (Fin d_u)) :
    ⟪g, u₁ - uBar⟫_ℝ + (L / 2) * ‖u₁ - uBar‖ ^ 2 =
      (⟪g, uGN - uBar⟫_ℝ + (L / 2) * ‖uGN - uBar‖ ^ 2) +
        (⟪g + L • (uGN - uBar), u₁ - uGN⟫_ℝ + (L / 2) * ‖u₁ - uGN‖ ^ 2) := by
  have hdecomp : u₁ - uBar = (uGN - uBar) + (u₁ - uGN) := by abel
  rw [hdecomp, inner_add_right, norm_add_sq_real, inner_add_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

/-- One-step expected excess-loss inequality for DEKI under `M`-Lipschitz `H`
(`∀ u, ‖fderiv ℝ H u‖ ≤ M`). -/
theorem one_step_expected_loss_le {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (z : EuclideanSpace ℝ (Fin d_z))
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {Hbound γ M θ μ L lMin c : ℝ}
    (hHess : HasBoundedHessian H Hbound) (hHlin : HasBoundedLinearizations Hlin γ M)
    (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M) (hL : IsLSmooth (loss H z) L)
    (hPL : SatisfiesPL (loss H z) lMin c) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (hμ₀ : 0 ≤ μ) (hμL : μ ≤ L⁻¹) (p : unitInterval) (uBar : EuclideanSpace ℝ (Fin d_u))
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hr : 0 < (empCov τ₀ τ₀).rank) (n : ℕ) :
    let τ := dekiDevSeq Hlin θ τ₀ n
    let β₀ := beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M c μ p
    let Δ := deltaN J Hbound M L μ ‖empCov τ τ‖
    ∫ ρ, (loss H z (dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹) uBar τ ρ) - lMin)
        ∂(bernoulliMaskMeasure d_u p) ≤
      (1 - 2 * β₀ + Δ) * (loss H z uBar - lMin) + Δ * lMin := by
  intro τ β₀ Δ
  have hC₀_ne : empCov τ₀ τ₀ ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hr
    exact lt_irrefl 0 hr
  have hCn_pos : 0 < ‖empCov τ τ‖ := l2_opNorm_empCov_dekiDevSeq_pos hJ Hlin hθ₀ hC₀_ne n
  have hτ_sum : ∑ j : Fin J, τ j = 0 := sum_dekiDevSeq_eq_zero Hlin θ hτ₀ n
  have hdiff : Differentiable ℝ H := hHess.1.differentiable (by decide)
  have hLpos : 0 < L := hL.2.1
  let hTilde := μ * ‖empCov τ τ‖⁻¹
  let fLoss : (Fin d_u → ℝ) → ℝ :=
    fun ρ ↦ loss H z (dekiMeanStep H z hTilde uBar τ ρ) - lMin
  let fGN : (Fin d_u → ℝ) → ℝ := fun ρ ↦
    ⟪gradient (loss H z) uBar, gaussNewtonStep H z hTilde uBar τ ρ - uBar⟫_ℝ +
      (L / 2) * ‖gaussNewtonStep H z hTilde uBar τ ρ - uBar‖ ^ 2
  have hpt : ∀ᵐ ρ ∂(bernoulliMaskMeasure d_u p),
      fLoss ρ ≤ (loss H z uBar - lMin) + fGN ρ + Δ * loss H z uBar := by
    filter_upwards [ae_abs_le_one_bernoulliMaskMeasure d_u p] with ρ hρ
    have hdesc := hL.descent_le uBar (dekiMeanStep H z hTilde uBar τ ρ)
    have hsplit := descent_split_identity L (gradient (loss H z) uBar) uBar
      (dekiMeanStep H z hTilde uBar τ ρ) (gaussNewtonStep H z hTilde uBar τ ρ)
    have hres := one_step_residual_bound hJ hHess hLip hLpos hμ₀ z uBar hτ_sum hCn_pos hρ
    dsimp [fLoss, fGN, Δ]
    linarith
  have hint_loss : Integrable fLoss (bernoulliMaskMeasure d_u p) :=
    integrable_of_bernoulliMaskMeasure p fLoss
  have hint_gn : Integrable fGN (bernoulliMaskMeasure d_u p) :=
    integrable_of_bernoulliMaskMeasure p fGN
  have hint_rhs : Integrable
      (fun ρ ↦ (loss H z uBar - lMin) + fGN ρ + Δ * loss H z uBar)
      (bernoulliMaskMeasure d_u p) :=
    ((integrable_const _).add hint_gn).add (integrable_const _)
  have hint_mono : ∫ ρ, fLoss ρ ∂(bernoulliMaskMeasure d_u p) ≤
      (loss H z uBar - lMin) + (∫ ρ, fGN ρ ∂(bernoulliMaskMeasure d_u p)) +
        Δ * loss H z uBar := by
    have hm := integral_mono_ae hint_loss hint_rhs hpt
    have heq_int : ∫ ρ, ((loss H z uBar - lMin) + fGN ρ + Δ * loss H z uBar)
        ∂(bernoulliMaskMeasure d_u p) =
        (loss H z uBar - lMin) + (∫ ρ, fGN ρ ∂(bernoulliMaskMeasure d_u p)) +
          Δ * loss H z uBar := by
      have h1 : ∫ ρ, ((loss H z uBar - lMin) + fGN ρ + Δ * loss H z uBar)
          ∂(bernoulliMaskMeasure d_u p) =
          ∫ ρ, ((loss H z uBar - lMin) + fGN ρ) ∂(bernoulliMaskMeasure d_u p) +
            ∫ _, Δ * loss H z uBar ∂(bernoulliMaskMeasure d_u p) :=
        integral_add ((integrable_const _).add hint_gn) (integrable_const _)
      have h2 : ∫ ρ, ((loss H z uBar - lMin) + fGN ρ) ∂(bernoulliMaskMeasure d_u p) =
          ∫ _, (loss H z uBar - lMin) ∂(bernoulliMaskMeasure d_u p) +
            ∫ ρ, fGN ρ ∂(bernoulliMaskMeasure d_u p) :=
        integral_add (integrable_const _) hint_gn
      rw [h1, h2]
      simp [integral_const]
    exact hm.trans_eq heq_int
  have hgn_exp := one_step_gaussNewton_expected_descent hJ hdiff z hHlin hLip hPL hθ₀ hθM hμ₀
    hμL hLpos p uBar hr n
  have hgn_exp' : ∫ ρ, fGN ρ ∂(bernoulliMaskMeasure d_u p) ≤
      -(2 * β₀ * (loss H z uBar - lMin)) := hgn_exp
  have harith : (loss H z uBar - lMin) + (-(2 * β₀ * (loss H z uBar - lMin))) +
      Δ * loss H z uBar = (1 - 2 * β₀ + Δ) * (loss H z uBar - lMin) + Δ * lMin := by ring
  linarith

/-- Filtered conditional-expectation form of the one-step excess-loss inequality under
`M`-Lipschitz `H`. -/
theorem condExp_loss_dekiMeanSeq_succ_le {d_u d_z J : ℕ} [NeZero d_u] (hJ : 2 ≤ J)
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} (z : EuclideanSpace ℝ (Fin d_z))
    {Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ} {Hbound γ M θ μ L lMin c : ℝ}
    (hHess : HasBoundedHessian H Hbound) (hHlin : HasBoundedLinearizations Hlin γ M)
    (hLip : ∀ u, ‖fderiv ℝ H u‖ ≤ M) (hL : IsLSmooth (loss H z) L)
    (hPL : SatisfiesPL (loss H z) lMin c) (hθ₀ : 0 ≤ θ) (hθM : θ ≤ M⁻¹ ^ 2)
    (hμ₀ : 0 ≤ μ) (hμL : μ ≤ L⁻¹) (p : unitInterval) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ₀ : ∑ j : Fin J, τ₀ j = 0)
    (hr : 0 < (empCov τ₀ τ₀).rank) (n : ℕ) :
    let ν := dekiMaskSpace d_u p
    let τ := dekiDevSeq Hlin θ τ₀ n
    let β₀ := beta0 (empCov τ₀ τ₀) (posSemidef_empCov_self hJ τ₀) hr γ M c μ p
    let Δ := deltaN J Hbound M L μ ‖empCov τ τ‖
    ν[fun ω ↦ loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω (n + 1)) - lMin |
        dekiFiltration d_u n] ≤ᵐ[ν]
      fun ω ↦ (1 - 2 * β₀ + Δ) *
          (loss H z (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) - lMin) + Δ * lMin := by
  intro ν τ β₀ Δ
  filter_upwards [condExp_loss_dekiMeanSeq_succ_eq_integral H z Hlin θ μ uBar₀ τ₀ p lMin n]
    with ω hω
  rw [hω]
  exact one_step_expected_loss_le hJ z hHess hHlin hLip hL hPL hθ₀ hθM hμ₀ hμL p
    (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ω n) hτ₀ hr n

end OneStep

end Papers.arxiv_2308_16784
