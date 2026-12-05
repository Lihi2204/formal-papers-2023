module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import Papers.arxiv_2305_06658.ErrorDynamics

import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform and Time-Varying Solution Error Bounds (Theorems 2 and 3)

This module formalizes the Jacobian perturbation estimates, Theorem 2 (uniform relative variation
error bound `\eqref{eq:bound}` and `\eqref{eq:uniform_error_bound}`), Theorem 3 (time-varying
relative variation error bound `\eqref{eq:tv_bound}` and sinusoidal bound
`\eqref{eq:tv_error_bound}`), and a concrete subsonic Hurwitz-stable non-vacuity witness from
Section 7 (`\section{Error Analysis}`) of Baker, Shivakumar, Armbruster, Platte, and Zlotnik,
*Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks*
(`arXiv:2305.06658v6`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `GasNetwork.edgeAlphaStar_sub_nominalAlpha_norm_le`,
  `GasNetwork.edgeBetaStar_sub_nominalBeta_norm_le`, `GasNetwork.stateErrorRemainder_norm_le`:
  $L^\infty$ operator-norm bounds on $A^* - \overline{A}$ and the MVT remainder
  $\bm{r}(\bm{\rho}, \varphi)$.
* `GasNetwork.stateError_norm_le_uniform`, `GasNetwork.exists_pos_constants_stateError_le_uniform`,
  `GasNetwork.uniformErrorBound`, `GasNetwork.uniformErrorBound_zero`,
  `GasNetwork.monotoneOn_uniformErrorBound`, `GasNetwork.rel_stateError_norm_le_uniformErrorBound`,
  `GasNetwork.tendsto_uniformErrorBound_atTop`: Theorem 2 uniform solution error bound and
  monotone Hurwitz convergence of $\bm{E}_U(t, \kappa)$.
* `GasNetwork.stateError_norm_le_timeVarying`, `GasNetwork.stateError_norm_le_timeVarying_shifted`,
  `GasNetwork.exists_pos_constant_stateError_le_timeVarying`, `GasNetwork.sinusoidalVariation`,
  `GasNetwork.timeVaryingErrorBound`, `GasNetwork.timeVaryingErrorBound_zero`,
  `GasNetwork.rel_stateError_norm_le_timeVaryingErrorBound`,
  `GasNetwork.timeVaryingErrorBound_le_uniformErrorBound`: Theorem 3 time-varying error bound and
  the sinusoidal relative error bound $\bm{E}_T(t, \kappa)$.
* `GasNetwork.unitSubsonicPipeNetwork`, `GasNetwork.unitSubsonicPipe_stateMatrix_eq`,
  `GasNetwork.isHurwitzStable_unitSubsonicPipe_stateMatrix`,
  `GasNetwork.unitSubsonicPipe_joint_error_bounds`: concrete subsonic Hurwitz-stable single-pipe
  network witnessing joint satisfiability of all hypotheses of Theorems 2 and 3.

## Source correspondence

* Section 7 (`sec:error`), Theorem 2 (`\eqref{eq:bound}`), `\eqref{eq:uniform_error_bound}`:
  `GasNetwork.edgeAlphaStar_sub_nominalAlpha_norm_le`,
  `GasNetwork.edgeBetaStar_sub_nominalBeta_norm_le`, `GasNetwork.stateErrorRemainder_norm_le`,
  `GasNetwork.stateError_norm_le_uniform`, `GasNetwork.exists_pos_constants_stateError_le_uniform`,
  `GasNetwork.uniformErrorBound`, `GasNetwork.rel_stateError_norm_le_uniformErrorBound`,
  `GasNetwork.tendsto_uniformErrorBound_atTop`.
* Section 7, Theorem 3 (`\eqref{eq:tv_bound}`), `\eqref{eq:tv_error_bound}`:
  `GasNetwork.stateError_norm_le_timeVarying`, `GasNetwork.stateError_norm_le_timeVarying_shifted`,
  `GasNetwork.exists_pos_constant_stateError_le_timeVarying`, `GasNetwork.sinusoidalVariation`,
  `GasNetwork.timeVaryingErrorBound`, `GasNetwork.rel_stateError_norm_le_timeVaryingErrorBound`,
  `GasNetwork.timeVaryingErrorBound_le_uniformErrorBound`.

## Formalization notes

* **Stray matrix symbol in `\eqref{eq:uniform_error_bound}`**: Equation
  `\eqref{eq:uniform_error_bound}` of `arXiv:2305.06658v6` prints $\|e^{\overline{A} P \tau}\|$
  with an undefined matrix $P$, whereas `\eqref{eq:bound}` and `\eqref{eq:tv_error_bound}` both
  use $\|e^{\overline{A} \tau}\|$. `GasNetwork.uniformErrorBound` uses
  `‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖`.
* **Convolution time argument in `\eqref{eq:tight_error_bound}`, `\eqref{eq:tv_bound}`, and
  `\eqref{eq:tv_error_bound}`**: The variation-of-constants solution of
  $\dot{\bm{e}}(\tau) = \overline{A}\bm{e}(\tau) + \bm{r}(\tau)$ with $\bm{e}(0) = 0$ is
  $\bm{e}(t) = \int_0^t e^{\overline{A}(t - \tau)}\bm{r}(\tau)\,d\tau$. For constant envelopes
  (Theorem 2), $\int_0^t \|e^{\overline{A}(t - \tau)}\|\,d\tau =
  \int_0^t \|e^{\overline{A}\tau}\|\,d\tau$ by $\tau \mapsto t - \tau$, so `\eqref{eq:bound}` holds
  unchanged; for time-varying $\gamma(\tau)$, the valid bound is
  $c \int_0^t \gamma^2(\tau) \|e^{\overline{A}(t - \tau)}\|\,d\tau =
  c \int_0^t \gamma^2(t - \tau) \|e^{\overline{A}\tau}\|\,d\tau$
  (`GasNetwork.stateError_norm_le_timeVarying` and
  `GasNetwork.stateError_norm_le_timeVarying_shifted`). A compiling counterexample refuting the
  literal `exp (τ • A)` convolution kernel in `\eqref{eq:tight_error_bound}` and
  `\eqref{eq:tv_bound}` on `unitSubsonicPipeNetwork` is proved in
  `ErrorCounterexample.lean` (`GasNetwork.exists_counterexample_literal_timeVarying_error_bound`).
-/

public section

namespace Papers.arxiv_2305_06658

open Filter MeasureTheory
open scoped Matrix Topology

namespace GasNetwork

/-! ### Part 3: Jacobian Perturbation Bounds and Theorem 2 (Uniform Error Bound) -/

section UniformErrorBound

variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

private lemma segment_rel_bounds {x₀ x xStar γ : ℝ}
    (hrel : |x - x₀| ≤ γ * x₀) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hxStar : xStar = (1 - θ) * x₀ + θ * x) :
    (1 - γ) * x₀ ≤ xStar ∧ xStar ≤ (1 + γ) * x₀ := by
  have hx_bounds := abs_sub_le_iff.mp hrel
  have hx_lo : (1 - γ) * x₀ ≤ x := by linarith
  have hx_hi : x ≤ (1 + γ) * x₀ := by linarith
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  rw [hxStar]
  refine ⟨?_, ?_⟩
  · calc
      (1 - γ) * x₀ = (1 - θ) * ((1 - γ) * x₀) + θ * ((1 - γ) * x₀) := by ring
      _ ≤ (1 - θ) * x₀ + θ * x := add_le_add
          (mul_le_mul_of_nonneg_left (by nlinarith) h1θ)
          (mul_le_mul_of_nonneg_left hx_lo hθ.1)
  · calc
      (1 - θ) * x₀ + θ * x ≤ (1 - θ) * ((1 + γ) * x₀) + θ * ((1 + γ) * x₀) := add_le_add
          (mul_le_mul_of_nonneg_left (by nlinarith) h1θ)
          (mul_le_mul_of_nonneg_left hx_hi hθ.1)
      _ = (1 + γ) * x₀ := by ring

private lemma abs_ratio_sub_le {r₀ q₀ rStar qStar γ : ℝ} (hr₀ : 0 < r₀) (hq₀ : 0 < q₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr_lo : (1 - γ) * r₀ ≤ rStar) (hr_hi : rStar ≤ (1 + γ) * r₀)
    (hq_lo : (1 - γ) * q₀ ≤ qStar) (hq_hi : qStar ≤ (1 + γ) * q₀) :
    |qStar / rStar - q₀ / r₀| ≤ (2 * γ / (1 - γ)) * (q₀ / r₀) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1p : 0 < 1 + γ := by linarith
  have hrStar_pos : 0 < rStar := lt_of_lt_of_le (mul_pos h1m hr₀) hr_lo
  have hqStar_nonneg : 0 ≤ qStar := le_trans (mul_nonneg h1m.le hq₀.le) hq_lo
  have h_upper : qStar / rStar - q₀ / r₀ ≤ (2 * γ / (1 - γ)) * (q₀ / r₀) := by
    have hdiv_hi : qStar / rStar ≤ ((1 + γ) * q₀) / ((1 - γ) * r₀) :=
      div_le_div₀ (by positivity) hq_hi (mul_pos h1m hr₀) hr_lo
    have hid : ((1 + γ) * q₀) / ((1 - γ) * r₀) - q₀ / r₀ = (2 * γ / (1 - γ)) * (q₀ / r₀) := by
      have hr₀' : r₀ ≠ 0 := hr₀.ne'; have h1m' : 1 - γ ≠ 0 := h1m.ne'; field_simp; ring
    linarith
  have h_lower : q₀ / r₀ - qStar / rStar ≤ (2 * γ / (1 - γ)) * (q₀ / r₀) := by
    have hdiv_lo : ((1 - γ) * q₀) / ((1 + γ) * r₀) ≤ qStar / rStar :=
      div_le_div₀ hqStar_nonneg hq_lo hrStar_pos hr_hi
    have hid : q₀ / r₀ - ((1 - γ) * q₀) / ((1 + γ) * r₀) = (2 * γ / (1 + γ)) * (q₀ / r₀) := by
      have hr₀' : r₀ ≠ 0 := hr₀.ne'; have h1p' : 1 + γ ≠ 0 := h1p.ne'; field_simp; ring
    have hmono : (2 * γ / (1 + γ)) * (q₀ / r₀) ≤ (2 * γ / (1 - γ)) * (q₀ / r₀) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h1m (by linarith))
        (div_nonneg hq₀.le hr₀.le)
    linarith
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

private lemma abs_ratio_sq_sub_le {r₀ q₀ rStar qStar γ : ℝ} (hr₀ : 0 < r₀) (hq₀ : 0 < q₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr_lo : (1 - γ) * r₀ ≤ rStar) (hr_hi : rStar ≤ (1 + γ) * r₀)
    (hq_lo : (1 - γ) * q₀ ≤ qStar) (hq_hi : qStar ≤ (1 + γ) * q₀) :
    |(qStar / rStar) ^ 2 - (q₀ / r₀) ^ 2| ≤ (4 * γ / (1 - γ) ^ 2) * (q₀ / r₀) ^ 2 := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1p : 0 < 1 + γ := by linarith
  have hrStar_pos : 0 < rStar := lt_of_lt_of_le (mul_pos h1m hr₀) hr_lo
  have hqStar_nonneg : 0 ≤ qStar := le_trans (mul_nonneg h1m.le hq₀.le) hq_lo
  have h_upper : (qStar / rStar) ^ 2 - (q₀ / r₀) ^ 2 ≤ (4 * γ / (1 - γ) ^ 2) * (q₀ / r₀) ^ 2 := by
    have hdiv_hi : qStar / rStar ≤ ((1 + γ) * q₀) / ((1 - γ) * r₀) :=
      div_le_div₀ (by positivity) hq_hi (mul_pos h1m hr₀) hr_lo
    have hsq_hi : (qStar / rStar) ^ 2 ≤ (((1 + γ) * q₀) / ((1 - γ) * r₀)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hqStar_nonneg hrStar_pos.le) hdiv_hi 2
    have hid : (((1 + γ) * q₀) / ((1 - γ) * r₀)) ^ 2 - (q₀ / r₀) ^ 2 =
        (4 * γ / (1 - γ) ^ 2) * (q₀ / r₀) ^ 2 := by
      have hr₀' : r₀ ≠ 0 := hr₀.ne'; have h1m' : 1 - γ ≠ 0 := h1m.ne'; field_simp; ring
    linarith
  have h_lower : (q₀ / r₀) ^ 2 - (qStar / rStar) ^ 2 ≤ (4 * γ / (1 - γ) ^ 2) * (q₀ / r₀) ^ 2 := by
    have hdiv_lo : ((1 - γ) * q₀) / ((1 + γ) * r₀) ≤ qStar / rStar :=
      div_le_div₀ hqStar_nonneg hq_lo hrStar_pos hr_hi
    have hsq_lo : (((1 - γ) * q₀) / ((1 + γ) * r₀)) ^ 2 ≤ (qStar / rStar) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv_lo 2
    have hid : (q₀ / r₀) ^ 2 - (((1 - γ) * q₀) / ((1 + γ) * r₀)) ^ 2 =
        (4 * γ / (1 + γ) ^ 2) * (q₀ / r₀) ^ 2 := by
      have hr₀' : r₀ ≠ 0 := hr₀.ne'; have h1p' : 1 + γ ≠ 0 := h1p.ne'; field_simp; ring
    have hmono : (4 * γ / (1 + γ) ^ 2) * (q₀ / r₀) ^ 2 ≤
        (4 * γ / (1 - γ) ^ 2) * (q₀ / r₀) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1m)
          (pow_le_pow_left₀ h1m.le (by linarith) 2)) (sq_nonneg _)
    linarith
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

omit [DecidableEq Vw] in
/-- $L^\infty$ operator-norm bound `‖α^* - \overline{α}‖ ≤ \frac{4γ}{(1 - γ)^2} ‖\overline{α}‖`
under componentwise relative deviations bounded by `γ ∈ [0, 1)`. -/
theorem edgeAlphaStar_sub_nominalAlpha_norm_le
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    {ρ : Vw → ℝ} {φ ρEdgeStar φStar : E → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hrelρ : ∀ j : Vw, |ρ j - ρBar j| ≤ γ * ρBar j)
    (hrelφ : ∀ k : E, |φ k - φBar k| ≤ γ * φBar k)
    (hseg : ∀ k : E, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ρEdgeStar k = (1 - θ) * ρBar (G.dstWithdrawal k) + θ * ρ (G.dstWithdrawal k) ∧
      φStar k = (1 - θ) * φBar k + θ * φ k) :
    (open scoped Matrix.Norms.Operator in
      ‖G.edgeAlphaStar ρEdgeStar φStar - G.nominalAlpha ρBar φBar‖ ≤
        (4 * γ / (1 - γ) ^ 2) * ‖G.nominalAlpha ρBar φBar‖) := by
  open scoped Matrix.Norms.Operator in
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hdiag : G.edgeAlphaStar ρEdgeStar φStar - G.nominalAlpha ρBar φBar =
      Matrix.diagonal fun k ↦
        G.edgeAlphaStar ρEdgeStar φStar k k - G.nominalAlpha ρBar φBar k k := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [edgeAlphaStar_def, nominalAlpha_def, frictionMatrix_def, hij]
  rw [hdiag, Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  obtain ⟨θ, hθ, hrStar, hφStar⟩ := hseg k
  obtain ⟨hr_lo, hr_hi⟩ := segment_rel_bounds (hrelρ (G.dstWithdrawal k)) hθ hrStar
  obtain ⟨hq_lo, hq_hi⟩ := segment_rel_bounds (hrelφ k) hθ hφStar
  have hK_pos : 0 < G.friction k / (2 * G.diameter k) :=
    div_pos (G.friction_pos k) (mul_pos two_pos (G.diameter_pos k))
  have hα_entry : G.nominalAlpha ρBar φBar k k =
      (G.friction k / (2 * G.diameter k)) * (φBar k / ρBar (G.dstWithdrawal k)) ^ 2 := by
    rw [nominalAlpha_apply_self, abs_of_pos (hφBar k)]; ring
  have hα_le_norm : G.nominalAlpha ρBar φBar k k ≤ ‖G.nominalAlpha ρBar φBar‖ := by
    have h := Matrix.norm_apply_le_linfty_opNorm (G.nominalAlpha ρBar φBar) k k
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  rw [Real.norm_eq_abs, edgeAlphaStar_apply_self, hα_entry, ← mul_sub, abs_mul, abs_of_pos hK_pos]
  calc
    (G.friction k / (2 * G.diameter k)) *
        |(φStar k / ρEdgeStar k) ^ 2 - (φBar k / ρBar (G.dstWithdrawal k)) ^ 2|
        ≤ (G.friction k / (2 * G.diameter k)) *
            ((4 * γ / (1 - γ) ^ 2) * (φBar k / ρBar (G.dstWithdrawal k)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (abs_ratio_sq_sub_le (hρBar (G.dstWithdrawal k)) (hφBar k) hγ₀ hγ₁
              hr_lo hr_hi hq_lo hq_hi) hK_pos.le
    _ = (4 * γ / (1 - γ) ^ 2) * G.nominalAlpha ρBar φBar k k := by rw [hα_entry]; ring
    _ ≤ (4 * γ / (1 - γ) ^ 2) * ‖G.nominalAlpha ρBar φBar‖ :=
          mul_le_mul_of_nonneg_left hα_le_norm (by positivity)

omit [DecidableEq Vw] in
/-- $L^\infty$ operator-norm bound `‖β^* - \overline{β}‖ ≤ \frac{2γ}{1 - γ} ‖\overline{β}‖`
under componentwise relative deviations bounded by `γ ∈ [0, 1)`. -/
theorem edgeBetaStar_sub_nominalBeta_norm_le
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    {ρ : Vw → ℝ} {φ ρEdgeStar φStar : E → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hrelρ : ∀ j : Vw, |ρ j - ρBar j| ≤ γ * ρBar j)
    (hrelφ : ∀ k : E, |φ k - φBar k| ≤ γ * φBar k)
    (hseg : ∀ k : E, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ρEdgeStar k = (1 - θ) * ρBar (G.dstWithdrawal k) + θ * ρ (G.dstWithdrawal k) ∧
      φStar k = (1 - θ) * φBar k + θ * φ k) :
    (open scoped Matrix.Norms.Operator in
      ‖G.edgeBetaStar ρEdgeStar φStar - G.nominalBeta ρBar φBar‖ ≤
        (2 * γ / (1 - γ)) * ‖G.nominalBeta ρBar φBar‖) := by
  open scoped Matrix.Norms.Operator in
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hdiag : G.edgeBetaStar ρEdgeStar φStar - G.nominalBeta ρBar φBar =
      Matrix.diagonal fun k ↦
        G.edgeBetaStar ρEdgeStar φStar k k - G.nominalBeta ρBar φBar k k := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [edgeBetaStar_def, nominalBeta_def, frictionMatrix_def, hij]
  rw [hdiag, Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  obtain ⟨θ, hθ, hrStar, hφStar⟩ := hseg k
  obtain ⟨hr_lo, hr_hi⟩ := segment_rel_bounds (hrelρ (G.dstWithdrawal k)) hθ hrStar
  obtain ⟨hq_lo, hq_hi⟩ := segment_rel_bounds (hrelφ k) hθ hφStar
  have hK_pos : 0 < G.friction k / G.diameter k :=
    div_pos (G.friction_pos k) (G.diameter_pos k)
  have hβ_entry : G.nominalBeta ρBar φBar k k =
      (G.friction k / G.diameter k) * (φBar k / ρBar (G.dstWithdrawal k)) := by
    rw [nominalBeta_apply_self, abs_of_pos (hφBar k), div_mul_div_comm]
  have hβ_le_norm : G.nominalBeta ρBar φBar k k ≤ ‖G.nominalBeta ρBar φBar‖ := by
    have h := Matrix.norm_apply_le_linfty_opNorm (G.nominalBeta ρBar φBar) k k
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  rw [Real.norm_eq_abs, edgeBetaStar_apply_self, hβ_entry, ← mul_sub, abs_mul, abs_of_pos hK_pos]
  calc
    (G.friction k / G.diameter k) *
        |φStar k / ρEdgeStar k - φBar k / ρBar (G.dstWithdrawal k)|
        ≤ (G.friction k / G.diameter k) *
            ((2 * γ / (1 - γ)) * (φBar k / ρBar (G.dstWithdrawal k))) :=
          mul_le_mul_of_nonneg_left
            (abs_ratio_sub_le (hρBar (G.dstWithdrawal k)) (hφBar k) hγ₀ hγ₁
              hr_lo hr_hi hq_lo hq_hi) hK_pos.le
    _ = (2 * γ / (1 - γ)) * G.nominalBeta ρBar φBar k k := by rw [hβ_entry]; ring
    _ ≤ (2 * γ / (1 - γ)) * ‖G.nominalBeta ρBar φBar‖ :=
          mul_le_mul_of_nonneg_left hβ_le_norm (by positivity)

/-- Pointwise $L^\infty$ norm bound on the nonlinear-minus-linear forcing residual
`‖r(ρ, φ)‖ ≤ \frac{4 ‖\overline{α}‖ ‖\overline{ρ}‖ γ^2}{(1 - γ)^2} +
\frac{2 ‖\overline{β}‖ ‖\overline{φ}‖ γ^2}{1 - γ}`. -/
theorem stateErrorRemainder_norm_le [Fintype Vs]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ)
    {ρ : Vw → ℝ} {φ : E → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hrelρ : ∀ j : Vw, |ρ j - ρBar j| ≤ γ * ρBar j)
    (hrelφ : ∀ k : E, |φ k - φBar k| ≤ γ * φBar k) :
    (open scoped Matrix.Norms.Operator in
      ‖G.stateErrorRemainder ρBar φBar μBar sBar ρ φ‖ ≤
        ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * γ ^ 2) / (1 - γ) ^ 2 +
          ((2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖) * γ ^ 2) / (1 - γ)) := by
  open scoped Matrix.Norms.Operator in
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hρ_pos : ∀ j : Vw, 0 < ρ j := fun j ↦ by
    have := (abs_sub_le_iff.mp (hrelρ j)).2
    have hpos : 0 < (1 - γ) * ρBar j := mul_pos h1m (hρBar j); linarith
  have hφ_pos : ∀ k : E, 0 < φ k := fun k ↦ by
    have := (abs_sub_le_iff.mp (hrelφ k)).2
    have hpos : 0 < (1 - γ) * φBar k := mul_pos h1m (hφBar k); linarith
  obtain ⟨ρEdgeStar, φStar, hseg, _, hrem⟩ :=
    G.exists_mvt_stateMatrix_representation hρBar hφBar μBar sBar hρ_pos hφ_pos
  have hα_bd := G.edgeAlphaStar_sub_nominalAlpha_norm_le hρBar hφBar hγ₀ hγ₁ hrelρ hrelφ hseg
  have hβ_bd := G.edgeBetaStar_sub_nominalBeta_norm_le hρBar hφBar hγ₀ hγ₁ hrelρ hrelφ hseg
  rw [hrem, G.stateMatrixStar_sub_stateMatrix, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, norm_sumElim, norm_zero, Matrix.neg_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [max_eq_right (norm_nonneg _), pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  have hk_apply :
      (((G.edgeAlphaStar ρEdgeStar φStar - G.nominalAlpha ρBar φBar) * G.posIncidence) *ᵥ
        (ρ - ρBar) +
      -((G.edgeBetaStar ρEdgeStar φStar - G.nominalBeta ρBar φBar) *ᵥ (φ - φBar))) k =
      (G.edgeAlphaStar ρEdgeStar φStar k k - G.nominalAlpha ρBar φBar k k) *
        (ρ (G.dstWithdrawal k) - ρBar (G.dstWithdrawal k)) -
      (G.edgeBetaStar ρEdgeStar φStar k k - G.nominalBeta ρBar φBar k k) *
        (φ k - φBar k) := by
    rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, ← Matrix.mulVec_mulVec]
    have h1 : ((G.edgeAlphaStar ρEdgeStar φStar - G.nominalAlpha ρBar φBar) *ᵥ
        (G.posIncidence *ᵥ (ρ - ρBar))) k =
        (G.edgeAlphaStar ρEdgeStar φStar k k - G.nominalAlpha ρBar φBar k k) *
          (ρ (G.dstWithdrawal k) - ρBar (G.dstWithdrawal k)) := by
      have hd : G.edgeAlphaStar ρEdgeStar φStar - G.nominalAlpha ρBar φBar =
          Matrix.diagonal fun i ↦
            G.edgeAlphaStar ρEdgeStar φStar i i - G.nominalAlpha ρBar φBar i i := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [edgeAlphaStar_def, nominalAlpha_def, frictionMatrix_def, hij]
      rw [hd, Matrix.mulVec_diagonal, posIncidence_mulVec_apply]; rfl
    have h2 : ((G.edgeBetaStar ρEdgeStar φStar - G.nominalBeta ρBar φBar) *ᵥ (φ - φBar)) k =
        (G.edgeBetaStar ρEdgeStar φStar k k - G.nominalBeta ρBar φBar k k) * (φ k - φBar k) := by
      have hd : G.edgeBetaStar ρEdgeStar φStar - G.nominalBeta ρBar φBar =
          Matrix.diagonal fun i ↦
            G.edgeBetaStar ρEdgeStar φStar i i - G.nominalBeta ρBar φBar i i := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [edgeBetaStar_def, nominalBeta_def, frictionMatrix_def, hij]
      rw [hd, Matrix.mulVec_diagonal]; rfl
    rw [h1, h2]
  rw [hk_apply, Real.norm_eq_abs]
  have hdα_le : |G.edgeAlphaStar ρEdgeStar φStar k k - G.nominalAlpha ρBar φBar k k| ≤
      (4 * γ / (1 - γ) ^ 2) * ‖G.nominalAlpha ρBar φBar‖ := by
    have h := Matrix.norm_apply_le_linfty_opNorm
      (G.edgeAlphaStar ρEdgeStar φStar - G.nominalAlpha ρBar φBar) k k
    rw [Matrix.sub_apply, Real.norm_eq_abs] at h; exact h.trans hα_bd
  have hdβ_le : |G.edgeBetaStar ρEdgeStar φStar k k - G.nominalBeta ρBar φBar k k| ≤
      (2 * γ / (1 - γ)) * ‖G.nominalBeta ρBar φBar‖ := by
    have h := Matrix.norm_apply_le_linfty_opNorm
      (G.edgeBetaStar ρEdgeStar φStar - G.nominalBeta ρBar φBar) k k
    rw [Matrix.sub_apply, Real.norm_eq_abs] at h; exact h.trans hβ_bd
  have hρBar_le : ρBar (G.dstWithdrawal k) ≤ ‖ρBar‖ :=
    (le_abs_self _).trans (norm_le_pi_norm ρBar (G.dstWithdrawal k))
  have hφBar_le : φBar k ≤ ‖φBar‖ := (le_abs_self _).trans (norm_le_pi_norm φBar k)
  calc
    |(G.edgeAlphaStar ρEdgeStar φStar k k - G.nominalAlpha ρBar φBar k k) *
        (ρ (G.dstWithdrawal k) - ρBar (G.dstWithdrawal k)) -
      (G.edgeBetaStar ρEdgeStar φStar k k - G.nominalBeta ρBar φBar k k) *
        (φ k - φBar k)|
        ≤ |(G.edgeAlphaStar ρEdgeStar φStar k k - G.nominalAlpha ρBar φBar k k) *
            (ρ (G.dstWithdrawal k) - ρBar (G.dstWithdrawal k))| +
          |(G.edgeBetaStar ρEdgeStar φStar k k - G.nominalBeta ρBar φBar k k) *
            (φ k - φBar k)| := abs_sub _ _
    _ = |G.edgeAlphaStar ρEdgeStar φStar k k - G.nominalAlpha ρBar φBar k k| *
          |ρ (G.dstWithdrawal k) - ρBar (G.dstWithdrawal k)| +
        |G.edgeBetaStar ρEdgeStar φStar k k - G.nominalBeta ρBar φBar k k| *
          |φ k - φBar k| := by rw [abs_mul, abs_mul]
    _ ≤ ((4 * γ / (1 - γ) ^ 2) * ‖G.nominalAlpha ρBar φBar‖) * (γ * ‖ρBar‖) +
          ((2 * γ / (1 - γ)) * ‖G.nominalBeta ρBar φBar‖) * (γ * ‖φBar‖) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hdα_le
            ((hrelρ (G.dstWithdrawal k)).trans (mul_le_mul_of_nonneg_left hρBar_le hγ₀))
            (abs_nonneg _) (by positivity)
        · exact mul_le_mul hdβ_le
            ((hrelφ k).trans (mul_le_mul_of_nonneg_left hφBar_le hγ₀))
            (abs_nonneg _) (by positivity)
    _ = ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * γ ^ 2) / (1 - γ) ^ 2 +
          ((2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖) * γ ^ 2) / (1 - γ) := by ring

omit [DecidableEq Vw] in
private lemma nominalAlpha_norm_pos [Nonempty Vs] [Nonempty Vw]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k) :
    (open scoped Matrix.Norms.Operator in 0 < ‖G.nominalAlpha ρBar φBar‖) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨k₀⟩ := nonempty_edges G
  have hpos : 0 < G.nominalAlpha ρBar φBar k₀ k₀ := by
    rw [nominalAlpha_apply_self, abs_of_pos (hφBar k₀)]
    have := G.friction_pos k₀; have := G.diameter_pos k₀; have := hρBar (G.dstWithdrawal k₀)
    have := hφBar k₀; positivity
  have hle := Matrix.norm_apply_le_linfty_opNorm (G.nominalAlpha ρBar φBar) k₀ k₀
  rw [Real.norm_eq_abs] at hle
  exact lt_of_lt_of_le hpos ((le_abs_self _).trans hle)

omit [DecidableEq Vw] in
private lemma nominalBeta_norm_pos [Nonempty Vs] [Nonempty Vw]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k) :
    (open scoped Matrix.Norms.Operator in 0 < ‖G.nominalBeta ρBar φBar‖) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨k₀⟩ := nonempty_edges G
  have hpos : 0 < G.nominalBeta ρBar φBar k₀ k₀ := by
    rw [nominalBeta_apply_self, abs_of_pos (hφBar k₀)]
    have := G.friction_pos k₀; have := G.diameter_pos k₀; have := hρBar (G.dstWithdrawal k₀)
    have := hφBar k₀; positivity
  have hle := Matrix.norm_apply_le_linfty_opNorm (G.nominalBeta ρBar φBar) k₀ k₀
  rw [Real.norm_eq_abs] at hle
  exact lt_of_lt_of_le hpos ((le_abs_self _).trans hle)

omit [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E] in
private lemma norm_density_pos_of_pos {Vw : Type*} [Fintype Vw] [Nonempty Vw]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j) : 0 < ‖ρBar‖ := by
  obtain ⟨j₀⟩ := ‹Nonempty Vw›
  exact lt_of_lt_of_le (hρBar j₀) ((le_abs_self _).trans (norm_le_pi_norm ρBar j₀))

omit [Fintype Vw] [DecidableEq Vw] [DecidableEq E] in
private lemma norm_flux_pos_of_pos [Nonempty Vs] [Nonempty Vw] (G : GasNetwork Vs Vw E)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k) : 0 < ‖φBar‖ := by
  obtain ⟨k₀⟩ := nonempty_edges G
  exact lt_of_lt_of_le (hφBar k₀) ((le_abs_self _).trans (norm_le_pi_norm φBar k₀))

private lemma norm_stateError_le_duhamel_envelope [Fintype Vs]
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    {t : ℝ} (ht₀ : 0 ≤ t) (htI : Set.Icc 0 t ⊆ I)
    (hg_int : IntervalIntegrable g MeasureTheory.volume 0 t)
    (hrem_le : ∀ τ ∈ Set.Ioc 0 t,
      ‖G.stateErrorRemainder ρBar φBar μBar sBar (ρ τ) (φ τ)‖ ≤ g τ) :
    (open scoped Matrix.Norms.Operator in
      ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
        ∫ τ in (0 : ℝ)..t, g τ * ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖) := by
  have he_deriv : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt (fun s ↦ stateError (ρ s) (ρLin s) (φ s) (φLin s))
        (G.stateMatrix ρBar φBar μBar *ᵥ stateError (ρ τ) (ρLin τ) (φ τ) (φLin τ) +
          G.stateErrorRemainder ρBar φBar μBar sBar (ρ τ) (φ τ)) τ := by
    intro τ hτ
    have hsub := ((hnonlin τ (htI hτ)).2).sub (hlin τ (htI hτ))
    rw [G.nonlinearStateRhs_sub_linearStateRhs] at hsub
    have hfun : ((fun s ↦ Sum.elim (ρ s) (φ s)) - fun s ↦ Sum.elim (ρLin s) (φLin s)) =
        fun s ↦ stateError (ρ s) (ρLin s) (φ s) (φLin s) := by
      ext s u; simp [stateError_def]
    rwa [hfun] at hsub
  have he0 : stateError (ρ 0) (ρLin 0) (φ 0) (φLin 0) = 0 := by
    simp [hinit.1, hinit.2]
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 t) := continuousOn_pi.mpr fun j τ hτ ↦
    (hasDerivAt_pi.1 ((hnonlin τ (htI hτ)).2) (Sum.inl j)).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := continuousOn_pi.mpr fun k τ hτ ↦
    (hasDerivAt_pi.1 ((hnonlin τ (htI hτ)).2) (Sum.inr k)).continuousAt.continuousWithinAt
  have hr_cont : ContinuousOn
      (fun τ : ℝ ↦ G.stateErrorRemainder ρBar φBar μBar sBar (ρ τ) (φ τ)) (Set.Icc 0 t) :=
    G.continuousOn_stateErrorRemainder ρBar φBar μBar sBar
      (fun τ hτ ↦ (hnonlin τ (htI hτ)).1) hρ_cont hφ_cont
  exact norm_duhamel_le (G.stateMatrix ρBar φBar μBar) ht₀ he0 he_deriv hr_cont hg_int hrem_le

/-- **Theorem 2 (`\eqref{eq:bound}`, explicit constants)**: under uniform componentwise relative
variations bounded by `κ ∈ [0, 1)`, the $L^\infty$ solution discrepancy between the nonlinear and
linearized ODE systems satisfies
`‖\bm{e}(t)‖ ≤ \left(\frac{a \kappa^2}{(1 - \kappa)^2} + \frac{b \kappa^2}{1 - \kappa}\right)
\int_0^t \|e^{\overline{A} \tau}\|\,d\tau` with
`a = 4 ‖\overline{\alpha}‖ ‖\overline{\bm{\rho}}‖` and
`b = 2 ‖\overline{\beta}‖ ‖\overline{\varphi}‖`. -/
theorem stateError_norm_le_uniform [Fintype Vs]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ} {κ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    (hrelρ : ∀ t ∈ I, ∀ j : Vw, |ρ t j - ρBar j| ≤ κ * ρBar j)
    (hrelφ : ∀ t ∈ I, ∀ k : E, |φ t k - φBar k| ≤ κ * φBar k)
    {t : ℝ} (ht₀ : 0 ≤ t) (htI : Set.Icc 0 t ⊆ I) :
    (open scoped Matrix.Norms.Operator in
      ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
        (((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * κ ^ 2) / (1 - κ) ^ 2 +
          ((2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖) * κ ^ 2) / (1 - κ)) *
          ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖) := by
  open scoped Matrix.Norms.Operator in
  let A := G.stateMatrix ρBar φBar μBar
  let Mκ : ℝ :=
    ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * κ ^ 2) / (1 - κ) ^ 2 +
      ((2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖) * κ ^ 2) / (1 - κ)
  have hbound := G.norm_stateError_le_duhamel_envelope ρBar φBar μBar sBar w
    hnonlin hlin hinit ht₀ htI intervalIntegrable_const
    fun τ hτ ↦ G.stateErrorRemainder_norm_le hρBar hφBar μBar sBar hκ₀ hκ₁
      (hrelρ τ (htI ⟨hτ.1.le, hτ.2⟩)) (hrelφ τ (htI ⟨hτ.1.le, hτ.2⟩))
  have hshift : (∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp ((t - τ) • A)‖) =
      ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • A)‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ ‖NormedSpace.exp (u • A)‖) t (a := 0) (b := t)
    simpa [sub_self, sub_zero] using hcomp
  calc
    ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖
        ≤ ∫ τ in (0 : ℝ)..t, Mκ * ‖NormedSpace.exp ((t - τ) • A)‖ := hbound
    _ = Mκ * ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp ((t - τ) • A)‖ :=
        intervalIntegral.integral_const_mul Mκ _
    _ = Mκ * ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • A)‖ := by rw [hshift]

/-- **Theorem 2 (`\eqref{eq:bound}`, positive-constants and Hurwitz convergence form)**: for a
nonempty Hurwitz-stable network, there exist strictly positive constants `a > 0` and `b > 0`
satisfying `\eqref{eq:bound}`, and the integral factor `∫_0^t ‖e^{\overline{A} \tau}‖ d\tau`
converges as `t → ∞`. -/
theorem exists_pos_constants_stateError_le_uniform [Fintype Vs] [Nonempty Vs] [Nonempty Vw]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    (hHurwitz : (G.stateMatrix ρBar φBar μBar).IsHurwitzStable)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ} {κ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    (hrelρ : ∀ t ∈ I, ∀ j : Vw, |ρ t j - ρBar j| ≤ κ * ρBar j)
    (hrelφ : ∀ t ∈ I, ∀ k : E, |φ t k - φBar k| ≤ κ * φBar k) :
    (open scoped Matrix.Norms.Operator in
      ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ B ∧
        Filter.Tendsto
          (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖)
          Filter.atTop (nhds B) ∧
        ∀ t : ℝ, 0 ≤ t → Set.Icc 0 t ⊆ I →
          ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
            (a * κ ^ 2 / (1 - κ) ^ 2 + b * κ ^ 2 / (1 - κ)) *
              ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨B, hB₀, hB_lim⟩ := tendsto_integral_linfty_opNorm_exp_of_isHurwitzStable hHurwitz
  refine ⟨4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖,
    2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖, B, ?_, ?_, hB₀, hB_lim, fun t ht₀ htI ↦ ?_⟩
  · have := G.nominalAlpha_norm_pos hρBar hφBar; have := norm_density_pos_of_pos hρBar; positivity
  · have := G.nominalBeta_norm_pos hρBar hφBar; have := G.norm_flux_pos_of_pos hφBar; positivity
  · exact G.stateError_norm_le_uniform hρBar hφBar μBar sBar w hκ₀ hκ₁
      hnonlin hlin hinit hrelρ hrelφ ht₀ htI

/-- Uniform relative error bound $\bm{E}_U(t, \kappa)$ (`\eqref{eq:uniform_error_bound}`)
normalized by `‖(\overline{\bm{\rho}}, \overline{\varphi})‖`. -/
noncomputable def uniformErrorBound
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (t κ : ℝ) : ℝ :=
  open scoped Matrix.Norms.Operator in
  let nBar := ‖Sum.elim ρBar φBar‖
  let a₀ := 4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / nBar
  let b₀ := 2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / nBar
  (a₀ * κ ^ 2 / (1 - κ) ^ 2 + b₀ * κ ^ 2 / (1 - κ)) *
    ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖

lemma uniformErrorBound_def (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (t κ : ℝ) :
    G.uniformErrorBound ρBar φBar μBar t κ =
      open scoped Matrix.Norms.Operator in
      ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 / (1 - κ) ^ 2 +
        (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 / (1 - κ)) *
        ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖ := by
  rw [uniformErrorBound]

@[simp, grind =] lemma uniformErrorBound_zero (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (κ : ℝ) :
    G.uniformErrorBound ρBar φBar μBar 0 κ = 0 := by
  simp [uniformErrorBound_def]

/-- Monotonicity of `t ↦ G.uniformErrorBound ρBar φBar μBar t κ` on `[0, ∞)` for `κ < 1`. -/
theorem monotoneOn_uniformErrorBound (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) {κ : ℝ} (hκ₁ : κ < 1) :
    MonotoneOn (fun t : ℝ ↦ G.uniformErrorBound ρBar φBar μBar t κ) (Set.Ici 0) := by
  open scoped Matrix.Norms.Operator in
  intro t₁ _ t₂ _ hle
  dsimp only
  rw [uniformErrorBound_def, uniformErrorBound_def]
  have h1m : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hpref : 0 ≤
      (4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 / (1 - κ) ^ 2 +
        (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 / (1 - κ) := by
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hpref
  have hcont : Continuous (fun τ : ℝ ↦ ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖) :=
    continuous_norm.comp (Matrix.continuous_exp_smul _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t₁) (hcont.intervalIntegrable t₁ t₂)]
  have hnonneg : 0 ≤ ∫ τ in t₁..t₂, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖ :=
    intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
  linarith

/-- Normalized relative error bound `‖\bm{e}(t)‖ / ‖(\overline{\bm{\rho}}, \overline{\varphi})‖
≤ \bm{E}_U(t, \kappa)`. -/
theorem rel_stateError_norm_le_uniformErrorBound [Fintype Vs] [Nonempty Vw]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ} {κ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    (hrelρ : ∀ t ∈ I, ∀ j : Vw, |ρ t j - ρBar j| ≤ κ * ρBar j)
    (hrelφ : ∀ t ∈ I, ∀ k : E, |φ t k - φBar k| ≤ κ * φBar k)
    {t : ℝ} (ht₀ : 0 ≤ t) (htI : Set.Icc 0 t ⊆ I) :
    ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ / ‖Sum.elim ρBar φBar‖ ≤
      G.uniformErrorBound ρBar φBar μBar t κ := by
  open scoped Matrix.Norms.Operator in
  have hnBar_pos : 0 < ‖Sum.elim ρBar φBar‖ := by
    rw [norm_sumElim]; exact lt_of_lt_of_le (norm_density_pos_of_pos hρBar) (le_max_left _ _)
  have hbd := G.stateError_norm_le_uniform hρBar hφBar μBar sBar w hκ₀ hκ₁
    hnonlin hlin hinit hrelρ hrelφ ht₀ htI
  rw [uniformErrorBound_def, div_le_iff₀ hnBar_pos]
  calc
    ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖
        ≤ (((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖) * κ ^ 2) / (1 - κ) ^ 2 +
            ((2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖) * κ ^ 2) / (1 - κ)) *
            ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖ := hbd
    _ = (((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 /
            (1 - κ) ^ 2 +
          (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 / (1 - κ)) *
          ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖) *
        ‖Sum.elim ρBar φBar‖ := by
      have hn : ‖Sum.elim ρBar φBar‖ ≠ 0 := hnBar_pos.ne'; field_simp

/-- Under Hurwitz stability of $\overline{A}$, `t ↦ G.uniformErrorBound ρBar φBar μBar t κ`
converges to a finite limit as `t → ∞`. -/
theorem tendsto_uniformErrorBound_atTop (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (κ : ℝ)
    (hHurwitz : (G.stateMatrix ρBar φBar μBar).IsHurwitzStable) :
    ∃ L : ℝ, Filter.Tendsto (fun t : ℝ ↦ G.uniformErrorBound ρBar φBar μBar t κ)
      Filter.atTop (nhds L) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨B, _, hB_lim⟩ := tendsto_integral_linfty_opNorm_exp_of_isHurwitzStable hHurwitz
  let pref :=
    (4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 / (1 - κ) ^ 2 +
      (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) * κ ^ 2 / (1 - κ)
  refine ⟨pref * B, ?_⟩
  simpa [uniformErrorBound_def, pref] using hB_lim.const_mul pref

end UniformErrorBound

/-! ### Part 4: Theorem 3 (Time-Varying Error Bound) and Sinusoidal Envelope -/

section TimeVaryingErrorBound

variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

/-- **Theorem 3 (`\eqref{eq:tv_bound}`, explicit constant)**: when componentwise relative
variations are bounded by `0 ≤ γ(τ) ≤ γMax < 1`, the solution discrepancy satisfies
`‖\bm{e}(t)‖ ≤ c \int_0^t \gamma^2(\tau) \|e^{\overline{A}(t - \tau)}\|\,d\tau` where
`c = \frac{a}{(1 - \gamma_{\max})^2} + \frac{b}{1 - \gamma_{\max}}`. -/
theorem stateError_norm_le_timeVarying [Fintype Vs]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ} {γMax : ℝ}
    (hγ_nonneg : ∀ t ∈ I, 0 ≤ γ t)
    (hγ_le : ∀ t ∈ I, γ t ≤ γMax)
    (hγMax : γMax < 1)
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    (hrelρ : ∀ t ∈ I, ∀ j : Vw, |ρ t j - ρBar j| ≤ γ t * ρBar j)
    (hrelφ : ∀ t ∈ I, ∀ k : E, |φ t k - φBar k| ≤ γ t * φBar k)
    {t : ℝ} (ht₀ : 0 ≤ t) (htI : Set.Icc 0 t ⊆ I)
    (hγ_int : IntervalIntegrable (fun τ : ℝ ↦ γ τ ^ 2) MeasureTheory.volume 0 t) :
    (open scoped Matrix.Norms.Operator in
      let a := 4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖
      let b := 2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖
      let c := a / (1 - γMax) ^ 2 + b / (1 - γMax)
      ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
        c * ∫ τ in (0 : ℝ)..t,
          γ τ ^ 2 * ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖) := by
  open scoped Matrix.Norms.Operator in
  let A := G.stateMatrix ρBar φBar μBar
  let a := 4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖
  let b := 2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖
  let c := a / (1 - γMax) ^ 2 + b / (1 - γMax)
  have hbound := G.norm_stateError_le_duhamel_envelope ρBar φBar μBar sBar w
    hnonlin hlin hinit ht₀ htI (hγ_int.const_mul c) fun τ hτ ↦ by
      have hτI : τ ∈ I := htI ⟨hτ.1.le, hτ.2⟩
      have hγτ₀ : 0 ≤ γ τ := hγ_nonneg τ hτI
      have hγτ_le : γ τ ≤ γMax := hγ_le τ hτI
      have hγτ₁ : γ τ < 1 := lt_of_le_of_lt hγτ_le hγMax
      have h1mMax : 0 < 1 - γMax := sub_pos.mpr hγMax
      have h1mτ : 0 < 1 - γ τ := sub_pos.mpr hγτ₁
      have hrem := G.stateErrorRemainder_norm_le hρBar hφBar μBar sBar hγτ₀ hγτ₁
        (hrelρ τ hτI) (hrelφ τ hτI)
      have ht1 : a * γ τ ^ 2 / (1 - γ τ) ^ 2 ≤ (a / (1 - γMax) ^ 2) * γ τ ^ 2 := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1mMax)
            (pow_le_pow_left₀ h1mMax.le (by linarith) 2)) (sq_nonneg _)
      have ht2 : b * γ τ ^ 2 / (1 - γ τ) ≤ (b / (1 - γMax)) * γ τ ^ 2 := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) h1mMax (by linarith)) (sq_nonneg _)
      calc
        ‖G.stateErrorRemainder ρBar φBar μBar sBar (ρ τ) (φ τ)‖
            ≤ a * γ τ ^ 2 / (1 - γ τ) ^ 2 + b * γ τ ^ 2 / (1 - γ τ) := hrem
        _ ≤ (a / (1 - γMax) ^ 2) * γ τ ^ 2 + (b / (1 - γMax)) * γ τ ^ 2 := add_le_add ht1 ht2
        _ = c * γ τ ^ 2 := by dsimp only [c]; ring
  calc
    ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖
        ≤ ∫ τ in (0 : ℝ)..t, (c * γ τ ^ 2) * ‖NormedSpace.exp ((t - τ) • A)‖ := hbound
    _ = ∫ τ in (0 : ℝ)..t, c * (γ τ ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖) :=
        intervalIntegral.integral_congr fun τ _ ↦ by ring
    _ = c * ∫ τ in (0 : ℝ)..t, γ τ ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖ :=
        intervalIntegral.integral_const_mul c _

/-- Equivalent convolution form of Theorem 3 with `γ(t - τ)^2 ‖e^{\overline{A} τ}‖`. -/
theorem stateError_norm_le_timeVarying_shifted [Fintype Vs]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ} {γMax : ℝ}
    (hγ_nonneg : ∀ t ∈ I, 0 ≤ γ t)
    (hγ_le : ∀ t ∈ I, γ t ≤ γMax)
    (hγMax : γMax < 1)
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    (hrelρ : ∀ t ∈ I, ∀ j : Vw, |ρ t j - ρBar j| ≤ γ t * ρBar j)
    (hrelφ : ∀ t ∈ I, ∀ k : E, |φ t k - φBar k| ≤ γ t * φBar k)
    {t : ℝ} (ht₀ : 0 ≤ t) (htI : Set.Icc 0 t ⊆ I)
    (hγ_int : IntervalIntegrable (fun τ : ℝ ↦ γ τ ^ 2) MeasureTheory.volume 0 t) :
    (open scoped Matrix.Norms.Operator in
      let a := 4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖
      let b := 2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖
      let c := a / (1 - γMax) ^ 2 + b / (1 - γMax)
      ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
        c * ∫ τ in (0 : ℝ)..t,
          γ (t - τ) ^ 2 * ‖NormedSpace.exp (τ • G.stateMatrix ρBar φBar μBar)‖) := by
  open scoped Matrix.Norms.Operator in
  have hbd := G.stateError_norm_le_timeVarying hρBar hφBar μBar sBar w
    hγ_nonneg hγ_le hγMax hnonlin hlin hinit hrelρ hrelφ ht₀ htI hγ_int
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ γ (t - u) ^ 2 * ‖NormedSpace.exp (u • G.stateMatrix ρBar φBar μBar)‖)
    t (a := 0) (b := t)
  simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
  simpa [hcomp] using hbd

/-- **Theorem 3 (`\eqref{eq:tv_bound}`, positive-constant form)**: on a nonempty network, there
exists a strictly positive constant `c > 0` satisfying the time-varying error bound. -/
theorem exists_pos_constant_stateError_le_timeVarying [Fintype Vs] [Nonempty Vs] [Nonempty Vw]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ} {γMax : ℝ}
    (hγ_nonneg : ∀ t ∈ I, 0 ≤ γ t)
    (hγ_le : ∀ t ∈ I, γ t ≤ γMax)
    (hγMax : γMax < 1)
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    (hrelρ : ∀ t ∈ I, ∀ j : Vw, |ρ t j - ρBar j| ≤ γ t * ρBar j)
    (hrelφ : ∀ t ∈ I, ∀ k : E, |φ t k - φBar k| ≤ γ t * φBar k) :
    (open scoped Matrix.Norms.Operator in
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → Set.Icc 0 t ⊆ I →
        IntervalIntegrable (fun τ : ℝ ↦ γ τ ^ 2) MeasureTheory.volume 0 t →
        ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ ≤
          c * ∫ τ in (0 : ℝ)..t,
            γ τ ^ 2 * ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖) := by
  open scoped Matrix.Norms.Operator in
  let a := 4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖
  let b := 2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖
  refine ⟨a / (1 - γMax) ^ 2 + b / (1 - γMax), ?_, fun t ht₀ htI hγ_int ↦ ?_⟩
  · have ha : 0 < a := by
      have := G.nominalAlpha_norm_pos hρBar hφBar; have := norm_density_pos_of_pos hρBar; positivity
    have hb : 0 < b := by
      have := G.nominalBeta_norm_pos hρBar hφBar; have := G.norm_flux_pos_of_pos hφBar; positivity
    have h1m : 0 < 1 - γMax := sub_pos.mpr hγMax; positivity
  · exact G.stateError_norm_le_timeVarying hρBar hφBar μBar sBar w
      hγ_nonneg hγ_le hγMax hnonlin hlin hinit hrelρ hrelφ ht₀ htI hγ_int

/-- Sinusoidal flow-variation envelope $\gamma(t) = \kappa |\sin(2\pi t / T)|$ with amplitude
$\kappa$ and period $T$. -/
noncomputable def sinusoidalVariation (κ T t : ℝ) : ℝ :=
  κ * |Real.sin (2 * Real.pi * t / T)|

lemma sinusoidalVariation_def (κ T t : ℝ) :
    sinusoidalVariation κ T t = κ * |Real.sin (2 * Real.pi * t / T)| := by
  rw [sinusoidalVariation]

lemma sinusoidalVariation_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (T t : ℝ) :
    0 ≤ sinusoidalVariation κ T t := by
  rw [sinusoidalVariation_def]; exact mul_nonneg hκ (abs_nonneg _)

lemma sinusoidalVariation_le {κ : ℝ} (hκ : 0 ≤ κ) (T t : ℝ) :
    sinusoidalVariation κ T t ≤ κ := by
  rw [sinusoidalVariation_def]; exact mul_le_of_le_one_right hκ (Real.abs_sin_le_one _)

@[simp, grind =] lemma sinusoidalVariation_sq (κ T t : ℝ) :
    sinusoidalVariation κ T t ^ 2 = κ ^ 2 * Real.sin (2 * Real.pi * t / T) ^ 2 := by
  rw [sinusoidalVariation_def, mul_pow, sq_abs]

/-- Sinusoidal time-varying relative error bound $\bm{E}_T(t, \kappa)$ (`\eqref{eq:tv_error_bound}`)
normalized by `‖(\overline{\bm{\rho}}, \overline{\varphi})‖`. -/
noncomputable def timeVaryingErrorBound
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (γMax κ T t : ℝ) : ℝ :=
  open scoped Matrix.Norms.Operator in
  let nBar := ‖Sum.elim ρBar φBar‖
  let a₀ := 4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / nBar
  let b₀ := 2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / nBar
  let c₀ := a₀ / (1 - γMax) ^ 2 + b₀ / (1 - γMax)
  c₀ * ∫ τ in (0 : ℝ)..t,
    κ ^ 2 * Real.sin (2 * Real.pi * τ / T) ^ 2 *
      ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖

lemma timeVaryingErrorBound_def
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (γMax κ T t : ℝ) :
    G.timeVaryingErrorBound ρBar φBar μBar γMax κ T t =
      open scoped Matrix.Norms.Operator in
      ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax) ^ 2 +
        (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax)) *
        ∫ τ in (0 : ℝ)..t,
          κ ^ 2 * Real.sin (2 * Real.pi * τ / T) ^ 2 *
            ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖ := by
  rw [timeVaryingErrorBound]

@[simp, grind =] lemma timeVaryingErrorBound_zero
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (γMax κ T : ℝ) :
    G.timeVaryingErrorBound ρBar φBar μBar γMax κ T 0 = 0 := by
  simp [timeVaryingErrorBound_def]

/-- Under sinusoidal variation bounds `γ(t) = κ |sin(2π t / T)|` with `0 ≤ κ ≤ γMax < 1`, the
normalized relative error satisfies
`‖\bm{e}(t)‖ / ‖(\overline{\bm{\rho}}, \overline{\varphi})‖ ≤ \bm{E}_T(t, \kappa)`. -/
theorem rel_stateError_norm_le_timeVaryingErrorBound [Fintype Vs] [Nonempty Vw]
    {ρBar : Vw → ℝ} (hρBar : ∀ j : Vw, 0 < ρBar j)
    {φBar : E → ℝ} (hφBar : ∀ k : E, 0 < φBar k)
    (μBar : E → ℝ) (sBar : Vs → ℝ) (w : ℝ → Vw → ℝ)
    {ρ ρLin : ℝ → Vw → ℝ} {φ φLin : ℝ → E → ℝ} {I : Set ℝ}
    {γMax κ T : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ_le : κ ≤ γMax) (hγMax : γMax < 1)
    (hnonlin : G.IsInertialNonlinearODESolution ρ φ (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hlin : G.IsInertialLinearODESolution ρBar φBar μBar sBar ρLin φLin
      (fun _ ↦ μBar) (fun _ ↦ sBar) w I)
    (hinit : ρ 0 = ρLin 0 ∧ φ 0 = φLin 0)
    (hrelρ : ∀ t ∈ I, ∀ j : Vw, |ρ t j - ρBar j| ≤ sinusoidalVariation κ T t * ρBar j)
    (hrelφ : ∀ t ∈ I, ∀ k : E, |φ t k - φBar k| ≤ sinusoidalVariation κ T t * φBar k)
    {t : ℝ} (ht₀ : 0 ≤ t) (htI : Set.Icc 0 t ⊆ I) :
    ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖ / ‖Sum.elim ρBar φBar‖ ≤
      G.timeVaryingErrorBound ρBar φBar μBar γMax κ T t := by
  open scoped Matrix.Norms.Operator in
  have hnBar_pos : 0 < ‖Sum.elim ρBar φBar‖ := by
    rw [norm_sumElim]; exact lt_of_lt_of_le (norm_density_pos_of_pos hρBar) (le_max_left _ _)
  have hsin_cont : Continuous (fun τ : ℝ ↦ sinusoidalVariation κ T τ ^ 2) := by
    simp only [sinusoidalVariation_sq]
    exact continuous_const.mul
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T)).pow 2)
  have hbd := G.stateError_norm_le_timeVarying hρBar hφBar μBar sBar w
    (fun τ _ ↦ sinusoidalVariation_nonneg hκ₀ T τ)
    (fun τ _ ↦ (sinusoidalVariation_le hκ₀ T τ).trans hκ_le)
    hγMax hnonlin hlin hinit hrelρ hrelφ ht₀ htI (hsin_cont.intervalIntegrable 0 t)
  rw [timeVaryingErrorBound_def, div_le_iff₀ hnBar_pos]
  simp only [sinusoidalVariation_sq] at hbd
  calc
    ‖stateError (ρ t) (ρLin t) (φ t) (φLin t)‖
        ≤ ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖) / (1 - γMax) ^ 2 +
            (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖) / (1 - γMax)) *
            ∫ τ in (0 : ℝ)..t,
              κ ^ 2 * Real.sin (2 * Real.pi * τ / T) ^ 2 *
                ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖ := hbd
    _ = (((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax) ^ 2 +
          (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax)) *
          ∫ τ in (0 : ℝ)..t,
            κ ^ 2 * Real.sin (2 * Real.pi * τ / T) ^ 2 *
              ‖NormedSpace.exp ((t - τ) • G.stateMatrix ρBar φBar μBar)‖) *
        ‖Sum.elim ρBar φBar‖ := by
      have hn : ‖Sum.elim ρBar φBar‖ ≠ 0 := hnBar_pos.ne'; field_simp

/-- The sinusoidal time-varying error bound `timeVaryingErrorBound` is bounded above by the
uniform error bound `uniformErrorBound` at `γMax` for all `0 ≤ κ ≤ γMax < 1` and `t ≥ 0`. -/
theorem timeVaryingErrorBound_le_uniformErrorBound
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) {γMax κ T t : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ_le : κ ≤ γMax) (hγMax : γMax < 1) (ht₀ : 0 ≤ t) :
    G.timeVaryingErrorBound ρBar φBar μBar γMax κ T t ≤
      G.uniformErrorBound ρBar φBar μBar t γMax := by
  open scoped Matrix.Norms.Operator in
  rw [timeVaryingErrorBound_def, uniformErrorBound_def]
  let A := G.stateMatrix ρBar φBar μBar
  have h1m : 0 < 1 - γMax := sub_pos.mpr hγMax
  have hc₀ : 0 ≤
      (4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax) ^ 2 +
        (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax) := by
    positivity
  have hsin_cont : Continuous
      (fun τ : ℝ ↦
        κ ^ 2 * Real.sin (2 * Real.pi * τ / T) ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖) :=
    (continuous_const.mul
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T)).pow 2)).mul
      (continuous_norm.comp
        ((Matrix.continuous_exp_smul A).comp (continuous_const.sub continuous_id)))
  have hexp_cont : Continuous (fun τ : ℝ ↦ γMax ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖) :=
    continuous_const.mul
      (continuous_norm.comp
        ((Matrix.continuous_exp_smul A).comp (continuous_const.sub continuous_id)))
  have hint_le :
      (∫ τ in (0 : ℝ)..t,
        κ ^ 2 * Real.sin (2 * Real.pi * τ / T) ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖) ≤
      ∫ τ in (0 : ℝ)..t, γMax ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖ := by
    refine intervalIntegral.integral_mono_on ht₀ (hsin_cont.intervalIntegrable 0 t)
      (hexp_cont.intervalIntegrable 0 t) fun τ _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsin1 : Real.sin (2 * Real.pi * τ / T) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hκ2 : κ ^ 2 ≤ γMax ^ 2 := pow_le_pow_left₀ hκ₀ hκ_le 2
    nlinarith [sq_nonneg κ]
  have hshift : (∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp ((t - τ) • A)‖) =
      ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • A)‖ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ ‖NormedSpace.exp (u • A)‖) t (a := 0) (b := t)
    simpa [sub_self, sub_zero] using hcomp
  calc
    ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax) ^ 2 +
        (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax)) *
        ∫ τ in (0 : ℝ)..t,
          κ ^ 2 * Real.sin (2 * Real.pi * τ / T) ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖
        ≤ ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax) ^ 2 +
            (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) / (1 - γMax)) *
            ∫ τ in (0 : ℝ)..t, γMax ^ 2 * ‖NormedSpace.exp ((t - τ) • A)‖ :=
          mul_le_mul_of_nonneg_left hint_le hc₀
    _ = ((4 * ‖G.nominalAlpha ρBar φBar‖ * ‖ρBar‖ / ‖Sum.elim ρBar φBar‖) * γMax ^ 2 /
            (1 - γMax) ^ 2 +
          (2 * ‖G.nominalBeta ρBar φBar‖ * ‖φBar‖ / ‖Sum.elim ρBar φBar‖) * γMax ^ 2 /
            (1 - γMax)) *
          ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • A)‖ := by
        rw [intervalIntegral.integral_const_mul, hshift]; ring

end TimeVaryingErrorBound

/-! ### Part 5: Concrete Subsonic Hurwitz-Stable Pipeline Network Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete connected, loopless single-pipe gas network (`0_s -> 0_w`) with unit length,
unit diameter, friction factor `2`, and unit sound speed. -/
def unitSubsonicPipeNetwork : GasNetwork (Fin 1) (Fin 1) (Fin 1) where
  src _ := Sum.inl 0
  dst _ := Sum.inr 0
  compressors := ∅
  length _ := 1
  diameter _ := 1
  friction _ := 2
  soundSpeed := 1
  loopless _ h := by cases h
  supply_outgoing _ _ h := by cases h
  connected := (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨(Sum.inr 0 : Fin 1 ⊕ Fin 1), fun u ↦ by
      rcases u with i | j
      · fin_cases i; exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromRel_adj])
      · fin_cases j; exact SimpleGraph.Reachable.refl _⟩
  length_pos _ := zero_lt_one
  diameter_pos _ := zero_lt_one
  friction_pos _ := zero_lt_two
  soundSpeed_pos := zero_lt_one

/-- Nominal steady density $\overline{\rho}_0 = 1$ on `unitSubsonicPipeNetwork`. -/
def unitSubsonicNomDensity : Fin 1 → ℝ := fun _ ↦ 1

/-- Nominal steady mass flux $\overline{\varphi}_0 = 1/2$ on `unitSubsonicPipeNetwork`. -/
noncomputable def unitSubsonicNomFlux : Fin 1 → ℝ := fun _ ↦ 1 / 2

/-- Nominal supply density $\overline{s}_0 = 5/4$ on `unitSubsonicPipeNetwork`. -/
noncomputable def unitSubsonicNomSupply : Fin 1 → ℝ := fun _ ↦ 5 / 4

/-- Nominal withdrawal rate $\overline{w}_0 = \pi / 8$ balancing $\overline{\varphi}_0 = 1/2$. -/
noncomputable def unitSubsonicNomWithdrawal : Fin 1 → ℝ := fun _ ↦ Real.pi / 8

@[simp] lemma unitSubsonicNomDensity_apply (j : Fin 1) : unitSubsonicNomDensity j = 1 := by rfl

@[simp] lemma unitSubsonicNomFlux_apply (k : Fin 1) : unitSubsonicNomFlux k = 1 / 2 := by rfl

@[simp] lemma unitSubsonicNomSupply_apply (i : Fin 1) : unitSubsonicNomSupply i = 5 / 4 := by rfl

@[simp] lemma unitSubsonicNomWithdrawal_apply (j : Fin 1) :
    unitSubsonicNomWithdrawal j = Real.pi / 8 := by rfl

private lemma unitSubsonicPipe_dstWithdrawal :
    unitSubsonicPipeNetwork.dstWithdrawal 0 = 0 :=
  (unitSubsonicPipeNetwork.dstWithdrawal_eq_iff (k := 0) (j := 0)).mpr rfl

private lemma unitSubsonicPipe_withdrawalVolume :
    unitSubsonicPipeNetwork.withdrawalVolume 0 = Real.pi / 4 := by
  rw [withdrawalVolume_def, Fin.sum_univ_one, unitSubsonicPipe_dstWithdrawal]
  simp [unitSubsonicPipeNetwork, area_def]

private lemma unitSubsonicPipe_hasIncoming :
    unitSubsonicPipeNetwork.HasIncomingAtWithdrawals := fun j ↦ by
  fin_cases j; exact ⟨0, rfl⟩

/-- Explicit density-component RHS on `unitSubsonicPipeNetwork`:
$\dot{\rho}_0 = \varphi_0 - (4 / \pi) w_0$. -/
theorem unitSubsonicPipe_nonlinearDensityRhs_apply (φ w : Fin 1 → ℝ) :
    unitSubsonicPipeNetwork.nonlinearDensityRhs φ w 0 = φ 0 - (4 / Real.pi) * w 0 := by
  rw [nonlinearDensityRhs_def, unitSubsonicPipe_hasIncoming.inv_massMatrix]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, signedIncidence_apply, areaMatrix_def]
  have hdiag : (Matrix.diagonal fun j : Fin 1 ↦
      (unitSubsonicPipeNetwork.withdrawalVolume j)⁻¹) 0 0 = (Real.pi / 4)⁻¹ := by
    simp [unitSubsonicPipe_withdrawalVolume]
  have harea : (Matrix.diagonal unitSubsonicPipeNetwork.area) 0 0 = Real.pi / 4 := by
    simp [unitSubsonicPipeNetwork, area_def]
  rw [hdiag, harea, unitSubsonicPipe_dstWithdrawal]
  dsimp [unitSubsonicPipeNetwork]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Explicit flux-component RHS on `unitSubsonicPipeNetwork` at nominal supply $5/4$ and unit
compression: $\dot{\varphi}_0 = 5/4 - \rho_0 - \varphi_0 |\varphi_0| / \rho_0$. -/
theorem unitSubsonicPipe_nonlinearFluxRhs_apply (ρ φ : Fin 1 → ℝ) :
    unitSubsonicPipeNetwork.nonlinearFluxRhs ρ φ (fun _ ↦ 1) unitSubsonicNomSupply 0 =
      5 / 4 - ρ 0 - φ 0 * |φ 0| / ρ 0 := by
  rw [nonlinearFluxRhs_apply, unitSubsonicPipe_dstWithdrawal]
  dsimp [unitSubsonicPipeNetwork, unitSubsonicNomSupply]
  ring

/-- Exact equilibrium identity for `nonlinearStateRhs` at the nominal subsonic state on
`unitSubsonicPipeNetwork`. -/
theorem unitSubsonicPipe_nonlinearStateRhs_nom_eq_zero :
    unitSubsonicPipeNetwork.nonlinearStateRhs unitSubsonicNomDensity unitSubsonicNomFlux
      (fun _ ↦ 1) unitSubsonicNomSupply unitSubsonicNomWithdrawal = 0 := by
  ext u; rcases u with j | k
  · rw [Fin.eq_zero j, nonlinearStateRhs_inl, unitSubsonicPipe_nonlinearDensityRhs_apply,
      unitSubsonicNomFlux_apply, unitSubsonicNomWithdrawal_apply, Pi.zero_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  · rw [Fin.eq_zero k, nonlinearStateRhs_inr, unitSubsonicPipe_nonlinearFluxRhs_apply,
      unitSubsonicNomDensity_apply, unitSubsonicNomFlux_apply, Pi.zero_apply]
    norm_num

/-- Exact equilibrium identity for `linearStateRhs` at the nominal subsonic state on
`unitSubsonicPipeNetwork`. -/
theorem unitSubsonicPipe_linearStateRhs_nom_eq_zero :
    unitSubsonicPipeNetwork.linearStateRhs unitSubsonicNomDensity unitSubsonicNomFlux
      (fun _ ↦ 1) unitSubsonicNomSupply unitSubsonicNomDensity unitSubsonicNomFlux
      (fun _ ↦ 1) unitSubsonicNomSupply unitSubsonicNomWithdrawal = 0 := by
  have hrem := unitSubsonicPipeNetwork.nonlinearStateRhs_sub_linearStateRhs
    unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
    unitSubsonicNomDensity unitSubsonicNomDensity
    unitSubsonicNomFlux unitSubsonicNomFlux unitSubsonicNomWithdrawal
  have hrem0 : unitSubsonicPipeNetwork.stateErrorRemainder unitSubsonicNomDensity
      unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      unitSubsonicNomDensity unitSubsonicNomFlux = 0 := by
    have hbd := unitSubsonicPipeNetwork.stateErrorRemainder_norm_le
      (ρBar := unitSubsonicNomDensity) (fun _ ↦ by simp)
      (φBar := unitSubsonicNomFlux) (fun _ ↦ by norm_num)
      (fun _ ↦ 1) unitSubsonicNomSupply
      (ρ := unitSubsonicNomDensity) (φ := unitSubsonicNomFlux) (γ := 0) le_rfl zero_lt_one
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      add_zero, norm_le_zero_iff] at hbd
    exact hbd
  rw [unitSubsonicPipe_nonlinearStateRhs_nom_eq_zero, stateError_self, Matrix.mulVec_zero, hrem0,
    add_zero, zero_sub, neg_eq_zero] at hrem
  exact hrem

/-- Explicit entry formula for `unitSubsonicPipeNetwork.stateMatrix` at the subsonic nominal
state `(1, 1/2, 1)`: `[[0, 1], [-3/4, -1]]`. -/
theorem unitSubsonicPipe_stateMatrix_eq :
    unitSubsonicPipeNetwork.stateMatrix unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) =
      Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((-3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  ext u v; rcases u with j₁ | k₁ <;> rcases v with j₂ | k₂
  · rw [Fin.eq_zero j₁, Fin.eq_zero j₂]; simp
  · rw [Fin.eq_zero j₁, Fin.eq_zero k₂, stateMatrix_inl_inr,
      unitSubsonicPipe_hasIncoming.inv_massMatrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, signedIncidence_apply,
      areaMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq]
    have hdiag : (Matrix.diagonal fun j : Fin 1 ↦
        (unitSubsonicPipeNetwork.withdrawalVolume j)⁻¹) 0 0 = (Real.pi / 4)⁻¹ := by
      simp [unitSubsonicPipe_withdrawalVolume]
    have harea : (Matrix.diagonal unitSubsonicPipeNetwork.area) 0 0 = Real.pi / 4 := by
      simp [unitSubsonicPipeNetwork, area_def]
    rw [hdiag, harea, unitSubsonicPipe_dstWithdrawal]
    dsimp [unitSubsonicPipeNetwork]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  · rw [Fin.eq_zero k₁, Fin.eq_zero j₂]
    simp only [stateMatrix_inr_inl, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
      nominalAlpha_apply_self, posIncidence_apply, Matrix.smul_apply, smul_eq_mul,
      inv_lengthMatrix, withdrawalIncidence_apply, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq]
    have hdiag : (Matrix.diagonal fun k : Fin 1 ↦
        (unitSubsonicPipeNetwork.length k)⁻¹) 0 0 = 1 := by
      simp [unitSubsonicPipeNetwork]
    rw [hdiag, unitSubsonicPipe_dstWithdrawal]
    dsimp [unitSubsonicPipeNetwork, unitSubsonicNomDensity, unitSubsonicNomFlux]
    norm_num
  · rw [Fin.eq_zero k₁, Fin.eq_zero k₂]
    simp only [stateMatrix_inr_inr, nominalBeta_apply_self, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [unitSubsonicPipe_dstWithdrawal]
    dsimp [unitSubsonicPipeNetwork, unitSubsonicNomDensity, unitSubsonicNomFlux]
    norm_num

/-- Exact closed-form flux component of `stateErrorRemainder` on `unitSubsonicPipeNetwork` for
$\rho_0 > 0$ and $\varphi_0 \ge 0$: $r_{\varphi} = -(\varphi_0 - \rho_0 / 2)^2 / \rho_0$. -/
theorem unitSubsonicPipe_stateErrorRemainder_inr (ρ φ : Fin 1 → ℝ) (hρ : 0 < ρ 0)
    (hφ : 0 ≤ φ 0) :
    unitSubsonicPipeNetwork.stateErrorRemainder unitSubsonicNomDensity unitSubsonicNomFlux
      (fun _ ↦ 1) unitSubsonicNomSupply ρ φ (Sum.inr 0) = -((φ 0 - ρ 0 / 2) ^ 2) / ρ 0 := by
  have hdiff := congr_fun (unitSubsonicPipeNetwork.nonlinearStateRhs_sub_linearStateRhs
    unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
    ρ unitSubsonicNomDensity φ unitSubsonicNomFlux unitSubsonicNomWithdrawal) (Sum.inr 0)
  rw [Pi.sub_apply, Pi.add_apply, unitSubsonicPipe_linearStateRhs_nom_eq_zero, Pi.zero_apply,
    sub_zero, nonlinearStateRhs_inr, unitSubsonicPipe_nonlinearFluxRhs_apply, abs_of_nonneg hφ]
    at hdiff
  have hmv : (unitSubsonicPipeNetwork.stateMatrix unitSubsonicNomDensity unitSubsonicNomFlux
      (fun _ ↦ 1) *ᵥ stateError ρ unitSubsonicNomDensity φ unitSubsonicNomFlux) (Sum.inr 0) =
      -(3 / 4) * (ρ 0 - 1) - (φ 0 - 1 / 2) := by
    rw [unitSubsonicPipe_stateMatrix_eq]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, stateError_inl, stateError_inr, unitSubsonicNomDensity_apply,
      unitSubsonicNomFlux_apply]
    ring
  rw [hmv] at hdiff
  have hρne : ρ 0 ≠ 0 := hρ.ne'
  field_simp [hρne] at hdiff ⊢
  linarith

/-- The linearized state matrix $\overline{A} = \begin{bmatrix} 0 & 1 \\ -3/4 & -1 \end{bmatrix}$
of `unitSubsonicPipeNetwork` at subsonic flux $\overline{\varphi}_0 = 1/2$ is Hurwitz stable
(its eigenvalues are $-1/2 \pm i / \sqrt{2}$). -/
theorem isHurwitzStable_unitSubsonicPipe_stateMatrix :
    (unitSubsonicPipeNetwork.stateMatrix unitSubsonicNomDensity unitSubsonicNomFlux
      (fun _ ↦ 1)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  rw [unitSubsonicPipe_stateMatrix_eq] at hmv
  have h0 : v (Sum.inr 0) = z * v (Sum.inl 0) := by
    have h := congr_fun hmv (Sum.inl 0)
    simpa [Matrix.mulVec, dotProduct] using h
  have h1 : ((-3 / 4 : ℝ) : ℂ) * v (Sum.inl 0) + ((-1 : ℝ) : ℂ) * v (Sum.inr 0) =
      z * v (Sum.inr 0) := by
    have h := congr_fun hmv (Sum.inr 0)
    simpa [Matrix.mulVec, dotProduct] using h
  have hv0_ne : v (Sum.inl 0) ≠ 0 := by
    intro hv0
    apply hv; ext u; rcases u with j | k
    · fin_cases j; exact hv0
    · fin_cases k; change v (Sum.inr 0) = 0; rw [h0, hv0, mul_zero]
  have hquad : z ^ 2 + z + (3 / 4 : ℂ) = 0 := by
    rw [h0] at h1
    push_cast at h1
    have hfac : (z ^ 2 + z + (3 / 4 : ℂ)) * v (Sum.inl 0) = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.mp hfac).resolve_right hv0_ne
  have him : (z ^ 2 + z + (3 / 4 : ℂ)).im = 0 := by rw [hquad, Complex.zero_im]
  simp only [sq, Complex.add_im, Complex.mul_im] at him
  norm_num at him
  have hmul : (2 * z.re + 1) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hre1 | hzim
  · linarith
  · have hre : (z ^ 2 + z + (3 / 4 : ℂ)).re = 0 := by rw [hquad, Complex.zero_re]
    simp only [sq, Complex.add_re, Complex.mul_re, hzim] at hre
    norm_num at hre
    nlinarith [mul_self_nonneg (z.re + 1 / 2)]

/-- Joint non-vacuity witness instantiating all hypotheses of Theorems 2 and 3 on
`unitSubsonicPipeNetwork`: the nominal subsonic state `(1, 1/2)` is an exact equilibrium solution
of both the nonlinear and linearized ODE systems on `ℝ`, $\overline{A}$ is Hurwitz stable, and
both the uniform and sinusoidal relative error bounds vanish identically at the equilibrium. -/
theorem unitSubsonicPipe_joint_error_bounds :
    (unitSubsonicPipeNetwork.stateMatrix unitSubsonicNomDensity unitSubsonicNomFlux
      (fun _ ↦ 1)).IsHurwitzStable ∧
    unitSubsonicPipeNetwork.IsInertialNonlinearODESolution
      (fun _ ↦ unitSubsonicNomDensity) (fun _ ↦ unitSubsonicNomFlux)
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) (fun _ ↦ unitSubsonicNomWithdrawal) Set.univ ∧
    unitSubsonicPipeNetwork.IsInertialLinearODESolution
      unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      (fun _ ↦ unitSubsonicNomDensity) (fun _ ↦ unitSubsonicNomFlux)
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply) (fun _ ↦ unitSubsonicNomWithdrawal) Set.univ ∧
    ∀ t : ℝ, 0 ≤ t →
      ‖stateError unitSubsonicNomDensity unitSubsonicNomDensity
        unitSubsonicNomFlux unitSubsonicNomFlux‖ /
        ‖Sum.elim unitSubsonicNomDensity unitSubsonicNomFlux‖ ≤
      unitSubsonicPipeNetwork.timeVaryingErrorBound
        unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) (1 / 2) (1 / 4) 3600 t := by
  have hnonlin : unitSubsonicPipeNetwork.IsInertialNonlinearODESolution
      (fun _ ↦ unitSubsonicNomDensity) (fun _ ↦ unitSubsonicNomFlux)
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply)
      (fun _ ↦ unitSubsonicNomWithdrawal) Set.univ := fun t _ ↦
    ⟨fun j ↦ by fin_cases j; exact zero_lt_one,
      by rw [unitSubsonicPipe_nonlinearStateRhs_nom_eq_zero]; exact hasDerivAt_const t _⟩
  have hlin : unitSubsonicPipeNetwork.IsInertialLinearODESolution
      unitSubsonicNomDensity unitSubsonicNomFlux (fun _ ↦ 1) unitSubsonicNomSupply
      (fun _ ↦ unitSubsonicNomDensity) (fun _ ↦ unitSubsonicNomFlux)
      (fun _ _ ↦ 1) (fun _ ↦ unitSubsonicNomSupply)
      (fun _ ↦ unitSubsonicNomWithdrawal) Set.univ := fun t _ ↦ by
    rw [unitSubsonicPipe_linearStateRhs_nom_eq_zero]; exact hasDerivAt_const t _
  refine ⟨isHurwitzStable_unitSubsonicPipe_stateMatrix, hnonlin, hlin, fun t ht₀ ↦ ?_⟩
  refine unitSubsonicPipeNetwork.rel_stateError_norm_le_timeVaryingErrorBound
    (fun j ↦ by fin_cases j; exact zero_lt_one)
    (fun k ↦ by fin_cases k; norm_num [unitSubsonicNomFlux])
    (fun _ ↦ 1) unitSubsonicNomSupply (fun _ ↦ unitSubsonicNomWithdrawal)
    (by norm_num) (by norm_num) (by norm_num) hnonlin hlin ⟨rfl, rfl⟩
    (fun s _ j ↦ ?_) (fun s _ k ↦ ?_) ht₀ (Set.subset_univ _)
  · fin_cases j
    have hnonneg : 0 ≤ sinusoidalVariation (1 / 4) 3600 s * unitSubsonicNomDensity 0 :=
      mul_nonneg (sinusoidalVariation_nonneg (by norm_num) _ _) zero_le_one
    simpa [sub_self, abs_zero] using hnonneg
  · fin_cases k
    have hnonneg : 0 ≤ sinusoidalVariation (1 / 4) 3600 s * unitSubsonicNomFlux 0 :=
      mul_nonneg (sinusoidalVariation_nonneg (by norm_num) _ _) (by norm_num [unitSubsonicNomFlux])
    simpa [sub_self, abs_zero] using hnonneg

end NonVacuityWitness

end GasNetwork

end Papers.arxiv_2305_06658
