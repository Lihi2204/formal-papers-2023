module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07889.RadialOxygen

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Radial Volume Dynamics, Linearized Eigenvalue, and Radial Stability

Formalization of the radial ODE dynamics, implicit-differentiation eigenvalue formula, and
Proposition 3.1 (linear radial stability for `r_p ≤ exp(-1)`) from Section 3.1 of Erik Blom and
Stefan Engblom, *Morphological stability for in silico models of avascular tumors*
(`arXiv:2309.07889`, `main.tex` lines 956–1044), building on
`Papers.«arxiv-2309.07889».RadialOxygen`.

## Main declarations

- `Papers.«arxiv-2309.07889».radialVolumeDeriv`, `Papers.«arxiv-2309.07889».radEigenvalue`,
  `Papers.«arxiv-2309.07889».deriv_radialVolumeDeriv_eq_radEigenvalue`: radial volume ODE
  (`eq:PDE_regional_dynamics`) and linearized eigenvalue (`eq:rad_eigenvalue`) via implicit
  differentiation of `radialThresholdRHS`.
- `Papers.«arxiv-2309.07889».radEigenvalueEta`,
  `Papers.«arxiv-2309.07889».radEigenvalue_eq_radEigenvalueEta`,
  `Papers.«arxiv-2309.07889».neg_le_exp_neg_sub_one_mul_one_add_half`,
  `Papers.«arxiv-2309.07889».radEigenvalueEta_neg`,
  `Papers.«arxiv-2309.07889».radEigenvalue_neg_of_stationary`,
  `Papers.«arxiv-2309.07889».tendsto_radEigenvalueEta_zero`,
  `Papers.«arxiv-2309.07889».tendsto_radEigenvalueEta_one`: Proposition 3.1
  (`proposition:rad_stab`) proving radial stability `Λ_r < 0` for `r_p ≤ exp(-1)` and its boundary
  limits `η → 0⁺`, `η → 1⁻`.
- `Papers.«arxiv-2309.07889».standardStationaryRadii`,
  `Papers.«arxiv-2309.07889».standardStationaryParams`,
  `Papers.«arxiv-2309.07889».unstableStationaryRadii`,
  `Papers.«arxiv-2309.07889».exists_stationary_radEigenvalue_pos_of_exp_neg_one_lt`: stationary
  non-vacuity (`r_p = 1/3 < exp(-1)`) and sharpness (`exp(-1) < r_p < 1`) witnesses.

## Source correspondence

- `main.tex` (`\label{subsec:analysis_radial_symmetry}`):
  - `\label{eq:PDE_regional_dynamics}`: `radialVolumeDeriv`.
  - `\label{eq:rad_eigenvalue}`: `radEigenvalue`, `deriv_radialVolumeDeriv_eq_radEigenvalue`.
  - `\label{proposition:rad_stab}`: `radEigenvalueEta`, `radEigenvalue_eq_radEigenvalueEta`,
    `neg_le_exp_neg_sub_one_mul_one_add_half`, `radEigenvalueEta_neg`,
    `radEigenvalue_neg_of_stationary`, `tendsto_radEigenvalueEta_zero`,
    `tendsto_radEigenvalueEta_one`, `exists_stationary_radEigenvalue_pos_of_exp_neg_one_lt`.

## Formalization notes

The boundary cases `r_n = 0` (`η → 0⁺`) and `r_n = r_q` (`η → 1⁻`) in
`\label{proposition:rad_stab}` are treated via the endpoint limits of `radEigenvalueEta`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open Filter Laplacian Metric Set
open scoped Topology

/-! ### 1. Radial Volume Dynamics and Linearized Eigenvalue -/

section RadialEigenvalue

/-- Right-hand side `d/dt (r_p²) = -μ_death r_n² - r_q² + r_p²` (`eq:PDE_regional_dynamics`). -/
def radialVolumeDeriv (muDeath rn rq rp : ℝ) : ℝ := -muDeath * rn ^ 2 - rq ^ 2 + rp ^ 2

theorem radialVolumeDeriv_def (muDeath rn rq rp : ℝ) :
    radialVolumeDeriv muDeath rn rq rp = -muDeath * rn ^ 2 - rq ^ 2 + rp ^ 2 := rfl

/-- Linearized radial stability eigenvalue `Λ_r` (`eq:rad_eigenvalue`). -/
def radEigenvalue (muDeath rn rq rp : ℝ) : ℝ :=
  1 - (Real.log rp / Real.log rn) *
    (muDeath + (2 * Real.log (rq / rn) / (rq ^ 2 - rn ^ 2)) * rq ^ 2)

theorem radEigenvalue_def (muDeath rn rq rp : ℝ) :
    radEigenvalue muDeath rn rq rp =
      1 - (Real.log rp / Real.log rn) *
        (muDeath + (2 * Real.log (rq / rn) / (rq ^ 2 - rn ^ 2)) * rq ^ 2) := rfl

private lemma hasDerivAt_mul_log_sub_self {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (hft : f t ≠ 0) :
    HasDerivAt (fun s ↦ f s * Real.log (f s) - f s) (f' * Real.log (f t)) t := by
  refine ((hf.mul (hf.log hft)).sub hf).congr_deriv ?_; field_simp [hft]; ring

/-- **Implicit differentiation derivation (`eq:rad_eigenvalue`)**:
differentiating the regional threshold relations along `t ↦ (r_n(t), r_q(t), r_p(t))` yields
`d/dt (-μ_death r_n² - r_q² + r_p²) = Λ_r · d/dt (r_p²)`. -/
theorem deriv_radialVolumeDeriv_eq_radEigenvalue {muDeath : ℝ} {rn rq rp : ℝ → ℝ} {t : ℝ}
    (hrn_diff : DifferentiableAt ℝ rn t) (hrq_diff : DifferentiableAt ℝ rq t)
    (hrp_diff : DifferentiableAt ℝ rp t)
    (hrn_pos : 0 < rn t) (hrnq : rn t < rq t) (hrqp : rq t < rp t) (hrp_lt : rp t < 1)
    (hKprol : deriv (fun s ↦ radialThresholdRHS (rn s) (rq s) (rp s)) t = 0)
    (hKdeath : deriv (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s)) t = 0) :
    deriv (fun s ↦ radialVolumeDeriv muDeath (rn s) (rq s) (rp s)) t =
      radEigenvalue muDeath (rn t) (rq t) (rp t) * deriv (fun s ↦ (rp s) ^ 2) t := by
  have hrq_pos : 0 < rq t := hrn_pos.trans hrnq
  have hrp_pos : 0 < rp t := hrq_pos.trans hrqp
  have hlog_rn_ne : Real.log (rn t) ≠ 0 :=
    (Real.log_neg hrn_pos (hrnq.trans (hrqp.trans hrp_lt))).ne
  have hdiff_sq : rq t ^ 2 - rn t ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_sq' (by linarith) hrnq)).ne'
  let xn : ℝ → ℝ := fun s ↦ (rn s) ^ 2
  let xq : ℝ → ℝ := fun s ↦ (rq s) ^ 2
  let xp : ℝ → ℝ := fun s ↦ (rp s) ^ 2
  have hxn_d : HasDerivAt xn (deriv xn t) t := (hrn_diff.pow 2).hasDerivAt
  have hxq_d : HasDerivAt xq (deriv xq t) t := (hrq_diff.pow 2).hasDerivAt
  have hxp_d : HasDerivAt xp (deriv xp t) t := (hrp_diff.pow 2).hasDerivAt
  have h1 : -(deriv xp t * Real.log (xp t)) + deriv xn t * Real.log (xn t) = 0 := by
    have hKd : HasDerivAt (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s))
        (-(deriv xp t * Real.log (xp t)) + deriv xn t * Real.log (xn t)) t := by
      rw [show (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s)) =
        fun s ↦ -(xp s * Real.log (xp s) - xp s) + (xn s * Real.log (xn s) - xn s) from
        by ext s; rw [radialThresholdRHS_def]; dsimp only [xn, xp]; ring]
      exact (hasDerivAt_mul_log_sub_self hxp_d (sq_pos_of_pos hrp_pos).ne').neg.add
        (hasDerivAt_mul_log_sub_self hxn_d (sq_pos_of_pos hrn_pos).ne')
    rw [← hKd.deriv, hKdeath]
  have h2 : -(deriv xp t * Real.log (xp t)) +
      (deriv xn t * Real.log (xq t) + xn t * (deriv xq t / xq t)) - deriv xq t = 0 := by
    have hKp : HasDerivAt (fun s ↦ radialThresholdRHS (rn s) (rq s) (rp s))
        (-(deriv xp t * Real.log (xp t)) +
          (deriv xn t * Real.log (xq t) + xn t * (deriv xq t / xq t)) - deriv xq t) t := by
      rw [show (fun s ↦ radialThresholdRHS (rn s) (rq s) (rp s)) =
        fun s ↦ -(xp s * Real.log (xp s) - xp s) + xn s * Real.log (xq s) - xq s from
        by ext s; rw [radialThresholdRHS_def]; dsimp only [xn, xq, xp]; ring]
      exact ((hasDerivAt_mul_log_sub_self hxp_d (sq_pos_of_pos hrp_pos).ne').neg.add
        (hxn_d.mul (hxq_d.log (sq_pos_of_pos hrq_pos).ne'))).sub hxq_d
    rw [← hKp.deriv, hKprol]
  have hV_deriv : HasDerivAt (fun s ↦ radialVolumeDeriv muDeath (rn s) (rq s) (rp s))
      (-muDeath * deriv xn t - deriv xq t + deriv xp t) t := by
    rw [show (fun s ↦ radialVolumeDeriv muDeath (rn s) (rq s) (rp s)) =
      fun s ↦ -muDeath * xn s - xq s + xp s from by ext s; rw [radialVolumeDeriv_def]]
    exact ((hxn_d.const_mul (-muDeath)).sub hxq_d).add hxp_d
  rw [hV_deriv.deriv]
  have hlog_xn : Real.log (xn t) = 2 * Real.log (rn t) := by simp [xn]
  have hlog_xq : Real.log (xq t) = 2 * Real.log (rq t) := by simp [xq]
  have hlog_xp : Real.log (xp t) = 2 * Real.log (rp t) := by simp [xp]
  rw [hlog_xn, hlog_xp] at h1
  rw [hlog_xq, hlog_xp] at h2
  have hxn_sol : deriv xn t = (Real.log (rp t) / Real.log (rn t)) * deriv xp t := by
    field_simp [hlog_rn_ne]; linarith
  have hxq_sol : deriv xq t =
      (2 * Real.log (rq t / rn t) / (rq t ^ 2 - rn t ^ 2)) * rq t ^ 2 *
        (Real.log (rp t) / Real.log (rn t)) * deriv xp t := by
    have hxq_eq : (rq t ^ 2 - rn t ^ 2) * deriv xq t =
        rq t ^ 2 * (2 * Real.log (rq t) * deriv xn t - 2 * Real.log (rp t) * deriv xp t) := by
      have h2' := congrArg (fun z ↦ xq t * z) h2
      dsimp only [xn, xq] at h2' ⊢; field_simp [hrq_pos.ne'] at h2'; linarith
    have hsub : 2 * Real.log (rq t) * deriv xn t - 2 * Real.log (rp t) * deriv xp t =
        2 * Real.log (rq t / rn t) * (Real.log (rp t) / Real.log (rn t)) * deriv xp t := by
      rw [hxn_sol, Real.log_div hrq_pos.ne' hrn_pos.ne']; field_simp [hlog_rn_ne]
    rw [hsub] at hxq_eq
    field_simp [hdiff_sq, hlog_rn_ne] at hxq_eq ⊢
    exact hxq_eq
  rw [radEigenvalue_def, hxn_sol, hxq_sol]; ring

/-- Quotient form of `deriv_radialVolumeDeriv_eq_radEigenvalue` when `d/dt (r_p²) ≠ 0`. -/
theorem deriv_radialVolumeDeriv_div_eq_radEigenvalue {muDeath : ℝ} {rn rq rp : ℝ → ℝ} {t : ℝ}
    (hrn_diff : DifferentiableAt ℝ rn t) (hrq_diff : DifferentiableAt ℝ rq t)
    (hrp_diff : DifferentiableAt ℝ rp t)
    (hrn_pos : 0 < rn t) (hrnq : rn t < rq t) (hrqp : rq t < rp t) (hrp_lt : rp t < 1)
    (hKprol : deriv (fun s ↦ radialThresholdRHS (rn s) (rq s) (rp s)) t = 0)
    (hKdeath : deriv (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s)) t = 0)
    (hrp_deriv : deriv (fun s ↦ (rp s) ^ 2) t ≠ 0) :
    deriv (fun s ↦ radialVolumeDeriv muDeath (rn s) (rq s) (rp s)) t /
        deriv (fun s ↦ (rp s) ^ 2) t = radEigenvalue muDeath (rn t) (rq t) (rp t) := by
  rw [deriv_radialVolumeDeriv_eq_radEigenvalue hrn_diff hrq_diff hrp_diff hrn_pos hrnq hrqp hrp_lt
    hKprol hKdeath, mul_div_cancel_right₀ _ hrp_deriv]

/-- Implicit differentiation derivation along a DAE curve satisfying `HasRadialOxygenEqs`. -/
theorem deriv_radialVolumeDeriv_eq_radEigenvalue_of_hasRadialOxygenEqs {par : TumorParams}
    {rn rq rp : ℝ → ℝ} {t : ℝ}
    (hrn_diff : DifferentiableAt ℝ rn t) (hrq_diff : DifferentiableAt ℝ rq t)
    (hrp_diff : DifferentiableAt ℝ rp t)
    (hrn_pos : 0 < rn t) (hrnq : rn t < rq t) (hrqp : rq t < rp t) (hrp_lt : rp t < 1)
    (heqs : ∀ᶠ s in 𝓝 t, HasRadialOxygenEqs par (rn s) (rq s) (rp s)) :
    deriv (fun s ↦ radialVolumeDeriv par.muDeath (rn s) (rq s) (rp s)) t =
      radEigenvalue par.muDeath (rn t) (rq t) (rp t) * deriv (fun s ↦ (rp s) ^ 2) t := by
  have hKprol : deriv (fun s ↦ radialThresholdRHS (rn s) (rq s) (rp s)) t = 0 := by
    have hev : (fun s ↦ radialThresholdRHS (rn s) (rq s) (rp s)) =ᶠ[𝓝 t] fun _ ↦ kProl par :=
      heqs.mono fun _ hs ↦ hs.1.symm
    rw [hev.deriv_eq, deriv_const']
  have hKdeath : deriv (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s)) t = 0 := by
    have hev : (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s)) =ᶠ[𝓝 t] fun _ ↦ kDeath par :=
      heqs.mono fun _ hs ↦ hs.2.symm
    rw [hev.deriv_eq, deriv_const']
  exact deriv_radialVolumeDeriv_eq_radEigenvalue hrn_diff hrq_diff hrp_diff hrn_pos hrnq hrqp hrp_lt
    hKprol hKdeath

/-- Relating radial front velocity `r_p' = -(1 / (2 r_p)) (μ_death r_n² + r_q² - r_p²)`
(`eq:PDE_front_velocity`) to `d/dt (r_p²) = radialVolumeDeriv μ_death r_n r_q r_p`
(`eq:PDE_regional_dynamics`). -/
theorem hasDerivAt_sq_of_front_velocity {muDeath rn rq rp' t : ℝ} {rp : ℝ → ℝ}
    (hrp : rp t ≠ 0) (hderiv : HasDerivAt rp rp' t)
    (hvel : rp' = -(1 / (2 * rp t)) * (muDeath * rn ^ 2 + rq ^ 2 - rp t ^ 2)) :
    HasDerivAt (fun s ↦ (rp s) ^ 2) (radialVolumeDeriv muDeath rn rq (rp t)) t := by
  refine (hderiv.pow 2).congr_deriv ?_
  rw [hvel, radialVolumeDeriv_def]
  field_simp [hrp]
  ring

/-- Implicit differentiation boundary case `r_n = 0` (`η = 0`): differentiating
`radialThresholdRHS 0 (r_q s) (r_p s)` yields slope `1 + 2 log r_p`. -/
theorem deriv_radialVolumeDeriv_eq_of_rn_zero {muDeath : ℝ} {rq rp : ℝ → ℝ} {t : ℝ}
    (hrq_diff : DifferentiableAt ℝ rq t) (hrp_diff : DifferentiableAt ℝ rp t)
    (hrp_pos : 0 < rp t)
    (hKprol : deriv (fun s ↦ radialThresholdRHS 0 (rq s) (rp s)) t = 0) :
    deriv (fun s ↦ radialVolumeDeriv muDeath 0 (rq s) (rp s)) t =
      (1 + 2 * Real.log (rp t)) * deriv (fun s ↦ (rp s) ^ 2) t := by
  let xq : ℝ → ℝ := fun s ↦ (rq s) ^ 2
  let xp : ℝ → ℝ := fun s ↦ (rp s) ^ 2
  have hxq_d : HasDerivAt xq (deriv xq t) t := (hrq_diff.pow 2).hasDerivAt
  have hxp_d : HasDerivAt xp (deriv xp t) t := (hrp_diff.pow 2).hasDerivAt
  have hK : HasDerivAt (fun s ↦ radialThresholdRHS 0 (rq s) (rp s))
      (-(deriv xp t * Real.log (xp t)) - deriv xq t) t := by
    rw [show (fun s ↦ radialThresholdRHS 0 (rq s) (rp s)) =
      fun s ↦ -(xp s * Real.log (xp s) - xp s) - xq s from by
      ext s; rw [radialThresholdRHS_zero_left]; dsimp only [xq, xp]; ring]
    exact (hasDerivAt_mul_log_sub_self hxp_d (sq_pos_of_pos hrp_pos).ne').neg.sub hxq_d
  rw [hK.deriv] at hKprol
  have hV : HasDerivAt (fun s ↦ radialVolumeDeriv muDeath 0 (rq s) (rp s))
      (-deriv xq t + deriv xp t) t := by
    rw [show (fun s ↦ radialVolumeDeriv muDeath 0 (rq s) (rp s)) =
      fun s ↦ -xq s + xp s from by ext s; rw [radialVolumeDeriv_def]; ring]
    exact hxq_d.neg.add hxp_d
  have hxq_sol : deriv xq t = -(2 * Real.log (rp t)) * deriv xp t := by
    have hlog : Real.log (xp t) = 2 * Real.log (rp t) := by simp [xp]
    rw [hlog] at hKprol; linarith
  rw [hV.deriv, hxq_sol]; ring

/-- Implicit differentiation boundary case `r_q = r_n > 0` (`η = 1`): differentiating
`radialThresholdRHS (r_n s) (r_n s) (r_p s)` yields slope `1 - (μ_death + 1) log r_p / log r_n`. -/
theorem deriv_radialVolumeDeriv_eq_of_rn_eq_rq {muDeath : ℝ} {rn rp : ℝ → ℝ} {t : ℝ}
    (hrn_diff : DifferentiableAt ℝ rn t) (hrp_diff : DifferentiableAt ℝ rp t)
    (hrn_pos : 0 < rn t) (hrnp : rn t < rp t) (hrp_lt : rp t < 1)
    (hKdeath : deriv (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s)) t = 0) :
    deriv (fun s ↦ radialVolumeDeriv muDeath (rn s) (rn s) (rp s)) t =
      (1 - (Real.log (rp t) / Real.log (rn t)) * (muDeath + 1)) *
        deriv (fun s ↦ (rp s) ^ 2) t := by
  have hrp_pos : 0 < rp t := hrn_pos.trans hrnp
  have hlog_rn_ne : Real.log (rn t) ≠ 0 := (Real.log_neg hrn_pos (hrnp.trans hrp_lt)).ne
  let xn : ℝ → ℝ := fun s ↦ (rn s) ^ 2
  let xp : ℝ → ℝ := fun s ↦ (rp s) ^ 2
  have hxn_d : HasDerivAt xn (deriv xn t) t := (hrn_diff.pow 2).hasDerivAt
  have hxp_d : HasDerivAt xp (deriv xp t) t := (hrp_diff.pow 2).hasDerivAt
  have hK : HasDerivAt (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s))
      (-(deriv xp t * Real.log (xp t)) + deriv xn t * Real.log (xn t)) t := by
    rw [show (fun s ↦ radialThresholdRHS (rn s) (rn s) (rp s)) =
      fun s ↦ -(xp s * Real.log (xp s) - xp s) + (xn s * Real.log (xn s) - xn s) from by
      ext s; rw [radialThresholdRHS_def]; dsimp only [xn, xp]; ring]
    exact (hasDerivAt_mul_log_sub_self hxp_d (sq_pos_of_pos hrp_pos).ne').neg.add
      (hasDerivAt_mul_log_sub_self hxn_d (sq_pos_of_pos hrn_pos).ne')
  rw [hK.deriv] at hKdeath
  have hlog_xn : Real.log (xn t) = 2 * Real.log (rn t) := by simp [xn]
  have hlog_xp : Real.log (xp t) = 2 * Real.log (rp t) := by simp [xp]
  rw [hlog_xn, hlog_xp] at hKdeath
  have hxn_sol : deriv xn t = (Real.log (rp t) / Real.log (rn t)) * deriv xp t := by
    field_simp [hlog_rn_ne]; linarith
  have hV : HasDerivAt (fun s ↦ radialVolumeDeriv muDeath (rn s) (rn s) (rp s))
      (-(muDeath + 1) * deriv xn t + deriv xp t) t := by
    rw [show (fun s ↦ radialVolumeDeriv muDeath (rn s) (rn s) (rp s)) =
      fun s ↦ -(muDeath + 1) * xn s + xp s from by ext s; rw [radialVolumeDeriv_def]; ring]
    exact (hxn_d.const_mul (-(muDeath + 1))).add hxp_d
  rw [hV.deriv, hxn_sol]; ring

end RadialEigenvalue

/-! ### 2. Proposition 3.1: Radial Stability for `r_p ≤ exp(-1)` and Endpoint Limits -/

section RadialStability

/-- Reformulation of `radEigenvalue` in terms of `η = (r_n / r_q)² ∈ (0, 1)`
(`proposition:rad_stab`). -/
def radEigenvalueEta (muDeath eta rp : ℝ) : ℝ :=
  1 - (Real.log rp / (Real.log rp + (1 / 2) * Real.log (eta / (1 + muDeath * eta)))) *
    (muDeath - Real.log eta / (1 - eta))

theorem radEigenvalueEta_def (muDeath eta rp : ℝ) :
    radEigenvalueEta muDeath eta rp =
      1 - (Real.log rp / (Real.log rp + (1 / 2) * Real.log (eta / (1 + muDeath * eta)))) *
        (muDeath - Real.log eta / (1 - eta)) := rfl

/-- At a stationary state `radialVolumeDeriv μ_death r_n r_q r_p = 0` (`0 < r_n < r_q`, `0 < r_p`),
`radEigenvalue` equals `radEigenvalueEta μ_death ((r_n / r_q)²) r_p`. -/
theorem radEigenvalue_eq_radEigenvalueEta {muDeath rn rq rp : ℝ}
    (hrn : 0 < rn) (hrq : rn < rq) (hrp : 0 < rp)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    radEigenvalue muDeath rn rq rp = radEigenvalueEta muDeath ((rn / rq) ^ 2) rp := by
  have hrq_pos : 0 < rq := hrn.trans hrq
  have hstat_eq : rp ^ 2 = rq ^ 2 + muDeath * rn ^ 2 := by
    rw [radialVolumeDeriv_def] at hstat; linarith
  have hden1 : 1 + muDeath * (rn / rq) ^ 2 = (rp / rq) ^ 2 := by field_simp [hrq_pos.ne']; linarith
  have hden2 : (rn / rq) ^ 2 / (1 + muDeath * (rn / rq) ^ 2) = (rn / rp) ^ 2 := by
    rw [hden1]; field_simp [hrq_pos.ne', hrp.ne']
  have hlog_rn_rp :
      Real.log rp + (1 / 2) * Real.log ((rn / rq) ^ 2 / (1 + muDeath * (rn / rq) ^ 2)) =
        Real.log rn := by
    rw [hden2, Real.log_pow, Real.log_div hrn.ne' hrp.ne']; norm_num; ring
  have hlog_eta : Real.log ((rn / rq) ^ 2) = -2 * Real.log (rq / rn) := by
    rw [Real.log_pow, Real.log_div hrn.ne' hrq_pos.ne', Real.log_div hrq_pos.ne' hrn.ne']
    norm_num; ring
  have hfrac_eq : -Real.log ((rn / rq) ^ 2) / (1 - (rn / rq) ^ 2) =
      (2 * Real.log (rq / rn) / (rq ^ 2 - rn ^ 2)) * rq ^ 2 := by
    rw [hlog_eta, show 1 - (rn / rq) ^ 2 = (rq ^ 2 - rn ^ 2) / rq ^ 2 by field_simp [hrq_pos.ne']]
    field_simp [hrq_pos.ne']
  rw [radEigenvalue_def, radEigenvalueEta_def, hlog_rn_rp, ← hfrac_eq]; ring

/-- Strict elementary inequality used in Proposition 3.1 (`main.tex` line 1019). -/
theorem neg_lt_exp_neg_sub_one_mul_one_add_half {y : ℝ} (hy : 0 < y) :
    -y < (Real.exp (-y) - 1) * (1 + y / 2) := by
  let h : ℝ → ℝ := fun u ↦ 1 + (u - 1) * Real.exp u
  have hh_deriv : ∀ u, HasDerivAt h (u * Real.exp u) u := fun u ↦
    (((hasDerivAt_id' u).sub_const 1).mul (Real.hasDerivAt_exp u) |>.const_add 1).congr_deriv
      (by ring)
  have hh_strict : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt) ?_
    intro u hu; rw [interior_Ici] at hu; rw [(hh_deriv u).deriv]
    exact mul_pos hu (Real.exp_pos u)
  let g : ℝ → ℝ := fun u ↦ 1 + u / 2 + (u / 2 - 1) * Real.exp u
  have hg_deriv : ∀ u, HasDerivAt g (h u / 2) u := fun u ↦
    ((((hasDerivAt_id' u).div_const 2).const_add 1).add
      ((((hasDerivAt_id' u).div_const 2).sub_const 1).mul
        (Real.hasDerivAt_exp u))).congr_deriv (by dsimp only [h]; ring)
  have hg_strict : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt) ?_
    intro u hu; rw [interior_Ici] at hu; rw [(hg_deriv u).deriv]
    exact half_pos (by rw [← (by simp [h] : h 0 = 0)]; exact hh_strict self_mem_Ici hu.le hu)
  have hg_pos : 0 < g y := by
    rw [← (by simp [g] : g 0 = 0)]; exact hg_strict self_mem_Ici hy.le hy
  have hmul := mul_pos (Real.exp_pos (-y)) hg_pos
  have hid : Real.exp (-y) * g y = (Real.exp (-y) - 1) * (1 + y / 2) + y := by
    have hinv : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [g]
    calc Real.exp (-y) * (1 + y / 2 + (y / 2 - 1) * Real.exp y)
        = Real.exp (-y) * (1 + y / 2) + (y / 2 - 1) * (Real.exp (-y) * Real.exp y) := by ring
      _ = Real.exp (-y) * (1 + y / 2) + (y / 2 - 1) * 1 := by rw [hinv]
      _ = (Real.exp (-y) - 1) * (1 + y / 2) + y := by ring
  linarith

/-- Key elementary inequality in Proposition 3.1 (`main.tex` line 1019):
for all `y ≥ 0`, `-y ≤ (exp(-y) - 1) * (1 + y / 2)`. -/
theorem neg_le_exp_neg_sub_one_mul_one_add_half {y : ℝ} (hy : 0 ≤ y) :
    -y ≤ (Real.exp (-y) - 1) * (1 + y / 2) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp
  · exact (neg_lt_exp_neg_sub_one_mul_one_add_half hpos).le

/-- Negativity of `radEigenvalueEta` for all `η ∈ (0, 1)`, `0 ≤ μ_death`, and
`0 < r_p ≤ exp(-1)`. -/
theorem radEigenvalueEta_neg {muDeath eta rp : ℝ} (hmu : 0 ≤ muDeath)
    (heta : eta ∈ Ioo (0 : ℝ) 1) (hrp₀ : 0 < rp) (hrp₁ : rp ≤ Real.exp (-1)) :
    radEigenvalueEta muDeath eta rp < 0 := by
  have heta_pos : 0 < eta := heta.1
  let A : ℝ := -Real.log rp
  let y : ℝ := -Real.log eta
  have hrp_log : Real.log rp = -A := by dsimp only [A]; ring
  have heta_log : Real.log eta = -y := by dsimp only [y]; ring
  have hA : 1 ≤ A := by
    have hlog_le : Real.log rp ≤ -1 := by simpa [Real.log_exp] using Real.log_le_log hrp₀ hrp₁
    dsimp only [A]; linarith
  have hy_pos : 0 < y := by dsimp only [y]; linarith [Real.log_neg heta_pos heta.2]
  have h1eta_pos : 0 < 1 - eta := sub_pos.mpr heta.2
  have h1mu_pos : 0 < 1 + muDeath * eta :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hmu heta_pos.le)
  let z : ℝ := Real.log (1 + muDeath * eta)
  have hz_nn : 0 ≤ z := Real.log_nonneg (by nlinarith)
  have hden0_pos : 0 < A + y / 2 := by linarith
  have hdenmu_pos : 0 < A + (y + z) / 2 := by linarith
  have h0_val : radEigenvalueEta 0 eta rp = 1 - (A / (A + y / 2)) * (y / (1 - eta)) := by
    rw [radEigenvalueEta_def, zero_mul, add_zero, div_one, hrp_log, heta_log,
      show -A + (1 / 2) * -y = -(A + y / 2) by ring, neg_div_neg_eq]; ring
  have hmu_val : radEigenvalueEta muDeath eta rp =
      1 - (A / (A + (y + z) / 2)) * (muDeath + y / (1 - eta)) := by
    rw [radEigenvalueEta_def, Real.log_div heta_pos.ne' h1mu_pos.ne', hrp_log, heta_log,
      show -A + (1 / 2) * (-y - Real.log (1 + muDeath * eta)) = -(A + (y + z) / 2) by
        dsimp only [z]; ring, neg_div_neg_eq]
    ring
  have hstep1 : radEigenvalueEta muDeath eta rp ≤ radEigenvalueEta 0 eta rp := by
    rw [h0_val, hmu_val]
    have hlog1u : z ≤ muDeath * eta := by simpa [z] using Real.log_le_sub_one_of_pos h1mu_pos
    have hlog_inv : y < (1 - eta) / eta := by
      have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr heta_pos)
        ((one_lt_inv₀ heta_pos).mpr heta.2).ne'
      rw [Real.log_inv] at hlt
      have heq : eta⁻¹ - 1 = (1 - eta) / eta := by field_simp [heta_pos.ne']
      linarith
    have hcross' : y * (z / 2) ≤ muDeath * (A + y / 2) * (1 - eta) := by
      have hy_eta : y * eta < 1 - eta := (lt_div_iff₀ heta_pos).mp hlog_inv
      have h1 : y * (muDeath * eta / 2) ≤ (1 - eta) * muDeath / 2 := by
        linarith [mul_le_mul_of_nonneg_right hy_eta.le (by positivity : 0 ≤ muDeath / 2)]
      have h2 : y * (z / 2) ≤ y * (muDeath * eta / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog1u zero_le_two) hy_pos.le
      have h3 : (1 - eta) * muDeath / 2 ≤ muDeath * (A + y / 2) * (1 - eta) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ A + y / 2) hmu) h1eta_pos.le
        linarith
      linarith
    have hA_cross : A * (y * (z / 2)) ≤ A * (muDeath * (A + y / 2) * (1 - eta)) :=
      mul_le_mul_of_nonneg_left hcross' (by linarith)
    have hl : (A / (A + y / 2)) * (y / (1 - eta)) = (A * y) / ((A + y / 2) * (1 - eta)) :=
      div_mul_div_comm _ _ _ _
    have hr : (A / (A + (y + z) / 2)) * (muDeath + y / (1 - eta)) =
        (A * (muDeath * (1 - eta) + y)) / ((A + (y + z) / 2) * (1 - eta)) := by
      field_simp [hdenmu_pos.ne', h1eta_pos.ne']
    have hfrac : (A / (A + y / 2)) * (y / (1 - eta)) ≤
        (A / (A + (y + z) / 2)) * (muDeath + y / (1 - eta)) := by
      rw [hl, hr, div_le_div_iff₀ (mul_pos hden0_pos h1eta_pos) (mul_pos hdenmu_pos h1eta_pos)]
      linarith [show A * y * ((A + (y + z) / 2) * (1 - eta)) -
          A * (muDeath * (1 - eta) + y) * ((A + y / 2) * (1 - eta)) =
          (1 - eta) * (A * (y * (z / 2)) - A * (muDeath * (A + y / 2) * (1 - eta))) by ring,
        mul_nonpos_of_nonneg_of_nonpos h1eta_pos.le (sub_nonpos.mpr hA_cross)]
    linarith
  have hstep2 : radEigenvalueEta 0 eta rp ≤ 1 - (1 / (1 + y / 2)) * (y / (1 - eta)) := by
    rw [h0_val]
    have hA_frac : 1 / (1 + y / 2) ≤ A / (A + y / 2) := by
      rw [div_le_div_iff₀ (by linarith) hden0_pos]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hA_frac (div_nonneg hy_pos.le h1eta_pos.le)]
  have hstep3 : 1 - (1 / (1 + y / 2)) * (y / (1 - eta)) < 0 := by
    have hineq := neg_lt_exp_neg_sub_one_mul_one_add_half hy_pos
    rw [show Real.exp (-y) = eta from by simp [y, Real.exp_log heta_pos]] at hineq
    have hmain : 1 < y / ((1 + y / 2) * (1 - eta)) := by
      rw [one_lt_div (mul_pos (by linarith) h1eta_pos)]; linarith
    rw [div_mul_div_comm, one_mul]; linarith
  linarith

/-- **Proposition 3.1 (`proposition:rad_stab`)**: every stationary solution
`0 < r_n < r_q < r_p ≤ exp(-1)` with `μ_death > 0` is linearly radially stable (`Λ_r < 0`). -/
theorem radEigenvalue_neg_of_stationary {muDeath rn rq rp : ℝ} (hmu : 0 < muDeath)
    (hrn : 0 < rn) (hrq : rn < rq) (hrp_gt : rq < rp) (hrp_le : rp ≤ Real.exp (-1))
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    radEigenvalue muDeath rn rq rp < 0 := by
  have hrp_pos : 0 < rp := hrn.trans (hrq.trans hrp_gt)
  have hrq_pos : 0 < rq := hrn.trans hrq
  have heta : (rn / rq) ^ 2 ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨sq_pos_of_pos (div_pos hrn hrq_pos), ?_⟩
    rw [sq_lt_one_iff₀ (div_pos hrn hrq_pos).le]; exact (div_lt_one hrq_pos).mpr hrq
  rw [radEigenvalue_eq_radEigenvalueEta hrn hrq hrp_pos hstat]
  exact radEigenvalueEta_neg hmu.le heta hrp_pos hrp_le

/-- Limit of `radEigenvalueEta μ_death η r_p` as `η → 0⁺`: `1 + 2 log r_p`. -/
theorem tendsto_radEigenvalueEta_zero (muDeath rp : ℝ) :
    Tendsto (fun eta ↦ radEigenvalueEta muDeath eta rp) (𝓝[>] 0) (𝓝 (1 + 2 * Real.log rp)) := by
  have hev : (fun eta ↦ radEigenvalueEta muDeath eta rp) =ᶠ[𝓝[>] 0]
      fun eta ↦ 1 - (Real.log rp / (Real.log rp / Real.log eta + 1 / 2 -
        Real.log (1 + muDeath * eta) / (2 * Real.log eta))) *
        (muDeath / Real.log eta - 1 / (1 - eta)) := by
    have hmem : ∀ᶠ eta in 𝓝[>] (0 : ℝ), eta ∈ Ioo 0 1 ∧ 0 < 1 + muDeath * eta :=
      Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds
          (by norm_num)))
    filter_upwards [hmem] with eta ⟨heta, h1mu⟩
    have hlog_ne : Real.log eta ≠ 0 := (Real.log_neg heta.1 heta.2).ne
    have h1eta_ne : 1 - eta ≠ 0 := (sub_pos.mpr heta.2).ne'
    rw [radEigenvalueEta_def, Real.log_div heta.1.ne' h1mu.ne']
    field_simp [hlog_ne, h1eta_ne]; ring
  rw [tendsto_congr' hev]
  have hlog_bot : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
  have h1mu_lim : Tendsto (fun eta : ℝ ↦ Real.log (1 + muDeath * eta)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun eta : ℝ ↦ Real.log (1 + muDeath * eta)) 0 :=
      (Real.continuousAt_log (by simp)).comp
        (continuousAt_const.add (continuousAt_const.mul (continuousAt_id (x := (0 : ℝ)))))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun eta ↦ Real.log rp / Real.log eta + 1 / 2 -
      Real.log (1 + muDeath * eta) / (2 * Real.log eta)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using ((tendsto_const_nhds.div_atBot hlog_bot).add tendsto_const_nhds).sub
      (h1mu_lim.div_atBot (hlog_bot.const_mul_atBot zero_lt_two))
  have h1eta : Tendsto (fun eta : ℝ ↦ 1 / (1 - eta)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun eta : ℝ ↦ 1 / (1 - eta)) 0 :=
      (continuousAt_const (y := (1 : ℝ))).div
        (continuousAt_const.sub (continuousAt_id (x := (0 : ℝ)))) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfac2 : Tendsto (fun eta ↦ muDeath / Real.log eta - 1 / (1 - eta)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds.div_atBot hlog_bot).sub h1eta
  have hprod := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_const_nhds (x := Real.log rp)).div hden (by norm_num)).mul hfac2)
  have hlim : 1 - (Real.log rp / (1 / 2)) * (-1) = 1 + 2 * Real.log rp := by ring
  rwa [← hlim]

/-- The `η → 0⁺` limit `1 + 2 log r_p` is strictly negative for `0 < r_p ≤ exp(-1)`. -/
theorem tendsto_radEigenvalueEta_zero_limit_neg {rp : ℝ} (hrp₀ : 0 < rp)
    (hrp₁ : rp ≤ Real.exp (-1)) : 1 + 2 * Real.log rp < 0 := by
  have hlog : Real.log rp ≤ -1 := by simpa [Real.log_exp] using Real.log_le_log hrp₀ hrp₁
  linarith

/-- Limit of `radEigenvalueEta μ_death η r_p` as `η → 1⁻`:
`1 - (log r_p / (log r_p - (1/2) log(1 + μ_death))) * (μ_death + 1)`. -/
theorem tendsto_radEigenvalueEta_one {muDeath rp : ℝ} (hmu : -1 < muDeath)
    (hden : Real.log rp - (1 / 2) * Real.log (1 + muDeath) ≠ 0) :
    Tendsto (fun eta ↦ radEigenvalueEta muDeath eta rp) (𝓝[<] 1)
      (𝓝 (1 - (Real.log rp / (Real.log rp - (1 / 2) * Real.log (1 + muDeath))) *
        (muDeath + 1))) := by
  have h1mu_pos : 0 < 1 + muDeath := by linarith
  have hlog_ratio : Tendsto (fun eta : ℝ ↦ Real.log (eta / (1 + muDeath * eta))) (𝓝[<] 1)
      (𝓝 (-Real.log (1 + muDeath))) := by
    have hc : ContinuousAt (fun eta : ℝ ↦ Real.log (eta / (1 + muDeath * eta))) 1 := by
      refine (Real.continuousAt_log ?_).comp
        (continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by simpa using h1mu_pos.ne'))
      simp [h1mu_pos.ne']
    simpa [Real.log_inv] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto
      (fun eta : ℝ ↦ Real.log rp + (1 / 2) * Real.log (eta / (1 + muDeath * eta)))
      (𝓝[<] 1) (𝓝 (Real.log rp - (1 / 2) * Real.log (1 + muDeath))) := by
    simpa [sub_eq_add_neg, mul_neg] using tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_ratio)
  have hslope : Tendsto (fun eta : ℝ ↦ Real.log eta / (1 - eta)) (𝓝[<] 1) (𝓝 (-1)) := by
    have hd : Tendsto (fun eta : ℝ ↦ (Real.log eta - Real.log 1) / (eta - 1)) (𝓝[≠] 1) (𝓝 1) :=
      ((Real.hasDerivAt_log one_ne_zero).congr_deriv inv_one |>
        hasDerivAt_iff_tendsto_slope.mp).congr (fun x ↦ slope_def_field Real.log 1 x)
    refine (hd.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eta heta
    have hne : eta - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt heta)
    have hne' : 1 - eta ≠ 0 := sub_ne_zero.mpr (ne_of_gt heta)
    simp only [Real.log_one, sub_zero]; field_simp [hne, hne']; ring
  have hfac2 : Tendsto (fun eta ↦ muDeath - Real.log eta / (1 - eta)) (𝓝[<] 1)
      (𝓝 (muDeath + 1)) := by
    simpa [sub_neg_eq_add] using tendsto_const_nhds.sub hslope
  simp only [radEigenvalueEta_def]
  exact tendsto_const_nhds.sub ((tendsto_const_nhds.div hden_lim hden).mul hfac2)

/-- The `η → 1⁻` limit is strictly negative for `0 < μ_death` and `0 < r_p ≤ exp(-1)`. -/
theorem tendsto_radEigenvalueEta_one_limit_neg {muDeath rp : ℝ} (hmu : 0 < muDeath)
    (hrp₀ : 0 < rp) (hrp₁ : rp ≤ Real.exp (-1)) :
    1 - (Real.log rp / (Real.log rp - (1 / 2) * Real.log (1 + muDeath))) *
      (muDeath + 1) < 0 := by
  let A : ℝ := -Real.log rp
  have hrp_log : Real.log rp = -A := by dsimp only [A]; ring
  have hA : 1 ≤ A := by
    have hlog_le : Real.log rp ≤ -1 := by simpa [Real.log_exp] using Real.log_le_log hrp₀ hrp₁
    dsimp only [A]; linarith
  let w : ℝ := Real.log (1 + muDeath)
  have hw_lt : w < muDeath := by
    simpa [w] using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + muDeath) (by linarith)
  have hden_pos : 0 < A + w / 2 := by linarith [Real.log_pos (by linarith : 1 < 1 + muDeath)]
  have hnum_gt : A + w / 2 < A * (muDeath + 1) := by nlinarith
  have hrew : 1 - (Real.log rp / (Real.log rp - (1 / 2) * Real.log (1 + muDeath))) *
      (muDeath + 1) = 1 - (A / (A + w / 2)) * (muDeath + 1) := by
    rw [hrp_log, show -A - (1 / 2) * Real.log (1 + muDeath) = -(A + w / 2) from by
      dsimp only [w]; ring, neg_div_neg_eq]
  rw [hrew, sub_lt_zero, div_mul_eq_mul_div, one_lt_div hden_pos]
  exact hnum_gt

end RadialStability

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Standard stable stationary radii `(r_n, r_q, r_p) = (1/8, 1/4, 1/3)` with `r_p < exp(-1)`. -/
def standardStationaryRadii : ℝ × ℝ × ℝ := (1 / 8, 1 / 4, 1 / 3)

theorem standardStationaryRadii_def : standardStationaryRadii = (1 / 8, 1 / 4, 1 / 3) := rfl

/-- Concrete `TumorParams` matched to `standardStationaryRadii` (`μ_death = 28/9`, `λ = 1`). -/
def standardStationaryParams : TumorParams where
  d := 1; dExt := 1; lam := 1; cOut := 1; muProl := 1; muDeath := 28 / 9
  kappaProl := 1 - (1 / 4) * radialThresholdRHS (1 / 8) (1 / 4) (1 / 3)
  kappaDeath := 1 - (1 / 4) * radialThresholdRHS (1 / 8) (1 / 8) (1 / 3)
  sigma := 1 / 500

@[simp] theorem standardStationaryParams_d : standardStationaryParams.d = 1 := rfl
@[simp] theorem standardStationaryParams_dExt : standardStationaryParams.dExt = 1 := rfl
@[simp] theorem standardStationaryParams_lam : standardStationaryParams.lam = 1 := rfl
@[simp] theorem standardStationaryParams_cOut : standardStationaryParams.cOut = 1 := rfl
@[simp] theorem standardStationaryParams_muProl : standardStationaryParams.muProl = 1 := rfl
@[simp] theorem standardStationaryParams_muDeath :
    standardStationaryParams.muDeath = 28 / 9 := rfl
@[simp] theorem standardStationaryParams_kappaProl :
    standardStationaryParams.kappaProl =
      1 - (1 / 4) * radialThresholdRHS (1 / 8) (1 / 4) (1 / 3) := rfl
@[simp] theorem standardStationaryParams_kappaDeath :
    standardStationaryParams.kappaDeath =
      1 - (1 / 4) * radialThresholdRHS (1 / 8) (1 / 8) (1 / 3) := rfl
@[simp] theorem standardStationaryParams_sigma : standardStationaryParams.sigma = 1 / 500 := rfl

theorem standardStationaryParams_isPositive : standardStationaryParams.IsPositive := by
  rw [TumorParams.isPositive_iff]
  have hKp_nn : 0 ≤ radialThresholdRHS (1 / 8) (1 / 4) (1 / 3) :=
    radialThresholdRHS_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hKp_le_Kd : radialThresholdRHS (1 / 8) (1 / 4) (1 / 3) ≤
      radialThresholdRHS (1 / 8) (1 / 8) (1 / 3) :=
    radialThresholdRHS_antitone (rp := 1 / 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hKd_le : radialThresholdRHS (1 / 8) (1 / 8) (1 / 3) ≤ 1 := by
    rw [radialThresholdRHS_def]
    have hlog9 : Real.log 9 ≤ 8 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
    have h1 : -(1 / 3 : ℝ) ^ 2 * Real.log ((1 / 3 : ℝ) ^ 2) = (1 / 9 : ℝ) * Real.log 9 := by
      rw [show (1 / 3 : ℝ) ^ 2 = (9 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    have h2 : (1 / 8 : ℝ) ^ 2 * Real.log ((1 / 8 : ℝ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (by norm_num) (by norm_num))
    linarith
  change 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
    0 ≤ (28 / 9 : ℝ) ∧ 0 ≤ standardStationaryParams.kappaDeath ∧
    standardStationaryParams.kappaDeath ≤ standardStationaryParams.kappaProl ∧
    standardStationaryParams.kappaProl ≤ 1 ∧ 0 ≤ (1 / 500 : ℝ)
  simp only [standardStationaryParams_kappaProl, standardStationaryParams_kappaDeath]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, by linarith, by norm_num⟩

theorem standardStationaryRadii_hasRadialOxygenEqs :
    HasRadialOxygenEqs standardStationaryParams standardStationaryRadii.1
      standardStationaryRadii.2.1 standardStationaryRadii.2.2 := by
  rw [hasRadialOxygenEqs_iff, kProl_def, kDeath_def, standardStationaryRadii_def]
  simp only [standardStationaryParams_lam, standardStationaryParams_kappaProl,
    standardStationaryParams_kappaDeath]
  constructor <;> ring

theorem standardStationaryRadii_stationary :
    radialVolumeDeriv standardStationaryParams.muDeath standardStationaryRadii.1
      standardStationaryRadii.2.1 standardStationaryRadii.2.2 = 0 := by
  rw [radialVolumeDeriv_def, standardStationaryRadii_def, standardStationaryParams_muDeath]
  norm_num

theorem standardStationaryRadii_rp_lt_exp_neg_one :
    standardStationaryRadii.2.2 < Real.exp (-1) := by
  rw [standardStationaryRadii_def, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

theorem standardStationaryRadii_radEigenvalue_neg :
    radEigenvalue standardStationaryParams.muDeath standardStationaryRadii.1
      standardStationaryRadii.2.1 standardStationaryRadii.2.2 < 0 := by
  refine radEigenvalue_neg_of_stationary
    (by rw [standardStationaryParams_muDeath]; norm_num) ?_ ?_ ?_
    standardStationaryRadii_rp_lt_exp_neg_one.le standardStationaryRadii_stationary <;>
    (rw [standardStationaryRadii_def]; norm_num)

theorem standardStationaryRadii_isOxygenPDEOn_annulus :
    IsOxygenPDEOn standardStationaryParams 1
      {x : EuclideanSpace ℝ (Fin 2) |
        standardStationaryRadii.1 < ‖x‖ ∧ ‖x‖ < standardStationaryRadii.2.2}
      (radialOxygenPlanar standardStationaryParams.lam standardStationaryParams.kappaDeath
        standardStationaryRadii.1 standardStationaryRadii.2.2) (fun _ ↦ 1) :=
  isOxygenPDEOn_radialOxygenPlanar_annulus standardStationaryParams_isPositive
    standardStationaryParams_cOut (by rw [standardStationaryRadii_def]; norm_num)
    (by rw [standardStationaryRadii_def]; norm_num) standardStationaryRadii_hasRadialOxygenEqs

theorem standardStationaryRadii_isOxygenPDEOn_outer :
    IsOxygenPDEOn standardStationaryParams 1
      {x : EuclideanSpace ℝ (Fin 2) | standardStationaryRadii.2.2 < ‖x‖ ∧ ‖x‖ < 1}
      (radialOxygenPlanar standardStationaryParams.lam standardStationaryParams.kappaDeath
        standardStationaryRadii.1 standardStationaryRadii.2.2) (fun _ ↦ 0) :=
  isOxygenPDEOn_radialOxygenPlanar_outer standardStationaryParams_cOut
    (by rw [standardStationaryRadii_def]; norm_num) (by rw [standardStationaryRadii_def]; norm_num)

theorem standardStationaryRadii_laplacian_necrotic
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 standardStationaryRadii.1) :
    Δ (radialOxygenPlanar standardStationaryParams.lam standardStationaryParams.kappaDeath
      standardStationaryRadii.1 standardStationaryRadii.2.2) x = 0 :=
  laplacian_radialOxygenPlanar_necrotic standardStationaryParams.lam
    standardStationaryParams.kappaDeath (by rw [standardStationaryRadii_def]; norm_num) hx

/-- Concrete unstable stationary radii `(r_n, r_q, r_p) = (1/2, 3/4, 4/5)` with
`exp(-1) < r_p < 1` and `μ_death = 31/100`. -/
def unstableStationaryRadii : ℝ × ℝ × ℝ := (1 / 2, 3 / 4, 4 / 5)

theorem unstableStationaryRadii_def : unstableStationaryRadii = (1 / 2, 3 / 4, 4 / 5) := rfl

theorem unstableStationaryRadii_stationary :
    radialVolumeDeriv (31 / 100) unstableStationaryRadii.1
      unstableStationaryRadii.2.1 unstableStationaryRadii.2.2 = 0 := by
  rw [radialVolumeDeriv_def, unstableStationaryRadii_def]; norm_num

theorem unstableStationaryRadii_exp_neg_one_lt_rp :
    Real.exp (-1) < unstableStationaryRadii.2.2 ∧ unstableStationaryRadii.2.2 < 1 := by
  rw [unstableStationaryRadii_def]
  have hexp : (5 / 4 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine ⟨?_, by norm_num⟩
  rw [Real.exp_neg, ← one_div]
  exact (one_div_lt_one_div_of_lt (by norm_num) hexp).trans_eq (by norm_num)

theorem unstableStationaryRadii_radEigenvalue_pos :
    0 < radEigenvalue (31 / 100) unstableStationaryRadii.1
      unstableStationaryRadii.2.1 unstableStationaryRadii.2.2 := by
  rw [radEigenvalue_def, unstableStationaryRadii_def]
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have h32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  rw [show (3 / 4 : ℝ) / (1 / 2 : ℝ) = 3 / 2 by norm_num,
    show (3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 5 / 16 by norm_num,
    show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv],
    show Real.log (4 / 5 : ℝ) = -Real.log (5 / 4) by
      rw [show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]]
  have hprod : Real.log (5 / 4 : ℝ) *
      (31 / 100 + 2 * Real.log (3 / 2 : ℝ) / (5 / 16) * (3 / 4 : ℝ) ^ 2) ≤ 211 / 400 := by
    have hinner_nn : 0 ≤ 31 / 100 + 2 * Real.log (3 / 2 : ℝ) / (5 / 16) * (3 / 4 : ℝ) ^ 2 := by
      have : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
      linarith
    calc Real.log (5 / 4 : ℝ) *
          (31 / 100 + 2 * Real.log (3 / 2 : ℝ) / (5 / 16) * (3 / 4 : ℝ) ^ 2)
        ≤ (1 / 4) * (211 / 100) := mul_le_mul h54 (by linarith) hinner_nn (by norm_num)
      _ = 211 / 400 := by norm_num
  have hlt : -Real.log (5 / 4 : ℝ) / -Real.log 2 *
      (31 / 100 + 2 * Real.log (3 / 2 : ℝ) / (5 / 16) * (3 / 4 : ℝ) ^ 2) < 1 := by
    rw [neg_div_neg_eq, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  linarith

private lemma exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hg_deriv : ∀ u, HasDerivAt g (Real.exp (-u) - (1 - u)) u := fun u ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg
    have hpoly := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).add
      ((hasDerivAt_pow 2 u).div_const 2)
    exact (hpoly.sub hexp).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u _; rw [(hg_deriv u).deriv]; linarith [Real.add_one_le_exp (-u)]
  have hg_nonneg : 0 ≤ g y := by
    rw [← (by simp [g] : g 0 = 0)]; exact hg_mono self_mem_Ici hy hy
  dsimp only [g] at hg_nonneg; linarith

/-- **Sharpness of `r_p ≤ exp(-1)` for radial stability**: for every `r_p ∈ (exp(-1), 1)`, there
exists a positive parameter tuple `par` (`par.cOut = 1`) and stationary radii `0 < r_n < r_q < r_p`
with `HasRadialOxygenEqs`, `radialVolumeDeriv = 0`, and `0 < radEigenvalue`. -/
theorem exists_stationary_radEigenvalue_pos_of_exp_neg_one_lt {rp : ℝ}
    (hrp1 : Real.exp (-1) < rp) (hrp2 : rp < 1) :
    ∃ (par : TumorParams) (rn rq : ℝ),
      par.IsPositive ∧ par.cOut = 1 ∧ 0 < rn ∧ rn < rq ∧ rq < rp ∧
        HasRadialOxygenEqs par rn rq rp ∧
        radialVolumeDeriv par.muDeath rn rq rp = 0 ∧
        0 < radEigenvalue par.muDeath rn rq rp := by
  have hrp_pos : 0 < rp := (Real.exp_pos (-1)).trans hrp1
  let A : ℝ := -Real.log rp
  have hrp_log : Real.log rp = -A := by dsimp only [A]; ring
  have hlog_gt : -1 < Real.log rp := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-1)) hrp1
  have hlog_lt : Real.log rp < 0 := Real.log_neg hrp_pos hrp2
  have hA_lt : A < 1 := by dsimp only [A]; linarith
  let y : ℝ := 1 - A
  have hy_pos : 0 < y := sub_pos.mpr hA_lt
  let eta : ℝ := Real.exp (-y)
  have heta_pos : 0 < eta := Real.exp_pos (-y)
  have heta_lt : eta < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1eta_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
  have h0_pos : 0 < radEigenvalueEta 0 eta rp := by
    have hexp_ub := exp_neg_le_one_sub_add_half_sq hy_pos.le
    have hdenom_pos : 0 < y - 1 + eta := by
      have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr hy_pos.ne')
      dsimp only [eta]; linarith
    have hcore : A * (y - 1 + eta) < (y / 2) * (1 - eta) := by
      have h1 : y - 1 + eta ≤ y ^ 2 / 2 := by dsimp only [eta]; linarith
      have h2 : (y ^ 2 / 2) * (1 - y / 2) ≤ (y / 2) * (1 - eta) := by
        have hsub : y - y ^ 2 / 2 ≤ 1 - eta := by dsimp only [eta]; linarith
        nlinarith
      calc A * (y - 1 + eta) < (1 - y / 2) * (y - 1 + eta) :=
            mul_lt_mul_of_pos_right (by dsimp only [y]; linarith) hdenom_pos
        _ ≤ (1 - y / 2) * (y ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h1 (by dsimp only [y, A]; linarith)
        _ ≤ (y / 2) * (1 - eta) := by linarith
    have hlog_eta : Real.log eta = -y := Real.log_exp (-y)
    rw [radEigenvalueEta_def, zero_mul, add_zero, div_one, hrp_log, hlog_eta,
      show -A + (1 / 2) * -y = -(A + y / 2) from by ring, neg_div_neg_eq, zero_sub,
      show A / (A + y / 2) * -(-y / (1 - eta)) = (A * y) / ((A + y / 2) * (1 - eta)) from by
        rw [show -(-y / (1 - eta)) = y / (1 - eta) from by ring, div_mul_div_comm],
      sub_pos, div_lt_one (mul_pos (by dsimp only [A]; linarith) h1eta_pos)]
    linarith
  have hcont : ContinuousAt (fun mu ↦ radEigenvalueEta mu eta rp) 0 := by
    have hden_ne : Real.log rp + (1 / 2) * Real.log (eta / (1 + 0 * eta)) ≠ 0 := by
      have hlog_eta : Real.log eta = -y := Real.log_exp (-y)
      simp only [zero_mul, add_zero, div_one, hlog_eta]; linarith
    have hlog_at0 : ContinuousAt (fun mu : ℝ ↦ Real.log (eta / (1 + mu * eta))) 0 :=
      (Real.continuousAt_log (by simpa using heta_pos.ne')).comp
        (continuousAt_const.div
          (continuousAt_const.add ((continuousAt_id (x := (0 : ℝ))).mul continuousAt_const))
          (by simp))
    exact continuousAt_const.sub
      ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul hlog_at0))
        hden_ne).mul ((continuousAt_id (x := (0 : ℝ))).sub continuousAt_const))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (isOpen_Ioi.mem_nhds h0_pos))
  let muDeath : ℝ := δ / 2
  have hmu_pos : 0 < muDeath := half_pos hδ_pos
  have hmu_eig : 0 < radEigenvalueEta muDeath eta rp :=
    hδ (by rw [mem_ball_zero_iff, Real.norm_of_nonneg hmu_pos.le]; dsimp only [muDeath]; linarith)
  let rq : ℝ := rp / Real.sqrt (1 + muDeath * eta)
  let rn : ℝ := Real.sqrt eta * rq
  have hsqrt_gt1 : 1 < Real.sqrt (1 + muDeath * eta) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  have hrq_pos : 0 < rq := div_pos hrp_pos (zero_lt_one.trans hsqrt_gt1)
  have hrqp : rq < rp := div_lt_self hrp_pos hsqrt_gt1
  have hrn_pos : 0 < rn := mul_pos (Real.sqrt_pos.mpr heta_pos) hrq_pos
  have hrnq : rn < rq := mul_lt_of_lt_one_left hrq_pos
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt heta_pos.le heta_lt)
  have hstat : radialVolumeDeriv muDeath rn rq rp = 0 := by
    have hrn_sq : rn ^ 2 = eta * rq ^ 2 := by
      dsimp only [rn]; rw [mul_pow, Real.sq_sqrt heta_pos.le]
    have hrq_sq : rp ^ 2 = (1 + muDeath * eta) * rq ^ 2 := by
      dsimp only [rq]; rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : 1 + muDeath * eta ≠ 0)]
    rw [radialVolumeDeriv_def, hrn_sq, hrq_sq]; ring
  have heig_pos : 0 < radEigenvalue muDeath rn rq rp := by
    rw [radEigenvalue_eq_radEigenvalueEta hrn_pos hrnq hrp_pos hstat,
      show (rn / rq) ^ 2 = eta from by
        dsimp only [rn]; rw [mul_div_cancel_right₀ _ hrq_pos.ne', Real.sq_sqrt heta_pos.le]]
    exact hmu_eig
  let Kp : ℝ := radialThresholdRHS rn rq rp
  let Kd : ℝ := radialThresholdRHS rn rn rp
  have hKp_nn : 0 ≤ Kp := radialThresholdRHS_nonneg hrn_pos.le hrnq.le hrqp.le hrp2.le
  have hKp_le_Kd : Kp ≤ Kd := radialThresholdRHS_antitone hrn_pos.le le_rfl hrnq.le hrnq.le
  let lam : ℝ := 1 / (Kd + 1)
  have hlam_pos : 0 < lam := div_pos zero_lt_one (by linarith)
  let par : TumorParams :=
    { d := 1, dExt := 1, lam := lam, cOut := 1, muProl := 1, muDeath := muDeath,
      kappaProl := 1 - (lam / 4) * Kp, kappaDeath := 1 - (lam / 4) * Kd, sigma := 1 / 500 }
  have hpar_pos : par.IsPositive := by
    rw [TumorParams.isPositive_iff]
    have hkd_lt : (lam / 4) * Kd < 1 / 4 := by
      have hdiv : Kd / (Kd + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc (lam / 4) * Kd = (Kd / (Kd + 1)) / 4 := by dsimp only [lam]; ring
        _ < 1 / 4 := by linarith
    refine ⟨by norm_num, by norm_num, hlam_pos, by norm_num, by norm_num, hmu_pos.le,
      ?_, ?_, ?_, by norm_num⟩ <;> dsimp only [par] <;> nlinarith
  have heqs : HasRadialOxygenEqs par rn rq rp := by
    rw [hasRadialOxygenEqs_iff, kProl_def, kDeath_def]; dsimp only [par]
    constructor <;> field_simp [hlam_pos.ne'] <;> ring
  exact ⟨par, rn, rq, hpar_pos, rfl, hrn_pos, hrnq, hrqp, heqs, hstat, heig_pos⟩

end Witnesses

end Papers.arxiv_2309_07889

end
