module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04684.FluidLimit
public import PaperLib.Analysis.ODE.Caratheodory

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Erlang-A Diffusion Variance Analysis (Section 2.2)

Formalization of Section 2.2 ("Diffusion Variance Analysis") of Ko, Pender, and Xu (2023),
`arXiv:2308.04684v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
time-varying and constant-rate diffusion variance ODE drifts (`\eqref{diffvar}`) with
$L^1$-Carathéodory-Lipschitz well-posedness, explicit transient variance trajectory
`diffusionVariance` (`\label{prop:var}`, `\eqref{eq:variance}`), integral-equation verification
and global Carathéodory uniqueness on `[0, ∞)`, nonnegativity, boundary and switching-branch
statement discrepancy counterexamples, steady-state variance limit, and infinite-server,
over-dispersion, and under-dispersion comparisons with the steady-state fluid mean.

## Main declarations

- `Papers.arxiv_2308_04684.erlangADiffVarDriftTV`, `erlangADiffVarDrift`,
  `isCaratheodoryLipschitzOn_erlangADiffVarDrift`
- `Papers.arxiv_2308_04684.diffVarOverFrom`, `diffVarUnderFrom`, `diffusionVariance`,
  `diffusionVariance_zero`, `continuous_diffusionVariance`, `diffusionVariance_nonneg`
- `Papers.arxiv_2308_04684.diffusionVariance_eq_add_intervalIntegral`,
  `eq_diffusionVariance_of_eq_add_intervalIntegral`,
  `absolutelyContinuousOnInterval_diffusionVariance`, `ae_hasDerivAt_diffusionVariance`
- `Papers.arxiv_2308_04684.diffusionVarianceLiteralBranch6`,
  `diffusionVarianceLiteral_branch6_not_continuous_and_not_sol`,
  `diffusionVariance_critical_ge_ne_lam_div_mu`
- `Papers.arxiv_2308_04684.diffusionVarianceSteadyState`, `tendsto_diffusionVariance_atTop`,
  `fluidQueueSteadyState_lt_diffusionVarianceSteadyState_of_lt`,
  `diffusionVarianceSteadyState_le_fluidQueueSteadyState_of_le`

## Source correspondence

- Equation `\eqref{diffvar}` (`mainArxiv0809.tex:192-196`)
- Proposition `\label{prop:var}` and Equation `\eqref{eq:variance}` (`mainArxiv0809.tex:270-406`)
- Steady-state diffusion variance corollary (`mainArxiv0809.tex:410-421, 445`)
- Steady-state over-dispersion and under-dispersion comparisons (`mainArxiv0809.tex:447-448`)

## Formalization Notes

Two statement discrepancies in `arXiv:2308.04684v1` are recorded with formal counterexamples and
repaired in `diffusionVariance` and `diffusionVarianceSteadyState`:
1. In the sixth branch of `\eqref{eq:variance}` (`q₀ ≤ c`, `mu * c < lam`, `t > t₂*`,
   `mainArxiv0809.tex:300, 400-401`), the prefactor `(v(t₂*) - c)` on `exp (-2 * theta * (t - t₂*))`
   gives right-hand limit `v(t₂*) + (mu - theta) * c / theta` at `t₂*`, creating a jump whenever
   `q₀ < c` and `mu ≠ theta` and failing the integral ODE on `[0, t₂* + 1]`; replacing `c` by
   `mu * c / theta` restores continuity and solves `\eqref{diffvar}`
   (`diffusionVarianceLiteral_branch6_not_continuous_and_not_sol`).
2. In Proposition 2.4 Branch 4 (`mainArxiv0809.tex:298`, `\eqref{eq:variance}`) and the
   steady-state variance corollary (`mainArxiv0809.tex:410-417`), at `lam = mu * c` with
   `q₀ ≥ c` (including the boundary `q₀ = c`), the fluid trajectory satisfies `q(t) ≥ c` for all
   `t ≥ 0`, so `\eqref{diffvar}` has damping rate `2 * theta` for all `t ≥ 0` and every continuous
   integral solution converges to `lam / theta` rather than `lam / mu` whenever `mu ≠ theta`
   (`diffusionVariance_critical_ge_ne_lam_div_mu`).
-/

public section

namespace Papers.arxiv_2308_04684

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped Topology

/-! ### 1. Diffusion variance ODE drift (`\eqref{diffvar}`) -/

section Drift
/-- Time-varying Erlang-A diffusion variance ODE drift for queue trajectory `q`. -/
noncomputable def erlangADiffVarDriftTV (lam : ℝ → ℝ) (mu theta c : ℝ) (q : ℝ → ℝ) (t v : ℝ) : ℝ :=
  lam t + mu * min (q t) c + theta * max (q t - c) 0 - 2 * v * (if q t < c then mu else theta)
/-- Unapplied definitional equality for `erlangADiffVarDriftTV`. -/
theorem erlangADiffVarDriftTV_def (lam : ℝ → ℝ) (mu theta c : ℝ) (q : ℝ → ℝ) :
    erlangADiffVarDriftTV lam mu theta c q = fun t v ↦
      lam t + mu * min (q t) c + theta * max (q t - c) 0 -
        2 * v * (if q t < c then mu else theta) := by rfl
@[simp] theorem erlangADiffVarDriftTV_apply (lam : ℝ → ℝ) (mu theta c : ℝ) (q : ℝ → ℝ) (t v : ℝ) :
    erlangADiffVarDriftTV lam mu theta c q t v = lam t + mu * min (q t) c +
      theta * max (q t - c) 0 - 2 * v * (if q t < c then mu else theta) := by rfl
/-- Constant-arrival-rate Erlang-A diffusion variance ODE drift driven by `fluidQueueLength`. -/
noncomputable def erlangADiffVarDrift (q₀ lam mu theta c t v : ℝ) : ℝ :=
  erlangADiffVarDriftTV (fun _ ↦ lam) mu theta c (fluidQueueLength q₀ lam mu theta c) t v
/-- Unapplied definitional equality for `erlangADiffVarDrift`. -/
theorem erlangADiffVarDrift_def (q₀ lam mu theta c : ℝ) : erlangADiffVarDrift q₀ lam mu theta c =
    erlangADiffVarDriftTV (fun _ ↦ lam) mu theta c (fluidQueueLength q₀ lam mu theta c) := by rfl
@[simp] theorem erlangADiffVarDrift_apply (q₀ lam mu theta c t v : ℝ) :
    erlangADiffVarDrift q₀ lam mu theta c t v =
      erlangADiffVarDriftTV (fun _ ↦ lam) mu theta c (fluidQueueLength q₀ lam mu theta c) t v := by
  rfl
/-- Unsaturated (`q(t) < c`) simplification of `erlangADiffVarDriftTV`. -/
theorem erlangADiffVarDriftTV_of_lt {lam : ℝ → ℝ} {mu theta c : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : q t < c) (v : ℝ) :
    erlangADiffVarDriftTV lam mu theta c q t v = lam t + mu * q t - 2 * mu * v := by
  simp only [erlangADiffVarDriftTV_apply, hq, ↓reduceIte, min_eq_left hq.le,
    max_eq_right (sub_nonpos.2 hq.le)]; ring
/-- Saturated (`c ≤ q(t)`) simplification of `erlangADiffVarDriftTV`. -/
theorem erlangADiffVarDriftTV_of_ge {lam : ℝ → ℝ} {mu theta c : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : c ≤ q t) (v : ℝ) : erlangADiffVarDriftTV lam mu theta c q t v =
      lam t + mu * c + theta * (q t - c) - 2 * theta * v := by
  simp only [erlangADiffVarDriftTV_apply, not_lt.2 hq, ↓reduceIte, min_eq_right hq,
    max_eq_left (sub_nonneg.2 hq)]; ring
/-- Unsaturated (`q(t) < c`) simplification of `erlangADiffVarDrift`. -/
theorem erlangADiffVarDrift_of_lt {q₀ lam mu theta c t : ℝ}
    (hq : fluidQueueLength q₀ lam mu theta c t < c) (v : ℝ) :
    erlangADiffVarDrift q₀ lam mu theta c t v =
      lam + mu * fluidQueueLength q₀ lam mu theta c t - 2 * mu * v := by
  rw [erlangADiffVarDrift_apply, erlangADiffVarDriftTV_of_lt hq]
/-- Saturated (`c ≤ q(t)`) simplification of `erlangADiffVarDrift`. -/
theorem erlangADiffVarDrift_of_ge {q₀ lam mu theta c t : ℝ}
    (hq : c ≤ fluidQueueLength q₀ lam mu theta c t) (v : ℝ) :
    erlangADiffVarDrift q₀ lam mu theta c t v =
      lam + mu * c + theta * (fluidQueueLength q₀ lam mu theta c t - c) - 2 * theta * v := by
  rw [erlangADiffVarDrift_apply, erlangADiffVarDriftTV_of_ge hq]
/-- Global Lipschitz bound in `v` for `erlangADiffVarDriftTV` with constant `2 * max |mu| |theta|`.
-/
theorem abs_erlangADiffVarDriftTV_sub_le (lam : ℝ → ℝ) (mu theta c : ℝ) (q : ℝ → ℝ)
    (t v₁ v₂ : ℝ) : |erlangADiffVarDriftTV lam mu theta c q t v₁ -
      erlangADiffVarDriftTV lam mu theta c q t v₂| ≤ 2 * max |mu| |theta| * |v₁ - v₂| := by
  have hdiff : erlangADiffVarDriftTV lam mu theta c q t v₁ -
      erlangADiffVarDriftTV lam mu theta c q t v₂ =
      -(2 * (if q t < c then mu else theta) * (v₁ - v₂)) := by
    simp only [erlangADiffVarDriftTV_apply]; ring
  rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hle : |if q t < c then mu else theta| ≤ max |mu| |theta| := by
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  nlinarith [abs_nonneg (v₁ - v₂)]
/-- Global Lipschitz bound in `v` for `erlangADiffVarDrift` with constant `2 * max |mu| |theta|`. -/
theorem abs_erlangADiffVarDrift_sub_le (q₀ lam mu theta c t v₁ v₂ : ℝ) :
    |erlangADiffVarDrift q₀ lam mu theta c t v₁ - erlangADiffVarDrift q₀ lam mu theta c t v₂| ≤
      2 * max |mu| |theta| * |v₁ - v₂| :=
  abs_erlangADiffVarDriftTV_sub_le (fun _ ↦ lam) mu theta c
    (fluidQueueLength q₀ lam mu theta c) t v₁ v₂
/-- `LipschitzWith` bound in `v` for `erlangADiffVarDriftTV`. -/
theorem lipschitzWith_erlangADiffVarDriftTV (lam : ℝ → ℝ) (mu theta c : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    LipschitzWith ⟨2 * max |mu| |theta|, by positivity⟩
      (erlangADiffVarDriftTV lam mu theta c q t) :=
  LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact abs_erlangADiffVarDriftTV_sub_le lam mu theta c q t v₁ v₂
/-- `LipschitzWith` bound in `v` for `erlangADiffVarDrift`. -/
theorem lipschitzWith_erlangADiffVarDrift (q₀ lam mu theta c t : ℝ) :
    LipschitzWith ⟨2 * max |mu| |theta|, by positivity⟩
      (erlangADiffVarDrift q₀ lam mu theta c t) :=
  lipschitzWith_erlangADiffVarDriftTV (fun _ ↦ lam) mu theta c
    (fluidQueueLength q₀ lam mu theta c) t
/-- `erlangADiffVarDrift` satisfies `ODE.IsCaratheodoryLipschitzOn` on `[0, T]` with constant
weight `2 * max mu theta` whenever `0 ≤ T`, `0 < mu`, and `0 < theta`. -/
theorem isCaratheodoryLipschitzOn_erlangADiffVarDrift {q₀ lam mu theta c T : ℝ}
    (hT : 0 ≤ T) (hmu : 0 < mu) (hθ : 0 < theta) :
    ODE.IsCaratheodoryLipschitzOn (erlangADiffVarDrift q₀ lam mu theta c) 0 T
      (fun _ ↦ 2 * max mu theta) := by
  let q := fluidQueueLength q₀ lam mu theta c
  have hq : Continuous q := continuous_fluidQueueLength hmu hθ
  have hbase : Continuous fun t ↦ lam + mu * min (q t) c + theta * max (q t - c) 0 := by fun_prop
  have hite : Measurable fun t ↦ if q t < c then mu else theta :=
    Measurable.ite (isOpen_lt hq continuous_const).measurableSet measurable_const measurable_const
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ by positivity,
    fun v ↦ (hbase.measurable.sub (measurable_const.mul hite)).aestronglyMeasurable,
    hbase.integrableOn_Icc.congr_fun (fun t _ ↦ ?_) measurableSet_Icc,
    Eventually.of_forall fun t v₁ v₂ ↦ ?_⟩
  · simp only [q, erlangADiffVarDrift_apply, erlangADiffVarDriftTV_apply, mul_zero, zero_mul,
      sub_zero]
  · simpa only [Real.norm_eq_abs, abs_of_pos hmu, abs_of_pos hθ] using
      abs_erlangADiffVarDrift_sub_le q₀ lam mu theta c t v₁ v₂
end Drift

/-! ### 2. Explicit transient diffusion variance (`\label{prop:var}`, `\eqref{eq:variance}`) -/

section Trajectory
/-- Closed-form solution on `[t₀, ∞)` of `v' = lam + mu * c + theta * (q - c) - 2 * theta * v`
driven by `q(t) = affineRelaxationFrom qInit (lam - mu * c + theta * c) theta t₀ t`. -/
noncomputable def diffVarOverFrom (qInit vInit lam mu theta c t₀ t : ℝ) : ℝ :=
  (vInit - qInit - (mu * c - theta * c) / theta) * Real.exp (-2 * theta * (t - t₀)) +
    lam / theta + (qInit - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * (t - t₀))
/-- Unapplied definitional equality for `diffVarOverFrom`. -/
theorem diffVarOverFrom_def (qInit vInit lam mu theta c t₀ : ℝ) :
    diffVarOverFrom qInit vInit lam mu theta c t₀ = fun t ↦
      (vInit - qInit - (mu * c - theta * c) / theta) * Real.exp (-2 * theta * (t - t₀)) +
        lam / theta + (qInit - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * (t - t₀)) :=
  by rfl
@[simp] theorem diffVarOverFrom_apply (qInit vInit lam mu theta c t₀ t : ℝ) :
    diffVarOverFrom qInit vInit lam mu theta c t₀ t =
      (vInit - qInit - (mu * c - theta * c) / theta) * Real.exp (-2 * theta * (t - t₀)) +
        lam / theta + (qInit - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * (t - t₀)) :=
  by rfl
/-- Closed-form solution on `[t₀, ∞)` of `v' = lam + mu * q - 2 * mu * v` driven by
`q(t) = affineRelaxationFrom qInit lam mu t₀ t` with `v(t₀) = vInit`. -/
noncomputable def diffVarUnderFrom (qInit vInit lam mu t₀ t : ℝ) : ℝ :=
  (vInit - qInit) * Real.exp (-2 * mu * (t - t₀)) +
    (1 - Real.exp (-mu * (t - t₀))) * (lam / mu) + qInit * Real.exp (-mu * (t - t₀))
/-- Unapplied definitional equality for `diffVarUnderFrom`. -/
theorem diffVarUnderFrom_def (qInit vInit lam mu t₀ : ℝ) :
    diffVarUnderFrom qInit vInit lam mu t₀ = fun t ↦ (vInit - qInit) *
      Real.exp (-2 * mu * (t - t₀)) + (1 - Real.exp (-mu * (t - t₀))) * (lam / mu) +
      qInit * Real.exp (-mu * (t - t₀)) := by rfl
@[simp] theorem diffVarUnderFrom_apply (qInit vInit lam mu t₀ t : ℝ) :
    diffVarUnderFrom qInit vInit lam mu t₀ t = (vInit - qInit) *
      Real.exp (-2 * mu * (t - t₀)) + (1 - Real.exp (-mu * (t - t₀))) * (lam / mu) +
      qInit * Real.exp (-mu * (t - t₀)) := by rfl
/-- Value of `diffVarOverFrom` at `t = t₀`. -/
theorem diffVarOverFrom_self (qInit vInit lam mu theta c t₀ : ℝ) :
    diffVarOverFrom qInit vInit lam mu theta c t₀ t₀ = vInit := by
  simp only [diffVarOverFrom_apply, sub_self, mul_zero, Real.exp_zero, mul_one]
  by_cases hθ : theta = 0 <;> [simp [hθ]; (field_simp [hθ]; ring)]
/-- Value of `diffVarUnderFrom` at `t = t₀`. -/
theorem diffVarUnderFrom_self (qInit vInit lam mu t₀ : ℝ) :
    diffVarUnderFrom qInit vInit lam mu t₀ t₀ = vInit := by
  simp only [diffVarUnderFrom_apply, sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul,
    add_zero, sub_add_cancel]
private lemma continuous_diffVarOverFrom (qInit vInit lam mu theta c t₀ : ℝ) :
    Continuous (diffVarOverFrom qInit vInit lam mu theta c t₀) := by
  rw [diffVarOverFrom_def]; fun_prop
private lemma continuous_diffVarUnderFrom (qInit vInit lam mu t₀ : ℝ) :
    Continuous (diffVarUnderFrom qInit vInit lam mu t₀) := by
  rw [diffVarUnderFrom_def]; fun_prop
private lemma hasDerivAt_exp_mul_sub (r t₀ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (r * (u - t₀))) (r * Real.exp (r * (t - t₀))) t := by
  simpa [mul_comm] using (show HasDerivAt (fun u : ℝ ↦ r * (u - t₀)) r t by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul r).exp
/-- Classical derivative of `diffVarOverFrom` on `ℝ` for `theta ≠ 0`. -/
theorem hasDerivAt_diffVarOverFrom {theta : ℝ} (hθ : theta ≠ 0) (qInit vInit lam mu c t₀ t : ℝ) :
    HasDerivAt (diffVarOverFrom qInit vInit lam mu theta c t₀)
      (lam + mu * c + theta * (affineRelaxationFrom qInit (lam - mu * c + theta * c) theta t₀ t -
        c) - 2 * theta * diffVarOverFrom qInit vInit lam mu theta c t₀ t) t := by
  have h2 := (hasDerivAt_exp_mul_sub (-2 * theta) t₀ t).const_mul
    (vInit - qInit - (mu * c - theta * c) / theta)
  have h1 := (hasDerivAt_exp_mul_sub (-theta) t₀ t).const_mul
    (qInit - (lam - mu * c + theta * c) / theta)
  refine (((h2.add_const (lam / theta)).add h1).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp only [diffVarOverFrom_apply, Pi.add_apply])).congr_deriv
    (by simp only [diffVarOverFrom_apply, affineRelaxationFrom_apply]; field_simp [hθ]; ring)
/-- Classical derivative of `diffVarUnderFrom` on `ℝ` for `mu ≠ 0`. -/
theorem hasDerivAt_diffVarUnderFrom {mu : ℝ} (hmu : mu ≠ 0) (qInit vInit lam t₀ t : ℝ) :
    HasDerivAt (diffVarUnderFrom qInit vInit lam mu t₀)
      (lam + mu * affineRelaxationFrom qInit lam mu t₀ t -
        2 * mu * diffVarUnderFrom qInit vInit lam mu t₀ t) t := by
  have h2 := (hasDerivAt_exp_mul_sub (-2 * mu) t₀ t).const_mul (vInit - qInit)
  have h1 := (hasDerivAt_exp_mul_sub (-mu) t₀ t).const_mul (qInit - lam / mu)
  refine (((h2.add_const (lam / mu)).add h1).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [diffVarUnderFrom_apply, Pi.add_apply]; ring)).congr_deriv
    (by simp only [diffVarUnderFrom_apply, affineRelaxationFrom_apply]; field_simp [hmu]; ring)
/-- Explicit continuous Carathéodory solution `v(t)` on `[0, ∞)` of the constant-rate Erlang-A
diffusion variance ODE with `v(0) = v₀`, handling `lam = mu * c` explicitly and using the continuous
post-switch prefactor `v(t₂*) - mu * c / theta` for `t > t₂*`. -/
noncomputable def diffusionVariance (q₀ v₀ lam mu theta c t : ℝ) : ℝ :=
  if c < q₀ then if mu * c ≤ lam then diffVarOverFrom q₀ v₀ lam mu theta c 0 t
    else let t₁ := fluidDownSwitchTime q₀ lam mu theta c
      if t ≤ t₁ then diffVarOverFrom q₀ v₀ lam mu theta c 0 t
      else diffVarUnderFrom c (diffVarOverFrom q₀ v₀ lam mu theta c 0 t₁) lam mu t₁ t
  else if lam < mu * c then diffVarUnderFrom q₀ v₀ lam mu 0 t
  else if lam = mu * c then if q₀ < c then diffVarUnderFrom q₀ v₀ lam mu 0 t
    else lam / theta + (v₀ - lam / theta) * Real.exp (-2 * theta * t)
  else let t₂ := fluidUpSwitchTime q₀ lam mu c
    if t ≤ t₂ then diffVarUnderFrom q₀ v₀ lam mu 0 t
    else (diffVarUnderFrom q₀ v₀ lam mu 0 t₂ - mu * c / theta) * Real.exp (-2 * theta * (t - t₂)) +
      lam / theta + ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂))
/-- Unapplied definitional equality for `diffusionVariance`. -/
theorem diffusionVariance_def (q₀ v₀ lam mu theta c : ℝ) : diffusionVariance q₀ v₀ lam mu theta c =
  fun t ↦ if c < q₀ then if mu * c ≤ lam then diffVarOverFrom q₀ v₀ lam mu theta c 0 t
      else let t₁ := fluidDownSwitchTime q₀ lam mu theta c
        if t ≤ t₁ then diffVarOverFrom q₀ v₀ lam mu theta c 0 t
        else diffVarUnderFrom c (diffVarOverFrom q₀ v₀ lam mu theta c 0 t₁) lam mu t₁ t
    else if lam < mu * c then diffVarUnderFrom q₀ v₀ lam mu 0 t
    else if lam = mu * c then if q₀ < c then diffVarUnderFrom q₀ v₀ lam mu 0 t
      else lam / theta + (v₀ - lam / theta) * Real.exp (-2 * theta * t)
    else let t₂ := fluidUpSwitchTime q₀ lam mu c
      if t ≤ t₂ then diffVarUnderFrom q₀ v₀ lam mu 0 t
      else (diffVarUnderFrom q₀ v₀ lam mu 0 t₂ - mu * c / theta) *
        Real.exp (-2 * theta * (t - t₂)) + lam / theta +
        ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂)) := by rfl
@[simp] theorem diffusionVariance_apply (q₀ v₀ lam mu theta c t : ℝ) :
  diffusionVariance q₀ v₀ lam mu theta c t = if c < q₀ then
      if mu * c ≤ lam then diffVarOverFrom q₀ v₀ lam mu theta c 0 t
      else let t₁ := fluidDownSwitchTime q₀ lam mu theta c
        if t ≤ t₁ then diffVarOverFrom q₀ v₀ lam mu theta c 0 t
        else diffVarUnderFrom c (diffVarOverFrom q₀ v₀ lam mu theta c 0 t₁) lam mu t₁ t
    else if lam < mu * c then diffVarUnderFrom q₀ v₀ lam mu 0 t
    else if lam = mu * c then if q₀ < c then diffVarUnderFrom q₀ v₀ lam mu 0 t
      else lam / theta + (v₀ - lam / theta) * Real.exp (-2 * theta * t)
    else let t₂ := fluidUpSwitchTime q₀ lam mu c
      if t ≤ t₂ then diffVarUnderFrom q₀ v₀ lam mu 0 t
      else (diffVarUnderFrom q₀ v₀ lam mu 0 t₂ - mu * c / theta) *
        Real.exp (-2 * theta * (t - t₂)) + lam / theta +
        ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂)) := by rfl
private lemma crit_saturated_eq_diffVarOverFrom {lam mu theta c : ℝ} (hlam : lam = mu * c)
    (hθ : theta ≠ 0) (v₀ t : ℝ) : lam / theta + (v₀ - lam / theta) * Real.exp (-2 * theta * t) =
      diffVarOverFrom c v₀ lam mu theta c 0 t := by
  simp only [diffVarOverFrom_apply, sub_zero, hlam]; field_simp [hθ]; ring
private lemma upSwitch_post_eq_diffVarOverFrom {theta : ℝ} (hθ : theta ≠ 0) (v₂ lam mu c t₂ t : ℝ) :
    (v₂ - mu * c / theta) * Real.exp (-2 * theta * (t - t₂)) + lam / theta +
        ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂)) =
      diffVarOverFrom c v₂ lam mu theta c t₂ t := by
  simp only [diffVarOverFrom_apply]; field_simp [hθ]; ring
/-- Saturated non-switching formula (`c < q₀`, `mu * c ≤ lam`). -/
theorem diffusionVariance_of_gt_of_ge {q₀ v₀ lam mu theta c : ℝ} (hq₀ : c < q₀)
    (hlam : mu * c ≤ lam) (t : ℝ) : diffusionVariance q₀ v₀ lam mu theta c t =
      (v₀ - q₀ - (mu * c - theta * c) / theta) * Real.exp (-2 * theta * t) + lam / theta +
        (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t) := by
  simp only [diffusionVariance_apply, hq₀, hlam, ↓reduceIte, diffVarOverFrom_apply, sub_zero]
/-- Strictly overloaded evaluation of `diffusionVariance` starting above `c` (`c < q₀`,
`mu * c < lam`). -/
theorem diffusionVariance_of_gt_of_overloaded {q₀ v₀ lam mu theta c : ℝ} (hq₀ : c < q₀)
    (hlam : mu * c < lam) (t : ℝ) : diffusionVariance q₀ v₀ lam mu theta c t =
      (v₀ - q₀ - (mu * c - theta * c) / theta) * Real.exp (-2 * theta * t) + lam / theta +
        (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t) :=
  diffusionVariance_of_gt_of_ge hq₀ hlam.le t
/-- Pre-switch evaluation of `diffusionVariance` (`c < q₀`, `lam < mu * c`, `t ≤ t₁*`). -/
theorem diffusionVariance_of_gt_of_underloaded_le {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (ht : t ≤ fluidDownSwitchTime q₀ lam mu theta c) :
    diffusionVariance q₀ v₀ lam mu theta c t =
      (v₀ - q₀ - (mu * c - theta * c) / theta) * Real.exp (-2 * theta * t) + lam / theta +
        (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t) := by
  simp only [diffusionVariance_apply, hq₀, not_le.2 hlam, ht, ↓reduceIte, diffVarOverFrom_apply,
    sub_zero]
/-- Post-switch evaluation of `diffusionVariance` (`c < q₀`, `lam < mu * c`, `t₁* < t`). -/
theorem diffusionVariance_of_gt_of_underloaded_gt {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (ht : fluidDownSwitchTime q₀ lam mu theta c < t) :
    let t₁ := fluidDownSwitchTime q₀ lam mu theta c
    diffusionVariance q₀ v₀ lam mu theta c t =
      (diffusionVariance q₀ v₀ lam mu theta c t₁ - c) * Real.exp (-2 * mu * (t - t₁)) +
        lam / mu + (c - lam / mu) * Real.exp (-mu * (t - t₁)) := by
  dsimp only; simp only [diffusionVariance_apply, hq₀, not_le.2 hlam, not_le.2 ht, le_rfl,
    ↓reduceIte, diffVarUnderFrom_apply]; ring
/-- Strictly underloaded evaluation of `diffusionVariance` starting at or below `c`
(`q₀ ≤ c`, `lam < mu * c`). -/
theorem diffusionVariance_of_le_of_underloaded {q₀ v₀ lam mu theta c : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : lam < mu * c) (t : ℝ) : diffusionVariance q₀ v₀ lam mu theta c t =
      (v₀ - q₀) * Real.exp (-2 * mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) +
        q₀ * Real.exp (-mu * t) := by
  simp only [diffusionVariance_apply, not_lt.2 hq₀, hlam, ↓reduceIte, diffVarUnderFrom_apply,
    sub_zero]
/-- Non-overloaded evaluation of `diffusionVariance` starting strictly below `c`
(`q₀ < c`, `lam ≤ mu * c`). -/
theorem diffusionVariance_of_lt_of_le {q₀ v₀ lam mu theta c : ℝ} (hq₀ : q₀ < c)
    (hlam : lam ≤ mu * c) (t : ℝ) : diffusionVariance q₀ v₀ lam mu theta c t =
      (v₀ - q₀) * Real.exp (-2 * mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) +
        q₀ * Real.exp (-mu * t) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · simp only [diffusionVariance_apply, not_lt.2 hq₀.le, lt_self_iff_false, hq₀, ↓reduceIte,
      diffVarUnderFrom_apply, sub_zero]
  · exact diffusionVariance_of_le_of_underloaded hq₀.le hlt t
/-- Critical saturated boundary formula (`q₀ = c`, `lam = mu * c`), where `q(t) = c` for all `t`. -/
theorem diffusionVariance_of_eq_of_crit {q₀ v₀ lam mu theta c : ℝ} (hq₀ : q₀ = c)
    (hlam : lam = mu * c) (t : ℝ) : diffusionVariance q₀ v₀ lam mu theta c t =
      lam / theta + (v₀ - lam / theta) * Real.exp (-2 * theta * t) := by
  subst hq₀; simp only [diffusionVariance_apply, lt_self_iff_false, hlam, ↓reduceIte]
/-- Pre-switch overloaded evaluation of `diffusionVariance` starting at or below `c`
(`q₀ ≤ c`, `mu * c < lam`, `t ≤ t₂*`). -/
theorem diffusionVariance_of_le_of_overloaded_le {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (ht : t ≤ fluidUpSwitchTime q₀ lam mu c) :
    diffusionVariance q₀ v₀ lam mu theta c t =
      (v₀ - q₀) * Real.exp (-2 * mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) +
        q₀ * Real.exp (-mu * t) := by
  simp only [diffusionVariance_apply, not_lt.2 hq₀, not_lt.2 hlam.le, hlam.ne', ht, ↓reduceIte,
    diffVarUnderFrom_apply, sub_zero]
/-- Post-switch overloaded evaluation of `diffusionVariance` (`q₀ ≤ c`, `mu * c < lam`,
`t₂* < t`), with continuous prefactor `v(t₂*) - mu * c / theta`. -/
theorem diffusionVariance_of_le_of_overloaded_gt {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (ht : fluidUpSwitchTime q₀ lam mu c < t) :
    let t₂ := fluidUpSwitchTime q₀ lam mu c
    diffusionVariance q₀ v₀ lam mu theta c t =
      (diffusionVariance q₀ v₀ lam mu theta c t₂ - mu * c / theta) *
        Real.exp (-2 * theta * (t - t₂)) + lam / theta +
        ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂)) := by
  dsimp only; simp only [diffusionVariance_apply, not_lt.2 hq₀, not_lt.2 hlam.le, hlam.ne',
    not_le.2 ht, le_rfl, ↓reduceIte]
/-- Initial value `v(0) = v₀` of `diffusionVariance` when `0 < mu` and `0 < theta`. -/
theorem diffusionVariance_zero {q₀ v₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) :
    diffusionVariance q₀ v₀ lam mu theta c 0 = v₀ := by
  rcases lt_or_ge c q₀ with hq₀ | hq₀
  · rcases le_or_gt (mu * c) lam with hlam | hlam
    · simp only [diffusionVariance_apply, hq₀, hlam, ↓reduceIte, diffVarOverFrom_self]
    · simp only [diffusionVariance_apply, hq₀, not_le.2 hlam,
        fluidDownSwitchTime_nonneg hq₀.le hlam hθ, ↓reduceIte, diffVarOverFrom_self]
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · simp only [diffusionVariance_apply, not_lt.2 hq₀, hlam, ↓reduceIte, diffVarUnderFrom_self]
    · rcases lt_or_eq_of_le hq₀ with hlt | rfl
      · simp only [diffusionVariance_apply, not_lt.2 hlt.le, hlam, lt_self_iff_false, hlt,
          ↓reduceIte, diffVarUnderFrom_self]
      · rw [diffusionVariance_of_eq_of_crit rfl hlam]
        simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
    · simp only [diffusionVariance_apply, not_lt.2 hq₀, not_lt.2 hlam.le, hlam.ne',
        fluidUpSwitchTime_nonneg hq₀ hlam hmu, ↓reduceIte, diffVarUnderFrom_self]
/-- Global continuity of `diffusionVariance` on `ℝ` for `0 < theta`. -/
theorem continuous_diffusionVariance {q₀ v₀ lam mu theta c : ℝ} (hθ : 0 < theta) :
    Continuous (diffusionVariance q₀ v₀ lam mu theta c) := by
  rcases lt_or_ge c q₀ with hq₀ | hq₀
  · rcases le_or_gt (mu * c) lam with hlam | hlam
    · exact (continuous_diffVarOverFrom q₀ v₀ lam mu theta c 0).congr fun t ↦ by
        simp only [diffusionVariance_apply, hq₀, hlam, ↓reduceIte]
    · set t₁ := fluidDownSwitchTime q₀ lam mu theta c
      refine ((continuous_diffVarOverFrom q₀ v₀ lam mu theta c 0).if_le
        (continuous_diffVarUnderFrom c (diffVarOverFrom q₀ v₀ lam mu theta c 0 t₁) lam mu t₁)
        continuous_id' (continuous_const (y := t₁)) fun t ht ↦ ?_).congr fun t ↦ ?_
      · rw [ht, diffVarUnderFrom_self]
      · simp only [diffusionVariance_apply, hq₀, not_le.2 hlam, ↓reduceIte, t₁]
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · exact (continuous_diffVarUnderFrom q₀ v₀ lam mu 0).congr fun t ↦ by
        simp only [diffusionVariance_apply, not_lt.2 hq₀, hlam, ↓reduceIte]
    · rcases lt_or_eq_of_le hq₀ with hlt | rfl
      · exact (continuous_diffVarUnderFrom q₀ v₀ lam mu 0).congr fun t ↦ by
          simp only [diffusionVariance_apply, not_lt.2 hlt.le, hlam, lt_self_iff_false, hlt,
            ↓reduceIte]
      · exact (by fun_prop : Continuous fun t ↦
            lam / theta + (v₀ - lam / theta) * Real.exp (-2 * theta * t)).congr
          fun t ↦ (diffusionVariance_of_eq_of_crit rfl hlam t).symm
    · set t₂ := fluidUpSwitchTime q₀ lam mu c
      set v₂ := diffVarUnderFrom q₀ v₀ lam mu 0 t₂
      refine ((continuous_diffVarUnderFrom q₀ v₀ lam mu 0).if_le
        (continuous_diffVarOverFrom c v₂ lam mu theta c t₂)
        continuous_id' (continuous_const (y := t₂)) fun t ht ↦ ?_).congr fun t ↦ ?_
      · rw [ht, diffVarOverFrom_self]
      · simp only [diffusionVariance_apply, not_lt.2 hq₀, not_lt.2 hlam.le, hlam.ne', ↓reduceIte,
          t₂, v₂]
        split_ifs with hle <;> [rfl; exact (upSwitch_post_eq_diffVarOverFrom hθ.ne' v₂ lam mu c
          t₂ t).symm]
end Trajectory

/-! ### 3. Regional ODE derivatives, integral equation, Carathéodory uniqueness & nonnegativity -/

section ODEAndUniqueness
private lemma fluidQueueLength_eq_affine_of_gt_of_ge {q₀ lam mu theta c : ℝ} (hq₀ : c < q₀)
    (hlam : mu * c ≤ lam) (hθ : theta ≠ 0) (t : ℝ) : fluidQueueLength q₀ lam mu theta c t =
      affineRelaxationFrom q₀ (lam - mu * c + theta * c) theta 0 t := by
  rcases eq_or_lt_of_le hlam with hcrit | hover
  · rw [fluidQueueLength_of_gt_of_crit hq₀ hcrit.symm, affineRelaxationFrom_apply, sub_zero,
      ← hcrit, sub_self, zero_add, mul_div_cancel_left₀ _ hθ]
  · exact fluidQueueLength_of_gt_of_overloaded hq₀ hover t
private lemma fluidQueueLength_lt_of_le_of_underloaded {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : lam < mu * c) (hmu : 0 < mu) (ht : 0 < t) :
    fluidQueueLength q₀ lam mu theta c t < c := by
  rw [fluidQueueLength_of_le_of_not_overloaded hq₀ hlam.le]
  have hlim : lam / mu < c := (div_lt_iff₀ hmu).2 (by linarith)
  exact (le_or_gt q₀ (lam / mu)).elim
    (fun hle ↦ (affineRelaxationFrom_mem_Icc_of_le hle hmu ht.le).2.trans_lt hlim) fun hgt ↦
    ((strictAnti_affineRelaxationFrom hgt hmu 0 ht).trans_eq
      (affineRelaxationFrom_self q₀ lam mu 0)).trans_le hq₀
private lemma fluidQueueLength_lt_of_lt_of_crit {q₀ lam mu theta c : ℝ} (hq₀ : q₀ < c)
    (hlam : lam = mu * c) (hmu : 0 < mu) (t : ℝ) : fluidQueueLength q₀ lam mu theta c t < c := by
  rw [fluidQueueLength_of_le_of_not_overloaded hq₀.le hlam.le, affineRelaxationFrom_apply,
    sub_zero, hlam, mul_div_cancel_left₀ _ hmu.ne']
  linarith [mul_neg_of_neg_of_pos (sub_neg.2 hq₀) (Real.exp_pos (-mu * t))]
private lemma hasDerivAt_over_congr {q₀ v₀ lam mu theta c qInit vInit t₀ t : ℝ} (hθ : theta ≠ 0)
    (hqge : c ≤ fluidQueueLength q₀ lam mu theta c t)
    (hqeq : fluidQueueLength q₀ lam mu theta c t =
      affineRelaxationFrom qInit (lam - mu * c + theta * c) theta t₀ t)
    (hveq : diffusionVariance q₀ v₀ lam mu theta c =ᶠ[𝓝 t]
      diffVarOverFrom qInit vInit lam mu theta c t₀) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t := by
  rw [erlangADiffVarDrift_of_ge hqge, hqeq, hveq.eq_of_nhds]
  exact (hasDerivAt_diffVarOverFrom hθ qInit vInit lam mu c t₀ t).congr_of_eventuallyEq hveq
private lemma hasDerivAt_under_congr {q₀ v₀ lam mu theta c qInit vInit t₀ t : ℝ} (hmu : mu ≠ 0)
    (hqlt : fluidQueueLength q₀ lam mu theta c t < c)
    (hqeq : fluidQueueLength q₀ lam mu theta c t = affineRelaxationFrom qInit lam mu t₀ t)
    (hveq : diffusionVariance q₀ v₀ lam mu theta c =ᶠ[𝓝 t]
      diffVarUnderFrom qInit vInit lam mu t₀) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t := by
  rw [erlangADiffVarDrift_of_lt hqlt, hqeq, hveq.eq_of_nhds]
  exact (hasDerivAt_diffVarUnderFrom hmu qInit vInit lam t₀ t).congr_of_eventuallyEq hveq
/-- Classical derivative of `diffusionVariance` for `c < q₀`, `mu * c ≤ lam`, and `0 < t`. -/
theorem hasDerivAt_diffusionVariance_of_gt_of_ge {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : mu * c ≤ lam) (hθ : 0 < theta) (ht : 0 < t) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t :=
  hasDerivAt_over_congr hθ.ne' (c_lt_fluidQueueLength_of_gt_of_ge hq₀ hlam hθ ht.le).le
    (fluidQueueLength_eq_affine_of_gt_of_ge hq₀ hlam hθ.ne' t)
    (Eventually.of_forall fun _ ↦ by
      simp only [diffusionVariance_apply, hq₀, hlam, ↓reduceIte]; rfl)
/-- Classical derivative of `diffusionVariance` for `t < t₁*` when `c < q₀` and `lam < mu * c`. -/
theorem hasDerivAt_diffusionVariance_of_lt_downSwitchTime {q₀ v₀ lam mu theta c t : ℝ}
    (hq₀ : c < q₀) (hlam : lam < mu * c) (hθ : 0 < theta)
    (ht : t < fluidDownSwitchTime q₀ lam mu theta c) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t :=
  hasDerivAt_over_congr hθ.ne' (c_lt_fluidQueueLength_of_lt_downSwitchTime hq₀ hlam hθ ht).le
    (fluidQueueLength_of_gt_of_underloaded_le hq₀ hlam ht.le) <| by
      filter_upwards [Iio_mem_nhds ht] with u hu
      simp only [diffusionVariance_apply, hq₀, not_le.2 hlam, hu.le, ↓reduceIte]; rfl
/-- Classical derivative of `diffusionVariance` for `t₁* < t` when `c < q₀` and `lam < mu * c`. -/
theorem hasDerivAt_diffusionVariance_of_downSwitchTime_lt {q₀ v₀ lam mu theta c t : ℝ}
    (hq₀ : c < q₀) (hlam : lam < mu * c) (hmu : 0 < mu)
    (ht : fluidDownSwitchTime q₀ lam mu theta c < t) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t :=
  hasDerivAt_under_congr hmu.ne' (fluidQueueLength_lt_of_downSwitchTime_lt hq₀ hlam hmu ht)
    (fluidQueueLength_of_gt_of_underloaded_gt hq₀ hlam ht) <| by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      simp only [diffusionVariance_apply, hq₀, not_le.2 hlam, not_le.2 hu, ↓reduceIte]; rfl
/-- Classical derivative of `diffusionVariance` for `0 < t` when `q₀ ≤ c` and `lam < mu * c`. -/
theorem hasDerivAt_diffusionVariance_of_le_of_underloaded {q₀ v₀ lam mu theta c t : ℝ}
    (hq₀ : q₀ ≤ c) (hlam : lam < mu * c) (hmu : 0 < mu) (ht : 0 < t) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t :=
  hasDerivAt_under_congr hmu.ne' (fluidQueueLength_lt_of_le_of_underloaded hq₀ hlam hmu ht)
    (fluidQueueLength_of_le_of_not_overloaded hq₀ hlam.le t)
    (Eventually.of_forall fun _ ↦ by
      simp only [diffusionVariance_apply, not_lt.2 hq₀, hlam, ↓reduceIte]; rfl)
/-- Classical derivative of `diffusionVariance` when `q₀ < c` and `lam = mu * c`. -/
theorem hasDerivAt_diffusionVariance_of_lt_of_crit {q₀ v₀ lam mu theta c : ℝ} (hq₀ : q₀ < c)
    (hlam : lam = mu * c) (hmu : 0 < mu) (t : ℝ) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t :=
  hasDerivAt_under_congr hmu.ne' (fluidQueueLength_lt_of_lt_of_crit hq₀ hlam hmu t)
    (fluidQueueLength_of_le_of_not_overloaded hq₀.le hlam.le t)
    (Eventually.of_forall fun _ ↦ by
      simp only [diffusionVariance_apply, not_lt.2 hq₀.le, hlam, lt_self_iff_false, hq₀,
        ↓reduceIte]; rfl)
/-- Classical derivative of `diffusionVariance` when `q₀ = c` and `lam = mu * c`. -/
theorem hasDerivAt_diffusionVariance_of_eq_of_crit {q₀ v₀ lam mu theta c : ℝ} (hq₀ : q₀ = c)
    (hlam : lam = mu * c) (hmu : 0 < mu) (hθ : 0 < theta) (t : ℝ) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t := by
  subst hq₀
  have hqc : fluidQueueLength q₀ lam mu theta q₀ t = q₀ := by
    rw [fluidQueueLength_of_le_of_not_overloaded le_rfl hlam.le, affineRelaxationFrom_apply,
      sub_zero, hlam, mul_div_cancel_left₀ _ hmu.ne', sub_self, zero_mul, add_zero]
  refine hasDerivAt_over_congr hθ.ne' hqc.symm.le (hqc.trans ?_) (Eventually.of_forall fun u ↦ by
    rw [diffusionVariance_of_eq_of_crit rfl hlam, crit_saturated_eq_diffVarOverFrom hlam hθ.ne'])
  rw [affineRelaxationFrom_apply, sub_zero, hlam, sub_self, zero_add,
    mul_div_cancel_left₀ _ hθ.ne', sub_self, zero_mul, add_zero]
/-- Classical derivative of `diffusionVariance` for `t < t₂*` when `q₀ ≤ c` and `mu * c < lam`. -/
theorem hasDerivAt_diffusionVariance_of_lt_upSwitchTime {q₀ v₀ lam mu theta c t : ℝ}
    (hq₀ : q₀ ≤ c) (hlam : mu * c < lam) (hmu : 0 < mu) (ht : t < fluidUpSwitchTime q₀ lam mu c) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t :=
  hasDerivAt_under_congr hmu.ne' (fluidQueueLength_lt_of_lt_upSwitchTime hq₀ hlam hmu ht)
    (fluidQueueLength_of_le_of_overloaded_le hq₀ hlam ht.le) <| by
      filter_upwards [Iio_mem_nhds ht] with u hu
      simp only [diffusionVariance_apply, not_lt.2 hq₀, not_lt.2 hlam.le, hlam.ne', hu.le,
        ↓reduceIte]; rfl
/-- Classical derivative of `diffusionVariance` for `t₂* < t` when `q₀ ≤ c` and `mu * c < lam`. -/
theorem hasDerivAt_diffusionVariance_of_upSwitchTime_lt {q₀ v₀ lam mu theta c t : ℝ}
    (hq₀ : q₀ ≤ c) (hlam : mu * c < lam) (hθ : 0 < theta)
    (ht : fluidUpSwitchTime q₀ lam mu c < t) :
    HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t :=
  hasDerivAt_over_congr hθ.ne' (c_lt_fluidQueueLength_of_upSwitchTime_lt hq₀ hlam hθ ht).le
    (fluidQueueLength_of_le_of_overloaded_gt hq₀ hlam hθ.ne' ht) <| by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      simp only [diffusionVariance_apply, not_lt.2 hq₀, not_lt.2 hlam.le, hlam.ne', not_le.2 hu,
        ↓reduceIte]
      exact upSwitch_post_eq_diffVarOverFrom hθ.ne' _ lam mu c _ u
private lemma intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo {q₀ v₀ lam mu theta c a b : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c s (diffusionVariance q₀ v₀ lam mu theta c s)) s) :
    (∫ s in a..b,
        erlangADiffVarDrift q₀ lam mu theta c s (diffusionVariance q₀ v₀ lam mu theta c s)) =
      diffusionVariance q₀ v₀ lam mu theta c b - diffusionVariance q₀ v₀ lam mu theta c a := by
  have hf := isCaratheodoryLipschitzOn_erlangADiffVarDrift (q₀ := q₀) (lam := lam) (c := c)
    (ha.trans hab) hmu hθ
  have hcont : Continuous (diffusionVariance q₀ v₀ lam mu theta c) :=
    continuous_diffusionVariance hθ
  have hg_int := (hf.integrableOn_comp hcont.continuousOn).mono_set (Icc_subset_Icc_left ha)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_int)
private lemma intervalIntegral_drift_split {q₀ v₀ lam mu theta c tstar t : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (htstar : 0 ≤ tstar) (hlt : tstar < t)
    (hd₁ : ∀ s ∈ Ioo 0 tstar, HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c s (diffusionVariance q₀ v₀ lam mu theta c s)) s)
    (hd₂ : ∀ s ∈ Ioo tstar t, HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c s (diffusionVariance q₀ v₀ lam mu theta c s)) s) :
    (∫ s in (0 : ℝ)..t,
        erlangADiffVarDrift q₀ lam mu theta c s (diffusionVariance q₀ v₀ lam mu theta c s)) =
      diffusionVariance q₀ v₀ lam mu theta c t - diffusionVariance q₀ v₀ lam mu theta c 0 := by
  have hf := isCaratheodoryLipschitzOn_erlangADiffVarDrift (q₀ := q₀) (lam := lam) (c := c)
    (htstar.trans hlt.le) hmu hθ
  have hg := hf.integrableOn_comp
    (continuous_diffusionVariance (q₀ := q₀) (v₀ := v₀) (lam := lam) (mu := mu) (c := c)
      hθ).continuousOn
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le htstar).mpr
    (hg.mono_set (Icc_subset_Icc_right hlt.le))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
    (hg.mono_set (Icc_subset_Icc_left htstar))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ le_rfl htstar hd₁,
    intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ htstar hlt.le hd₂]; ring
/-- `diffusionVariance` satisfies the exact Carathéodory integral equation of the Erlang-A
diffusion variance ODE on `[0, ∞)` for `0 < mu` and `0 < theta`. -/
theorem diffusionVariance_eq_add_intervalIntegral {q₀ v₀ lam mu theta c t : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (ht : 0 ≤ t) :
    diffusionVariance q₀ v₀ lam mu theta c t = v₀ + ∫ s in (0 : ℝ)..t,
      erlangADiffVarDrift q₀ lam mu theta c s (diffusionVariance q₀ v₀ lam mu theta c s) := by
  suffices h : (∫ s in (0 : ℝ)..t,
        erlangADiffVarDrift q₀ lam mu theta c s (diffusionVariance q₀ v₀ lam mu theta c s)) =
      diffusionVariance q₀ v₀ lam mu theta c t - diffusionVariance q₀ v₀ lam mu theta c 0 by
    rw [h, diffusionVariance_zero hmu hθ]; ring
  rcases lt_or_ge c q₀ with hq₀ | hq₀
  · rcases le_or_gt (mu * c) lam with hlam | hlam
    · exact intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ le_rfl ht fun _ hs ↦
        hasDerivAt_diffusionVariance_of_gt_of_ge hq₀ hlam hθ hs.1
    · rcases le_or_gt t (fluidDownSwitchTime q₀ lam mu theta c) with hle | hgt
      · exact intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ le_rfl ht fun _ hs ↦
          hasDerivAt_diffusionVariance_of_lt_downSwitchTime hq₀ hlam hθ (hs.2.trans_le hle)
      · exact intervalIntegral_drift_split hmu hθ (fluidDownSwitchTime_nonneg hq₀.le hlam hθ) hgt
          (fun _ hs ↦ hasDerivAt_diffusionVariance_of_lt_downSwitchTime hq₀ hlam hθ hs.2)
          (fun _ hs ↦ hasDerivAt_diffusionVariance_of_downSwitchTime_lt hq₀ hlam hmu hs.1)
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · exact intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ le_rfl ht fun _ hs ↦
        hasDerivAt_diffusionVariance_of_le_of_underloaded hq₀ hlam hmu hs.1
    · rcases lt_or_eq_of_le hq₀ with hlt | rfl
      · exact intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ le_rfl ht fun s _ ↦
          hasDerivAt_diffusionVariance_of_lt_of_crit hlt hlam hmu s
      · exact intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ le_rfl ht fun s _ ↦
          hasDerivAt_diffusionVariance_of_eq_of_crit rfl hlam hmu hθ s
    · rcases le_or_gt t (fluidUpSwitchTime q₀ lam mu c) with hle | hgt
      · exact intervalIntegral_drift_eq_sub_of_hasDerivAt_Ioo hmu hθ le_rfl ht fun _ hs ↦
          hasDerivAt_diffusionVariance_of_lt_upSwitchTime hq₀ hlam hmu (hs.2.trans_le hle)
      · exact intervalIntegral_drift_split hmu hθ (fluidUpSwitchTime_nonneg hq₀ hlam hmu) hgt
          (fun _ hs ↦ hasDerivAt_diffusionVariance_of_lt_upSwitchTime hq₀ hlam hmu hs.2)
          (fun _ hs ↦ hasDerivAt_diffusionVariance_of_upSwitchTime_lt hq₀ hlam hθ hs.1)
/-- Agreement on `[0, T]` between `diffusionVariance` and `IsCaratheodoryLipschitzOn.forwardSol`. -/
theorem diffusionVariance_eqOn_forwardSol {q₀ v₀ lam mu theta c T : ℝ}
    (hT : 0 ≤ T) (hmu : 0 < mu) (hθ : 0 < theta) :
    EqOn (diffusionVariance q₀ v₀ lam mu theta c)
      ((isCaratheodoryLipschitzOn_erlangADiffVarDrift
        (q₀ := q₀) (lam := lam) (c := c) hT hmu hθ).forwardSol v₀) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_erlangADiffVarDrift
    (q₀ := q₀) (lam := lam) (c := c) hT hmu hθ).eqOn_forwardSol_of_eq_add_intervalIntegral
    (continuous_diffusionVariance hθ).continuousOn
    fun _ ht ↦ diffusionVariance_eq_add_intervalIntegral hmu hθ ht.1
/-- Global Carathéodory uniqueness on `[0, T]`: any continuous solution of the Erlang-A diffusion
variance integral ODE equals `diffusionVariance` on `[0, T]`. -/
theorem eq_diffusionVariance_of_eq_add_intervalIntegral {v : ℝ → ℝ} {q₀ v₀ lam mu theta c T : ℝ}
    (hT : 0 ≤ T) (hmu : 0 < mu) (hθ : 0 < theta) (hv : ContinuousOn v (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t,
      erlangADiffVarDrift q₀ lam mu theta c s (v s)) :
    EqOn v (diffusionVariance q₀ v₀ lam mu theta c) (Icc 0 T) :=
  ((isCaratheodoryLipschitzOn_erlangADiffVarDrift (q₀ := q₀) (lam := lam) (c := c) hT
    hmu hθ).eqOn_forwardSol_of_eq_add_intervalIntegral hv hsol).trans
    (diffusionVariance_eqOn_forwardSol hT hmu hθ).symm
/-- Global Carathéodory uniqueness on `[0, ∞)`: any continuous solution of the Erlang-A diffusion
variance integral ODE on `[0, ∞)` equals `diffusionVariance` for all `t ≥ 0`. -/
theorem eq_diffusionVariance_of_eq_add_intervalIntegral_Ici {v : ℝ → ℝ}
    {q₀ v₀ lam mu theta c t : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) (hv : ContinuousOn v (Ici 0))
    (hsol : ∀ u ∈ Ici (0 : ℝ), v u = v₀ + ∫ s in (0 : ℝ)..u,
      erlangADiffVarDrift q₀ lam mu theta c s (v s)) (ht : 0 ≤ t) :
    v t = diffusionVariance q₀ v₀ lam mu theta c t :=
  eq_diffusionVariance_of_eq_add_intervalIntegral ht hmu hθ (hv.mono Icc_subset_Ici_self)
    (fun u hu ↦ hsol u hu.1) ⟨ht, le_rfl⟩
/-- `diffusionVariance` is absolutely continuous on every compact interval `[0, T]` (`0 ≤ T`). -/
theorem absolutelyContinuousOnInterval_diffusionVariance {q₀ v₀ lam mu theta c T : ℝ}
    (hT : 0 ≤ T) (hmu : 0 < mu) (hθ : 0 < theta) :
    AbsolutelyContinuousOnInterval (diffusionVariance q₀ v₀ lam mu theta c) 0 T := by
  have hf := isCaratheodoryLipschitzOn_erlangADiffVarDrift (q₀ := q₀) (lam := lam) (c := c)
    hT hmu hθ
  have hc : Continuous (diffusionVariance q₀ v₀ lam mu theta c) := continuous_diffusionVariance hθ
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (hf.integrableOn_comp hc.continuousOn)).mpr fun t ht ↦ by
      rw [diffusionVariance_zero hmu hθ]
      exact diffusionVariance_eq_add_intervalIntegral hmu hθ ht.1).1
/-- `diffusionVariance` satisfies `HasDerivAt` for the Erlang-A diffusion variance ODE a.e. on
`[0, T]`. -/
theorem ae_hasDerivAt_diffusionVariance {q₀ v₀ lam mu theta c T : ℝ}
    (hT : 0 ≤ T) (hmu : 0 < mu) (hθ : 0 < theta) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (diffusionVariance q₀ v₀ lam mu theta c)
      (erlangADiffVarDrift q₀ lam mu theta c t (diffusionVariance q₀ v₀ lam mu theta c t)) t := by
  have hf := isCaratheodoryLipschitzOn_erlangADiffVarDrift (q₀ := q₀) (lam := lam) (c := c)
    hT hmu hθ
  have hc : Continuous (diffusionVariance q₀ v₀ lam mu theta c) := continuous_diffusionVariance hθ
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (hf.integrableOn_comp hc.continuousOn)).mpr fun t ht ↦ by
      rw [diffusionVariance_zero hmu hθ]
      exact diffusionVariance_eq_add_intervalIntegral hmu hθ ht.1).2
private lemma nonneg_of_hasDerivAt_linear_nonneg {f g : ℝ → ℝ} {b t₀ t : ℝ}
    (ht : t₀ ≤ t) (hf0 : 0 ≤ f t₀) (hd : ∀ s ∈ Icc t₀ t, HasDerivAt f (g s - b * f s) s)
    (hg : ∀ s ∈ Icc t₀ t, 0 ≤ g s) : 0 ≤ f t := by
  let F (s : ℝ) := f s * Real.exp (b * (s - t₀))
  have hF (s : ℝ) (hs : s ∈ Icc t₀ t) : HasDerivAt F (g s * Real.exp (b * (s - t₀))) s := by
    convert (hd s hs).mul (hasDerivAt_exp_mul_sub b t₀ s) using 1; ring
  have hmono : MonotoneOn F (Icc t₀ t) := monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
    (fun s hs ↦ (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hF s (interior_subset hs)).deriv]
      exact mul_nonneg (hg s (interior_subset hs)) (Real.exp_nonneg _)
  have hle : F t₀ ≤ F t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [F, sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  exact nonneg_of_mul_nonneg_left (hf0.trans hle) (Real.exp_pos _)
private lemma diffVarOverFrom_nonneg_of_c_le_affine (qInit vInit lam mu theta c t₀ t : ℝ)
    (ht : t₀ ≤ t) (hv : 0 ≤ vInit) (hlam : 0 ≤ lam) (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c)
    (hq : ∀ s ∈ Icc t₀ t, c ≤ affineRelaxationFrom qInit (lam - mu * c + theta * c) theta t₀ s) :
    0 ≤ diffVarOverFrom qInit vInit lam mu theta c t₀ t :=
  nonneg_of_hasDerivAt_linear_nonneg (b := 2 * theta)
    (g := fun s ↦ lam + mu * c +
      theta * (affineRelaxationFrom qInit (lam - mu * c + theta * c) theta t₀ s - c))
    ht (by rw [diffVarOverFrom_self]; exact hv)
    (fun s _ ↦ hasDerivAt_diffVarOverFrom hθ.ne' qInit vInit lam mu c t₀ s)
    fun s hs ↦ by have := sub_nonneg.2 (hq s hs); nlinarith
private lemma diffVarUnderFrom_nonneg_of_affine_nonneg (qInit vInit lam mu t₀ t : ℝ)
    (ht : t₀ ≤ t) (hv : 0 ≤ vInit) (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hq : ∀ s ∈ Icc t₀ t, 0 ≤ affineRelaxationFrom qInit lam mu t₀ s) :
    0 ≤ diffVarUnderFrom qInit vInit lam mu t₀ t :=
  nonneg_of_hasDerivAt_linear_nonneg
    (g := fun s ↦ lam + mu * affineRelaxationFrom qInit lam mu t₀ s)
    (b := 2 * mu) ht (by rw [diffVarUnderFrom_self]; exact hv)
    (fun s _ ↦ hasDerivAt_diffVarUnderFrom hmu.ne' qInit vInit lam t₀ s)
    fun s hs ↦ by have := hq s hs; nlinarith
/-- Nonnegativity of `diffusionVariance` on `[0, ∞)` under nonnegative initial conditions and
standard positive Erlang-A parameters (`0 ≤ q₀`, `0 ≤ v₀`, `0 ≤ lam`, `0 < mu`, `0 < theta`,
`0 < c`, `0 ≤ t`). -/
theorem diffusionVariance_nonneg {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : 0 ≤ q₀) (hv₀ : 0 ≤ v₀)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ diffusionVariance q₀ v₀ lam mu theta c t := by
  have hq_nn (s : ℝ) (hs : 0 ≤ s) := fluidQueueLength_nonneg hq₀ hlam hmu hθ hc hs
  rcases lt_or_ge c q₀ with hgt | hle
  · rcases le_or_gt (mu * c) lam with hover | hunder
    · simp only [diffusionVariance_apply, hgt, hover, ↓reduceIte]
      exact diffVarOverFrom_nonneg_of_c_le_affine q₀ v₀ lam mu theta c 0 t ht hv₀ hlam hmu hθ hc
        fun s hs ↦ by
          rw [← fluidQueueLength_eq_affine_of_gt_of_ge hgt hover hθ.ne' s]
          exact (c_lt_fluidQueueLength_of_gt_of_ge hgt hover hθ hs.1).le
    · set t₁ := fluidDownSwitchTime q₀ lam mu theta c
      have ht₁ : 0 ≤ t₁ := fluidDownSwitchTime_nonneg hgt.le hunder hθ
      have hv₁_over (u : ℝ) (hu0 : 0 ≤ u) (hu₁ : u ≤ t₁) :=
        diffVarOverFrom_nonneg_of_c_le_affine q₀ v₀ lam mu theta c 0 u hu0 hv₀ hlam hmu hθ hc
          fun s hs ↦ by
            rw [← fluidQueueLength_of_gt_of_underloaded_le hgt hunder (hs.2.trans hu₁)]
            exact (eq_or_lt_of_le (hs.2.trans hu₁)).elim
              (fun h ↦ h ▸ (fluidQueueLength_at_downSwitchTime hgt hunder hθ).symm.le)
              fun h ↦ (c_lt_fluidQueueLength_of_lt_downSwitchTime hgt hunder hθ h).le
      rcases le_or_gt t t₁ with hpre | hpost
      · simp only [diffusionVariance_apply, hgt, not_le.2 hunder, hpre, ↓reduceIte, t₁]
        exact hv₁_over t ht hpre
      · simp only [diffusionVariance_apply, hgt, not_le.2 hunder, not_le.2 hpost, ↓reduceIte, t₁]
        exact diffVarUnderFrom_nonneg_of_affine_nonneg c
          (diffVarOverFrom q₀ v₀ lam mu theta c 0 t₁) lam mu t₁ t hpost.le
          (hv₁_over t₁ ht₁ le_rfl) hlam hmu fun s hs ↦ (eq_or_lt_of_le hs.1).elim
            (fun h ↦ by rw [← h, affineRelaxationFrom_self]; exact hc.le) fun hslt ↦ by
              rw [← fluidQueueLength_of_gt_of_underloaded_gt hgt hunder hslt]
              exact hq_nn s (ht₁.trans hs.1)
  · rcases lt_trichotomy lam (mu * c) with hunder | hcrit | hover
    · simp only [diffusionVariance_apply, not_lt.2 hle, hunder, ↓reduceIte]
      exact diffVarUnderFrom_nonneg_of_affine_nonneg q₀ v₀ lam mu 0 t ht hv₀ hlam hmu fun s hs ↦ by
        rw [← fluidQueueLength_of_le_of_not_overloaded (theta := theta) hle hunder.le s]
        exact hq_nn s hs.1
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hval : diffusionVariance q₀ v₀ lam mu theta c t = diffVarUnderFrom q₀ v₀ lam mu 0 t :=
          by simp only [diffusionVariance_apply, not_lt.2 hlt.le, hcrit, lt_self_iff_false, hlt,
            ↓reduceIte]
        rw [hval]
        exact diffVarUnderFrom_nonneg_of_affine_nonneg q₀ v₀ lam mu 0 t ht hv₀ hlam hmu
          fun s hs ↦ by
            rw [← fluidQueueLength_of_le_of_not_overloaded (theta := theta) hlt.le hcrit.le s]
            exact hq_nn s hs.1
      · rw [diffusionVariance_of_eq_of_crit heq hcrit,
          crit_saturated_eq_diffVarOverFrom hcrit hθ.ne']
        exact diffVarOverFrom_nonneg_of_c_le_affine c v₀ lam mu theta c 0 t ht hv₀ hlam hmu hθ hc
          fun s _ ↦ by rw [affineRelaxationFrom_apply, sub_zero, hcrit, sub_self, zero_add,
            mul_div_cancel_left₀ _ hθ.ne', sub_self, zero_mul, add_zero]
    · set t₂ := fluidUpSwitchTime q₀ lam mu c
      have ht₂ : 0 ≤ t₂ := fluidUpSwitchTime_nonneg hle hover hmu
      have hv₂_under (u : ℝ) (hu0 : 0 ≤ u) (hu₂ : u ≤ t₂) :=
        diffVarUnderFrom_nonneg_of_affine_nonneg q₀ v₀ lam mu 0 u hu0 hv₀ hlam hmu fun s hs ↦ by
          rw [← fluidQueueLength_of_le_of_overloaded_le (theta := theta) hle hover (hs.2.trans hu₂)]
          exact hq_nn s hs.1
      rcases le_or_gt t t₂ with hpre | hpost
      · simp only [diffusionVariance_apply, not_lt.2 hle, not_lt.2 hover.le, hover.ne', hpre,
          ↓reduceIte, t₂]; exact hv₂_under t ht hpre
      · simp only [diffusionVariance_apply, not_lt.2 hle, not_lt.2 hover.le, hover.ne',
          not_le.2 hpost, ↓reduceIte, t₂]; rw [upSwitch_post_eq_diffVarOverFrom hθ.ne']
        exact diffVarOverFrom_nonneg_of_c_le_affine c (diffVarUnderFrom q₀ v₀ lam mu 0 t₂) lam mu
          theta c t₂ t hpost.le (hv₂_under t₂ ht₂ le_rfl) hlam hmu hθ hc fun s hs ↦
            (eq_or_lt_of_le hs.1).elim (fun h ↦ by rw [← h, affineRelaxationFrom_self]) fun hslt ↦
              by rw [← fluidQueueLength_of_le_of_overloaded_gt hle hover hθ.ne' hslt]
                 exact (c_lt_fluidQueueLength_of_upSwitchTime_lt hle hover hθ hslt).le
end ODEAndUniqueness

/-! ### 4. Compiled-source discrepancy counterexamples (genuine carriers) -/

section Errata
/-- Literal upward-switching formula (`q₀ ≤ c`, `mu * c < lam`) using `(v(t₂*) - c)` in place
of `(v(t₂*) - mu * c / theta)` on `t > t₂*`. -/
noncomputable def diffusionVarianceLiteralBranch6 (q₀ v₀ lam mu theta c t : ℝ) : ℝ :=
  let t₂ := fluidUpSwitchTime q₀ lam mu c
  if t ≤ t₂ then diffVarUnderFrom q₀ v₀ lam mu 0 t
  else (diffVarUnderFrom q₀ v₀ lam mu 0 t₂ - c) * Real.exp (-2 * theta * (t - t₂)) +
    lam / theta + ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂))
/-- Unapplied definitional equality for `diffusionVarianceLiteralBranch6`. -/
theorem diffusionVarianceLiteralBranch6_def (q₀ v₀ lam mu theta c : ℝ) :
    diffusionVarianceLiteralBranch6 q₀ v₀ lam mu theta c = fun t ↦
      let t₂ := fluidUpSwitchTime q₀ lam mu c
      if t ≤ t₂ then diffVarUnderFrom q₀ v₀ lam mu 0 t
      else (diffVarUnderFrom q₀ v₀ lam mu 0 t₂ - c) * Real.exp (-2 * theta * (t - t₂)) +
        lam / theta + ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂)) := by rfl
@[simp] theorem diffusionVarianceLiteralBranch6_apply (q₀ v₀ lam mu theta c t : ℝ) :
    diffusionVarianceLiteralBranch6 q₀ v₀ lam mu theta c t =
      let t₂ := fluidUpSwitchTime q₀ lam mu c
      if t ≤ t₂ then diffVarUnderFrom q₀ v₀ lam mu 0 t
      else (diffVarUnderFrom q₀ v₀ lam mu 0 t₂ - c) * Real.exp (-2 * theta * (t - t₂)) +
        lam / theta + ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂)) := by rfl
/-- General upward-switch jump discrepancy theorem: for any `q₀ < c`, `mu * c < lam`, `0 < mu`,
`0 < theta`, `0 < c`, and `mu ≠ theta`, `diffusionVarianceLiteralBranch6` has a nonzero jump
`(mu - theta) * c / theta` at `t₂* > 0`, so it is discontinuous at `t₂*` and fails the Erlang-A
diffusion variance integral equation on `[0, t₂* + 1]`. -/
theorem diffusionVarianceLiteral_branch6_not_continuous_and_not_sol
    {q₀ v₀ lam mu theta c : ℝ} (hq₀ : q₀ < c) (hlam : mu * c < lam) (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) (hne : mu ≠ theta) :
    let t₂ := fluidUpSwitchTime q₀ lam mu c
    let vLit := diffusionVarianceLiteralBranch6 q₀ v₀ lam mu theta c
    0 < t₂ ∧ vLit t₂ = diffusionVariance q₀ v₀ lam mu theta c t₂ ∧
      Tendsto vLit (𝓝[>] t₂)
        (𝓝 (diffusionVariance q₀ v₀ lam mu theta c t₂ + (mu - theta) * c / theta)) ∧
      diffusionVariance q₀ v₀ lam mu theta c t₂ + (mu - theta) * c / theta ≠ vLit t₂ ∧
      ¬ ContinuousAt vLit t₂ ∧ ¬ (∀ t ∈ Icc 0 (t₂ + 1),
        vLit t = v₀ + ∫ s in (0 : ℝ)..t, erlangADiffVarDrift q₀ lam mu theta c s (vLit s)) := by
  dsimp only
  set t₂ := fluidUpSwitchTime q₀ lam mu c
  set vLit := diffusionVarianceLiteralBranch6 q₀ v₀ lam mu theta c
  have ht₂_pos : 0 < t₂ := fluidUpSwitchTime_pos hq₀ hlam hmu
  have hval : vLit t₂ = diffusionVariance q₀ v₀ lam mu theta c t₂ := by
    simp only [vLit, diffusionVarianceLiteralBranch6_apply, diffusionVariance_apply,
      not_lt.2 hq₀.le, not_lt.2 hlam.le, hlam.ne', le_rfl, ↓reduceIte, t₂]
  set v₂ := diffVarUnderFrom q₀ v₀ lam mu 0 t₂
  have hv₂_eq : diffusionVariance q₀ v₀ lam mu theta c t₂ = v₂ := by
    simp only [diffusionVariance_apply, not_lt.2 hq₀.le, not_lt.2 hlam.le, hlam.ne', le_rfl,
      ↓reduceIte, t₂, v₂]
  let post (t : ℝ) := (v₂ - c) * Real.exp (-2 * theta * (t - t₂)) + lam / theta +
    ((-lam + mu * c) / theta) * Real.exp (-theta * (t - t₂))
  have hpost_cont : Continuous post := by dsimp only [post]; fun_prop
  have hpost_val : post t₂ = v₂ + (mu - theta) * c / theta := by
    simp only [post, sub_self, mul_zero, Real.exp_zero, mul_one]; field_simp [hθ.ne']; ring
  have hrlim : Tendsto vLit (𝓝[>] t₂)
      (𝓝 (diffusionVariance q₀ v₀ lam mu theta c t₂ + (mu - theta) * c / theta)) := by
    rw [hv₂_eq, ← hpost_val]
    refine (hpost_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t₂ < t)
    simp only [vLit, diffusionVarianceLiteralBranch6_apply, not_le.2 ht, ↓reduceIte, t₂, v₂, post]
  have hjump_ne :
      diffusionVariance q₀ v₀ lam mu theta c t₂ + (mu - theta) * c / theta ≠ vLit t₂ := by
    rw [hval]; intro heq
    exact mul_ne_zero (sub_ne_zero.2 hne) hc.ne'
      ((div_eq_zero_iff.1 (by linarith : (mu - theta) * c / theta = 0)).resolve_right hθ.ne')
  have hnot_cont : ¬ ContinuousAt vLit t₂ := fun hcont ↦
    hjump_ne (tendsto_nhds_unique hrlim (hcont.tendsto.mono_left nhdsWithin_le_nhds))
  refine ⟨ht₂_pos, hval, hrlim, hjump_ne, hnot_cont, fun hsol ↦ hnot_cont ?_⟩
  have hT : 0 ≤ t₂ + 1 := by linarith
  have hf := isCaratheodoryLipschitzOn_erlangADiffVarDrift (q₀ := q₀) (lam := lam) (c := c)
    hT hmu hθ
  have hg₁ := hf.integrableOn_comp (continuous_diffVarUnderFrom q₀ v₀ lam mu 0).continuousOn
  have hg₂ := hf.integrableOn_comp hpost_cont.continuousOn
  have hm : MeasurableSet (Iic t₂) := measurableSet_Iic
  have hg_int : IntegrableOn (fun s ↦ erlangADiffVarDrift q₀ lam mu theta c s (vLit s))
      (Icc 0 (t₂ + 1)) := by
    refine ((hg₁.indicator hm).add (hg₂.indicator hm.compl)).congr_fun (fun s _ ↦ ?_)
      measurableSet_Icc
    by_cases hs : s ≤ t₂
    · have hmem : s ∈ Iic t₂ := hs; have hnmem : s ∉ (Iic t₂)ᶜ := fun hc ↦ hc hmem
      rw [Pi.add_apply, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem, add_zero]
      simp only [vLit, diffusionVarianceLiteralBranch6_apply, hs, ↓reduceIte, t₂]
    · have hnmem : s ∉ Iic t₂ := hs; have hmem : s ∈ (Iic t₂)ᶜ := hnmem
      rw [Pi.add_apply, Set.indicator_of_notMem hnmem, Set.indicator_of_mem hmem, zero_add]
      simp only [vLit, diffusionVarianceLiteralBranch6_apply, hs, ↓reduceIte, t₂, v₂, post]
  have hprim : ContinuousOn
      (fun t ↦ v₀ + ∫ s in (0 : ℝ)..t, erlangADiffVarDrift q₀ lam mu theta c s (vLit s))
      (Icc 0 (t₂ + 1)) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hg_int)
    rw [uIcc_of_le hT] at h; exact continuousOn_const.add h
  exact (hprim.congr fun t ht ↦ hsol t ht).continuousAt (Icc_mem_nhds ht₂_pos (lt_add_one t₂))
/-- Concrete witness for the upward-switching jump discontinuity under standing Erlang-A
assumptions (`c = 1`, `mu = 2`, `theta = 1`, `lam = 3`, `q₀ = 0`, `v₀ = 0`). -/
theorem diffusionVarianceLiteral_branch6_counterexample :
    let t₂ := fluidUpSwitchTime 0 3 2 1
    let vLit := diffusionVarianceLiteralBranch6 0 0 3 2 1 1
    0 < t₂ ∧ ¬ ContinuousAt vLit t₂ ∧ ¬ (∀ t ∈ Icc 0 (t₂ + 1),
      vLit t = 0 + ∫ s in (0 : ℝ)..t, erlangADiffVarDrift 0 3 2 1 1 s (vLit s)) := by
  have h := diffusionVarianceLiteral_branch6_not_continuous_and_not_sol (q₀ := 0) (v₀ := 0)
    (lam := 3) (mu := 2) (theta := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
end Errata

/-! ### 5. Steady-state diffusion variance and dispersion comparisons -/

section SteadyState
/-- Steady-state limit `v(∞) = lim_{t → ∞} v(t)` of the Erlang-A diffusion variance, equal to
`lam / theta` when `mu * c < lam` or `(lam = mu * c ∧ c ≤ q₀)`, and `lam / mu` otherwise. -/
noncomputable def diffusionVarianceSteadyState (q₀ lam mu theta c : ℝ) : ℝ :=
  if mu * c < lam ∨ (lam = mu * c ∧ c ≤ q₀) then lam / theta else lam / mu
/-- Unapplied definitional equality for `diffusionVarianceSteadyState`. -/
theorem diffusionVarianceSteadyState_def (q₀ lam mu theta c : ℝ) :
    diffusionVarianceSteadyState q₀ lam mu theta c =
      if mu * c < lam ∨ (lam = mu * c ∧ c ≤ q₀) then lam / theta else lam / mu := by rfl
@[simp] theorem diffusionVarianceSteadyState_apply (q₀ lam mu theta c : ℝ) :
    diffusionVarianceSteadyState q₀ lam mu theta c =
      if mu * c < lam ∨ (lam = mu * c ∧ c ≤ q₀) then lam / theta else lam / mu := by rfl
/-- Agreement between `diffusionVarianceSteadyState` and the literal two-branch formula
`if mu * c < lam then lam / theta else lam / mu` away from `(lam = mu * c ∧ c ≤ q₀)`. -/
theorem diffusionVarianceSteadyState_eq_ite_of_ne {q₀ lam mu theta c : ℝ}
    (h : lam ≠ mu * c ∨ q₀ < c) : diffusionVarianceSteadyState q₀ lam mu theta c =
      if mu * c < lam then lam / theta else lam / mu := by
  rw [diffusionVarianceSteadyState_apply]
  rcases h with hne | hlt <;> [simp only [hne, false_and, or_false];
    simp only [not_le.2 hlt, and_false, or_false]]
/-- Nonnegativity of `diffusionVarianceSteadyState` when `0 ≤ lam`, `0 < mu`, and `0 < theta`. -/
theorem diffusionVarianceSteadyState_nonneg {q₀ lam mu theta c : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (hθ : 0 < theta) : 0 ≤ diffusionVarianceSteadyState q₀ lam mu theta c := by
  rw [diffusionVarianceSteadyState_apply]
  split_ifs <;> [exact div_nonneg hlam hθ.le; exact div_nonneg hlam hmu.le]
private lemma tendsto_diffVarOverFrom_atTop {theta : ℝ} (hθ : 0 < theta)
    (qInit vInit lam mu c t₀ : ℝ) :
    Tendsto (diffVarOverFrom qInit vInit lam mu theta c t₀) atTop (𝓝 (lam / theta)) := by
  have hsum := ((tendsto_expDecayFrom_atTop (x₀ := vInit - qInit - (mu * c - theta * c) / theta)
    (by positivity : 0 < 2 * theta) t₀).add_const (lam / theta)).add
    (tendsto_expDecayFrom_atTop (x₀ := qInit - (lam - mu * c + theta * c) / theta) hθ t₀)
  rw [zero_add, add_zero] at hsum
  exact hsum.congr fun _ ↦ by simp only [diffVarOverFrom_apply, expDecayFrom_apply, neg_mul]
private lemma tendsto_diffVarUnderFrom_atTop {mu : ℝ} (hmu : 0 < mu) (qInit vInit lam t₀ : ℝ) :
    Tendsto (diffVarUnderFrom qInit vInit lam mu t₀) atTop (𝓝 (lam / mu)) := by
  have hsum := ((tendsto_expDecayFrom_atTop (x₀ := vInit - qInit) (by positivity : 0 < 2 * mu)
    t₀).add_const (lam / mu)).add (tendsto_expDecayFrom_atTop (x₀ := qInit - lam / mu) hmu t₀)
  rw [zero_add, add_zero] at hsum
  exact hsum.congr fun _ ↦ by simp only [diffVarUnderFrom_apply, expDecayFrom_apply, neg_mul]; ring
/-- Steady-state convergence of `diffusionVariance` to `diffusionVarianceSteadyState` as `t → ∞`
for `0 < mu` and `0 < theta`. -/
theorem tendsto_diffusionVariance_atTop {q₀ v₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) :
    Tendsto (diffusionVariance q₀ v₀ lam mu theta c) atTop
      (𝓝 (diffusionVarianceSteadyState q₀ lam mu theta c)) := by
  rw [diffusionVarianceSteadyState_apply]
  rcases lt_or_ge c q₀ with hq₀ | hq₀
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · simp only [not_lt.2 hlam.le, hlam.ne, false_and, or_false, ↓reduceIte]
      set t₁ := fluidDownSwitchTime q₀ lam mu theta c
      refine (tendsto_diffVarUnderFrom_atTop hmu c (diffVarOverFrom q₀ v₀ lam mu theta c 0 t₁)
        lam t₁).congr' ?_
      filter_upwards [eventually_gt_atTop t₁] with t ht
      simp only [diffusionVariance_apply, hq₀, not_le.2 hlam, not_le.2 ht, ↓reduceIte, t₁]
    · simp only [show mu * c < lam ∨ lam = mu * c ∧ c ≤ q₀ from Or.inr ⟨hlam, hq₀.le⟩, ↓reduceIte]
      exact (tendsto_diffVarOverFrom_atTop hθ q₀ v₀ lam mu c 0).congr fun _ ↦ by
        simp only [diffusionVariance_apply, hq₀, hlam.symm.le, ↓reduceIte]
    · simp only [show mu * c < lam ∨ lam = mu * c ∧ c ≤ q₀ from Or.inl hlam, ↓reduceIte]
      exact (tendsto_diffVarOverFrom_atTop hθ q₀ v₀ lam mu c 0).congr fun _ ↦ by
        simp only [diffusionVariance_apply, hq₀, hlam.le, ↓reduceIte]
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · simp only [not_lt.2 hlam.le, hlam.ne, false_and, or_false, ↓reduceIte]
      exact (tendsto_diffVarUnderFrom_atTop hmu q₀ v₀ lam 0).congr fun _ ↦ by
        simp only [diffusionVariance_apply, not_lt.2 hq₀, hlam, ↓reduceIte]
    · rcases lt_or_eq_of_le hq₀ with hlt | heq
      · simp only [not_lt.2 hlam.le, not_le.2 hlt, and_false, or_false, ↓reduceIte]
        exact (tendsto_diffVarUnderFrom_atTop hmu q₀ v₀ lam 0).congr fun _ ↦ by
          simp only [diffusionVariance_apply, not_lt.2 hlt.le, hlam, lt_self_iff_false, hlt,
            ↓reduceIte]
      · simp only [show mu * c < lam ∨ lam = mu * c ∧ c ≤ q₀ from Or.inr ⟨hlam, heq.symm.le⟩,
          ↓reduceIte]
        exact (tendsto_diffVarOverFrom_atTop hθ c v₀ lam mu c 0).congr fun t ↦ by
          rw [diffusionVariance_of_eq_of_crit heq hlam,
            crit_saturated_eq_diffVarOverFrom hlam hθ.ne']
    · simp only [show mu * c < lam ∨ lam = mu * c ∧ c ≤ q₀ from Or.inl hlam, ↓reduceIte]
      set t₂ := fluidUpSwitchTime q₀ lam mu c; set v₂ := diffVarUnderFrom q₀ v₀ lam mu 0 t₂
      refine (tendsto_diffVarOverFrom_atTop hθ c v₂ lam mu c t₂).congr' ?_
      filter_upwards [eventually_gt_atTop t₂] with t ht
      simp only [diffusionVariance_apply, not_lt.2 hq₀, not_lt.2 hlam.le, hlam.ne', not_le.2 ht,
        ↓reduceIte, t₂, v₂]
      exact (upSwitch_post_eq_diffVarOverFrom hθ.ne' v₂ lam mu c t₂ t).symm
/-- Critical-boundary statement-discrepancy theorem: when `lam = mu * c` and `c ≤ q₀`
(`0 < c`, `0 < mu`, `0 < theta`, `mu ≠ theta`), every continuous integral solution `v` of the
Erlang-A diffusion variance ODE on `[0, ∞)` converges as `t → ∞` to `lam / theta` (`≠ lam / mu`). -/
theorem diffusionVariance_critical_ge_ne_lam_div_mu {q₀ v₀ lam mu theta c : ℝ}
    (hlam : lam = mu * c) (hq₀ : c ≤ q₀) (hc : 0 < c) (hmu : 0 < mu) (hθ : 0 < theta)
    (hne : mu ≠ theta) :
    lam / theta ≠ lam / mu ∧
      Tendsto (diffusionVariance q₀ v₀ lam mu theta c) atTop (𝓝 (lam / theta)) ∧
      ¬ Tendsto (diffusionVariance q₀ v₀ lam mu theta c) atTop (𝓝 (lam / mu)) ∧
      ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          v t = v₀ + ∫ s in (0 : ℝ)..t, erlangADiffVarDrift q₀ lam mu theta c s (v s)) →
        Tendsto v atTop (𝓝 (lam / theta)) ∧ ¬ Tendsto v atTop (𝓝 (lam / mu)) := by
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hlim_ne : lam / theta ≠ lam / mu := fun heq ↦
    hne (mul_left_cancel₀ hlam_pos.ne' ((div_eq_div_iff hθ.ne' hmu.ne').1 heq))
  have htend : Tendsto (diffusionVariance q₀ v₀ lam mu theta c) atTop (𝓝 (lam / theta)) := by
    have h := tendsto_diffusionVariance_atTop (q₀ := q₀) (v₀ := v₀) (lam := lam) (c := c) hmu hθ
    have hcond : mu * c < lam ∨ lam = mu * c ∧ c ≤ q₀ := Or.inr ⟨hlam, hq₀⟩
    simpa only [diffusionVarianceSteadyState_apply, hcond, ↓reduceIte] using h
  have hnot : ¬ Tendsto (diffusionVariance q₀ v₀ lam mu theta c) atTop (𝓝 (lam / mu)) :=
    fun hbad ↦ hlim_ne (tendsto_nhds_unique htend hbad)
  refine ⟨hlim_ne, htend, hnot, fun v hv hsol ↦ ?_⟩
  have hv_tend : Tendsto v atTop (𝓝 (lam / theta)) := htend.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eq_diffusionVariance_of_eq_add_intervalIntegral_Ici hmu hθ hv hsol ht).symm
  exact ⟨hv_tend, fun hbad ↦ hlim_ne (tendsto_nhds_unique hv_tend hbad)⟩
/-- Concrete critical-boundary witnesses under standing Erlang-A assumptions
(`c = 1`, `mu = 2`, `theta = 1`, `lam = 2`, `v₀ = 0`, at both `q₀ = 1` and `q₀ = 2`):
`diffusionVariance` converges to `lam / theta = 2` rather than `lam / mu = 1`. -/
theorem diffusionVariance_critical_counterexample :
    Tendsto (diffusionVariance 1 0 2 2 1 1) atTop (𝓝 2) ∧
      ¬ Tendsto (diffusionVariance 1 0 2 2 1 1) atTop (𝓝 1) ∧
      Tendsto (diffusionVariance 2 0 2 2 1 1) atTop (𝓝 2) ∧
      ¬ Tendsto (diffusionVariance 2 0 2 2 1 1) atTop (𝓝 1) := by
  obtain ⟨_, ht1, hn1, _⟩ := diffusionVariance_critical_ge_ne_lam_div_mu (q₀ := 1) (v₀ := 0)
    (lam := 2) (mu := 2) (theta := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, ht2, hn2, _⟩ := diffusionVariance_critical_ge_ne_lam_div_mu (q₀ := 2) (v₀ := 0)
    (lam := 2) (mu := 2) (theta := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at ht1 hn1 ht2 hn2; exact ⟨ht1, hn1, ht2, hn2⟩
/-- In the underloaded regime (`lam < mu * c`, or `lam = mu * c` with `q₀ < c`), the steady-state
diffusion variance equals the steady-state fluid mean `lam / mu` (Poisson dispersion). -/
theorem diffusionVarianceSteadyState_eq_fluidQueueSteadyState_of_underloaded
    {q₀ lam mu theta c : ℝ} (h : lam < mu * c ∨ (lam = mu * c ∧ q₀ < c)) :
    diffusionVarianceSteadyState q₀ lam mu theta c = fluidQueueSteadyState lam mu theta c := by
  rw [diffusionVarianceSteadyState_apply, fluidQueueSteadyState_apply]
  rcases h with hlt | ⟨heq, hq⟩
  · simp only [not_lt.2 hlt.le, hlt.ne, false_and, or_false, ↓reduceIte]
  · simp only [not_lt.2 heq.le, not_le.2 hq, and_false, or_false, ↓reduceIte]
/-- When `theta = mu > 0` (the infinite-server special case), the steady-state diffusion variance
equals the steady-state fluid mean `lam / mu` across all arrival and initial regimes. -/
theorem diffusionVarianceSteadyState_eq_fluidQueueSteadyState_of_theta_eq_mu
    {mu : ℝ} (hmu : 0 < mu) (q₀ lam c : ℝ) :
    diffusionVarianceSteadyState q₀ lam mu mu c = fluidQueueSteadyState lam mu mu c := by
  rw [diffusionVarianceSteadyState_apply, fluidQueueSteadyState_apply]
  split_ifs with h1 h2 h2 <;> [ (field_simp [hmu.ne']; ring); rfl; exact absurd (Or.inl h2) h1; rfl]
/-- Exact steady-state variance-minus-mean gap `(mu - theta) * c / theta` in the overloaded regime
(`mu * c < lam`, `theta ≠ 0`). -/
theorem diffusionVarianceSteadyState_sub_fluidQueueSteadyState_of_overloaded
    {q₀ lam mu theta c : ℝ} (hlam : mu * c < lam) (hθ : theta ≠ 0) :
    diffusionVarianceSteadyState q₀ lam mu theta c - fluidQueueSteadyState lam mu theta c =
      (mu - theta) * c / theta := by
  simp only [diffusionVarianceSteadyState_apply, fluidQueueSteadyState_apply, hlam, true_or,
    ↓reduceIte]; field_simp [hθ]; ring
/-- Overloaded strict over-dispersion: when `mu * c < lam` and `theta < mu` (`0 < theta`,
`0 < c`), the steady-state fluid mean is strictly smaller than the steady-state diffusion variance.
-/
theorem fluidQueueSteadyState_lt_diffusionVarianceSteadyState_of_lt
    {q₀ lam mu theta c : ℝ} (hlam : mu * c < lam) (hθ : 0 < theta) (hc : 0 < c)
    (hdisp : theta < mu) :
    fluidQueueSteadyState lam mu theta c < diffusionVarianceSteadyState q₀ lam mu theta c := by
  have hdiff := diffusionVarianceSteadyState_sub_fluidQueueSteadyState_of_overloaded
    (q₀ := q₀) hlam hθ.ne'
  linarith [div_pos (mul_pos (sub_pos.2 hdisp) hc) hθ]
/-- Overloaded weak under-dispersion: when `mu * c < lam` and `mu ≤ theta` (`0 < theta`,
`0 ≤ c`), the steady-state diffusion variance is less than or equal to the steady-state fluid mean.
-/
theorem diffusionVarianceSteadyState_le_fluidQueueSteadyState_of_le
    {q₀ lam mu theta c : ℝ} (hlam : mu * c < lam) (hθ : 0 < theta) (hc : 0 ≤ c)
    (hdisp : mu ≤ theta) :
    diffusionVarianceSteadyState q₀ lam mu theta c ≤ fluidQueueSteadyState lam mu theta c := by
  have hdiff := diffusionVarianceSteadyState_sub_fluidQueueSteadyState_of_overloaded
    (q₀ := q₀) hlam hθ.ne'
  linarith [div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hdisp) hc) hθ.le]
/-- Overloaded strict under-dispersion: when `mu * c < lam` and `mu < theta` (`0 < theta`,
`0 < c`), the steady-state diffusion variance is strictly smaller than the steady-state fluid
mean. -/
theorem diffusionVarianceSteadyState_lt_fluidQueueSteadyState_of_lt
    {q₀ lam mu theta c : ℝ} (hlam : mu * c < lam) (hθ : 0 < theta) (hc : 0 < c)
    (hdisp : mu < theta) :
    diffusionVarianceSteadyState q₀ lam mu theta c < fluidQueueSteadyState lam mu theta c := by
  have hdiff := diffusionVarianceSteadyState_sub_fluidQueueSteadyState_of_overloaded
    (q₀ := q₀) hlam hθ.ne'
  linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 hdisp) hc) hθ]
end SteadyState

end Papers.arxiv_2308_04684
