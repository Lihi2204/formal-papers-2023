module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhe Zhang, Jun Zheng, Guchuan Zhu,
   "Power Tracking Control of Heterogeneous Populations of TCLs with Partially Measured States",
   arXiv:2310.07906 (v1), https://arxiv.org/abs/2310.07906v1, DOI:
   https://doi.org/10.1109/ACCESS.2024.3392511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07906.FTISS
public import Papers.arxiv_2310_07906.Model

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2310_07906.Leibniz

/-!
# Section 4.1–4.2: Control Design, Tracking Error Dynamics, and FTISS

This module formalizes Sections 4.1 and 4.2 of Zhang, Zheng, and Zhu (`arXiv:2310.07906v1`):

1. **Augmented output, tracking error, and nonlinear feedback controller** (`powerOutput`,
   `trackingError`, `auxControlPhi`, `controlLaw`, `realSign_neg`, `realSign_zero`,
   `realSign_pos`, `errorDisturbance`, `errorRHS`): exact formalization of the input-output
   linearization controller using only boundary measurements `f₁(xOver t, t)` and
   `f₀(xUnder t, t)`.
2. **Error ODE derivation** (`hasDerivAt_integral_f1_over_xH`,
   `hasDerivAt_integral_f1_under_over`, `hasDerivAt_integral_f1_under_xH`,
   `hasDerivAt_integral_f0_xL_under`, `error_ode_of_derivBCs`, `error_ode_of_fluxBCs`):
   application of the moving-interval Leibniz rule and spatial fundamental theorem of calculus
   on `(p.xL, xUnder)`, `(xUnder, xOver)`, and `(xOver, p.xH)`.
3. **Finite-time input-to-state stability of the error dynamics**
   (`errorDynamics_isFTISSLyapunov`, `errorDynamics_isFTISS`,
   `errorDynamics_isFTISS_witness`): construction of the quadratic FTISS Lyapunov function
   `V(e) = (1 / 2) * e ^ 2` with dissipation exponent `(1 + γ) / 2 ∈ (1 / 2, 1)` and class-`K`
   gain `χ(s) = ((η / (P * (k / 2))) * s) ^ (1 / γ)`, plus a concrete Table 1 witness with
   `k = 8` and `γ = 1 / 2`.

## Main declarations

- `powerOutput`, `powerOutput_def`, `trackingError`, `trackingError_def`.
- `auxControlPhi`, `auxControlPhi_def`, `controlLaw`, `controlLaw_def`,
  `realSign_neg`, `realSign_zero`, `realSign_pos`.
- `errorDisturbance`, `errorDisturbance_def`, `errorRHS`, `errorRHS_def`.
- `hasDerivAt_integral_f1_over_xH`, `hasDerivAt_integral_f1_under_over`,
  `hasDerivAt_integral_f1_under_xH`, `hasDerivAt_integral_f0_xL_under`.
- `error_ode_of_derivBCs`, `error_ode_of_fluxBCs`.
- `errorDynamics_isFTISSLyapunov`, `errorDynamics_isFTISS`, `errorDynamics_isFTISS_witness`.

## Source correspondence

- `TCL_arxiv.tex` (`arXiv:2310.07906v1`, Sections 4.1–4.2):
  - Line 383: `powerOutput`.
  - Line 394: `trackingError`.
  - Lines 399–428: `controlLaw`, `realSign_neg`, `realSign_zero`,
    `realSign_pos`, `auxControlPhi`, `errorRHS`, `errorDisturbance`, `error_ode_of_derivBCs`,
    `error_ode_of_fluxBCs`.
  - Lines 456–524:
    `hasDerivAt_integral_f1_over_xH`, `hasDerivAt_integral_f1_under_over`,
    `hasDerivAt_integral_f1_under_xH`, `hasDerivAt_integral_f0_xL_under`.
  - Lines 569–599: `errorDynamics_isFTISSLyapunov`,
    `errorDynamics_isFTISS`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_07906

/-! ## 1. Output, Tracking Error, Control Law, and Error ODE Right-Hand Side -/

section Definitions

/-- Augmented aggregate power output `y(t)` (`TCL_arxiv.tex:383`, `\eqref{eqn:output}`):
`totalPower p xUnder f₁ t + (p.P / p.η) * (∫ x in xOver t..p.xH, f₁ x t) -`
`(p.P / p.η) * ∫ x in p.xL..xUnder t, f₀ x t`. -/
noncomputable def powerOutput (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  totalPower p xUnder f₁ t + (p.P / p.η) * (∫ x in xOver t..p.xH, f₁ x t) -
    (p.P / p.η) * ∫ x in p.xL..xUnder t, f₀ x t

/-- Definitional equality for `powerOutput`. -/
theorem powerOutput_def (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    powerOutput p xUnder xOver f₀ f₁ t =
      totalPower p xUnder f₁ t + (p.P / p.η) * (∫ x in xOver t..p.xH, f₁ x t) -
        (p.P / p.η) * ∫ x in p.xL..xUnder t, f₀ x t := by
  rfl

/-- Power tracking error `e(t) = y(t) - y_d(t)` (`TCL_arxiv.tex:394`). -/
noncomputable def trackingError (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (yd : ℝ → ℝ) (t : ℝ) : ℝ :=
  powerOutput p xUnder xOver f₀ f₁ t - yd t

/-- Definitional equality for `trackingError`. -/
theorem trackingError_def (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (yd : ℝ → ℝ) (t : ℝ) :
    trackingError p xUnder xOver f₀ f₁ yd t =
      powerOutput p xUnder xOver f₀ f₁ t - yd t := by
  rfl

/-- Reference-derivative feedforward term `Φ(t) = -(η / P) * yd'(t)`
(`TCL_arxiv.tex:414`, `\eqref{PhiT}`). -/
noncomputable def auxControlPhi (p : TCLParams) (yd' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(p.η / p.P) * yd' t

/-- Definitional equality for `auxControlPhi`. -/
theorem auxControlPhi_def (p : TCLParams) (yd' : ℝ → ℝ) (t : ℝ) :
    auxControlPhi p yd' t = -(p.η / p.P) * yd' t := by
  rfl

/-- Input-output linearizing feedback control law `u(t)`
(`TCL_arxiv.tex:402`, `\eqref{ideal-controller}`). -/
noncomputable def controlLaw (p : TCLParams) (k γ : ℝ) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (e yd' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (k * |e t| ^ γ * Real.sign (e t) + auxControlPhi p yd' t) /
    (2 * (f₁ (xOver t) t + f₀ (xUnder t) t))

/-- Definitional equality for `controlLaw`. -/
theorem controlLaw_def (p : TCLParams) (k γ : ℝ) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (e yd' : ℝ → ℝ) (t : ℝ) :
    controlLaw p k γ xUnder xOver f₀ f₁ e yd' t =
      (k * |e t| ^ γ * Real.sign (e t) + auxControlPhi p yd' t) /
        (2 * (f₁ (xOver t) t + f₀ (xUnder t) t)) := by
  rfl

/-- Negative branch of `Real.sign`, matching `\mathrm{sgn}` (`TCL_arxiv.tex:405-410`). -/
theorem realSign_neg {e : ℝ} (he : e < 0) : Real.sign e = -1 :=
  Real.sign_of_neg he

/-- Zero branch of `Real.sign`, matching `\mathrm{sgn}` (`TCL_arxiv.tex:405-410`). -/
theorem realSign_zero : Real.sign (0 : ℝ) = 0 :=
  Real.sign_zero

/-- Positive branch of `Real.sign`, matching `\mathrm{sgn}` (`TCL_arxiv.tex:405-410`). -/
theorem realSign_pos {e : ℝ} (he : 0 < e) : Real.sign e = 1 :=
  Real.sign_of_pos he

/-- Disturbance term `Γ(t)` in the tracking error dynamics
(`TCL_arxiv.tex:421-426`, `\eqref{GammaT}`). -/
noncomputable def errorDisturbance (p : TCLParams) (xa xUnder xOver : ℝ → ℝ)
    (g f₀ f₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (p.P / p.η) *
      (driftAlpha1 p xa (xOver t) t * f₁ (xOver t) t +
        driftAlpha0 p xa (xUnder t) t * f₀ (xUnder t) t) -
    (p.σ ^ 2 * p.P / (2 * p.η)) *
      (spatialSlope f₁ xUnder xOver (xUnder t) t +
        spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t) -
    (p.σ ^ 2 * p.P / (2 * p.η)) *
      (spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t +
        spatialSlope f₀ xUnder xOver (xOver t) t) +
    (p.P / p.η) * ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t)

/-- Definitional equality for `errorDisturbance`. -/
theorem errorDisturbance_def (p : TCLParams) (xa xUnder xOver : ℝ → ℝ)
    (g f₀ f₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    errorDisturbance p xa xUnder xOver g f₀ f₁ t =
      (p.P / p.η) *
          (driftAlpha1 p xa (xOver t) t * f₁ (xOver t) t +
            driftAlpha0 p xa (xUnder t) t * f₀ (xUnder t) t) -
        (p.σ ^ 2 * p.P / (2 * p.η)) *
          (spatialSlope f₁ xUnder xOver (xUnder t) t +
            spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t) -
        (p.σ ^ 2 * p.P / (2 * p.η)) *
          (spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t +
            spatialSlope f₀ xUnder xOver (xOver t) t) +
        (p.P / p.η) * ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t) := by
  rfl

/-- Right-hand side `-(P / η) * k * |e| ^ γ * sgn(e) + d` of the tracking error ODE
(`TCL_arxiv.tex:418`, `\eqref{error}`). -/
noncomputable def errorRHS (p : TCLParams) (k γ : ℝ) (e d : ℝ) : ℝ :=
  -(p.P / p.η) * k * |e| ^ γ * Real.sign e + d

/-- Definitional equality for `errorRHS`. -/
theorem errorRHS_def (p : TCLParams) (k γ : ℝ) (e d : ℝ) :
    errorRHS p k γ e d = -(p.P / p.η) * k * |e| ^ γ * Real.sign e + d := by
  rfl

end Definitions

/-! ## 2. Moving-Interval Differentiation Steps and Error ODE Derivation -/

section ErrorODE

private lemma hasDerivAt_strip_integral_flux (p : TCLParams)
    {a b u : ℝ → ℝ} {α f : ℝ → ℝ → ℝ} {src : ℝ → ℝ} {t a' b' : ℝ}
    (ht : 0 < t)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hb_cont : ContinuousOn b (Set.Ici 0))
    (hab : ∀ τ ∈ Set.Ici (0 : ℝ), a τ < b τ)
    (ha_deriv : HasDerivAt a a' t) (hb_deriv : HasDerivAt b b' t)
    (hstrip : IsStripClassical a b f)
    (hα_cont : Continuous (fun y ↦ α y t))
    (hα_diff : ∀ x ∈ Set.Ioo (a t) (b t), DifferentiableAt ℝ (fun y ↦ α y t) x)
    (hsrc_int : IntervalIntegrable src MeasureTheory.volume (a t) (b t))
    (hpde : ∀ x ∈ Set.Ioo (a t) (b t),
      deriv (fun τ ↦ f x τ) t =
        deriv (fun y ↦ (p.σ ^ 2 / 2) * deriv (fun z ↦ f z t) y -
          (α y t - u t) * f y t) x + src x) :
    HasDerivAt (fun τ ↦ ∫ x in a τ..b τ, f x τ)
      (b' * f (b t) t - a' * f (a t) t +
        (probFlow p α u (f (b t) t) (spatialSlope f a b (b t) t) (b t) t -
         probFlow p α u (f (a t) t) (spatialSlope f a b (a t) t) (a t) t) +
        ∫ x in a t..b t, src x) t := by
  have hleib := hasDerivAt_moving_intervalIntegral_Ici (a := a) (b := b) (φ := f)
    (φt := fun x τ ↦ deriv (fun r ↦ f x r) τ) ht ha_cont hb_cont hab ha_deriv hb_deriv
    hstrip.continuousOn_slab (hstrip.continuousOn_deriv_t ha_cont hb_cont)
    (fun _ _ hτ hax hxb ↦ hstrip.hasDerivAt_t ha_cont hb_cont hτ hax hxb)
    (by
      obtain ⟨δ, hδ, M, _, hM⟩ := hstrip.exists_deriv_t_bound ht
      exact ⟨δ, hδ, M, fun x τ _ hax hxb hτ_Icc ↦ hM hτ_Icc hax hxb⟩)
  let F : ℝ → ℝ := fun x ↦ probFlow p α u (f x t) (spatialSlope f a b x t) x t
  let F' : ℝ → ℝ := fun x ↦ deriv (fun r ↦ f x r) t - src x
  have hF_cont : ContinuousOn F (Set.Icc (a t) (b t)) := by
    have hcont_eq : ContinuousOn (fun x ↦ (p.σ ^ 2 / 2) * spatialSlope f a b x t -
        (α x t - u t) * f x t) (Set.Icc (a t) (b t)) :=
      (continuousOn_const.mul (hstrip.continuousOn_spatialSlope ht)).sub
        ((hα_cont.continuousOn.sub continuousOn_const).mul (hstrip.continuousOn_Icc ht.le))
    refine hcont_eq.congr fun x _ ↦ ?_
    simp only [F, probFlow_apply]
  have hF_deriv : ∀ x ∈ Set.Ioo (a t) (b t), HasDerivAt F (F' x) x := by
    intro x hx
    let G : ℝ → ℝ := fun y ↦
      (p.σ ^ 2 / 2) * deriv (fun z ↦ f z t) y - (α y t - u t) * f y t
    have hev : F =ᶠ[𝓝 x] G := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      simp only [F, G, probFlow_apply, spatialSlope_eq_deriv_of_mem_Ioo hy]
    have hf_cd := hstrip.contDiffAt_x ht hx.1 hx.2
    have hd_f : DifferentiableAt ℝ (fun y ↦ f y t) x := hf_cd.differentiableAt (by norm_num)
    have hd_f' : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f z t) y) x :=
      (hf_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdG : DifferentiableAt ℝ G x :=
      (hd_f'.const_mul (p.σ ^ 2 / 2)).sub (((hα_diff x hx).sub_const (u t)).mul hd_f)
    have hG_deriv : HasDerivAt G (F' x) x := by
      convert hdG.hasDerivAt using 1
      dsimp only [F']
      linarith [hpde x hx]
    exact hG_deriv.congr_of_eventuallyEq hev
  have hftc : ∫ x in a t..b t, F' x = F (b t) - F (a t) :=
    integral_deriv_eq_sub_of_continuousOn (hab t ht.le).le hF_cont hF_deriv (hleib.1.sub hsrc_int)
  have hint_sub :
      ∫ x in a t..b t, F' x =
        (∫ x in a t..b t, deriv (fun r ↦ f x r) t) - ∫ x in a t..b t, src x :=
    intervalIntegral.integral_sub hleib.1 hsrc_int
  refine hleib.2.congr_deriv ?_
  dsimp only [F] at hftc
  linarith

/-- Step 1 of the tracking error ODE derivation (`TCL_arxiv.tex:456-460`, `\eqref{Step1}`):
time derivative of `∫_{xOver t}^{xH} f₁(x, t) dx` for `t > 0`. -/
theorem hasDerivAt_integral_f1_over_xH {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ x in xOver τ..p.xH, f₁ x τ)
      (-2 * u t * f₁ (xOver t) t -
        (p.σ ^ 2 / 2) * spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t +
        driftAlpha1 p xa (xOver t) t * f₁ (xOver t) t) t := by
  have hf₁_reg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hpde_c := (satisfiesTCL_PDEs_iff p xa u xUnder xOver g f₀ f₁).mp hpde |>.2.2.2
  have hbc6 := (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht |>.2.2.2.2.2.2.2.1
  have hgen := hasDerivAt_strip_integral_flux p (a := xOver) (b := fun _ ↦ p.xH) (u := u)
    (α := driftAlpha1 p xa) (f := f₁) (src := fun _ ↦ 0) ht hdb.continuousOn_xOver
    continuousOn_const (fun _ hτ ↦ hdb.xOver_lt_xH hτ) (hdb.hasDerivAt_xOver ht)
    (hasDerivAt_const t p.xH) hf₁_reg.2 (continuous_driftAlpha1_x p xa t)
    (fun x _ ↦ (hasDerivAt_driftAlpha1_x p xa x t).differentiableAt) intervalIntegrable_const
    (fun x hx ↦ by simpa using hpde_c ht hx.1 hx.2)
  refine hgen.congr_deriv ?_
  have hflow_xH : probFlow p (driftAlpha1 p xa) u (f₁ p.xH t)
      (spatialSlope f₁ xOver (fun _ ↦ p.xH) p.xH t) p.xH t = 0 := by
    rw [probFlow_apply, hbc6, sub_self]
  rw [hflow_xH, probFlow_apply]
  simp only [intervalIntegral.integral_zero, zero_mul, zero_sub, add_zero]
  ring

/-- Intermediate Step 2 identity (`TCL_arxiv.tex:486-487`, `\eqref{eq: Step2_1}`):
time derivative of `∫_{xUnder t}^{xOver t} f₁(x, t) dx` for `t > 0`. -/
theorem hasDerivAt_integral_f1_under_over {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ x in xUnder τ..xOver τ, f₁ x τ)
      (2 * u t * f₁ (xOver t) t +
        (p.σ ^ 2 / 2) * spatialSlope f₁ xUnder xOver (xOver t) t -
        driftAlpha1 p xa (xOver t) t * f₁ (xOver t) t -
        (p.σ ^ 2 / 2) * spatialSlope f₁ xUnder xOver (xUnder t) t +
        ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t)) t := by
  have hf₀_reg := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  have hf₁_reg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hpde_b2 := (satisfiesTCL_PDEs_iff p xa u xUnder xOver g f₀ f₁).mp hpde |>.2.2.1
  have hbc4 := (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht |>.2.2.2.2.1
  have hsrc_cont : ContinuousOn (fun x ↦ g (f₀ x t) (f₁ x t))
      (Set.Icc (xUnder t) (xOver t)) := by
    have hpair : ContinuousOn (fun x ↦ (f₀ x t, f₁ x t)) (Set.Icc (xUnder t) (xOver t)) :=
      (hf₀_reg.2.continuousOn_Icc ht.le).prodMk (hf₁_reg.1.continuousOn_Icc ht.le)
    exact hg_cont.comp_continuousOn hpair
  have hsrc_int : IntervalIntegrable (fun x ↦ g (f₀ x t) (f₁ x t)) MeasureTheory.volume
      (xUnder t) (xOver t) :=
    hsrc_cont.intervalIntegrable_of_Icc (hdb.xUnder_lt_xOver ht.le).le
  have hgen := hasDerivAt_strip_integral_flux p (a := xUnder) (b := xOver) (u := u)
    (α := driftAlpha1 p xa) (f := f₁) (src := fun x ↦ g (f₀ x t) (f₁ x t)) ht
    hdb.continuousOn_xUnder hdb.continuousOn_xOver (fun _ hτ ↦ hdb.xUnder_lt_xOver hτ)
    (hdb.hasDerivAt_xUnder ht) (hdb.hasDerivAt_xOver ht) hf₁_reg.1
    (continuous_driftAlpha1_x p xa t)
    (fun x _ ↦ (hasDerivAt_driftAlpha1_x p xa x t).differentiableAt) hsrc_int
    (fun x hx ↦ hpde_b2 ht hx.1 hx.2)
  refine hgen.congr_deriv ?_
  rw [probFlow_apply, probFlow_apply, hbc4]
  ring

/-- Step 2 of the tracking error ODE derivation (`TCL_arxiv.tex:505-509`, `\eqref{Step2}`):
time derivative of `∫_{xUnder t}^{xH} f₁(x, t) dx` for `t > 0`, obtained by splitting at
`xOver t` and applying boundary condition `\eqref{BC5}`. -/
theorem hasDerivAt_integral_f1_under_xH {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ x in xUnder τ..p.xH, f₁ x τ)
      (-(p.σ ^ 2 / 2) * spatialSlope f₁ xUnder xOver (xUnder t) t -
        (p.σ ^ 2 / 2) * spatialSlope f₀ xUnder xOver (xOver t) t +
        ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t)) t := by
  have hf₁_reg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hbc5 :=
    (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht |>.2.2.2.2.2.2.1
  have hstep1 := hasDerivAt_integral_f1_over_xH hdb hf₁ hpde hbc ht
  have hstep2a := hasDerivAt_integral_f1_under_over hdb hg_cont hf₀ hf₁ hpde hbc ht
  have hsum := hstep2a.add hstep1
  have hev : (fun τ ↦ (∫ x in xUnder τ..xOver τ, f₁ x τ) + ∫ x in xOver τ..p.xH, f₁ x τ)
      =ᶠ[𝓝 t] fun τ ↦ ∫ x in xUnder τ..p.xH, f₁ x τ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have hi1 : IntervalIntegrable (fun x ↦ f₁ x τ) MeasureTheory.volume (xUnder τ) (xOver τ) :=
      (hf₁_reg.1.continuousOn_Icc hτ.le).intervalIntegrable_of_Icc
        (hdb.xUnder_lt_xOver hτ.le).le
    have hi2 : IntervalIntegrable (fun x ↦ f₁ x τ) MeasureTheory.volume (xOver τ) p.xH :=
      (hf₁_reg.2.continuousOn_Icc hτ.le).intervalIntegrable_of_Icc
        (hdb.xOver_lt_xH hτ.le).le
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hbc5]
  ring

/-- Step 3 of the tracking error ODE derivation (`TCL_arxiv.tex:511-524`, `\eqref{Step3}`):
time derivative of `∫_{xL}^{xUnder t} f₀(x, t) dx` for `t > 0`. -/
theorem hasDerivAt_integral_f0_xL_under {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ x in p.xL..xUnder τ, f₀ x τ)
      (2 * u t * f₀ (xUnder t) t +
        (p.σ ^ 2 / 2) * spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t -
        driftAlpha0 p xa (xUnder t) t * f₀ (xUnder t) t) t := by
  have hf₀_reg := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  have hpde_a := (satisfiesTCL_PDEs_iff p xa u xUnder xOver g f₀ f₁).mp hpde |>.1
  have hbc1 := (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht |>.1
  have hgen := hasDerivAt_strip_integral_flux p (a := fun _ ↦ p.xL) (b := xUnder) (u := u)
    (α := driftAlpha0 p xa) (f := f₀) (src := fun _ ↦ 0) ht continuousOn_const
    hdb.continuousOn_xUnder (fun _ hτ ↦ hdb.xL_lt_xUnder hτ) (hasDerivAt_const t p.xL)
    (hdb.hasDerivAt_xUnder ht) hf₀_reg.1 (continuous_driftAlpha0_x p xa t)
    (fun x _ ↦ (hasDerivAt_driftAlpha0_x p xa x t).differentiableAt) intervalIntegrable_const
    (fun x hx ↦ by simpa using hpde_a ht hx.1 hx.2)
  refine hgen.congr_deriv ?_
  have hflow_xL : probFlow p (driftAlpha0 p xa) u (f₀ p.xL t)
      (spatialSlope f₀ (fun _ ↦ p.xL) xUnder p.xL t) p.xL t = 0 := by
    rw [probFlow_apply, hbc1, sub_self]
  rw [hflow_xL, probFlow_apply]
  simp only [intervalIntegral.integral_zero, zero_mul, sub_zero, add_zero]
  ring

/-- Tracking error ODE under the spatial-derivative boundary conditions `SatisfiesDerivBCs`
(`TCL_arxiv.tex:399-428`). Generalized over arbitrary `k γ : ℝ`, as the
pointwise differentiation algebra does not require `0 < k` or `γ ∈ (0, 1)`. -/
theorem error_ode_of_derivBCs (p : TCLParams) {k γ : ℝ}
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hyd : ∀ t : ℝ, 0 < t → HasDerivAt yd (yd' t) t)
    (hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw p k γ xUnder xOver f₀ f₁
        (trackingError p xUnder xOver f₀ f₁ yd) yd' t)
    (hdenom : ∀ t : ℝ, 0 < t → f₁ (xOver t) t + f₀ (xUnder t) t ≠ 0) :
    ∀ t : ℝ, 0 < t →
      HasDerivAt (trackingError p xUnder xOver f₀ f₁ yd)
        (errorRHS p k γ (trackingError p xUnder xOver f₀ f₁ yd t)
          (errorDisturbance p xa xUnder xOver g f₀ f₁ t)) t := by
  intro t ht
  have h1 := hasDerivAt_integral_f1_over_xH hdb hf₁ hpde hbc ht
  have h2 := hasDerivAt_integral_f1_under_xH hdb hg_cont hf₀ hf₁ hpde hbc ht
  have h3 := hasDerivAt_integral_f0_xL_under hdb hf₀ hpde hbc ht
  have hd_err := (((h2.const_mul (p.P / p.η)).add (h1.const_mul (p.P / p.η))).sub
    (h3.const_mul (p.P / p.η))).sub (hyd t ht)
  refine (hd_err.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, trackingError_def, powerOutput_def,
      totalPower_def])).congr_deriv ?_
  rw [errorRHS_def, errorDisturbance_def, hctrl t ht, controlLaw_def, auxControlPhi_def]
  have hP := p.P_ne_zero
  have hη := p.η_ne_zero
  have hden := hdenom t ht
  field_simp
  ring

/-- Tracking error ODE under the probability-flux boundary conditions `SatisfiesFluxBCs`
(`TCL_arxiv.tex:399-428`). Generalized over arbitrary `k γ : ℝ`, as the
pointwise differentiation algebra does not require `0 < k` or `γ ∈ (0, 1)`. -/
theorem error_ode_of_fluxBCs (p : TCLParams) {k γ : ℝ}
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesFluxBCs p xa u xUnder xOver f₀ f₁)
    (hyd : ∀ t : ℝ, 0 < t → HasDerivAt yd (yd' t) t)
    (hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw p k γ xUnder xOver f₀ f₁
        (trackingError p xUnder xOver f₀ f₁ yd) yd' t)
    (hdenom : ∀ t : ℝ, 0 < t → f₁ (xOver t) t + f₀ (xUnder t) t ≠ 0) :
    ∀ t : ℝ, 0 < t →
      HasDerivAt (trackingError p xUnder xOver f₀ f₁ yd)
        (errorRHS p k γ (trackingError p xUnder xOver f₀ f₁ yd t)
          (errorDisturbance p xa xUnder xOver g f₀ f₁ t)) t :=
  error_ode_of_derivBCs p hdb hg_cont hf₀ hf₁ hpde
    ((satisfiesFluxBCs_iff_satisfiesDerivBCs p xa u xUnder xOver f₀ f₁).mp hbc)
    hyd hctrl hdenom

end ErrorODE

/-! ## 3. Finite-Time Input-to-State Stability of the Error Dynamics -/

section ErrorFTISS

/-- Quadratic FTISS Lyapunov function `V(e) = (1 / 2) * e ^ 2` for `errorRHS p k γ` when
`0 < k` and `γ ∈ (0, 1)` (`TCL_arxiv.tex:573-597`). -/
theorem errorDynamics_isFTISSLyapunov (p : TCLParams) {k γ : ℝ}
    (hk : 0 < k) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsFTISSLyapunov (errorRHS p k γ) (fun e : ℝ ↦ (1 / 2 : ℝ) * e ^ 2) := by
  let V : ℝ → ℝ := fun e ↦ (1 / 2 : ℝ) * e ^ 2
  let C₀ : ℝ := k / 2
  have hC₀_pos : 0 < C₀ := half_pos hk
  have hk_sub : 0 < k - C₀ := by dsimp only [C₀]; linarith
  let a : ℝ := p.η / (p.P * C₀)
  have ha_pos : 0 < a := div_pos p.hη (mul_pos p.hP hC₀_pos)
  let q : ℝ := 1 / γ
  have hq_pos : 0 < q := div_pos one_pos hγ.1
  let χ : ℝ → ℝ := fun s ↦ (a * s) ^ q
  have hχ : ODE.IsClassK χ := by
    rw [ODE.isClassK_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).rpow_const
        fun _ ↦ Or.inr hq_pos.le).continuousOn
    · dsimp only [χ]
      rw [mul_zero, Real.zero_rpow hq_pos.ne']
    · intro s₁ hs₁ s₂ _ hs₁₂
      exact Real.rpow_lt_rpow (mul_nonneg ha_pos.le hs₁)
        (mul_lt_mul_of_pos_left hs₁₂ ha_pos) hq_pos
  let θ : ℝ := (1 + γ) / 2
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [θ]
    exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  let c : ℝ := (p.P / p.η) * (k - C₀) * (2 : ℝ) ^ θ
  have hc_pos : 0 < c :=
    mul_pos (mul_pos p.P_div_η_pos hk_sub) (Real.rpow_pos_of_pos zero_lt_two θ)
  refine isFTISSLyapunov_real (V := V) (V' := fun z ↦ z)
    (μ₁ := fun r ↦ (1 / 2 : ℝ) * r ^ 2) (μ₂ := fun r ↦ (1 / 2 : ℝ) * r ^ 2)
    (χ := χ) (c := c) (θ := θ)
    (fun z ↦ ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
    continuous_id (fun _ ↦ by positivity)
    ((ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num))
    ((ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num))
    hχ hc_pos hθ_mem (fun x ↦ by simp [V, sq_abs]) ?_
  intro z d hzd
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hzd
  have hsign : z * Real.sign z = |z| := by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [realSign_neg hz, abs_of_neg hz]; ring
    · simp
    · rw [realSign_pos hz, abs_of_pos hz, mul_one]
  have hd_bound : |d| ≤ (p.P / p.η) * C₀ * |z| ^ γ := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg ha_pos.le (abs_nonneg d)) q)
      hzd hγ.1.le
    rw [← Real.rpow_mul (mul_nonneg ha_pos.le (abs_nonneg d))] at hpow
    have hqγ : q * γ = 1 := div_mul_cancel₀ 1 hγ.1.ne'
    rw [hqγ, Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow
      (mul_pos p.P_div_η_pos hC₀_pos).le
    have hcancel : (p.P / p.η * C₀) * a = 1 := by
      dsimp only [a]
      field_simp [p.P_ne_zero, p.η_ne_zero, hC₀_pos.ne']
    calc |d| = ((p.P / p.η) * C₀ * a) * |d| := by rw [hcancel, one_mul]
      _ = (p.P / p.η * C₀) * (a * |d|) := by ring
      _ ≤ (p.P / p.η) * C₀ * |z| ^ γ := hmul
  have hzd_le : z * d ≤ (p.P / p.η) * C₀ * (|z| ^ γ * |z|) := by
    calc z * d ≤ |z * d| := le_abs_self _
      _ = |z| * |d| := abs_mul z d
      _ ≤ |z| * ((p.P / p.η) * C₀ * |z| ^ γ) :=
        mul_le_mul_of_nonneg_left hd_bound (abs_nonneg z)
      _ = (p.P / p.η) * C₀ * (|z| ^ γ * |z|) := by ring
  have hV_eq : (2 : ℝ) ^ θ * (V z) ^ θ = |z| ^ γ * |z| := by
    have h2V : (2 : ℝ) * V z = |z| ^ 2 := by
      dsimp only [V]
      rw [sq_abs]
      ring
    calc (2 : ℝ) ^ θ * (V z) ^ θ
        = ((2 : ℝ) * V z) ^ θ := (Real.mul_rpow zero_le_two (by dsimp only [V]; positivity)).symm
      _ = (|z| ^ 2) ^ θ := by rw [h2V]
      _ = |z| ^ (γ + 1) := by
          rw [← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
          congr 1
          dsimp only [θ]
          ring
      _ = |z| ^ γ * |z| := by
          rcases eq_or_lt_of_le (abs_nonneg z) with hz0 | hz_pos
          · rw [← hz0, Real.zero_rpow (by linarith [hγ.1]), mul_zero]
          · rw [Real.rpow_add hz_pos, Real.rpow_one]
  calc z * errorRHS p k γ z d
      = -(p.P / p.η) * k * |z| ^ γ * (z * Real.sign z) + z * d := by
          rw [errorRHS_def]; ring
    _ = -(p.P / p.η) * k * (|z| ^ γ * |z|) + z * d := by rw [hsign]; ring
    _ ≤ -(p.P / p.η) * k * (|z| ^ γ * |z|) + (p.P / p.η) * C₀ * (|z| ^ γ * |z|) := by
          linarith
    _ = -((p.P / p.η) * (k - C₀)) * (|z| ^ γ * |z|) := by ring
    _ = -c * (V z) ^ θ := by
          rw [← hV_eq]
          dsimp only [c]
          ring

/-- **Finite-time input-to-state stability of the tracking error dynamics**
(`TCL_arxiv.tex:569-599`): for all `p : TCLParams`, `0 < k`, and
`γ ∈ (0, 1)`, the closed-loop tracking error ODE `errorRHS p k γ` is FTISS with respect to
disturbance `Γ(t)`. -/
theorem errorDynamics_isFTISS (p : TCLParams) {k γ : ℝ}
    (hk : 0 < k) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsFTISS (errorRHS p k γ) :=
  ftiss_of_ftissLyapunov (errorRHS p k γ) (fun e : ℝ ↦ (1 / 2 : ℝ) * e ^ 2)
    (errorDynamics_isFTISSLyapunov p hk hγ)

/-- Concrete FTISS witness for `errorRHS` on the Table 1 physical parameters `table1TCLParams`
with gain `k = 8` and exponent `γ = 1 / 2`. -/
theorem errorDynamics_isFTISS_witness :
    IsFTISS (errorRHS table1TCLParams 8 (1 / 2)) :=
  errorDynamics_isFTISS table1TCLParams (by norm_num) ⟨by norm_num, by norm_num⟩

end ErrorFTISS

end Papers.arxiv_2310_07906
