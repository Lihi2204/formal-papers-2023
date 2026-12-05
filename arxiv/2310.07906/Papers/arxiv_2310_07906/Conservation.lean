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

public import Papers.arxiv_2310_07906.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2310_07906.Leibniz

/-!
# Mass Conservation for the Coupled TCL Fokker-Planck System

Definitions of the OFF-state probability mass `offStateMass`, ON-state probability mass
`onStateMass`, and total probability mass `totalMass`, together with the time-derivative
identities for each state and Theorem 3 (mass conservation under derivative or probability-flux
boundary conditions) for the coupled Fokker-Planck IBVP in `arXiv:2310.07906v1`.

## Main declarations

* `Papers.arxiv_2310_07906.offStateMass`, `Papers.arxiv_2310_07906.onStateMass`,
  `Papers.arxiv_2310_07906.totalMass`: OFF-state, ON-state, and total probability mass.
* `Papers.arxiv_2310_07906.hasDerivAt_offStateMass`: time derivative of `offStateMass` for
  `t > 0`.
* `Papers.arxiv_2310_07906.hasDerivAt_onStateMass`: time derivative of `onStateMass` for
  `t > 0`.
* `Papers.arxiv_2310_07906.hasDerivAt_totalMass_zero`: vanishing time derivative of `totalMass`
  on `(0, ∞)`.
* `Papers.arxiv_2310_07906.continuousOn_totalMass_Ici`: continuity of `totalMass` on `[0, ∞)`.
* `Papers.arxiv_2310_07906.mass_conservation_of_derivBCs`,
  `Papers.arxiv_2310_07906.mass_conservation_of_fluxBCs`: total mass conservation `= 1` on
  `[0, ∞)` whenever the initial total mass equals `1`.

## Source correspondence

`TCL_arxiv.tex` (`arXiv:2310.07906v1`, Section 4.2, lines
602-654):
* `\label{eq: conservativity}` (lines 606-608): `totalMass`, `mass_conservation_of_derivBCs`,
  `mass_conservation_of_fluxBCs`.
* `\label{Prop. conservation}` (lines 604-654): `mass_conservation_of_derivBCs`,
  `mass_conservation_of_fluxBCs`.
* `\label{2}` (lines 625-638): `hasDerivAt_offStateMass`.
* `\label{3}` (lines 640-646): `hasDerivAt_onStateMass`.
* Lines 649-650: `hasDerivAt_totalMass_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07906

open Filter Topology

/-! ### 1. Probability mass definitions -/

/-- Total probability mass of TCLs in the OFF state at time `t`,
`∫_{xL}^{xOver t} f₀(x, t) dx`. -/
noncomputable def offStateMass (p : TCLParams) (xOver : ℝ → ℝ)
    (f₀ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in p.xL..xOver t, f₀ x t

/-- Definitional unfolding of `offStateMass`. -/
theorem offStateMass_def (p : TCLParams) (xOver : ℝ → ℝ) (f₀ : ℝ → ℝ → ℝ) (t : ℝ) :
    offStateMass p xOver f₀ t = ∫ x in p.xL..xOver t, f₀ x t := by rfl

/-- Total probability mass of TCLs in the ON state at time `t`,
`∫_{xUnder t}^{xH} f₁(x, t) dx`. -/
noncomputable def onStateMass (p : TCLParams) (xUnder : ℝ → ℝ)
    (f₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in xUnder t..p.xH, f₁ x t

/-- Definitional unfolding of `onStateMass`. -/
theorem onStateMass_def (p : TCLParams) (xUnder : ℝ → ℝ) (f₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    onStateMass p xUnder f₁ t = ∫ x in xUnder t..p.xH, f₁ x t := by rfl

/-- Total probability mass of the TCL population at time `t`,
`offStateMass p xOver f₀ t + onStateMass p xUnder f₁ t`. -/
noncomputable def totalMass (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  offStateMass p xOver f₀ t + onStateMass p xUnder f₁ t

/-- Definitional unfolding of `totalMass`. -/
theorem totalMass_def (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalMass p xUnder xOver f₀ f₁ t =
      offStateMass p xOver f₀ t + onStateMass p xUnder f₁ t := by rfl

/-! ### 2. Strip splitting, Leibniz differentiation, and spatial flux FTC helpers -/

private lemma offStateMass_eq_split {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f₀ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) {t : ℝ} (ht : 0 ≤ t) :
    offStateMass p xOver f₀ t =
      (∫ x in p.xL..xUnder t, f₀ x t) + ∫ x in xUnder t..xOver t, f₀ x t := by
  rw [isSolutionF0Reg_iff] at hf₀
  have h1 : IntervalIntegrable (fun x ↦ f₀ x t) MeasureTheory.volume p.xL (xUnder t) :=
    (hf₀.1.continuousOn_Icc ht).intervalIntegrable_of_Icc (hdb.xL_lt_xUnder ht).le
  have h2 : IntervalIntegrable (fun x ↦ f₀ x t) MeasureTheory.volume (xUnder t) (xOver t) :=
    (hf₀.2.continuousOn_Icc ht).intervalIntegrable_of_Icc (hdb.xUnder_lt_xOver ht).le
  rw [offStateMass_def, intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma onStateMass_eq_split {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f₁ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁) {t : ℝ} (ht : 0 ≤ t) :
    onStateMass p xUnder f₁ t =
      (∫ x in xUnder t..xOver t, f₁ x t) + ∫ x in xOver t..p.xH, f₁ x t := by
  rw [isSolutionF1Reg_iff] at hf₁
  have h1 : IntervalIntegrable (fun x ↦ f₁ x t) MeasureTheory.volume (xUnder t) (xOver t) :=
    (hf₁.1.continuousOn_Icc ht).intervalIntegrable_of_Icc (hdb.xUnder_lt_xOver ht).le
  have h2 : IntervalIntegrable (fun x ↦ f₁ x t) MeasureTheory.volume (xOver t) p.xH :=
    (hf₁.2.continuousOn_Icc ht).intervalIntegrable_of_Icc (hdb.xOver_lt_xH ht).le
  rw [onStateMass_def, intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma hasDerivAt_strip_integral {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {t a' b' : ℝ} (ht : 0 < t)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hb_cont : ContinuousOn b (Set.Ici 0))
    (hab : ∀ τ : ℝ, 0 ≤ τ → a τ < b τ)
    (ha_deriv : HasDerivAt a a' t) (hb_deriv : HasDerivAt b b' t)
    (hstrip : IsStripClassical a b f) :
    IntervalIntegrable (fun x ↦ deriv (fun τ ↦ f x τ) t) MeasureTheory.volume
        (a t) (b t) ∧
      HasDerivAt (fun τ ↦ ∫ x in a τ..b τ, f x τ)
        (b' * f (b t) t - a' * f (a t) t +
          ∫ x in a t..b t, deriv (fun τ ↦ f x τ) t) t := by
  refine hasDerivAt_moving_intervalIntegral_Ici ht ha_cont hb_cont (fun τ hτ ↦ hab τ hτ)
    ha_deriv hb_deriv hstrip.continuousOn_slab
    (hstrip.continuousOn_deriv_t ha_cont hb_cont)
    (fun _ _ hτ hax hxb ↦ hstrip.hasDerivAt_t ha_cont hb_cont hτ hax hxb) ?_
  obtain ⟨δ, hδ, M, _, hM⟩ := hstrip.exists_deriv_t_bound ht
  exact ⟨δ, hδ, M, fun _ _ _ hax hxb ht_Icc ↦ hM ht_Icc hax hxb⟩

private lemma continuousOn_probFlow_slice {p : TCLParams} {α : ℝ → ℝ → ℝ}
    {u a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hα : Continuous (fun x ↦ α x t)) (hstrip : IsStripClassical a b f) :
    ContinuousOn
      (fun x ↦ probFlow p α u (f x t) (spatialSlope f a b x t) x t)
      (Set.Icc (a t) (b t)) := by
  simp only [probFlow_apply]
  exact (continuousOn_const.fun_mul (hstrip.continuousOn_spatialSlope ht)).fun_sub
    ((hα.continuousOn.fun_sub continuousOn_const).fun_mul (hstrip.continuousOn_Icc ht.le))

private lemma hasDerivAt_probFlow_slice {p : TCLParams} {α : ℝ → ℝ → ℝ}
    {u a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t x α' : ℝ} (ht : 0 < t)
    (hax : a t < x) (hxb : x < b t) (hstrip : IsStripClassical a b f)
    (hα : HasDerivAt (fun y ↦ α y t) α' x) :
    HasDerivAt (fun y ↦ probFlow p α u (f y t) (spatialSlope f a b y t) y t)
      ((p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x -
        (α x t - u t) * deriv (fun z ↦ f z t) x - α' * f x t) x := by
  have hf_diff : DifferentiableAt ℝ (fun y ↦ f y t) x :=
    (hstrip.contDiffAt_x ht hax hxb).differentiableAt (by norm_num)
  have hd1 : HasDerivAt (fun y ↦ (p.σ ^ 2 / 2) * spatialSlope f a b y t)
      ((p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x) x :=
    (hstrip.hasDerivAt_spatialSlope ht hax hxb).const_mul (p.σ ^ 2 / 2)
  have hd2 : HasDerivAt (fun y ↦ (α y t - u t) * f y t)
      (α' * f x t + (α x t - u t) * deriv (fun z ↦ f z t) x) x :=
    (hα.sub_const (u t)).fun_mul hf_diff.hasDerivAt
  simp only [probFlow_apply]
  convert hd1.fun_sub hd2 using 1
  ring

private lemma intervalIntegrable_g_Ib {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun x ↦ g (f₀ x t) (f₁ x t)) MeasureTheory.volume
      (xUnder t) (xOver t) := by
  rw [isSolutionF0Reg_iff] at hf₀
  rw [isSolutionF1Reg_iff] at hf₁
  have hcont : ContinuousOn (fun x ↦ g (f₀ x t) (f₁ x t)) (Set.Icc (xUnder t) (xOver t)) :=
    hg_cont.comp_continuousOn
      ((hf₀.2.continuousOn_Icc ht).prodMk (hf₁.1.continuousOn_Icc ht))
  exact hcont.intervalIntegrable_of_Icc (hdb.xUnder_lt_xOver ht).le

private lemma integral_dt_f0_Ia {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {t : ℝ} (ht : 0 < t)
    (hint : IntervalIntegrable (fun x ↦ deriv (fun τ ↦ f₀ x τ) t)
      MeasureTheory.volume p.xL (xUnder t)) :
    ∫ x in p.xL..xUnder t, deriv (fun τ ↦ f₀ x τ) t =
      probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
        (spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t) (xUnder t) t -
      probFlow p (driftAlpha0 p xa) u (f₀ p.xL t)
        (spatialSlope f₀ (fun _ ↦ p.xL) xUnder p.xL t) p.xL t := by
  have hreg := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  refine integral_deriv_eq_sub_of_continuousOn (hdb.xL_lt_xUnder ht.le).le
    (continuousOn_probFlow_slice ht (continuous_driftAlpha0_x p xa t) hreg.1)
    (fun x hx ↦ ?_) hint
  have hd := hasDerivAt_probFlow_slice (p := p) (u := u) ht hx.1 hx.2 hreg.1
    (hasDerivAt_driftAlpha0_x p xa x t)
  rwa [← deriv_driftAlpha0_x p xa x t, ← pde_expanded_f0_Ia hf₀ hpde ht hx.1 hx.2] at hd

private lemma integral_dt_f0_Ib {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {t : ℝ} (ht : 0 < t)
    (hint : IntervalIntegrable (fun x ↦ deriv (fun τ ↦ f₀ x τ) t)
      MeasureTheory.volume (xUnder t) (xOver t)) :
    ∫ x in xUnder t..xOver t, deriv (fun τ ↦ f₀ x τ) t =
      probFlow p (driftAlpha0 p xa) u (f₀ (xOver t) t)
        (spatialSlope f₀ xUnder xOver (xOver t) t) (xOver t) t -
      probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
        (spatialSlope f₀ xUnder xOver (xUnder t) t) (xUnder t) t -
      ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t) := by
  have hreg := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  have hg_int := intervalIntegrable_g_Ib hdb hg_cont hf₀ hf₁ ht.le
  have hftc :
      ∫ x in xUnder t..xOver t, (deriv (fun τ ↦ f₀ x τ) t + g (f₀ x t) (f₁ x t)) =
        probFlow p (driftAlpha0 p xa) u (f₀ (xOver t) t)
          (spatialSlope f₀ xUnder xOver (xOver t) t) (xOver t) t -
        probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
          (spatialSlope f₀ xUnder xOver (xUnder t) t) (xUnder t) t := by
    refine integral_deriv_eq_sub_of_continuousOn (hdb.xUnder_lt_xOver ht.le).le
      (continuousOn_probFlow_slice ht (continuous_driftAlpha0_x p xa t) hreg.2)
      (fun x hx ↦ ?_) (hint.add hg_int)
    have hd := hasDerivAt_probFlow_slice (p := p) (u := u) ht hx.1 hx.2 hreg.2
      (hasDerivAt_driftAlpha0_x p xa x t)
    have hp := pde_expanded_f0_Ib hf₀ hpde ht hx.1 hx.2
    rw [← deriv_driftAlpha0_x p xa x t] at hd
    convert hd using 1
    linarith
  rw [intervalIntegral.integral_add hint hg_int] at hftc
  linarith

private lemma integral_dt_f1_Ib {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {t : ℝ} (ht : 0 < t)
    (hint : IntervalIntegrable (fun x ↦ deriv (fun τ ↦ f₁ x τ) t)
      MeasureTheory.volume (xUnder t) (xOver t)) :
    ∫ x in xUnder t..xOver t, deriv (fun τ ↦ f₁ x τ) t =
      probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
        (spatialSlope f₁ xUnder xOver (xOver t) t) (xOver t) t -
      probFlow p (driftAlpha1 p xa) u (f₁ (xUnder t) t)
        (spatialSlope f₁ xUnder xOver (xUnder t) t) (xUnder t) t +
      ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t) := by
  have hreg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hg_int := intervalIntegrable_g_Ib hdb hg_cont hf₀ hf₁ ht.le
  have hftc :
      ∫ x in xUnder t..xOver t, (deriv (fun τ ↦ f₁ x τ) t - g (f₀ x t) (f₁ x t)) =
        probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
          (spatialSlope f₁ xUnder xOver (xOver t) t) (xOver t) t -
        probFlow p (driftAlpha1 p xa) u (f₁ (xUnder t) t)
          (spatialSlope f₁ xUnder xOver (xUnder t) t) (xUnder t) t := by
    refine integral_deriv_eq_sub_of_continuousOn (hdb.xUnder_lt_xOver ht.le).le
      (continuousOn_probFlow_slice ht (continuous_driftAlpha1_x p xa t) hreg.1)
      (fun x hx ↦ ?_) (hint.sub hg_int)
    have hd := hasDerivAt_probFlow_slice (p := p) (u := u) ht hx.1 hx.2 hreg.1
      (hasDerivAt_driftAlpha1_x p xa x t)
    have hp := pde_expanded_f1_Ib hf₁ hpde ht hx.1 hx.2
    rw [← deriv_driftAlpha1_x p xa x t] at hd
    convert hd using 1
    linarith
  rw [intervalIntegral.integral_sub hint hg_int] at hftc
  linarith

private lemma integral_dt_f1_Ic {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {t : ℝ} (ht : 0 < t)
    (hint : IntervalIntegrable (fun x ↦ deriv (fun τ ↦ f₁ x τ) t)
      MeasureTheory.volume (xOver t) p.xH) :
    ∫ x in xOver t..p.xH, deriv (fun τ ↦ f₁ x τ) t =
      probFlow p (driftAlpha1 p xa) u (f₁ p.xH t)
        (spatialSlope f₁ xOver (fun _ ↦ p.xH) p.xH t) p.xH t -
      probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
        (spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t) (xOver t) t := by
  have hreg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  refine integral_deriv_eq_sub_of_continuousOn (hdb.xOver_lt_xH ht.le).le
    (continuousOn_probFlow_slice ht (continuous_driftAlpha1_x p xa t) hreg.2)
    (fun x hx ↦ ?_) hint
  have hd := hasDerivAt_probFlow_slice (p := p) (u := u) ht hx.1 hx.2 hreg.2
    (hasDerivAt_driftAlpha1_x p xa x t)
  rwa [← deriv_driftAlpha1_x p xa x t, ← pde_expanded_f1_Ic hf₁ hpde ht hx.1 hx.2] at hd

/-! ### 3. Time derivatives of OFF-state, ON-state, and total probability mass -/

/-- Time derivative identity for the OFF-state probability mass `offStateMass` at `t > 0`. -/
theorem hasDerivAt_offStateMass {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (offStateMass p xOver f₀)
      ((p.σ ^ 2 / 2) * spatialSlope f₁ xUnder xOver (xUnder t) t +
        (p.σ ^ 2 / 2) * spatialSlope f₀ xUnder xOver (xOver t) t -
        ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t)) t := by
  have hreg := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  obtain ⟨hint_a, hderiv_a⟩ := hasDerivAt_strip_integral ht continuousOn_const
    hdb.continuousOn_xUnder (fun _ hτ ↦ hdb.xL_lt_xUnder hτ)
    (hasDerivAt_const t p.xL) (hdb.hasDerivAt_xUnder ht) hreg.1
  obtain ⟨hint_b, hderiv_b⟩ := hasDerivAt_strip_integral ht hdb.continuousOn_xUnder
    hdb.continuousOn_xOver (fun _ hτ ↦ hdb.xUnder_lt_xOver hτ)
    (hdb.hasDerivAt_xUnder ht) (hdb.hasDerivAt_xOver ht) hreg.2
  have hftc_a := integral_dt_f0_Ia hdb hf₀ hpde ht hint_a
  have hftc_b := integral_dt_f0_Ib hdb hg_cont hf₀ hf₁ hpde ht hint_b
  rcases (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht with
    ⟨hbc1, hbc2, _, hbc3, _⟩
  have hev : offStateMass p xOver f₀ =ᶠ[𝓝 t]
      fun τ ↦ (∫ x in p.xL..xUnder τ, f₀ x τ) + ∫ x in xUnder τ..xOver τ, f₀ x τ :=
    Filter.eventuallyEq_of_mem (Ici_mem_nhds ht) fun _ hτ ↦ offStateMass_eq_split hdb hf₀ hτ
  refine (hderiv_a.add hderiv_b).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [hftc_a, hftc_b]
  simp only [probFlow_apply]
  rw [hbc1, hbc2, hbc3]
  ring

/-- Time derivative identity for the ON-state probability mass `onStateMass` at `t > 0`. -/
theorem hasDerivAt_onStateMass {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (onStateMass p xUnder f₁)
      (-(p.σ ^ 2 / 2) * spatialSlope f₁ xUnder xOver (xUnder t) t -
        (p.σ ^ 2 / 2) * spatialSlope f₀ xUnder xOver (xOver t) t +
        ∫ x in xUnder t..xOver t, g (f₀ x t) (f₁ x t)) t := by
  have hreg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  obtain ⟨hint_b, hderiv_b⟩ := hasDerivAt_strip_integral ht hdb.continuousOn_xUnder
    hdb.continuousOn_xOver (fun _ hτ ↦ hdb.xUnder_lt_xOver hτ)
    (hdb.hasDerivAt_xUnder ht) (hdb.hasDerivAt_xOver ht) hreg.1
  obtain ⟨hint_c, hderiv_c⟩ := hasDerivAt_strip_integral ht hdb.continuousOn_xOver
    continuousOn_const (fun _ hτ ↦ hdb.xOver_lt_xH hτ)
    (hdb.hasDerivAt_xOver ht) (hasDerivAt_const t p.xH) hreg.2
  have hftc_b := integral_dt_f1_Ib hdb hg_cont hf₀ hf₁ hpde ht hint_b
  have hftc_c := integral_dt_f1_Ic hdb hf₁ hpde ht hint_c
  rcases (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht with
    ⟨_, _, _, _, hbc4, _, hbc5, hbc6, _⟩
  have hev : onStateMass p xUnder f₁ =ᶠ[𝓝 t]
      fun τ ↦ (∫ x in xUnder τ..xOver τ, f₁ x τ) + ∫ x in xOver τ..p.xH, f₁ x τ :=
    Filter.eventuallyEq_of_mem (Ici_mem_nhds ht) fun _ hτ ↦ onStateMass_eq_split hdb hf₁ hτ
  refine (hderiv_b.add hderiv_c).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [hftc_b, hftc_c]
  simp only [probFlow_apply]
  rw [hbc4, hbc5, hbc6]
  ring

/-- The total probability mass has zero time derivative for all `t > 0`. -/
theorem hasDerivAt_totalMass_zero {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁) :
    ∀ t : ℝ, 0 < t → HasDerivAt (totalMass p xUnder xOver f₀ f₁) 0 t := by
  intro t ht
  have h0 := hasDerivAt_offStateMass hdb hg_cont hf₀ hf₁ hpde hbc ht
  have h1 := hasDerivAt_onStateMass hdb hg_cont hf₀ hf₁ hpde hbc ht
  have heq : totalMass p xUnder xOver f₀ f₁ =
      fun τ ↦ offStateMass p xOver f₀ τ + onStateMass p xUnder f₁ τ :=
    funext fun τ ↦ totalMass_def p xUnder xOver f₀ f₁ τ
  rw [heq]
  exact (h0.add h1).congr_deriv (by ring)

/-- Continuity of the total probability mass `totalMass` on `[0, ∞)`. -/
theorem continuousOn_totalMass_Ici {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f₀ f₁ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁) :
    ContinuousOn (totalMass p xUnder xOver f₀ f₁) (Set.Ici 0) := by
  have hreg0 := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  have hreg1 := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hc_a : ContinuousOn (fun t ↦ ∫ x in p.xL..xUnder t, f₀ x t) (Set.Ici 0) :=
    continuousOn_moving_intervalIntegral_Ici continuousOn_const hdb.continuousOn_xUnder
      (fun _ ht ↦ (hdb.xL_lt_xUnder ht).le) hreg0.1.continuousOn_slab
  have hc_b0 : ContinuousOn (fun t ↦ ∫ x in xUnder t..xOver t, f₀ x t) (Set.Ici 0) :=
    continuousOn_moving_intervalIntegral_Ici hdb.continuousOn_xUnder hdb.continuousOn_xOver
      (fun _ ht ↦ (hdb.xUnder_lt_xOver ht).le) hreg0.2.continuousOn_slab
  have hc_b1 : ContinuousOn (fun t ↦ ∫ x in xUnder t..xOver t, f₁ x t) (Set.Ici 0) :=
    continuousOn_moving_intervalIntegral_Ici hdb.continuousOn_xUnder hdb.continuousOn_xOver
      (fun _ ht ↦ (hdb.xUnder_lt_xOver ht).le) hreg1.1.continuousOn_slab
  have hc_c : ContinuousOn (fun t ↦ ∫ x in xOver t..p.xH, f₁ x t) (Set.Ici 0) :=
    continuousOn_moving_intervalIntegral_Ici hdb.continuousOn_xOver continuousOn_const
      (fun _ ht ↦ (hdb.xOver_lt_xH ht).le) hreg1.2.continuousOn_slab
  have hc_off : ContinuousOn (offStateMass p xOver f₀) (Set.Ici 0) :=
    (hc_a.add hc_b0).congr (fun _ ht ↦ offStateMass_eq_split hdb hf₀ ht)
  have hc_on : ContinuousOn (onStateMass p xUnder f₁) (Set.Ici 0) :=
    (hc_b1.add hc_c).congr (fun _ ht ↦ onStateMass_eq_split hdb hf₁ ht)
  exact (hc_off.add hc_on).congr (fun t _ ↦ totalMass_def p xUnder xOver f₀ f₁ t)

/-! ### 4. Mass conservation (Theorem 3) -/

private lemma totalMass_zero_eq_one {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hmass0 : (∫ x in p.xL..xUnder 0, f0a0 x) + (∫ x in xUnder 0..xOver 0, f0b0 x) +
      (∫ x in xUnder 0..xOver 0, f1b0 x) + (∫ x in xOver 0..p.xH, f1c0 x) = 1) :
    totalMass p xUnder xOver f₀ f₁ 0 = 1 := by
  rcases (satisfiesICs_iff p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁).mp hic with
    ⟨ha0, hb0, hb1, hc1⟩
  have hia : ∫ x in p.xL..xUnder 0, f₀ x 0 = ∫ x in p.xL..xUnder 0, f0a0 x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (hdb.xL_lt_xUnder le_rfl).le] at hx
      exact ha0 x hx
  have hib0 : ∫ x in xUnder 0..xOver 0, f₀ x 0 = ∫ x in xUnder 0..xOver 0, f0b0 x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (hdb.xUnder_lt_xOver le_rfl).le] at hx
      exact hb0 x hx
  have hib1 : ∫ x in xUnder 0..xOver 0, f₁ x 0 = ∫ x in xUnder 0..xOver 0, f1b0 x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (hdb.xUnder_lt_xOver le_rfl).le] at hx
      exact hb1 x hx
  have hic1 : ∫ x in xOver 0..p.xH, f₁ x 0 = ∫ x in xOver 0..p.xH, f1c0 x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (hdb.xOver_lt_xH le_rfl).le] at hx
      exact hc1 x hx
  rw [totalMass_def, offStateMass_eq_split hdb hf₀ le_rfl,
    onStateMass_eq_split hdb hf₁ le_rfl, hia, hib0, hib1, hic1]
  linarith

/-- Mass conservation property (Theorem 3) under the spatial-derivative boundary conditions
`SatisfiesDerivBCs`: if the initial total probability mass equals `1`, then
`totalMass p xUnder xOver f₀ f₁ t = 1` for all `t ≥ 0`. -/
theorem mass_conservation_of_derivBCs {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hmass0 : (∫ x in p.xL..xUnder 0, f0a0 x) + (∫ x in xUnder 0..xOver 0, f0b0 x) +
      (∫ x in xUnder 0..xOver 0, f1b0 x) + (∫ x in xOver 0..p.xH, f1c0 x) = 1) :
    ∀ t : ℝ, 0 ≤ t → totalMass p xUnder xOver f₀ f₁ t = 1 := by
  have hm0 : totalMass p xUnder xOver f₀ f₁ 0 = 1 :=
    totalMass_zero_eq_one hdb hf₀ hf₁ hic hmass0
  have hcont := continuousOn_totalMass_Ici hdb hf₀ hf₁
  have hderiv := hasDerivAt_totalMass_zero hdb hg_cont hf₀ hf₁ hpde hbc
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hm0
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (totalMass p xUnder xOver f₀ f₁)
      (fun _ ↦ 0) ht_pos (hcont.mono fun _ h ↦ h.1)
      (fun τ hτ ↦ hderiv τ hτ.1)
    have hdiff : totalMass p xUnder xOver f₀ f₁ t - totalMass p xUnder xOver f₀ f₁ 0 = 0 := by
      rw [eq_div_iff (sub_ne_zero.mpr ht_pos.ne')] at hc
      linarith
    linarith

/-- Mass conservation property (Theorem 3) under the probability-flux boundary conditions
`SatisfiesFluxBCs`: if the initial total probability mass equals `1`, then
`totalMass p xUnder xOver f₀ f₁ t = 1` for all `t ≥ 0`. -/
theorem mass_conservation_of_fluxBCs {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hg_cont : Continuous (Function.uncurry g))
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesFluxBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hmass0 : (∫ x in p.xL..xUnder 0, f0a0 x) + (∫ x in xUnder 0..xOver 0, f0b0 x) +
      (∫ x in xUnder 0..xOver 0, f1b0 x) + (∫ x in xOver 0..p.xH, f1c0 x) = 1) :
    ∀ t : ℝ, 0 ≤ t → totalMass p xUnder xOver f₀ f₁ t = 1 :=
  mass_conservation_of_derivBCs hdb hg_cont hf₀ hf₁ hpde
    ((satisfiesFluxBCs_iff_satisfiesDerivBCs p xa u xUnder xOver f₀ f₁).mp hbc) hic hmass0

end Papers.arxiv_2310_07906
