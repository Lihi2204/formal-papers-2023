module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.PDE.IntervalNeumann.Comparison
public import PaperLib.Analysis.PDE.IntervalNeumann.Poincare
public import Papers.arxiv_2302_02582.Defs

import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
import PaperLib.Analysis.Fourier.CosineSeries
import PaperLib.Analysis.PDE.IntervalNeumann.AsymptoticConvergence
import PaperLib.Analysis.PDE.IntervalNeumann.ResolventSpectral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Steady-State Dichotomy, A Priori Bounds, and Nonexistence of Patterns (§3.3.1 & Appendix A)

This module formalizes §3.3.1 (Proposition 1 / `\label{prop5}`, Theorem 5 / `\label{prop6}`, and
Remark 1, `main.tex` lines 505–588) together with Appendix A (`\label{Ap1}`, `main.tex`
lines 1049–1071) of `arXiv:2302.02582v1`:

1. **Proposition 1 — Strong-positivity dichotomy and sharp coexisting bounds**:
   every nonnegative nontrivial solution `(u, v)` of `IsNeumannSteadyState` is either a positive
   semi-trivial scalar Allee steady state `(u, 0)` satisfying `u ≤ u₁` (with `u < u₁` unless
   `u ≡ u₁`) or a strictly positive coexisting solution `0 < u < u₁`, `0 < v` satisfying the
   Lou–Ni combined estimate `γ u + d v ≤ γ d u₁ (σ / 4 - η + 1 / d)`, the predator nullcline
   bound `v < ((γ - 1) u₁ - α) / β`, and the spatial-average bound `(∫_0^L v) / L < M^*`
   (whereas the pointwise bound `v(x) < M^*` fails; see `SteadyStateBoundsCounterexample.lean`).
2. **Appendix A — Energy decomposition, upper bounds on `I₁, I₂, I₃`, and `σ`-omission erratum**:
   exact Neumann integration-by-parts identities `∫ (u')² = I₁ + I₂` (with the omitted factor `σ`
   restored in `I₁`) and `d ∫ (v')² = ∫ (v - v̄)² (γ u / (α + u + β v) - 1) + I₃`, Appendix A's
   three quadratic deviation bounds, and a genuine Crandall–Rabinowitz steady-state counterexample
   (`not_forall_steadyState_energy_without_sigma`) refuting the printed `σ`-omitted bound `(15)`.
3. **Theorem 5 & Remark 1 — Nonexistence of non-constant steady states for `d^* < min(1, d)`**:
   Poincaré–Wirtinger energy closure showing every nonnegative steady state is spatially constant
   whenever `nonexistenceThresholdDStar σ η α β γ L < min 1 d` (in particular for `d ∈ (d^*, 1)`),
   validated on Remark 1's rational parameter set (`remark1_nonexistenceThresholdDStar_lt_one`).

## Main declarations

* Proposition 1 dichotomy & sharp bounds: `scalarAlleeSteadyState_le_axialRoot₁`,
  `neumannSteadyState_dichotomy`, `neumannSteadyState_prey_le_axialRoot₁`,
  `coexisting_neumannSteadyState_bounds`.
* Appendix A energy integrals, bounds & counterexample: `steadyStateI₁`, `steadyStateI₁_def`,
  `steadyStateI₂`, `steadyStateI₂_def`, `steadyStateI₃`, `steadyStateI₃_def`,
  `steadyState_prey_energy_eq`, `steadyState_predator_energy_eq`, `steadyStateI₁_le`,
  `steadyStateI₂_le`, `steadyStateI₃_le`, `steadyState_prey_energy_le`,
  `steadyState_predator_energy_le`, `not_forall_steadyState_energy_without_sigma`.
* Theorem 5 nonexistence & Remark 1 witness:
  `eq_const_of_isNeumannSteadyState_of_dStar_lt`,
  `not_exists_nonconstant_neumannSteadyState_of_mem_Ioo`,
  `remark1_nonexistenceThresholdDStar_lt_one`.
-/

public section

open Filter MeasureTheory Metric Real Set TauCeti Topology intervalIntegral
open scoped ContDiff Interval

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Private Algebraic and `C²([0, L])` Neumann Calculus Helpers -/

private lemma denom_pos {α β u v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < α + u + β * v := by nlinarith

private lemma intble_on {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) :
    IntervalIntegrable f volume 0 L :=
  (by rwa [uIcc_of_le hL.le] : ContinuousOn f [[0, L]]).intervalIntegrable

private lemma reactionF₁_continuousOn (σ η α β L : ℝ) {u v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : ContinuousOn u (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    ContinuousOn (fun x ↦ reactionF₁ σ η α β (u x) (v x)) (Icc 0 L) := by
  have hden : ContinuousOn (fun x ↦ α + u x + β * v x) (Icc 0 L) :=
    (continuousOn_const.add hu).add (continuousOn_const.mul hv)
  have hne : ∀ x ∈ Icc 0 L, α + u x + β * v x ≠ 0 :=
    fun x hx ↦ (denom_pos hα hβ (hnn x hx).1 (hnn x hx).2).ne'
  have hc : ContinuousOn (fun x ↦ σ * u x ^ 2 * (1 - u x) - η * u x -
      u x * v x / (α + u x + β * v x)) (Icc 0 L) :=
    (((continuousOn_const.mul (hu.pow 2)).mul (continuousOn_const.sub hu)).sub
      (continuousOn_const.mul hu)).sub ((hu.mul hv).div hden hne)
  exact hc.congr fun _ _ ↦ reactionF₁_apply _ _ _ _ _ _

private lemma reactionF₂_continuousOn (α β γ L : ℝ) {u v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : ContinuousOn u (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    ContinuousOn (fun x ↦ reactionF₂ α β γ (u x) (v x)) (Icc 0 L) := by
  have hden : ContinuousOn (fun x ↦ α + u x + β * v x) (Icc 0 L) :=
    (continuousOn_const.add hu).add (continuousOn_const.mul hv)
  have hne : ∀ x ∈ Icc 0 L, α + u x + β * v x ≠ 0 :=
    fun x hx ↦ (denom_pos hα hβ (hnn x hx).1 (hnn x hx).2).ne'
  have hc : ContinuousOn (fun x ↦ γ * u x * v x / (α + u x + β * v x) - v x) (Icc 0 L) :=
    (((continuousOn_const.mul hu).mul hv).div hden hne).sub hv
  exact hc.congr fun _ _ ↦ reactionF₂_apply _ _ _ _ _

private lemma allee_roots_and_cubic {σ η : ℝ} (hη : 0 < η) (hσ : 4 * η < σ) :
    0 < σ ∧ 0 < axialRoot₂ σ η ∧ axialRoot₂ σ η < 1 / 2 ∧
      1 / 2 < axialRoot₁ σ η ∧ axialRoot₁ σ η < 1 ∧
      axialRoot₁ σ η + axialRoot₂ σ η = 1 ∧
      ∀ u : ℝ, σ * u ^ 2 * (1 - u) - η * u =
        σ * u * (u - axialRoot₁ σ η) * (axialRoot₂ σ η - u) := by
  have hσ_pos : 0 < σ := by linarith
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  set s := Real.sqrt (σ ^ 2 - 4 * σ * η) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hsq : s ^ 2 = σ ^ 2 - 4 * σ * η := Real.sq_sqrt hdisc.le
  have hs_lt : s < σ :=
    (Real.sqrt_lt_sqrt hdisc.le (by nlinarith)).trans_eq (Real.sqrt_sq hσ_pos.le)
  have h2σ : 0 < 2 * σ := by linarith
  refine ⟨hσ_pos,
    by rw [axialRoot₂_def, ← hs_def]; exact div_pos (by linarith) h2σ,
    by rw [axialRoot₂_def, ← hs_def, div_lt_div_iff₀ h2σ two_pos]; linarith,
    by rw [axialRoot₁_def, ← hs_def, div_lt_div_iff₀ two_pos h2σ]; linarith,
    by rw [axialRoot₁_def, ← hs_def, div_lt_one h2σ]; linarith,
    by rw [axialRoot₁_def, axialRoot₂_def]; field_simp [hσ_pos.ne']; ring,
    fun u ↦ ?_⟩
  rw [axialRoot₁_def, axialRoot₂_def, ← hs_def]
  have hp : σ * u * (u - (σ + s) / (2 * σ)) * ((σ - s) / (2 * σ) - u) =
      σ * u ^ 2 * (1 - u) - u * ((σ ^ 2 - s ^ 2) / (4 * σ)) := by field_simp [hσ_pos.ne']; ring
  rw [hp, hsq]; field_simp [hσ_pos.ne']; ring

private lemma neumann_c2_calculus {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L))
    (hbc : derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0) :
    let w' := derivWithin w (Icc 0 L)
    let w'' := derivWithin w' (Icc 0 L)
    ContinuousOn w (Icc 0 L) ∧ ContinuousOn w' (Icc 0 L) ∧ ContinuousOn w'' (Icc 0 L) ∧
      (∀ x ∈ Ioo 0 L, DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x ∧
        HasDerivAt w (w' x) x ∧ w' x = deriv w x ∧
        HasDerivAt w' (deriv (deriv w) x) x ∧ w'' x = deriv (deriv w) x) ∧
      HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L := by
  intro w' w''
  have hud : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hw'_c1 : ContDiffOn ℝ 1 w' (Icc 0 L) :=
    hw.derivWithin hud (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  have hd_on := hw.differentiableOn two_ne_zero
  have h0_icc := (hd_on 0 (left_mem_Icc.mpr hL.le)).hasDerivWithinAt; rw [hbc.1] at h0_icc
  have hL_icc := (hd_on L (right_mem_Icc.mpr hL.le)).hasDerivWithinAt; rw [hbc.2] at hL_icc
  refine ⟨hw.continuousOn, hw'_c1.continuousOn, hw'_c1.continuousOn_derivWithin hud le_rfl,
    fun x hx ↦ ?_, (PDE.hasDerivWithinAt_Ici_iff_Icc hL).mpr h0_icc,
    (PDE.hasDerivWithinAt_Iic_iff_Icc hL).mpr hL_icc⟩
  obtain ⟨hd1, hd2⟩ := PDE.differentiableAt_and_deriv_of_contDiffOn_two_Icc hw hx
  have hw'_ev : w' =ᶠ[𝓝 x] deriv w := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  have hw'_eq : w' x = deriv w x := hw'_ev.self_of_nhds
  have hd_w' : HasDerivAt w' (deriv (deriv w) x) x := hd2.hasDerivAt.congr_of_eventuallyEq hw'_ev
  have hw''_eq : w'' x = deriv (deriv w) x := by
    change derivWithin w' (Icc 0 L) x = deriv (deriv w) x
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hd_w'.deriv]
  exact ⟨hd1, hd2, hw'_eq ▸ hd1.hasDerivAt, hw'_eq, hd_w', hw''_eq⟩

private lemma integral_deriv_sq_eq_derivWithin_sq {L : ℝ} (hL : 0 < L) (w : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..L, deriv w x ^ 2 = ∫ x in (0 : ℝ)..L, derivWithin w (Icc 0 L) x ^ 2 := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ L := by rw [ae_iff]; simp
  filter_upwards [hne] with x hxL hx
  rw [uIoc_of_le hL.le] at hx
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxL))]

private lemma integral_neg_second_deriv_eq_zero {L : ℝ} (hL : 0 < L) {w f : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L))
    (hbc : derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0)
    (heq : ∀ x ∈ Ioo 0 L, deriv (deriv w) x + f x = 0) :
    ∫ x in (0 : ℝ)..L, f x = 0 := by
  obtain ⟨_, hw'_cont, hw''_cont, hint, _, _⟩ := neumann_c2_calculus hL hw hbc
  set w' := derivWithin w (Icc 0 L)
  set w'' := derivWithin w' (Icc 0 L)
  have hftc : ∫ x in (0 : ℝ)..L, w'' x = w' L - w' 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hw'_cont
      (fun x hx ↦ (hint x hx).2.2.2.2.2 ▸ (hint x hx).2.2.2.2.1) (intble_on hL hw''_cont)
  rw [hbc.2, hbc.1, sub_self] at hftc
  have hcongr : ∫ x in (0 : ℝ)..L, f x = -∫ x in (0 : ℝ)..L, w'' x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ L := by rw [ae_iff]; simp
    filter_upwards [hne] with x hxL hx
    rw [uIoc_of_le hL.le] at hx
    have hx_ioo : x ∈ Ioo 0 L := ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩
    rw [(hint x hx_ioo).2.2.2.2.2]; linarith [heq x hx_ioo]
  rw [hcongr, hftc, neg_zero]

private lemma neumann_ibp_energy {L : ℝ} (hL : 0 < L) {w f : ℝ → ℝ} (c : ℝ)
    (hw : ContDiffOn ℝ 2 w (Icc 0 L))
    (hbc : derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0)
    (heq : ∀ x ∈ Ioo 0 L, deriv (deriv w) x + f x = 0) :
    ∫ x in (0 : ℝ)..L, deriv w x ^ 2 = ∫ x in (0 : ℝ)..L, (w x - c) * f x := by
  obtain ⟨hw_cont, hw'_cont, hw''_cont, hint, _, _⟩ := neumann_c2_calculus hL hw hbc
  set w' := derivWithin w (Icc 0 L)
  set w'' := derivWithin w' (Icc 0 L)
  let G : ℝ → ℝ := fun x ↦ (w x - c) * w' x
  let g : ℝ → ℝ := fun x ↦ w' x ^ 2 + (w x - c) * w'' x
  have hg1 : IntervalIntegrable (fun x ↦ w' x ^ 2) volume 0 L := intble_on hL (hw'_cont.pow 2)
  have hg2 : IntervalIntegrable (fun x ↦ (w x - c) * w'' x) volume 0 L :=
    intble_on hL ((hw_cont.sub continuousOn_const).mul hw''_cont)
  have hG_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt G (g x) x := fun x hx ↦ by
    obtain ⟨_, _, hdw, _, hdw', hw''_eq⟩ := hint x hx
    exact ((hdw.sub_const c).fun_mul hdw').congr_deriv (by dsimp [g]; rw [← hw''_eq]; ring)
  have hftc : ∫ x in (0 : ℝ)..L, g x = G L - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
      ((hw_cont.sub continuousOn_const).mul hw'_cont) hG_deriv (hg1.add hg2)
  have hG0 : G 0 = 0 := by simp [G, w', hbc.1]
  have hGL : G L = 0 := by simp [G, w', hbc.2]
  rw [hGL, hG0, sub_self] at hftc
  have hsplit : (∫ x in (0 : ℝ)..L, w' x ^ 2) + ∫ x in (0 : ℝ)..L, (w x - c) * w'' x = 0 := by
    rw [← intervalIntegral.integral_add hg1 hg2]; exact hftc
  rw [integral_deriv_sq_eq_derivWithin_sq hL w]
  have hcongr : ∫ x in (0 : ℝ)..L, (w x - c) * w'' x =
      -∫ x in (0 : ℝ)..L, (w x - c) * f x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ L := by rw [ae_iff]; simp
    filter_upwards [hne] with x hxL hx
    rw [uIoc_of_le hL.le] at hx
    have hx_ioo : x ∈ Ioo 0 L := ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩
    rw [(hint x hx_ioo).2.2.2.2.2]
    have hfx : deriv (deriv w) x = -f x := by linarith [heq x hx_ioo]
    rw [hfx]; ring
  linarith

/-! ### 2. Proposition 1: Strong-Positivity Dichotomy and Sharp Coexisting Bounds (§3.3.1) -/

/-- Every nonnegative classical steady state `(u, v)` of `IsNeumannSteadyState` (whether trivial,
semi-trivial, or coexisting) satisfies `u(x) ≤ axialRoot₁ σ η` on `[0, L]`. -/
theorem neumannSteadyState_prey_le_axialRoot₁ {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    ∀ x ∈ Icc 0 L, u x ≤ axialRoot₁ σ η := by
  let _ := hd
  obtain ⟨hσ_pos, _, hu2_half, hu1_half, _, _, hcub⟩ := allee_roots_and_cubic hη hσ
  obtain ⟨hu_cont, _, _, hint, hu0, huL⟩ := neumann_c2_calculus hL hsol.u_c2 hsol.u_neumann
  set u₁ := axialRoot₁ σ η
  set u₂ := axialRoot₂ σ η
  have hu1_pos : 0 < u₁ := by linarith
  have hu12 : 0 < u₁ - u₂ := by linarith
  let c₀ : ℝ := σ * u₁ * (u₁ - u₂)
  exact PDE.interval_elliptic_neumann_le_const (c := fun _ ↦ c₀) hL (by positivity) hu_cont
    (fun x hx ↦ (hint x hx).1) (fun x hx _ ↦ (hint x hx).2.1) (fun _ _ _ ↦ le_rfl)
    (fun x hx hgt ↦ by
      obtain ⟨hux, hvx⟩ := hnn x (Ioo_subset_Icc_self hx)
      have hueq := hsol.u_eq x hx; rw [reactionF₁_apply, hcub (u x)] at hueq
      have hdiv_nn : 0 ≤ u x * v x / (α + u x + β * v x) :=
        div_nonneg (mul_nonneg hux hvx) (denom_pos hα hβ hux hvx).le
      have hdd : σ * u x * (u x - u₂) * (u x - u₁) ≤ deriv (deriv u) x := by linarith
      have h3 : σ * u₁ * (u₁ - u₂) ≤ σ * u x * (u x - u₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgt.le hσ_pos.le) (by linarith) hu12.le
          (mul_nonneg hσ_pos.le hux)
      dsimp [c₀]; nlinarith [sub_pos.mpr hgt])
    (fun _ ↦ ⟨0, hu0, le_rfl⟩) (fun _ ↦ ⟨0, huL, le_rfl⟩)

/-- Every nonnegative classical solution `u` of `IsScalarAlleeSteadyState σ η L u` (`0 < η`,
`4 * η < σ`, `0 < L`) satisfies `u(x) ≤ axialRoot₁ σ η` on `[0, L]`, with strict inequality
everywhere on `[0, L]` unless `u` is identically equal to `axialRoot₁ σ η`. -/
theorem scalarAlleeSteadyState_le_axialRoot₁ {σ η L : ℝ} (hη : 0 < η) (hσ : 4 * η < σ)
    (hL : 0 < L) {u : ℝ → ℝ} (hsol : IsScalarAlleeSteadyState σ η L u)
    (hu_nn : ∀ x ∈ Icc 0 L, 0 ≤ u x) :
    (∀ x ∈ Icc 0 L, u x ≤ axialRoot₁ σ η) ∧
      ((∀ x ∈ Icc 0 L, u x = axialRoot₁ σ η) ∨ (∀ x ∈ Icc 0 L, u x < axialRoot₁ σ η)) := by
  obtain ⟨hσ_pos, hu2_pos, _, _, _, _, hcub⟩ := allee_roots_and_cubic hη hσ
  have hsys : IsNeumannSteadyState σ η 1 1 2 1 L u (fun _ ↦ 0) :=
    { u_c2 := hsol.u_c2, v_c2 := contDiffOn_const
      u_eq := fun x hx ↦ by simpa [reactionF₁_apply] using hsol.u_eq x hx
      v_eq := fun _ _ ↦ by simp [reactionF₂_apply]
      u_neumann := hsol.u_neumann, v_neumann := by simp }
  have hle := neumannSteadyState_prey_le_axialRoot₁ hη hσ one_pos one_pos one_pos hL hsys
    fun x hx ↦ ⟨hu_nn x hx, le_rfl⟩
  refine ⟨hle, ?_⟩
  by_cases hall : ∀ x ∈ Icc 0 L, u x = axialRoot₁ σ η
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨x₀, hx₀, hne⟩ := hall
    obtain ⟨hu_cont, _, _, hint, hu0, huL⟩ := neumann_c2_calculus hL hsol.u_c2 hsol.u_neumann
    set u₁ := axialRoot₁ σ η; set u₂ := axialRoot₂ σ η
    refine Or.inr (PDE.interval_elliptic_neumann_lt_const_of_exists_lt
      (c := fun _ ↦ σ * u₁ ^ 2) (B := σ * u₁ ^ 2) hL hu_cont
      (fun x hx ↦ (hint x hx).1) (fun x hx ↦ (hint x hx).2.1)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
      (fun x hx ↦ by
        have heq := hsol.u_eq x hx; rw [hcub (u x)] at heq
        have hdd : deriv (deriv u) x = -(σ * u x * (u x - u₂)) * (u₁ - u x) := by linarith
        rw [hdd]
        have hx_icc := Ioo_subset_Icc_self hx
        have hux_nn := hu_nn x hx_icc
        have hux_le := hle x hx_icc
        have hcoef : σ * u x * (u x - u₂) ≤ σ * u₁ ^ 2 := by
          nlinarith [pow_le_pow_left₀ hux_nn hux_le 2, mul_nonneg hux_nn hu2_pos.le]
        nlinarith [sub_nonneg.mpr hux_le])
      hle hu0 le_rfl huL le_rfl ⟨x₀, hx₀, lt_of_le_of_ne (hle x₀ hx₀) hne⟩)

/-- **Proposition 1 — Strong-positivity dichotomy** (`\label{prop5}`, `main.tex` lines 515–520):
every nonnegative nontrivial solution `(u, v)` of `IsNeumannSteadyState` is either a positive
semi-trivial scalar Allee steady state `(u, 0)` with `u ≤ u₁`, or a strictly positive coexisting
steady state `0 < u`, `0 < v` on `[0, L]`. -/
theorem neumannSteadyState_dichotomy {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ) (hd : 0 < d)
    (hL : 0 < L) {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x)
    (hnt : ∃ x ∈ Icc 0 L, u x ≠ 0 ∨ v x ≠ 0) :
    ((∀ x ∈ Icc 0 L, 0 < u x ∧ v x = 0) ∧ IsScalarAlleeSteadyState σ η L u ∧
      (∀ x ∈ Icc 0 L, u x ≤ axialRoot₁ σ η) ∧
      ((∀ x ∈ Icc 0 L, u x = axialRoot₁ σ η) ∨ (∀ x ∈ Icc 0 L, u x < axialRoot₁ σ η))) ∨
    (∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x) := by
  have hσ_pos : 0 < σ := by linarith
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨hu_cont, _, _, hu_int, hu0, huL⟩ := neumann_c2_calculus hL hsol.u_c2 hsol.u_neumann
  obtain ⟨hv_cont, _, _, hv_int, hv0, hvL⟩ := neumann_c2_calculus hL hsol.v_c2 hsol.v_neumann
  obtain ⟨xu_M, hxu_M, hxu_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hu_cont
  obtain ⟨xv_M, hxv_M, hxv_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hv_cont
  have hv_dich := PDE.interval_elliptic_neumann_eq_zero_or_pos_of_nonneg
    (c := fun _ ↦ d⁻¹) (M := d⁻¹) hL hv_cont
    (fun x hx ↦ (hv_int x hx).1) (fun x hx ↦ (hv_int x hx).2.1)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
    (fun x hx ↦ by
      obtain ⟨hux, hvx⟩ := hnn x (Ioo_subset_Icc_self hx)
      have hveq := hsol.v_eq x hx; rw [reactionF₂_apply] at hveq
      have hden := denom_pos hα hβ hux hvx
      have hdd : deriv (deriv v) x - d⁻¹ * v x =
          -(d⁻¹ * (γ * u x * v x / (α + u x + β * v x))) := by
        field_simp [hd.ne', hden.ne'] at hveq ⊢; linarith
      rw [hdd]; linarith [show 0 ≤ d⁻¹ * (γ * u x * v x / (α + u x + β * v x)) by positivity])
    (fun x hx ↦ (hnn x hx).2) hv0 le_rfl hvL le_rfl
  let cu : ℝ → ℝ := fun x ↦ σ * u x ^ 2 + η + v x / (α + u x + β * v x)
  have hu_dich := PDE.interval_elliptic_neumann_eq_zero_or_pos_of_nonneg
    (c := cu) (M := σ * u xu_M ^ 2 + η + v xv_M / α) hL hu_cont
    (fun x hx ↦ (hu_int x hx).1) (fun x hx ↦ (hu_int x hx).2.1)
    (fun x hx ↦ by
      obtain ⟨hux, hvx⟩ := hnn x (Ioo_subset_Icc_self hx)
      have hden := denom_pos hα hβ hux hvx; dsimp [cu]; positivity)
    (fun x hx ↦ by
      have hx_icc := Ioo_subset_Icc_self hx
      obtain ⟨hux, hvx⟩ := hnn x hx_icc
      have hden := denom_pos hα hβ hux hvx
      have hu_sq : u x ^ 2 ≤ u xu_M ^ 2 := pow_le_pow_left₀ hux (hxu_max hx_icc) 2
      have hv_div : v x / (α + u x + β * v x) ≤ v xv_M / α :=
        (div_le_div_of_nonneg_left hvx hα (by nlinarith)).trans
          (div_le_div_of_nonneg_right (hxv_max hx_icc) hα.le)
      dsimp [cu]; nlinarith)
    (fun x hx ↦ by
      have hueq := hsol.u_eq x hx; rw [reactionF₁_apply] at hueq
      have hdd : deriv (deriv u) x - cu x * u x = -(σ * u x ^ 2) := by
        dsimp [cu]
        have hmul : v x / (α + u x + β * v x) * u x = u x * v x / (α + u x + β * v x) := by ring
        linarith
      rw [hdd]; nlinarith [sq_nonneg (u x)])
    (fun x hx ↦ (hnn x hx).1) hu0 le_rfl huL le_rfl
  rcases hv_dich with hv_zero | hv_pos
  · rcases hu_dich with hu_zero | hu_pos
    · exfalso
      obtain ⟨x₀, hx₀, hne⟩ := hnt
      exact hne.elim (fun h ↦ h (hu_zero x₀ hx₀)) (fun h ↦ h (hv_zero x₀ hx₀))
    · left
      have hscal : IsScalarAlleeSteadyState σ η L u :=
        { u_c2 := hsol.u_c2
          u_eq := fun x hx ↦ by
            simpa [reactionF₁_apply, hv_zero x (Ioo_subset_Icc_self hx)] using hsol.u_eq x hx
          u_neumann := hsol.u_neumann }
      obtain ⟨hle, hstrict⟩ := scalarAlleeSteadyState_le_axialRoot₁ hη hσ hL hscal
        fun x hx ↦ (hnn x hx).1
      exact ⟨fun x hx ↦ ⟨hu_pos x hx, hv_zero x hx⟩, hscal, hle, hstrict⟩
  · rcases hu_dich with hu_zero | hu_pos
    · exfalso
      have hv_np := PDE.interval_elliptic_neumann_nonpos_of_bdd (c := fun _ ↦ d⁻¹) hL
        (inv_pos.mpr hd) hv_cont (fun x hx ↦ (hv_int x hx).1) (fun x hx _ ↦ (hv_int x hx).2.1)
        (fun _ _ _ ↦ le_rfl)
        (fun x hx _ ↦ by
          have hveq := hsol.v_eq x hx
          rw [reactionF₂_apply, hu_zero x (Ioo_subset_Icc_self hx), mul_zero, zero_mul, zero_div,
            zero_sub] at hveq
          have hid : deriv (deriv v) x - d⁻¹ * v x = d⁻¹ * (d * deriv (deriv v) x + -v x) := by
            field_simp [hd.ne']; ring
          rw [hid, hveq, mul_zero])
        (fun _ ↦ ⟨0, hv0, le_rfl⟩) (fun _ ↦ ⟨0, hvL, le_rfl⟩)
      linarith [hv_pos 0 (left_mem_Icc.mpr hL.le), hv_np 0 (left_mem_Icc.mpr hL.le)]
    · exact Or.inr fun x hx ↦ ⟨hu_pos x hx, hv_pos x hx⟩

/-- **Proposition 1 — Sharp a priori bounds for coexisting steady states**
(`\label{prop5}`, `main.tex` lines 521–530): if `(u, v)` is a strictly positive solution of
`IsNeumannSteadyState`, then on `[0, L]`:
`u(x) < u₁`, `γ u(x) + d v(x) ≤ γ d u₁ (σ / 4 - η + 1 / d)`, `v(x) < M^* + γ u₁ / d`,
`v(x) < ((γ - 1) u₁ - α) / β`, and `(∫_0^L v(x) dx) / L < M^*`. -/
theorem coexisting_neumannSteadyState_bounds {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ) (hd : 0 < d)
    (hL : 0 < L) {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hpos : ∀ x ∈ Icc 0 L, 0 < u x ∧ 0 < v x) :
    (∀ x ∈ Icc 0 L, u x < axialRoot₁ σ η) ∧
      (∀ x ∈ Icc 0 L,
        γ * u x + d * v x ≤ γ * d * axialRoot₁ σ η * (σ / 4 - η + 1 / d)) ∧
      (∀ x ∈ Icc 0 L,
        v x < steadyStatePredatorBound σ η γ + γ * axialRoot₁ σ η / d) ∧
      (∀ x ∈ Icc 0 L, v x < ((γ - 1) * axialRoot₁ σ η - α) / β) ∧
      (∫ x in (0 : ℝ)..L, v x) / L < steadyStatePredatorBound σ η γ := by
  obtain ⟨hσ_pos, hu2_pos, _, hu1_half, _, _, hcub⟩ := allee_roots_and_cubic hη hσ
  have hγ_pos : 0 < γ := by linarith
  have hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x :=
    fun x hx ↦ ⟨(hpos x hx).1.le, (hpos x hx).2.le⟩
  have hu_le := neumannSteadyState_prey_le_axialRoot₁ hη hσ hα hβ hd hL hsol hnn
  obtain ⟨hu_cont, _, _, hu_int, hu0, huL⟩ := neumann_c2_calculus hL hsol.u_c2 hsol.u_neumann
  obtain ⟨hv_cont, _, _, hv_int, hv0, hvL⟩ := neumann_c2_calculus hL hsol.v_c2 hsol.v_neumann
  set u₁ := axialRoot₁ σ η; set u₂ := axialRoot₂ σ η
  have hu1_pos : 0 < u₁ := by linarith
  have hnot_const : ∃ x₀ ∈ Icc 0 L, u x₀ < u₁ := by
    by_contra hall; push Not at hall
    have heq_on : ∀ x ∈ Icc 0 L, u x = u₁ := fun x hx ↦ le_antisymm (hu_le x hx) (hall x hx)
    have hxm : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
    have hd1 : deriv u =ᶠ[𝓝 (L / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxm] with y hy
      have hy_ev : u =ᶠ[𝓝 y] fun _ ↦ u₁ :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun z hz ↦
          heq_on z (Ioo_subset_Icc_self hz)
      rw [hy_ev.deriv_eq, deriv_const]
    have hdd0 : deriv (deriv u) (L / 2) = 0 := by rw [hd1.deriv_eq, deriv_const]
    have hueq := hsol.u_eq (L / 2) hxm
    rw [hdd0, zero_add, reactionF₁_apply, hcub (u (L / 2)),
      heq_on (L / 2) (Ioo_subset_Icc_self hxm), sub_self, mul_zero, zero_mul, zero_sub] at hueq
    obtain ⟨_, hvxm⟩ := hpos (L / 2) (Ioo_subset_Icc_self hxm)
    linarith [div_pos (mul_pos hu1_pos hvxm) (denom_pos hα hβ hu1_pos.le hvxm.le)]
  have hu_lt : ∀ x ∈ Icc 0 L, u x < u₁ :=
    PDE.interval_elliptic_neumann_lt_const_of_exists_lt (c := fun _ ↦ σ * u₁ ^ 2)
      (B := σ * u₁ ^ 2) hL hu_cont (fun x hx ↦ (hu_int x hx).1) (fun x hx ↦ (hu_int x hx).2.1)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
      (fun x hx ↦ by
        have hx_icc := Ioo_subset_Icc_self hx
        obtain ⟨hux, hvx⟩ := hnn x hx_icc
        have hueq := hsol.u_eq x hx; rw [reactionF₁_apply, hcub (u x)] at hueq
        have hdiv_nn := div_nonneg (mul_nonneg hux hvx) (denom_pos hα hβ hux hvx).le
        have hdd : -(σ * u x * (u x - u₂)) * (u₁ - u x) ≤ deriv (deriv u) x := by linarith
        have hcoef : σ * u x * (u x - u₂) ≤ σ * u₁ ^ 2 := by
          nlinarith [pow_le_pow_left₀ hux (hu_le x hx_icc) 2, mul_nonneg hux hu2_pos.le]
        nlinarith [sub_nonneg.mpr (hu_le x hx_icc)])
      hu_le hu0 le_rfl huL le_rfl hnot_const
  let w : ℝ → ℝ := fun x ↦ γ * u x + d * v x
  set Mw := γ * d * u₁ * (σ / 4 - η + 1 / d)
  have hw0 : HasDerivWithinAt w 0 (Ici 0) 0 := by
    simpa [w] using (hu0.const_mul γ).fun_add (hv0.const_mul d)
  have hwL : HasDerivWithinAt w 0 (Iic L) L := by
    simpa [w] using (huL.const_mul γ).fun_add (hvL.const_mul d)
  have hw_le : ∀ x ∈ Icc 0 L, w x ≤ Mw := by
    refine PDE.interval_elliptic_neumann_le_const (z := w) (c := fun _ ↦ d⁻¹) hL (inv_pos.mpr hd)
      ((continuousOn_const.mul hu_cont).add (continuousOn_const.mul hv_cont))
      (fun x hx ↦ ((hu_int x hx).1.const_mul γ).add ((hv_int x hx).1.const_mul d))
      (fun x hx _ ↦ by
        have hdw : deriv w =ᶠ[𝓝 x] fun y ↦ γ * deriv u y + d * deriv v y := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          exact (((hu_int y hy).1.hasDerivAt.const_mul γ).fun_add
            ((hv_int y hy).1.hasDerivAt.const_mul d)).deriv
        exact (((hu_int x hx).2.1.const_mul γ).add
          ((hv_int x hx).2.1.const_mul d)).congr_of_eventuallyEq hdw)
      (fun _ _ _ ↦ le_rfl) (fun x hx _ ↦ ?_)
      (fun _ ↦ ⟨0, hw0, le_rfl⟩) (fun _ ↦ ⟨0, hwL, le_rfl⟩)
    have hdw_ev : deriv w =ᶠ[𝓝 x] fun y ↦ γ * deriv u y + d * deriv v y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (((hu_int y hy).1.hasDerivAt.const_mul γ).fun_add
        ((hv_int y hy).1.hasDerivAt.const_mul d)).deriv
    have hddw : deriv (deriv w) x = γ * deriv (deriv u) x + d * deriv (deriv v) x := by
      rw [hdw_ev.deriv_eq]
      exact (((hu_int x hx).2.1.hasDerivAt.const_mul γ).fun_add
        ((hv_int x hx).2.1.hasDerivAt.const_mul d)).deriv
    have hueq := hsol.u_eq x hx; rw [reactionF₁_apply] at hueq
    have hveq := hsol.v_eq x hx; rw [reactionF₂_apply] at hveq
    have hu_dd : deriv (deriv u) x =
        -(σ * u x ^ 2 * (1 - u x) - η * u x) + u x * v x / (α + u x + β * v x) := by linarith
    have hv_dd : d * deriv (deriv v) x = v x - γ * u x * v x / (α + u x + β * v x) := by linarith
    have hsum_eq : γ * deriv (deriv u) x + d * deriv (deriv v) x =
        d⁻¹ * w x - γ * u x * (σ * u x * (1 - u x) - η + 1 / d) := by
      rw [hu_dd, hv_dd]; dsimp [w]; field_simp [hd.ne']; ring
    rw [hddw, hsum_eq]
    have hx_icc := Ioo_subset_Icc_self hx
    have hquad : σ * u x * (1 - u x) - η + 1 / d ≤ σ / 4 - η + 1 / d := by
      nlinarith [sq_nonneg (u x - 1 / 2)]
    have hpos_c : 0 < σ / 4 - η + 1 / d := by linarith [one_div_pos.mpr hd]
    have hub : γ * u x * (σ * u x * (1 - u x) - η + 1 / d) ≤ γ * u₁ * (σ / 4 - η + 1 / d) :=
      (mul_le_mul_of_nonneg_left hquad (mul_pos hγ_pos (hpos x hx_icc).1).le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu_lt x hx_icc).le hγ_pos.le)
          hpos_c.le)
    have hd_inv : d⁻¹ * Mw = γ * u₁ * (σ / 4 - η + 1 / d) := by dsimp [Mw]; field_simp [hd.ne']
    linarith
  have hv_lt_corr : ∀ x ∈ Icc 0 L, v x < steadyStatePredatorBound σ η γ + γ * u₁ / d :=
    fun x hx ↦ by
      have hwx := hw_le x hx; dsimp [w, Mw] at hwx
      have hux_pos : 0 < γ * u x := mul_pos hγ_pos (hpos x hx).1
      have hdv_lt : v x * d < γ * d * u₁ * (σ / 4 - η + 1 / d) := by linarith
      have hdiv := (lt_div_iff₀ hd).mpr hdv_lt
      rw [steadyStatePredatorBound_apply]
      have hrhs : γ * d * u₁ * (σ / 4 - η + 1 / d) / d =
          γ * u₁ * (σ / 4 - η) + γ * u₁ / d := by field_simp [hd.ne']
      linarith
  obtain ⟨xu_M, hxu_M, hxu_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hu_cont
  obtain ⟨xv_m, hxv_m, hxv_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hv_cont
  obtain ⟨xv_M, hxv_M, hxv_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hv_cont
  have hmv_pos : 0 < v xv_m := (hpos xv_m hxv_m).2
  have hMv_pos : 0 < v xv_M := (hpos xv_M hxv_M).2
  have hU_pos : 0 < u xu_M := (hpos xu_M hxu_M).1
  set V := ((γ - 1) * u xu_M - α) / β
  let cv₀ : ℝ := v xv_m * β / (d * (α + u xu_M + β * v xv_M))
  have hcv₀ : 0 < cv₀ := div_pos (mul_pos hmv_pos hβ)
    (mul_pos hd (denom_pos hα hβ hU_pos.le hMv_pos.le))
  have hv_le_V : ∀ x ∈ Icc 0 L, v x ≤ V :=
    PDE.interval_elliptic_neumann_le_const (c := fun _ ↦ cv₀) hL hcv₀ hv_cont
      (fun x hx ↦ (hv_int x hx).1) (fun x hx _ ↦ (hv_int x hx).2.1) (fun _ _ _ ↦ le_rfl)
      (fun x hx hgt ↦ by
        have hx_icc := Ioo_subset_Icc_self hx
        obtain ⟨hux, hvx⟩ := hpos x hx_icc
        have hveq := hsol.v_eq x hx; rw [reactionF₂_apply] at hveq
        have hden := denom_pos hα hβ hux.le hvx.le
        have hux_U : u x ≤ u xu_M := hxu_max hx_icc
        have hvx_M : v x ≤ v xv_M := hxv_max hx_icc
        have hmv_le : v xv_m ≤ v x := hxv_min hx_icc
        have hden_ub : α + u x + β * v x ≤ α + u xu_M + β * v xv_M := by
          linarith [mul_le_mul_of_nonneg_left hvx_M hβ.le]
        have hnum_lb : β * (v x - V) ≤ α + (1 - γ) * u x + β * v x := by
          have hβV : β * V = (γ - 1) * u xu_M - α := mul_div_cancel₀ _ hβ.ne'
          linarith [mul_le_mul_of_nonneg_left hux_U (by linarith : 0 ≤ γ - 1)]
        have hdd_eq : deriv (deriv v) x =
            v x * (α + (1 - γ) * u x + β * v x) / (d * (α + u x + β * v x)) := by
          field_simp [hd.ne', hden.ne'] at hveq ⊢; linarith
        rw [hdd_eq]
        have hdiff_pos : 0 < v x - V := sub_pos.mpr hgt
        have hnum_nn : 0 ≤ α + (1 - γ) * u x + β * v x := le_trans (by positivity) hnum_lb
        have h1 : v xv_m * (β * (v x - V)) ≤ v x * (α + (1 - γ) * u x + β * v x) :=
          mul_le_mul hmv_le hnum_lb (by positivity) hvx.le
        have h2 : cv₀ * (v x - V) =
            v xv_m * (β * (v x - V)) / (d * (α + u xu_M + β * v xv_M)) := by dsimp [cv₀]; ring
        rw [h2]
        have h3 := div_le_div_of_nonneg_right h1
          (mul_pos hd (denom_pos hα hβ hU_pos.le hMv_pos.le)).le
        have h4 := div_le_div_of_nonneg_left (mul_nonneg hvx.le hnum_nn) (mul_pos hd hden)
          (mul_le_mul_of_nonneg_left hden_ub hd.le)
        linarith)
      (fun _ ↦ ⟨0, hv0, le_rfl⟩) (fun _ ↦ ⟨0, hvL, le_rfl⟩)
  have hv_lt_null : ∀ x ∈ Icc 0 L, v x < ((γ - 1) * u₁ - α) / β := fun x hx ↦
    (hv_le_V x hx).trans_lt (div_lt_div_of_pos_right (by nlinarith [hu_lt xu_M hxu_M]) hβ)
  have hint_F1 := integral_neg_second_deriv_eq_zero hL hsol.u_c2 hsol.u_neumann hsol.u_eq
  have hint_F2 := integral_neg_second_deriv_eq_zero hL hsol.v_c2 hsol.v_neumann
    (f := fun x ↦ d⁻¹ * reactionF₂ α β γ (u x) (v x)) fun x hx ↦ by
      have hveq := hsol.v_eq x hx; field_simp [hd.ne'] at hveq ⊢; linarith
  rw [intervalIntegral.integral_const_mul, mul_eq_zero] at hint_F2
  have hint_F2' := hint_F2.resolve_left (inv_ne_zero hd.ne')
  let g : ℝ → ℝ := fun x ↦ γ * (σ * u x ^ 2 * (1 - u x) - η * u x)
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    continuousOn_const.mul (((continuousOn_const.mul (hu_cont.pow 2)).mul
      (continuousOn_const.sub hu_cont)).sub (continuousOn_const.mul hu_cont))
  have hF1_i : IntervalIntegrable (fun x ↦ reactionF₁ σ η α β (u x) (v x)) volume 0 L :=
    intble_on hL (reactionF₁_continuousOn σ η α β L hα hβ hu_cont hv_cont hnn)
  have hF2_i : IntervalIntegrable (fun x ↦ reactionF₂ α β γ (u x) (v x)) volume 0 L :=
    intble_on hL (reactionF₂_continuousOn α β γ L hα hβ hu_cont hv_cont hnn)
  have hv_int_eq : ∫ x in (0 : ℝ)..L, v x = ∫ x in (0 : ℝ)..L, g x := by
    have hsum0 : ∫ x in (0 : ℝ)..L,
        (γ * reactionF₁ σ η α β (u x) (v x) + reactionF₂ α β γ (u x) (v x)) = 0 := by
      rw [intervalIntegral.integral_add (hF1_i.const_mul γ) hF2_i,
        intervalIntegral.integral_const_mul, hint_F1, hint_F2', mul_zero, add_zero]
    have hpt : (fun x ↦ γ * reactionF₁ σ η α β (u x) (v x) + reactionF₂ α β γ (u x) (v x)) =
        fun x ↦ g x - v x := by funext x; rw [reactionF₁_apply, reactionF₂_apply]; dsimp [g]; ring
    rw [hpt, intervalIntegral.integral_sub (intble_on hL hg_cont) (intble_on hL hv_cont)] at hsum0
    linarith
  obtain ⟨xg_M, hxg_M, hxg_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hg_cont
  have hg_lt_M : g xg_M < steadyStatePredatorBound σ η γ := by
    rw [steadyStatePredatorBound_apply]; dsimp [g]
    have hquad : σ * u xg_M * (1 - u xg_M) - η ≤ σ / 4 - η := by
      nlinarith [sq_nonneg (u xg_M - 1 / 2)]
    have h1 := mul_le_mul_of_nonneg_left hquad (hpos xg_M hxg_M).1.le
    have h2 := mul_lt_mul_of_pos_right (hu_lt xg_M hxg_M) (by linarith : 0 < σ / 4 - η)
    nlinarith
  have hv_avg : (∫ x in (0 : ℝ)..L, v x) / L < steadyStatePredatorBound σ η γ := by
    rw [div_lt_iff₀ hL, hv_int_eq]
    have hmono : ∫ x in (0 : ℝ)..L, g x ≤ g xg_M * L := by
      calc ∫ x in (0 : ℝ)..L, g x ≤ ∫ _ in (0 : ℝ)..L, g xg_M :=
            intervalIntegral.integral_mono_on hL.le (intble_on hL hg_cont)
              intervalIntegrable_const hxg_max
        _ = g xg_M * L := by simp; ring
    nlinarith
  exact ⟨hu_lt, hw_le, hv_lt_corr, hv_lt_null, hv_avg⟩

/-! ### 3. Appendix A: Energy Integrals `I₁, I₂, I₃` and `σ`-Omission Counterexample -/

/-- Prey Allee cubic energy integral `I₁` (`main.tex` line 550 & Appendix A line 1052, with the
leading factor `σ` restored so `σ u² (1 - u) - η u = σ u (u - u₁) (u₂ - u)`). -/
def steadyStateI₁ (σ η L : ℝ) (u : ℝ → ℝ) : ℝ :=
  let uBar := (∫ y in (0 : ℝ)..L, u y) / L
  ∫ x in (0 : ℝ)..L, (u x - uBar) *
    (σ * u x * (u x - axialRoot₁ σ η) * (axialRoot₂ σ η - u x) -
      σ * uBar * (uBar - axialRoot₁ σ η) * (axialRoot₂ σ η - uBar))

/-- Unfolding of `steadyStateI₁`. -/
theorem steadyStateI₁_def (σ η L : ℝ) (u : ℝ → ℝ) :
    steadyStateI₁ σ η L u =
      let uBar := (∫ y in (0 : ℝ)..L, u y) / L
      ∫ x in (0 : ℝ)..L, (u x - uBar) *
        (σ * u x * (u x - axialRoot₁ σ η) * (axialRoot₂ σ η - u x) -
          σ * uBar * (uBar - axialRoot₁ σ η) * (axialRoot₂ σ η - uBar)) := by rfl

/-- Prey Beddington–DeAngelis energy integral `I₂` (`main.tex` line 550 & Appendix A line 1057). -/
def steadyStateI₂ (α β L : ℝ) (u v : ℝ → ℝ) : ℝ :=
  let uBar := (∫ y in (0 : ℝ)..L, u y) / L
  let vBar := (∫ y in (0 : ℝ)..L, v y) / L
  ∫ x in (0 : ℝ)..L, (uBar - u x) *
    (u x * v x / (α + u x + β * v x) - uBar * vBar / (α + uBar + β * vBar))

/-- Unfolding of `steadyStateI₂`. -/
theorem steadyStateI₂_def (α β L : ℝ) (u v : ℝ → ℝ) :
    steadyStateI₂ α β L u v =
      let uBar := (∫ y in (0 : ℝ)..L, u y) / L
      let vBar := (∫ y in (0 : ℝ)..L, v y) / L
      ∫ x in (0 : ℝ)..L, (uBar - u x) *
        (u x * v x / (α + u x + β * v x) - uBar * vBar / (α + uBar + β * vBar)) := by rfl

/-- Predator cross-coupling energy integral `I₃` (`main.tex` line 564 & Appendix A line 1064). -/
def steadyStateI₃ (α β γ L : ℝ) (u v : ℝ → ℝ) : ℝ :=
  let vBar := (∫ y in (0 : ℝ)..L, v y) / L
  ∫ x in (0 : ℝ)..L, (v x - vBar) * vBar * (γ * u x / (α + u x + β * v x) - 1)

/-- Unfolding of `steadyStateI₃`. -/
theorem steadyStateI₃_def (α β γ L : ℝ) (u v : ℝ → ℝ) :
    steadyStateI₃ α β γ L u v =
      let vBar := (∫ y in (0 : ℝ)..L, v y) / L
      ∫ x in (0 : ℝ)..L, (v x - vBar) * vBar * (γ * u x / (α + u x + β * v x) - 1) := by rfl

private lemma integral_sub_mean_mul_const {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 L)) (c : ℝ) :
    ∫ x in (0 : ℝ)..L, (w x - (∫ y in (0 : ℝ)..L, w y) / L) * c = 0 := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (intble_on hL hw)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [hL.ne']; ring

private lemma mean_nonneg {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hnn : ∀ x ∈ Icc 0 L, 0 ≤ w x) :
    0 ≤ (∫ y in (0 : ℝ)..L, w y) / L :=
  div_nonneg (intervalIntegral.integral_nonneg hL.le hnn) hL.le

private lemma mean_le {L M : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 L))
    (hle : ∀ x ∈ Icc 0 L, w x ≤ M) : (∫ y in (0 : ℝ)..L, w y) / L ≤ M := by
  rw [div_le_iff₀ hL]
  calc ∫ y in (0 : ℝ)..L, w y ≤ ∫ _ in (0 : ℝ)..L, M :=
        intervalIntegral.integral_mono_on hL.le (intble_on hL hw) intervalIntegrable_const hle
    _ = M * L := by simp; ring

/-- Prey Neumann energy identity `∫_0^L (u')² dx = I₁ + I₂` (`main.tex` line 546). -/
theorem steadyState_prey_energy_eq {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L)
    {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    ∫ x in (0 : ℝ)..L, deriv u x ^ 2 =
      steadyStateI₁ σ η L u + steadyStateI₂ α β L u v := by
  obtain ⟨_, _, _, _, _, _, hcub⟩ := allee_roots_and_cubic hη hσ
  have hu_cont := hsol.u_c2.continuousOn; have hv_cont := hsol.v_c2.continuousOn
  set uBar := (∫ y in (0 : ℝ)..L, u y) / L; set vBar := (∫ y in (0 : ℝ)..L, v y) / L
  have hF1_cont : ContinuousOn (fun x ↦ reactionF₁ σ η α β (u x) (v x)) (Icc 0 L) :=
    reactionF₁_continuousOn σ η α β L hα hβ hu_cont hv_cont hnn
  have hden_c : ContinuousOn (fun x ↦ α + u x + β * v x) (Icc 0 L) :=
    (continuousOn_const.add hu_cont).add (continuousOn_const.mul hv_cont)
  have hden_ne : ∀ x ∈ Icc 0 L, α + u x + β * v x ≠ 0 :=
    fun x hx ↦ (denom_pos hα hβ (hnn x hx).1 (hnn x hx).2).ne'
  rw [neumann_ibp_energy hL uBar hsol.u_c2 hsol.u_neumann hsol.u_eq]
  have hzero : ∫ x in (0 : ℝ)..L, (u x - uBar) * reactionF₁ σ η α β uBar vBar = 0 :=
    integral_sub_mean_mul_const hL hu_cont (reactionF₁ σ η α β uBar vBar)
  have hdiff : ∫ x in (0 : ℝ)..L, (u x - uBar) * reactionF₁ σ η α β (u x) (v x) =
      ∫ x in (0 : ℝ)..L,
        (u x - uBar) * (reactionF₁ σ η α β (u x) (v x) - reactionF₁ σ η α β uBar vBar) := by
    have hi1 : IntervalIntegrable (fun x ↦ (u x - uBar) * reactionF₁ σ η α β (u x) (v x))
        volume 0 L := intble_on hL ((hu_cont.sub continuousOn_const).mul hF1_cont)
    have hi2 : IntervalIntegrable (fun x ↦ (u x - uBar) * reactionF₁ σ η α β uBar vBar)
        volume 0 L := intble_on hL ((hu_cont.sub continuousOn_const).mul continuousOn_const)
    have hpt : (fun x ↦ (u x - uBar) *
        (reactionF₁ σ η α β (u x) (v x) - reactionF₁ σ η α β uBar vBar)) =
        fun x ↦ (u x - uBar) * reactionF₁ σ η α β (u x) (v x) -
          (u x - uBar) * reactionF₁ σ η α β uBar vBar := by funext x; ring
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, hzero, sub_zero]
  rw [hdiff, steadyStateI₁_def, steadyStateI₂_def]
  dsimp only
  change ∫ x in (0 : ℝ)..L,
      (u x - uBar) * (reactionF₁ σ η α β (u x) (v x) - reactionF₁ σ η α β uBar vBar) =
    (∫ x in (0 : ℝ)..L, (u x - uBar) *
      (σ * u x * (u x - axialRoot₁ σ η) * (axialRoot₂ σ η - u x) -
        σ * uBar * (uBar - axialRoot₁ σ η) * (axialRoot₂ σ η - uBar))) +
    ∫ x in (0 : ℝ)..L, (uBar - u x) *
      (u x * v x / (α + u x + β * v x) - uBar * vBar / (α + uBar + β * vBar))
  have hg1_i : IntervalIntegrable (fun x ↦ (u x - uBar) *
      (σ * u x * (u x - axialRoot₁ σ η) * (axialRoot₂ σ η - u x) -
        σ * uBar * (uBar - axialRoot₁ σ η) * (axialRoot₂ σ η - uBar))) volume 0 L :=
    intble_on hL ((hu_cont.sub continuousOn_const).mul
      ((((continuousOn_const.mul hu_cont).mul (hu_cont.sub continuousOn_const)).mul
        (continuousOn_const.sub hu_cont)).sub continuousOn_const))
  have hg2_i : IntervalIntegrable (fun x ↦ (uBar - u x) *
      (u x * v x / (α + u x + β * v x) - uBar * vBar / (α + uBar + β * vBar))) volume 0 L :=
    intble_on hL ((continuousOn_const.sub hu_cont).mul
      (((hu_cont.mul hv_cont).div hden_c hden_ne).sub continuousOn_const))
  rw [← intervalIntegral.integral_add hg1_i hg2_i]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [reactionF₁_apply, reactionF₁_apply, hcub (u x), hcub uBar]; ring

/-- Predator Neumann energy identity `d ∫_0^L (v')² dx = ∫_0^L (v - v̄)² (γ u / D - 1) dx + I₃`
(`main.tex` lines 558–560). -/
theorem steadyState_predator_energy_eq {σ η α β γ d L : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    let vBar := (∫ y in (0 : ℝ)..L, v y) / L
    d * ∫ x in (0 : ℝ)..L, deriv v x ^ 2 =
      (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2 * (γ * u x / (α + u x + β * v x) - 1)) +
        steadyStateI₃ α β γ L u v := by
  intro vBar
  have hu_cont := hsol.u_c2.continuousOn; have hv_cont := hsol.v_c2.continuousOn
  have hden_c : ContinuousOn (fun x ↦ α + u x + β * v x) (Icc 0 L) :=
    (continuousOn_const.add hu_cont).add (continuousOn_const.mul hv_cont)
  have hden_ne : ∀ x ∈ Icc 0 L, α + u x + β * v x ≠ 0 :=
    fun x hx ↦ (denom_pos hα hβ (hnn x hx).1 (hnn x hx).2).ne'
  have hq_cont : ContinuousOn (fun x ↦ γ * u x / (α + u x + β * v x) - 1) (Icc 0 L) :=
    ((continuousOn_const.mul hu_cont).div hden_c hden_ne).sub continuousOn_const
  have hibp := neumann_ibp_energy hL vBar hsol.v_c2 hsol.v_neumann
    (f := fun x ↦ d⁻¹ * reactionF₂ α β γ (u x) (v x)) fun x hx ↦ by
      have hveq := hsol.v_eq x hx; field_simp [hd.ne'] at hveq ⊢; linarith
  have hd_mul : d * ∫ x in (0 : ℝ)..L, deriv v x ^ 2 =
      ∫ x in (0 : ℝ)..L, (v x - vBar) * reactionF₂ α β γ (u x) (v x) := by
    rw [hibp, show (fun x ↦ (v x - vBar) * (d⁻¹ * reactionF₂ α β γ (u x) (v x))) =
      fun x ↦ d⁻¹ * ((v x - vBar) * reactionF₂ α β γ (u x) (v x)) by funext x; ring,
      intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [hd_mul, steadyStateI₃_def]
  change ∫ x in (0 : ℝ)..L, (v x - vBar) * reactionF₂ α β γ (u x) (v x) =
    (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2 * (γ * u x / (α + u x + β * v x) - 1)) +
      ∫ x in (0 : ℝ)..L, (v x - vBar) * vBar * (γ * u x / (α + u x + β * v x) - 1)
  have hi1 : IntervalIntegrable
      (fun x ↦ (v x - vBar) ^ 2 * (γ * u x / (α + u x + β * v x) - 1)) volume 0 L :=
    intble_on hL (((hv_cont.sub continuousOn_const).pow 2).mul hq_cont)
  have hi2 : IntervalIntegrable
      (fun x ↦ (v x - vBar) * vBar * (γ * u x / (α + u x + β * v x) - 1)) volume 0 L :=
    intble_on hL (((hv_cont.sub continuousOn_const).mul continuousOn_const).mul hq_cont)
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [reactionF₂_apply]; ring

/-- **Appendix A — Upper bound on `I₁`** (`main.tex` lines 1052–1054, with `σ` restored):
whenever `0 ≤ u ≤ u₁` on `[0, L]`, `I₁ ≤ σ u₁ (2 - u₂) ∫_0^L (u - ū)² dx`. -/
theorem steadyStateI₁_le {σ η L : ℝ} (hη : 0 < η) (hσ : 4 * η < σ) (hL : 0 < L)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 L))
    (hu_bds : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ u x ≤ axialRoot₁ σ η) :
    let uBar := (∫ y in (0 : ℝ)..L, u y) / L
    steadyStateI₁ σ η L u ≤
      σ * axialRoot₁ σ η * (2 - axialRoot₂ σ η) * ∫ x in (0 : ℝ)..L, (u x - uBar) ^ 2 := by
  intro uBar
  obtain ⟨hσ_pos, _, _, _, _, hsum, _⟩ := allee_roots_and_cubic hη hσ
  have huBar_nn := mean_nonneg hL fun x hx ↦ (hu_bds x hx).1
  have huBar_ub := mean_le hL hu_cont fun x hx ↦ (hu_bds x hx).2
  set u₁ := axialRoot₁ σ η; set u₂ := axialRoot₂ σ η
  rw [steadyStateI₁_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hL.le
    (intble_on hL ((hu_cont.sub continuousOn_const).mul
      ((((continuousOn_const.mul hu_cont).mul (hu_cont.sub continuousOn_const)).mul
        (continuousOn_const.sub hu_cont)).sub continuousOn_const)))
    (intble_on hL (continuousOn_const.mul ((hu_cont.sub continuousOn_const).pow 2))) fun x hx ↦ ?_
  obtain ⟨hux_nn, hux_le⟩ := hu_bds x hx
  have hfac : (u x - uBar) *
      (σ * u x * (u x - u₁) * (u₂ - u x) - σ * uBar * (uBar - u₁) * (u₂ - uBar)) =
      σ * (-(u x ^ 2 + u x * uBar + uBar ^ 2) + (u x + uBar) * (u₁ + u₂) - u₁ * u₂) *
        (u x - uBar) ^ 2 := by ring
  rw [hfac, hsum]
  have hsq_sum : 0 ≤ u x ^ 2 + u x * uBar + uBar ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- **Appendix A — Upper bound on `I₂`** (`main.tex` lines 1057–1061):
whenever `0 ≤ u ≤ u₁` and `0 ≤ v` on `[0, L]`,
`I₂ ≤ (u₁ / (2 α)) ∫_0^L (u - ū)² dx + (u₁ / (2 α)) ∫_0^L (v - v̄)² dx`. -/
theorem steadyStateI₂_le {σ η α β L : ℝ} (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α)
    (hβ : 0 < β) (hL : 0 < L) {u v : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 L)) (hv_cont : ContinuousOn v (Icc 0 L))
    (hu_bds : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ u x ≤ axialRoot₁ σ η)
    (hv_nn : ∀ x ∈ Icc 0 L, 0 ≤ v x) :
    let uBar := (∫ y in (0 : ℝ)..L, u y) / L
    let vBar := (∫ y in (0 : ℝ)..L, v y) / L
    steadyStateI₂ α β L u v ≤
      axialRoot₁ σ η / (2 * α) * (∫ x in (0 : ℝ)..L, (u x - uBar) ^ 2) +
        axialRoot₁ σ η / (2 * α) * (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2) := by
  intro uBar vBar
  obtain ⟨_, _, _, hu1_half, _, _, _⟩ := allee_roots_and_cubic hη hσ
  set u₁ := axialRoot₁ σ η
  have hu1_pos : 0 < u₁ := by linarith
  have huBar_nn : 0 ≤ uBar := mean_nonneg hL fun x hx ↦ (hu_bds x hx).1
  have hvBar_nn : 0 ≤ vBar := mean_nonneg hL hv_nn
  have hden_bar : 0 < α + uBar + β * vBar := denom_pos hα hβ huBar_nn hvBar_nn
  have hden_c : ContinuousOn (fun x ↦ α + u x + β * v x) (Icc 0 L) :=
    (continuousOn_const.add hu_cont).add (continuousOn_const.mul hv_cont)
  have hden_ne : ∀ x ∈ Icc 0 L, α + u x + β * v x ≠ 0 :=
    fun x hx ↦ (denom_pos hα hβ (hu_bds x hx).1 (hv_nn x hx)).ne'
  have hi_u : IntervalIntegrable (fun x ↦ (u x - uBar) ^ 2) volume 0 L :=
    intble_on hL ((hu_cont.sub continuousOn_const).pow 2)
  have hi_v : IntervalIntegrable (fun x ↦ (v x - vBar) ^ 2) volume 0 L :=
    intble_on hL ((hv_cont.sub continuousOn_const).pow 2)
  have hi_u' : IntervalIntegrable (fun x ↦ u₁ / (2 * α) * (u x - uBar) ^ 2) volume 0 L :=
    hi_u.const_mul _
  have hi_v' : IntervalIntegrable (fun x ↦ u₁ / (2 * α) * (v x - vBar) ^ 2) volume 0 L :=
    hi_v.const_mul _
  rw [steadyStateI₂_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_u' hi_v']
  refine intervalIntegral.integral_mono_on hL.le
    (intble_on hL ((continuousOn_const.sub hu_cont).mul
      (((hu_cont.mul hv_cont).div hden_c hden_ne).sub continuousOn_const)))
    (hi_u'.add hi_v') fun x hx ↦ ?_
  obtain ⟨hux_nn, hux_le⟩ := hu_bds x hx
  have hvx_nn := hv_nn x hx; have hden_x := denom_pos hα hβ hux_nn hvx_nn
  have halg : (uBar - u x) *
      (u x * v x / (α + u x + β * v x) - uBar * vBar / (α + uBar + β * vBar)) =
      -((u x - uBar) ^ 2 * vBar * (α + β * v x) /
          ((α + u x + β * v x) * (α + uBar + β * vBar))) +
        ((α + uBar) / (α + uBar + β * vBar)) * (u x / (α + u x + β * v x)) *
          ((u x - uBar) * (vBar - v x)) := by field_simp [hden_x.ne', hden_bar.ne']; ring
  rw [halg]
  have hneg_t : 0 ≤ (u x - uBar) ^ 2 * vBar * (α + β * v x) /
      ((α + u x + β * v x) * (α + uBar + β * vBar)) := by positivity
  have hf1 : (α + uBar) / (α + uBar + β * vBar) ≤ 1 := (div_le_one hden_bar).mpr (by nlinarith)
  have hf2 : u x / (α + u x + β * v x) ≤ u₁ / α :=
    (div_le_div_of_nonneg_left hux_nn hα (by nlinarith)).trans
      (div_le_div_of_nonneg_right hux_le hα.le)
  have hprod : ((α + uBar) / (α + uBar + β * vBar)) * (u x / (α + u x + β * v x)) ≤ u₁ / α :=
    (mul_le_mul hf1 hf2 (by positivity) zero_le_one).trans_eq (one_mul _)
  have hyoung : (u x - uBar) * (vBar - v x) ≤ ((u x - uBar) ^ 2 + (v x - vBar) ^ 2) / 2 := by
    nlinarith [sq_nonneg ((u x - uBar) + (v x - vBar))]
  have hmain : ((α + uBar) / (α + uBar + β * vBar)) * (u x / (α + u x + β * v x)) *
      ((u x - uBar) * (vBar - v x)) ≤
      u₁ / (2 * α) * (u x - uBar) ^ 2 + u₁ / (2 * α) * (v x - vBar) ^ 2 := by
    rcases le_or_gt ((u x - uBar) * (vBar - v x)) 0 with hnp | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp).trans (by positivity)
    · exact (mul_le_mul hprod hyoung hp.le (by positivity)).trans_eq (by ring)
  linarith

/-- **Appendix A — Upper bound on `I₃`** (`main.tex` lines 1064–1070):
whenever `0 ≤ u` and `0 ≤ v` on `[0, L]`,
`I₃ ≤ (γ / (2 β)) ∫_0^L (u - ū)² dx + (γ / (2 β)) ∫_0^L (v - v̄)² dx`. -/
theorem steadyStateI₃_le {α β γ L : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hL : 0 < L)
    {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 L)) (hv_cont : ContinuousOn v (Icc 0 L))
    (hu_nn : ∀ x ∈ Icc 0 L, 0 ≤ u x) (hv_nn : ∀ x ∈ Icc 0 L, 0 ≤ v x) :
    let uBar := (∫ y in (0 : ℝ)..L, u y) / L
    let vBar := (∫ y in (0 : ℝ)..L, v y) / L
    steadyStateI₃ α β γ L u v ≤
      γ / (2 * β) * (∫ x in (0 : ℝ)..L, (u x - uBar) ^ 2) +
        γ / (2 * β) * (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2) := by
  intro uBar vBar
  have huBar_nn : 0 ≤ uBar := mean_nonneg hL hu_nn
  have hvBar_nn : 0 ≤ vBar := mean_nonneg hL hv_nn
  have hden_bar : 0 < α + uBar + β * vBar := denom_pos hα hβ huBar_nn hvBar_nn
  have hden_c : ContinuousOn (fun x ↦ α + u x + β * v x) (Icc 0 L) :=
    (continuousOn_const.add hu_cont).add (continuousOn_const.mul hv_cont)
  have hden_ne : ∀ x ∈ Icc 0 L, α + u x + β * v x ≠ 0 :=
    fun x hx ↦ (denom_pos hα hβ (hu_nn x hx) (hv_nn x hx)).ne'
  have hzero : ∫ x in (0 : ℝ)..L,
      (v x - vBar) * (vBar * (γ * uBar / (α + uBar + β * vBar) - 1)) = 0 :=
    integral_sub_mean_mul_const hL hv_cont (vBar * (γ * uBar / (α + uBar + β * vBar) - 1))
  have hshift : steadyStateI₃ α β γ L u v = ∫ x in (0 : ℝ)..L,
      (v x - vBar) * vBar *
        (γ * u x / (α + u x + β * v x) - γ * uBar / (α + uBar + β * vBar)) := by
    rw [steadyStateI₃_def]
    change ∫ x in (0 : ℝ)..L, (v x - vBar) * vBar * (γ * u x / (α + u x + β * v x) - 1) = _
    have hi1 : IntervalIntegrable
        (fun x ↦ (v x - vBar) * vBar * (γ * u x / (α + u x + β * v x) - 1)) volume 0 L :=
      intble_on hL (((hv_cont.sub continuousOn_const).mul continuousOn_const).mul
        (((continuousOn_const.mul hu_cont).div hden_c hden_ne).sub continuousOn_const))
    have hi2 : IntervalIntegrable
        (fun x ↦ (v x - vBar) * (vBar * (γ * uBar / (α + uBar + β * vBar) - 1))) volume 0 L :=
      intble_on hL ((hv_cont.sub continuousOn_const).mul continuousOn_const)
    have hpt : (fun x ↦ (v x - vBar) * vBar *
        (γ * u x / (α + u x + β * v x) - γ * uBar / (α + uBar + β * vBar))) =
        fun x ↦ (v x - vBar) * vBar * (γ * u x / (α + u x + β * v x) - 1) -
          (v x - vBar) * (vBar * (γ * uBar / (α + uBar + β * vBar) - 1)) := by funext x; ring
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, hzero, sub_zero]
  have hi_u : IntervalIntegrable (fun x ↦ (u x - uBar) ^ 2) volume 0 L :=
    intble_on hL ((hu_cont.sub continuousOn_const).pow 2)
  have hi_v : IntervalIntegrable (fun x ↦ (v x - vBar) ^ 2) volume 0 L :=
    intble_on hL ((hv_cont.sub continuousOn_const).pow 2)
  have hi_u' : IntervalIntegrable (fun x ↦ γ / (2 * β) * (u x - uBar) ^ 2) volume 0 L :=
    hi_u.const_mul _
  have hi_v' : IntervalIntegrable (fun x ↦ γ / (2 * β) * (v x - vBar) ^ 2) volume 0 L :=
    hi_v.const_mul _
  rw [hshift, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi_u' hi_v']
  refine intervalIntegral.integral_mono_on hL.le
    (intble_on hL (((hv_cont.sub continuousOn_const).mul continuousOn_const).mul
      (((continuousOn_const.mul hu_cont).div hden_c hden_ne).sub continuousOn_const)))
    (hi_u'.add hi_v') fun x hx ↦ ?_
  have hux_nn := hu_nn x hx; have hvx_nn := hv_nn x hx
  have hden_x := denom_pos hα hβ hux_nn hvx_nn
  have halg : (v x - vBar) * vBar *
      (γ * u x / (α + u x + β * v x) - γ * uBar / (α + uBar + β * vBar)) =
      -(γ * β * vBar * u x * (v x - vBar) ^ 2 /
          ((α + u x + β * v x) * (α + uBar + β * vBar))) +
        γ * (vBar / (α + uBar + β * vBar)) * ((α + β * v x) / (α + u x + β * v x)) *
          ((v x - vBar) * (u x - uBar)) := by field_simp [hden_x.ne', hden_bar.ne']; ring
  rw [halg]
  have hneg_t : 0 ≤ γ * β * vBar * u x * (v x - vBar) ^ 2 /
      ((α + u x + β * v x) * (α + uBar + β * vBar)) := by positivity
  have hf1 : vBar / (α + uBar + β * vBar) ≤ 1 / β := by
    rw [div_le_div_iff₀ hden_bar hβ]; nlinarith
  have hf2 : (α + β * v x) / (α + u x + β * v x) ≤ 1 := (div_le_one hden_x).mpr (by nlinarith)
  have hcoef_le : γ * (vBar / (α + uBar + β * vBar)) * ((α + β * v x) / (α + u x + β * v x)) ≤
      γ / β := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 (by positivity) (by positivity))
      hγ.le).trans_eq (by ring)
  have hyoung : (v x - vBar) * (u x - uBar) ≤ ((u x - uBar) ^ 2 + (v x - vBar) ^ 2) / 2 := by
    nlinarith [sq_nonneg ((u x - uBar) - (v x - vBar))]
  have hmain : γ * (vBar / (α + uBar + β * vBar)) * ((α + β * v x) / (α + u x + β * v x)) *
      ((v x - vBar) * (u x - uBar)) ≤
      γ / (2 * β) * (u x - uBar) ^ 2 + γ / (2 * β) * (v x - vBar) ^ 2 := by
    rcases le_or_gt ((v x - vBar) * (u x - uBar)) 0 with hnp | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp).trans (by positivity)
    · exact (mul_le_mul hcoef_le hyoung hp.le (by positivity)).trans_eq (by ring)
  linarith

/-- Repaired prey gradient energy inequality (`main.tex` equation `(15)` / `\label{none1}` with
`σ` restored): for every nonnegative steady state `(u, v)`,
`∫_0^L (u')² ≤ (u₁ / (2 α) + σ u₁ (2 - u₂)) ∫_0^L (u - ū)² + (u₁ / (2 α)) ∫_0^L (v - v̄)²`. -/
theorem steadyState_prey_energy_le {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hL : 0 < L)
    {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    let uBar := (∫ y in (0 : ℝ)..L, u y) / L
    let vBar := (∫ y in (0 : ℝ)..L, v y) / L
    ∫ x in (0 : ℝ)..L, deriv u x ^ 2 ≤
      (axialRoot₁ σ η / (2 * α) + σ * axialRoot₁ σ η * (2 - axialRoot₂ σ η)) *
          (∫ x in (0 : ℝ)..L, (u x - uBar) ^ 2) +
        axialRoot₁ σ η / (2 * α) * (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2) := by
  intro uBar vBar
  have hu_le := neumannSteadyState_prey_le_axialRoot₁ hη hσ hα hβ hd hL hsol hnn
  have heq := steadyState_prey_energy_eq hη hσ hα hβ hL hsol hnn
  have h1 := steadyStateI₁_le hη hσ hL hsol.u_c2.continuousOn fun x hx ↦ ⟨(hnn x hx).1, hu_le x hx⟩
  have h2 := steadyStateI₂_le hη hσ hα hβ hL hsol.u_c2.continuousOn hsol.v_c2.continuousOn
    (fun x hx ↦ ⟨(hnn x hx).1, hu_le x hx⟩) (fun x hx ↦ (hnn x hx).2)
  dsimp only at h1 h2; linarith

/-- Predator gradient energy inequality (`main.tex` equation `(16)` / `\label{none2}`): for every
nonnegative steady state `(u, v)`,
`d ∫_0^L (v')² ≤ (γ / (2 β)) ∫_0^L (u - ū)² + (γ / (2 β) + (γ - 1)) ∫_0^L (v - v̄)²`. -/
theorem steadyState_predator_energy_le {σ η α β γ d L : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ) (hd : 0 < d) (hL : 0 < L)
    {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    let uBar := (∫ y in (0 : ℝ)..L, u y) / L
    let vBar := (∫ y in (0 : ℝ)..L, v y) / L
    d * ∫ x in (0 : ℝ)..L, deriv v x ^ 2 ≤
      γ / (2 * β) * (∫ x in (0 : ℝ)..L, (u x - uBar) ^ 2) +
        (γ / (2 * β) + (γ - 1)) * (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2) := by
  intro uBar vBar
  have hγ_pos : 0 < γ := by linarith
  have hu_cont := hsol.u_c2.continuousOn; have hv_cont := hsol.v_c2.continuousOn
  have heq := steadyState_predator_energy_eq hα hβ hd hL hsol hnn
  have h3 := steadyStateI₃_le hα hβ hγ_pos hL hu_cont hv_cont
    (fun x hx ↦ (hnn x hx).1) (fun x hx ↦ (hnn x hx).2)
  dsimp only at heq h3
  have hden_c : ContinuousOn (fun x ↦ α + u x + β * v x) (Icc 0 L) :=
    (continuousOn_const.add hu_cont).add (continuousOn_const.mul hv_cont)
  have hden_ne : ∀ x ∈ Icc 0 L, α + u x + β * v x ≠ 0 :=
    fun x hx ↦ (denom_pos hα hβ (hnn x hx).1 (hnn x hx).2).ne'
  have hi_v : IntervalIntegrable (fun x ↦ (v x - vBar) ^ 2) volume 0 L :=
    intble_on hL ((hv_cont.sub continuousOn_const).pow 2)
  have hdiag : ∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2 * (γ * u x / (α + u x + β * v x) - 1) ≤
      (γ - 1) * ∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le
      (intble_on hL (((hv_cont.sub continuousOn_const).pow 2).mul
        (((continuousOn_const.mul hu_cont).div hden_c hden_ne).sub continuousOn_const)))
      (hi_v.const_mul _) fun x hx ↦ ?_
    obtain ⟨hux, hvx⟩ := hnn x hx
    have hden := denom_pos hα hβ hux hvx
    have hfrac : γ * u x / (α + u x + β * v x) ≤ γ := by
      rw [div_le_iff₀ hden]
      linarith [mul_pos hγ_pos hα, mul_nonneg hγ_pos.le (mul_nonneg hβ.le hvx)]
    calc (v x - vBar) ^ 2 * (γ * u x / (α + u x + β * v x) - 1)
        ≤ (v x - vBar) ^ 2 * (γ - 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (γ - 1) * (v x - vBar) ^ 2 := mul_comm _ _
  linarith

private lemma resolvent_cram_simple_at_mode1 :
    let E := C(Icc (0 : ℝ) 1, ℝ)
    let R := PDE.neumannResolventCLM 1 one_pos
    let μ₀ : ℝ := 1 / (1 + π ^ 2)
    let v₀ : E := PDE.neumannCosMode 1 1
    let N : ℝ × E → E := fun p ↦ -(9 * (1 - p.1)) • R (p.2 ^ 3)
    Bifurcation.IsCrandallRabinowitzAt
      (fun p : ℝ × E ↦ (R - p.1 • ContinuousLinearMap.id ℝ E) p.2 + N p) μ₀ v₀ := by
  intro E R μ₀ v₀ N
  have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have h1pi2_pos : 0 < 1 + π ^ 2 := by positivity
  have hmul : ContDiff ℝ ⊤ (fun p : E × E ↦ p.1 * p.2) :=
    (ContinuousLinearMap.mul ℝ E).isBoundedBilinearMap.contDiff
  have hsq : ContDiff ℝ ⊤ (fun w : E ↦ w * w) := hmul.comp (contDiff_id.prodMk contDiff_id)
  have hcube_cd : ContDiff ℝ ⊤ (fun w : E ↦ w ^ 3) := by
    rw [show (fun w : E ↦ w ^ 3) = fun w ↦ w * (w * w) from funext fun w ↦ by ring]
    exact hmul.comp (contDiff_id.prodMk hsq)
  have hN_cd : ContDiff ℝ ⊤ N :=
    ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).neg).smul
      (R.contDiff.comp (hcube_cd.comp contDiff_snd))
  have hN_d0 : ∀ μ : ℝ, spatialFDeriv (𝕜 := ℝ) N 0 μ = 0 := fun μ ↦ by
    have hcb0 : HasFDerivAt (fun w : E ↦ w ^ 3) (0 : E →L[ℝ] E) 0 := by
      refine Asymptotics.IsBigO.hasFDerivAt (n := 3) ?_ (by norm_num)
      refine (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun w ↦ ?_⟩)
      rw [sub_zero, one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 3)]
      calc ‖w ^ 3‖ = ‖w * (w * w)‖ := by ring_nf
        _ ≤ ‖w‖ * ‖w * w‖ := norm_mul_le _ _
        _ ≤ ‖w‖ * (‖w‖ * ‖w‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖w‖ ^ 3 := by ring
    have hslice : HasFDerivAt (fun w : E ↦ N (μ, w)) (0 : E →L[ℝ] E) 0 := by
      have hR0 : HasFDerivAt R R ((0 : E) ^ 3) := R.hasFDerivAt
      have h1 := (hR0.comp 0 hcb0).const_smul (-(9 * (1 - μ)))
      rw [ContinuousLinearMap.comp_zero, smul_zero] at h1
      exact h1
    rw [← fderiv_timeSlice (hN_cd.differentiable (by simp) (μ, 0)), hslice.fderiv]
  let ℓ₀ : E →L[ℝ] ℝ := PDE.neumannCosCoeff 1 one_pos 1
  have hℓ₀_v₀ : ℓ₀ v₀ = 1 := by dsimp [ℓ₀, v₀]; rw [PDE.neumannCosCoeff_neumannCosMode]; simp
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hℓ₀_v₀
  have hker : (R - μ₀ • ContinuousLinearMap.id ℝ E).ker = Submodule.span ℝ {v₀} := by
    ext g; simp only [LinearMap.mem_ker]; constructor
    · intro hg
      have hg' : R g = μ₀ • g := sub_eq_zero.mp hg
      let c1 := PDE.neumannCosCoeff 1 one_pos 1 g
      suffices h_eq : g = c1 • v₀ by
        rw [h_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀)
      have hortho : ∀ k : ℕ, ∫ x in (0 : ℝ)..1,
          Set.IccExtend zero_le_one (g - c1 • v₀) x *
            Real.cos (k * π * (x - 0) / (1 - 0)) = 0 := fun k ↦ by
        simp only [sub_zero]
        have hck_zero : PDE.neumannCosCoeff 1 one_pos k (g - c1 • v₀) = 0 := by
          by_cases hk1 : k = 1
          · subst hk1; rw [map_sub, map_smul, PDE.neumannCosCoeff_neumannCosMode]; simp [c1]
          · have hc_g : PDE.neumannCosCoeff 1 one_pos k (R g) =
                μ₀ * PDE.neumannCosCoeff 1 one_pos k g := by rw [hg', map_smul, smul_eq_mul]
            rw [PDE.neumannCosCoeff_neumannResolventCLM] at hc_g
            have hne_eig : (1 + ((k : ℝ) * π / 1) ^ 2)⁻¹ ≠ μ₀ := by
              dsimp [μ₀]; intro heq; rw [one_div] at heq
              have hp1 : 0 < 1 + ((k : ℝ) * π / 1) ^ 2 := by positivity
              have hk_sq : (k : ℝ) ^ 2 * π ^ 2 = π ^ 2 := by
                field_simp [hp1.ne', h1pi2_pos.ne'] at heq; linarith
              have hk2 : (k : ℝ) ^ 2 = 1 :=
                mul_right_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero) (by linarith)
              have hk_nat : k ^ 2 = 1 := by exact_mod_cast hk2
              rcases k with _ | _ | k <;> simp_all
            have hck0 : PDE.neumannCosCoeff 1 one_pos k g = 0 := by
              by_contra hnz; exact hne_eig (mul_right_cancel₀ hnz hc_g)
            rw [map_sub, map_smul, hck0, PDE.neumannCosCoeff_neumannCosMode]; simp [hk1]
        rw [PDE.neumannCosCoeff_apply] at hck_zero
        exact (mul_eq_zero.mp hck_zero).resolve_left (by split_ifs <;> norm_num)
      let w := Set.IccExtend zero_le_one (g - c1 • v₀)
      have hw_cont : Continuous w := (g - c1 • v₀).continuous.Icc_extend' (h := zero_le_one)
      have hw_L2 : MemLp w 2 (volume.restrict (Ioc 0 1)) :=
        hw_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
          Ioc_subset_Icc_self 2
      have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hw_L2 hortho
      have heq0 : EqOn w 0 (Icc 0 1) := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
        (by rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae)
        hw_cont.continuousOn continuousOn_const
      ext x
      have hx0 := heq0 x.2
      simp only [w, Set.IccExtend_of_mem zero_le_one _ x.2, Pi.zero_apply] at hx0
      exact sub_eq_zero.mp hx0
    · intro hg
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
      rw [map_smul, ContinuousLinearMap.coe_coe]
      have hm := PDE.neumannResolventCLM_neumannCosMode 1 one_pos 1
      have h0 : (R - μ₀ • ContinuousLinearMap.id ℝ E) v₀ = 0 := by
        rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
        simpa [R, v₀, μ₀, one_div] using sub_eq_zero.mpr hm
      rw [h0, smul_zero]
  have hrange_ker : LinearMap.ker (ℓ₀ : E →ₗ[ℝ] ℝ) =
      (R - μ₀ • ContinuousLinearMap.id ℝ E).range := by
    ext y; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
    constructor
    · intro hc1_y
      let P₃ := PDE.neumannCosProj 1 one_pos 3
      let Q₃ := ContinuousLinearMap.id ℝ E - P₃
      let T : E →L[ℝ] E := (1 + π ^ 2) • (R.comp Q₃)
      have hT_lt : ‖T‖ < 1 := by
        have htail := PDE.norm_neumannResolventCLM_comp_sub_neumannCosProj_le 1 one_pos 3
        have h1 : ‖T‖ ≤ (1 + π ^ 2) * (1 ^ 2 / ((3 + 1 : ℝ) * π)) := by
          refine (ContinuousLinearMap.opNorm_smul_le (1 + π ^ 2) (R.comp Q₃)).trans ?_
          rw [Real.norm_eq_abs, abs_of_pos h1pi2_pos]
          exact mul_le_mul_of_nonneg_left htail h1pi2_pos.le
        refine h1.trans_lt ?_
        rw [mul_div_assoc', one_pow, mul_one, div_lt_one (by positivity : 0 < (3 + 1 : ℝ) * π)]
        have hsq_p : (π - 2) ^ 2 < 3 := by nlinarith [hpi_gt, hpi_lt]
        nlinarith
      let uT := Units.oneSub T hT_lt
      let y_high : E := Q₃ y
      let w_high : E := (↑uT⁻¹ : E →L[ℝ] E) y_high
      have hw_high_eq : w_high - T w_high = y_high := by
        have hmul : ((1 : E →L[ℝ] E) - T) w_high = y_high := by
          change (↑uT * ↑uT⁻¹ : E →L[ℝ] E) y_high = y_high; simp
        rwa [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hmul
      have hP3_idem : ∀ g : E, P₃ (P₃ g) = P₃ g := fun g ↦
        congrArg (fun L : E →L[ℝ] E ↦ L g) (PDE.neumannCosProj_idem 1 one_pos 3)
      have hP3_yhigh : P₃ y_high = 0 := by
        dsimp [y_high, Q₃]
        rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, hP3_idem, sub_self]
      have hP3_T : P₃ (T w_high) = 0 := by
        dsimp [T, Q₃]
        rw [smul_apply, map_smul, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.comp_apply P₃ R, ← PDE.neumannResolventCLM_comp_neumannCosProj,
          ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub,
          hP3_idem, sub_self, map_zero, smul_zero]
      have hP3_whigh : P₃ w_high = 0 := by
        have h := congrArg P₃ hw_high_eq; rw [map_sub, hP3_T, sub_zero, hP3_yhigh] at h; exact h
      have hTw_eq : T w_high = (1 + π ^ 2) • R w_high := by
        dsimp [T, Q₃]
        rw [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
          hP3_whigh, sub_zero]
      let e₀ := PDE.neumannCosMode 1 0; let e₂ := PDE.neumannCosMode 1 2
      let e₃ := PDE.neumannCosMode 1 3
      let c₀ := PDE.neumannCosCoeff 1 one_pos 0 y
      let c₂ := PDE.neumannCosCoeff 1 one_pos 2 y
      let c₃ := PDE.neumannCosCoeff 1 one_pos 3 y
      have hc1' : PDE.neumannCosCoeff 1 one_pos 1 y = 0 := hc1_y
      have hP3_y : P₃ y = c₀ • e₀ + c₂ • e₂ + c₃ • e₃ := by
        rw [PDE.neumannCosProj_eq_sum]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc1',
          zero_smul, add_zero]
        rfl
      let w_low : E := (-(c₀ / π ^ 2)) • e₀ + (c₂ * (1 + 4 * π ^ 2) / (3 * π ^ 2)) • e₂ +
        (c₃ * (1 + 9 * π ^ 2) / (8 * π ^ 2)) • e₃
      have hw_low_eq : w_low - (1 + π ^ 2) • R w_low = P₃ y := by
        have hR0 : R e₀ = e₀ := by
          simpa [R, e₀] using PDE.neumannResolventCLM_neumannCosMode 1 one_pos 0
        have hR2 : R e₂ = (1 + ((2 : ℝ) * π / 1) ^ 2)⁻¹ • e₂ :=
          PDE.neumannResolventCLM_neumannCosMode 1 one_pos 2
        have hR3 : R e₃ = (1 + ((3 : ℝ) * π / 1) ^ 2)⁻¹ • e₃ :=
          PDE.neumannResolventCLM_neumannCosMode 1 one_pos 3
        dsimp [w_low]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hR0, hR2, hR3, hP3_y]
        have h4p : 1 + 4 * π ^ 2 ≠ 0 := by positivity
        have h9p : 1 + 9 * π ^ 2 ≠ 0 := by positivity
        have h4p' : 1 + ((2 : ℝ) * π / 1) ^ 2 = 1 + 4 * π ^ 2 := by ring
        have h9p' : 1 + ((3 : ℝ) * π / 1) ^ 2 = 1 + 9 * π ^ 2 := by ring
        rw [h4p', h9p']; ext x
        change -(c₀ / π ^ 2) * e₀ x + c₂ * (1 + 4 * π ^ 2) / (3 * π ^ 2) * e₂ x +
            c₃ * (1 + 9 * π ^ 2) / (8 * π ^ 2) * e₃ x -
          (1 + π ^ 2) * (-(c₀ / π ^ 2) * e₀ x +
            c₂ * (1 + 4 * π ^ 2) / (3 * π ^ 2) * ((1 + 4 * π ^ 2)⁻¹ * e₂ x) +
            c₃ * (1 + 9 * π ^ 2) / (8 * π ^ 2) * ((1 + 9 * π ^ 2)⁻¹ * e₃ x)) =
          c₀ * e₀ x + c₂ * e₂ x + c₃ * e₃ x
        field_simp [Real.pi_ne_zero, h4p, h9p]; ring
      let w := w_low + w_high
      refine ⟨-((1 + π ^ 2) • w), ?_⟩
      have hw_tot : w - (1 + π ^ 2) • R w = y := by
        dsimp [w]; rw [map_add, smul_add]
        have hsp : w_low + w_high - ((1 + π ^ 2) • R w_low + (1 + π ^ 2) • R w_high) =
            (w_low - (1 + π ^ 2) • R w_low) + (w_high - T w_high) := by rw [hTw_eq]; abel
        rw [hsp, hw_low_eq, hw_high_eq]; dsimp [y_high, Q₃]
        rw [sub_apply, ContinuousLinearMap.id_apply]; abel
      rw [map_neg, map_smul]; ext x
      have hx := congrArg (fun f : E ↦ f x) hw_tot
      change w x - (1 + π ^ 2) * (R w) x = y x at hx
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
      change -((1 + π ^ 2) * ((R w) x - μ₀ * w x)) = y x
      dsimp [μ₀]; field_simp [h1pi2_pos.ne']; linarith
    · rintro ⟨g, rfl⟩
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
      dsimp [ℓ₀, R, μ₀]
      rw [PDE.neumannCosCoeff_neumannResolventCLM]
      have h1 : (1 + (((1 : ℕ) : ℝ) * π / 1) ^ 2)⁻¹ = 1 / (1 + π ^ 2) := by
        norm_num
      rw [h1, sub_self]
  have huniq : ∃! β : E →L[ℝ] ℝ,
      LinearMap.ker (β : E →ₗ[ℝ] ℝ) = (R - μ₀ • ContinuousLinearMap.id ℝ E).range ∧ β v₀ = 1 := by
    refine ⟨ℓ₀, ⟨hrange_ker, hℓ₀_v₀⟩, fun β ⟨hβ_ker, hβ_v⟩ ↦ ?_⟩
    ext g
    have hg_mem : g - (ℓ₀ g) • v₀ ∈ LinearMap.ker (β : E →ₗ[ℝ] ℝ) := by
      rw [hβ_ker, ← hrange_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul,
        hℓ₀_v₀, smul_eq_mul, mul_one, sub_self]
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, hβ_v, smul_eq_mul,
      mul_one, sub_eq_zero] at hg_mem
  obtain ⟨_, hcoker, hriesz⟩ :=
    (Bifurcation.isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual
      (R - μ₀ • ContinuousLinearMap.id ℝ E) v₀).mpr huniq
  exact Bifurcation.IsCrandallRabinowitzAt.of_spectral_family R
    ((hN_cd.contDiffAt (x := (μ₀, 0))).of_le (by simp))
    (Filter.Eventually.of_forall fun μ ↦ by simp [N])
    (Filter.Eventually.of_forall hN_d0) hv₀_ne hker hcoker hriesz

/-- **Counterexample to the printed `σ`-omitted energy inequality `(15)`**
(`main.tex` line 569 & Appendix A line 1054): without the leading factor `σ` in front of
`u₁ (2 - u₂)`, inequality `(15)` does not hold for all nonnegative solutions `(u, v)` of
`IsNeumannSteadyState`. -/
theorem not_forall_steadyState_energy_without_sigma :
    ¬ ∀ (σ η α β γ d L : ℝ) (u v : ℝ → ℝ),
      0 < σ → 0 < η → 4 * η < σ → 0 < α → 0 < β → 1 < γ → 0 < d → 0 < L →
      IsNeumannSteadyState σ η α β γ d L u v →
      (∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) →
      let uBar := (∫ y in (0 : ℝ)..L, u y) / L
      let vBar := (∫ y in (0 : ℝ)..L, v y) / L
      ∫ x in (0 : ℝ)..L, deriv u x ^ 2 ≤
        (axialRoot₁ σ η / (2 * α) + axialRoot₁ σ η * (2 - axialRoot₂ σ η)) *
            (∫ x in (0 : ℝ)..L, (u x - uBar) ^ 2) +
          axialRoot₁ σ η / (2 * α) * (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2) := by
  intro hall
  let E := C(Icc (0 : ℝ) 1, ℝ)
  let R := PDE.neumannResolventCLM 1 one_pos
  let μ₀ : ℝ := 1 / (1 + π ^ 2)
  let v₀ : E := PDE.neumannCosMode 1 1
  let N : ℝ × E → E := fun p ↦ -(9 * (1 - p.1)) • R (p.2 ^ 3)
  let F : ℝ × E → E := fun p ↦ (R - p.1 • ContinuousLinearMap.id ℝ E) p.2 + N p
  have hcr : Bifurcation.IsCrandallRabinowitzAt F μ₀ v₀ := resolvent_cram_simple_at_mode1
  have hF_cd : ContDiffOn ℝ ((1 : ℕ∞) + 1) F univ := by
    have hmul : ContDiff ℝ ⊤ (fun p : E × E ↦ p.1 * p.2) :=
      (ContinuousLinearMap.mul ℝ E).isBoundedBilinearMap.contDiff
    have hsq : ContDiff ℝ ⊤ (fun w : E ↦ w * w) := hmul.comp (contDiff_id.prodMk contDiff_id)
    have hcube : ContDiff ℝ ⊤ (fun w : E ↦ w ^ 3) := by
      rw [show (fun w : E ↦ w ^ 3) = fun w ↦ w * (w * w) from funext fun w ↦ by ring]
      exact hmul.comp (contDiff_id.prodMk hsq)
    have hlin_eq : (fun p : ℝ × E ↦ (R - p.1 • ContinuousLinearMap.id ℝ E) p.2) =
        fun p ↦ R p.2 - p.1 • p.2 := funext fun p ↦ by
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    have hlin : ContDiff ℝ ⊤ (fun p : ℝ × E ↦ (R - p.1 • ContinuousLinearMap.id ℝ E) p.2) := by
      have hsub : ContDiff ℝ ⊤ (fun p : ℝ × E ↦ R p.2 - p.1 • p.2) :=
        (R.contDiff.comp contDiff_snd).sub (contDiff_fst.smul contDiff_snd)
      rwa [hlin_eq]
    have hN : ContDiff ℝ ⊤ N :=
      ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).neg).smul
        (R.contDiff.comp (hcube.comp contDiff_snd))
    exact (hlin.add hN).contDiffOn.of_le (by simp)
  obtain ⟨_, ε, _, μ, z, _, _, hε, _, _, _, hμ0, hz0, hμ_cd, hz_cd, _, hne, hbr, _⟩ :=
    Bifurcation.exists_crandallRabinowitz_branch_of_simple isOpen_univ (mem_univ _) le_rfl
      hF_cd hcr
  let state : ℝ → E := fun s ↦ s • v₀ + s • (z s : E)
  have hIoo_nhds : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩
  have hμ_cont : ContinuousAt μ 0 := hμ_cd.continuousOn.continuousAt hIoo_nhds
  have hst_cont : ContinuousAt state 0 :=
    ((continuousAt_id.smul continuousAt_const).add (continuousAt_id.smul
      (continuous_subtype_val.continuousAt.comp (hz_cd.continuousOn.continuousAt hIoo_nhds))))
  have hμ0_mem : μ 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [hμ0]; refine ⟨by dsimp [μ₀]; positivity, ?_⟩
    dsimp [μ₀]; rw [div_lt_one (by positivity)]; linarith [sq_pos_of_pos Real.pi_pos]
  have hev_μ : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < μ s ∧ μ s < 1 :=
    hμ_cont.eventually (isOpen_Ioo.mem_nhds hμ0_mem)
  have hev_norm : ∀ᶠ s in 𝓝 (0 : ℝ), ‖state s‖ < 1 / 6 := by
    have hst_t : Tendsto state (𝓝 0) (𝓝 0) := by simpa [state, hz0] using hst_cont.tendsto
    simpa using hst_t.eventually (Metric.ball_mem_nhds (0 : E) (by norm_num))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hev_μ.and (hev_norm.and hIoo_nhds))
  let s₀ := δ / 2
  have hs₀_pos : 0 < s₀ := half_pos hδ_pos
  have hs₀_dist : dist s₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]; dsimp [s₀]; linarith
  obtain ⟨⟨hμs_pos, hμs_lt⟩, hnorm_lt, hs₀_mem⟩ := hδ_ball hs₀_dist
  have hw_ne : state s₀ ≠ 0 := hne s₀ hs₀_mem hs₀_pos.ne'
  have hFs0 : F (μ s₀, state s₀) = 0 := (hbr s₀ hs₀_mem).2
  set μs := μ s₀; set wE := state s₀; set κ := μs⁻¹ - 1
  have hκ_pos : 0 < κ := by dsimp [κ]; rwa [sub_pos, one_lt_inv₀ hμs_pos]
  let gE : E := (1 + κ) • wE - (9 * κ) • wE ^ 3
  have hw_eq_Rg : ∀ x : Icc (0 : ℝ) 1, R gE x = wE x := fun x ↦ by
    have hx := congrArg (fun f : E ↦ f x) hFs0
    dsimp [F, N] at hx
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hx
    change (R wE) x - μs * wE x + -(9 * (1 - μs)) * (R (wE ^ 3)) x = 0 at hx
    dsimp [gE]; rw [map_sub, map_smul, map_smul]
    change (1 + κ) * (R wE) x - 9 * κ * (R (wE ^ 3)) x = wE x
    dsimp [κ]; field_simp [hμs_pos.ne'] at hx ⊢; linarith
  let w : ℝ → ℝ := PDE.intervalNeumannResolvent 1 (Set.IccExtend zero_le_one gE)
  let u : ℝ → ℝ := fun x ↦ 1 / 3 + w x
  let σ : ℝ := 9 * κ; let η : ℝ := 2 * κ
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h4η : 4 * η < σ := by dsimp [σ, η]; linarith
  have hg_cont : ContinuousOn (Set.IccExtend zero_le_one gE) (Icc 0 1) :=
    (gE.continuous.Icc_extend' (h := zero_le_one)).continuousOn
  have hw_c2 : ContDiffOn ℝ 2 w (Icc 0 1) := PDE.contDiffOn_intervalNeumannResolvent one_pos hg_cont
  obtain ⟨happly, _, _, _, _, _, hw0_bc, hw1_bc, _⟩ := PDE.neumannResolventCLM_ode 1 one_pos gE
  have hw_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1), w x = wE ⟨x, hx⟩ := fun x hx ↦
    (happly x hx).symm.trans (hw_eq_Rg ⟨x, hx⟩)
  have hu_pos_on : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x := fun x hx ↦ by
    have hbd : |w x| < 1 / 6 := by
      rw [hw_val x hx]; exact (wE.norm_coe_le_norm ⟨x, hx⟩).trans_lt hnorm_lt
    rw [abs_lt] at hbd; dsimp [u]; linarith
  have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 1) := contDiffOn_const.add hw_c2
  have hu_bc := PDE.derivWithin_Icc_eq_zero_of_hasDerivWithinAt one_pos (w := u)
    (hw0_bc.const_add (1 / 3)) (hw1_bc.const_add (1 / 3))
  have hsol : IsNeumannSteadyState σ η 1 1 2 1 1 u (fun _ ↦ 0) :=
    { u_c2 := hu_c2, v_c2 := contDiffOn_const
      u_eq := fun x hx ↦ by
        have hx_icc := Ioo_subset_Icc_self hx
        have hsub_dd := PDE.sub_deriv_deriv_intervalNeumannResolvent one_pos hg_cont hx
        have hd1 : deriv u = deriv w := funext fun _ ↦ deriv_const_add (1 / 3)
        rw [hd1, reactionF₁_apply]
        have hg_at : Set.IccExtend zero_le_one gE x = (1 + κ) * w x - 9 * κ * w x ^ 3 := by
          rw [Set.IccExtend_of_mem zero_le_one gE hx_icc]
          change (1 + κ) * wE ⟨x, hx_icc⟩ - 9 * κ * (wE ⟨x, hx_icc⟩) ^ 3 = _
          rw [← hw_val x hx_icc]
        rw [hg_at] at hsub_dd; dsimp [u, σ, η]
        simp only [mul_zero, zero_div, sub_zero]; linarith
      v_eq := fun _ _ ↦ by simp [reactionF₂_apply]
      u_neumann := hu_bc, v_neumann := by simp }
  have hdisc_eq : Real.sqrt (σ ^ 2 - 4 * σ * η) = 3 * κ := by
    rw [show σ ^ 2 - 4 * σ * η = (3 * κ) ^ 2 by dsimp [σ, η]; ring, Real.sqrt_sq (by positivity)]
  have hu1_eq : axialRoot₁ σ η = 2 / 3 := by
    rw [axialRoot₁_def, hdisc_eq]; dsimp [σ]; field_simp [hκ_pos.ne']; ring
  have hu2_eq : axialRoot₂ σ η = 1 / 3 := by
    rw [axialRoot₂_def, hdisc_eq]; dsimp [σ]; field_simp [hκ_pos.ne']; ring
  have hu_nonconst : ∃ x₀ ∈ Icc (0 : ℝ) 1, u x₀ ≠ u 0 := by
    by_contra hconst; push Not at hconst
    have hw_const : ∀ x : Icc (0 : ℝ) 1, wE x = w 0 := fun x ↦ by
      have hx := hconst x.1 x.2; dsimp [u] at hx; rw [← hw_val x.1 x.2]; linarith
    have hw0_ne : w 0 ≠ 0 := fun hw0 ↦ hw_ne (by ext x; rw [hw_const x, hw0]; rfl)
    have hw0_lt : |w 0| < 1 / 6 := by
      rw [hw_val 0 (left_mem_Icc.mpr zero_le_one)]
      exact (wE.norm_coe_le_norm ⟨0, left_mem_Icc.mpr zero_le_one⟩).trans_lt hnorm_lt
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hd1 : deriv u =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf] with y hy
      have hy_ev : u =ᶠ[𝓝 y] fun _ ↦ u 0 :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun z hz ↦
          hconst z (Ioo_subset_Icc_self hz)
      rw [hy_ev.deriv_eq, deriv_const]
    have hdd0 : deriv (deriv u) (1 / 2) = 0 := by rw [hd1.deriv_eq, deriv_const]
    have hueq := hsol.u_eq (1 / 2) hhalf
    rw [hdd0, zero_add, reactionF₁_apply, hconst (1 / 2) (by norm_num)] at hueq
    simp only [mul_zero, zero_div, sub_zero] at hueq; dsimp [u, σ, η] at hueq
    have h9sq : 1 - 9 * w 0 ^ 2 = 0 :=
      (mul_eq_zero.mp (show (κ * w 0) * (1 - 9 * w 0 ^ 2) = 0 by linarith)).resolve_left
        (mul_ne_zero hκ_pos.ne' hw0_ne)
    have hsq_bd : w 0 ^ 2 < (1 / 6 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hw0_lt (abs_nonneg _) two_ne_zero
    linarith
  obtain ⟨hu_cont, hu'_cont, _, hu_int, _, _⟩ := neumann_c2_calculus one_pos hu_c2 hu_bc
  set uBar := (∫ y in (0 : ℝ)..1, u y) / 1
  have hpw := PDE.interval_neumann_poincare_wirtinger_of_continuousOn_deriv one_pos
    hu_cont hu'_cont (fun x hx ↦ (hu_int x hx).2.2.1)
  rw [sub_zero, ← integral_deriv_sq_eq_derivWithin_sq one_pos u] at hpw
  have hgrad_pos : 0 < ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
    rcases (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg (deriv u _)).eq_or_lt
      with h0 | hp
    · exfalso
      rw [integral_deriv_sq_eq_derivWithin_sq one_pos u] at h0
      have hc := PDE.eq_const_of_integral_deriv_sq_eq_zero_of_continuousOn_deriv one_pos
        hu_cont hu'_cont (fun x hx ↦ (hu_int x hx).2.2.1) h0.symm
      obtain ⟨x₀, hx₀, hne₀⟩ := hu_nonconst
      exact hne₀ ((hc x₀ hx₀).trans (hc 0 (left_mem_Icc.mpr zero_le_one)).symm)
    · exact hp
  have hpw' : ∫ x in (0 : ℝ)..1, (u x - uBar) ^ 2 <
      (1 / 9) * ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
    refine hpw.trans_lt (mul_lt_mul_of_pos_right ?_ hgrad_pos)
    rw [div_pow, one_pow, div_lt_div_iff₀ (pow_pos Real.pi_pos 2) (by norm_num : (0 : ℝ) < 9)]
    nlinarith [Real.pi_gt_three]
  have hbad := hall σ η 1 1 2 1 1 u (fun _ ↦ 0) hσ_pos hη_pos h4η one_pos one_pos one_lt_two
    one_pos one_pos hsol (fun x hx ↦ ⟨hu_pos_on x hx, le_rfl⟩)
  dsimp only at hbad; rw [hu1_eq, hu2_eq] at hbad
  have hv_zero : ∫ _ in (0 : ℝ)..1, ((0 : ℝ) - (∫ _ in (0 : ℝ)..1, (0 : ℝ)) / 1) ^ 2 = 0 := by simp
  rw [hv_zero, mul_zero, add_zero] at hbad; linarith

/-! ### 4. Theorem 5 & Remark 1: Nonexistence of Non-Constant Steady States (§3.3.1) -/

/-- **Theorem 5 — Constancy of nonnegative Neumann steady states when `d^* < min(1, d)`**
(`\label{prop6}`, `main.tex` lines 532–584): if
`nonexistenceThresholdDStar σ η α β γ L < min 1 d`, then every nonnegative classical steady state
`(u, v)` of `IsNeumannSteadyState` is spatially constant on `[0, L]`. -/
theorem eq_const_of_isNeumannSteadyState_of_dStar_lt {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ) (hd : 0 < d)
    (hL : 0 < L) (hdStar : nonexistenceThresholdDStar σ η α β γ L < min 1 d)
    {u v : ℝ → ℝ} (hsol : IsNeumannSteadyState σ η α β γ d L u v)
    (hnn : ∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) :
    ∀ x ∈ Icc 0 L, u x = u 0 ∧ v x = v 0 := by
  obtain ⟨hσ_pos, _, hu2_half, hu1_half, _, _, _⟩ := allee_roots_and_cubic hη hσ
  have hγ_pos : 0 < γ := by linarith
  have hu1_pos : 0 < axialRoot₁ σ η := by linarith
  have h2_u2 : 0 < 2 - axialRoot₂ σ η := by linarith
  have hA_pos : 0 < nonexistenceConstA σ η α β γ := by rw [nonexistenceConstA_apply]; positivity
  have hB_pos : 0 < nonexistenceConstB σ η α β γ := by
    rw [nonexistenceConstB_apply]; have : 0 < γ - 1 := by linarith
    positivity
  have he_u := steadyState_prey_energy_le hη hσ hα hβ hd hL hsol hnn
  have he_v := steadyState_predator_energy_le hα hβ hγ hd hL hsol hnn
  dsimp only at he_u he_v
  set uBar := (∫ y in (0 : ℝ)..L, u y) / L; set vBar := (∫ y in (0 : ℝ)..L, v y) / L
  set Eu := ∫ x in (0 : ℝ)..L, deriv u x ^ 2; set Ev := ∫ x in (0 : ℝ)..L, deriv v x ^ 2
  have hEu_nn : 0 ≤ Eu := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hEv_nn : 0 ≤ Ev := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hsum_le : Eu + d * Ev ≤
      nonexistenceConstA σ η α β γ * (∫ x in (0 : ℝ)..L, (u x - uBar) ^ 2) +
        nonexistenceConstB σ η α β γ * (∫ x in (0 : ℝ)..L, (v x - vBar) ^ 2) := by
    rw [nonexistenceConstA_apply, nonexistenceConstB_apply]; linarith
  obtain ⟨hu_cont, hu'_cont, _, hu_int, _, _⟩ := neumann_c2_calculus hL hsol.u_c2 hsol.u_neumann
  obtain ⟨hv_cont, hv'_cont, _, hv_int, _, _⟩ := neumann_c2_calculus hL hsol.v_c2 hsol.v_neumann
  have hpw_u := PDE.interval_neumann_poincare_wirtinger_of_continuousOn_deriv hL
    hu_cont hu'_cont (fun x hx ↦ (hu_int x hx).2.2.1)
  have hpw_v := PDE.interval_neumann_poincare_wirtinger_of_continuousOn_deriv hL
    hv_cont hv'_cont (fun x hx ↦ (hv_int x hx).2.2.1)
  rw [sub_zero, ← integral_deriv_sq_eq_derivWithin_sq hL u] at hpw_u
  rw [sub_zero, ← integral_deriv_sq_eq_derivWithin_sq hL v] at hpw_v
  have hk1_inv : (L / π) ^ 2 = 1 / neumannEigenvalue L 1 := by
    rw [neumannEigenvalue_apply]; field_simp [hL.ne', Real.pi_ne_zero]; ring
  rw [hk1_inv] at hpw_u hpw_v
  set M := max (nonexistenceConstA σ η α β γ) (nonexistenceConstB σ η α β γ)
  have hA_le : nonexistenceConstA σ η α β γ ≤ M := le_max_left _ _
  have hB_le : nonexistenceConstB σ η α β γ ≤ M := le_max_right _ _
  have hd_ub : Eu + d * Ev ≤ nonexistenceThresholdDStar σ η α β γ L * (Eu + Ev) := by
    have h1 := mul_le_mul hA_le hpw_u
      (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _) (hA_pos.le.trans hA_le)
    have h2 := mul_le_mul hB_le hpw_v
      (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _) (hB_pos.le.trans hB_le)
    rw [nonexistenceThresholdDStar_def]
    exact (hsum_le.trans (add_le_add h1 h2)).trans_eq (by ring)
  have hd_lb : min 1 d * (Eu + Ev) ≤ Eu + d * Ev := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left 1 d) hEu_nn,
      mul_le_mul_of_nonneg_right (min_le_right 1 d) hEv_nn]
  have hEu0 : ∫ x in (0 : ℝ)..L, derivWithin u (Icc 0 L) x ^ 2 = 0 := by
    rw [← integral_deriv_sq_eq_derivWithin_sq hL u]; nlinarith
  have hEv0 : ∫ x in (0 : ℝ)..L, derivWithin v (Icc 0 L) x ^ 2 = 0 := by
    rw [← integral_deriv_sq_eq_derivWithin_sq hL v]; nlinarith
  have hu_c := PDE.eq_const_of_integral_deriv_sq_eq_zero_of_continuousOn_deriv hL
    hu_cont hu'_cont (fun x hx ↦ (hu_int x hx).2.2.1) hEu0
  have hv_c := PDE.eq_const_of_integral_deriv_sq_eq_zero_of_continuousOn_deriv hL
    hv_cont hv'_cont (fun x hx ↦ (hv_int x hx).2.2.1) hEv0
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  exact fun x hx ↦ ⟨(hu_c x hx).trans (hu_c 0 h0_mem).symm, (hv_c x hx).trans (hv_c 0 h0_mem).symm⟩

/-- **Theorem 5 — Nonexistence of non-constant steady states on `(d^*, 1)`**
(`\label{prop6}`, `main.tex` lines 532–535): for
`d ∈ Ioo (nonexistenceThresholdDStar σ η α β γ L) 1`, no non-constant nonnegative classical steady
state of `IsNeumannSteadyState` exists. -/
theorem not_exists_nonconstant_neumannSteadyState_of_mem_Ioo {σ η α β γ d L : ℝ}
    (hη : 0 < η) (hσ : 4 * η < σ) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ) (hL : 0 < L)
    (hd : d ∈ Ioo (nonexistenceThresholdDStar σ η α β γ L) 1) :
    ¬ ∃ u v : ℝ → ℝ, IsNeumannSteadyState σ η α β γ d L u v ∧
      (∀ x ∈ Icc 0 L, 0 ≤ u x ∧ 0 ≤ v x) ∧
      (∃ x ∈ Icc 0 L, u x ≠ u 0 ∨ v x ≠ v 0) := by
  rintro ⟨u, v, hsol, hnn, x, hx, hne⟩
  obtain ⟨_, _, hu2_half, hu1_half, _, _, _⟩ := allee_roots_and_cubic hη hσ
  have hu1_pos : 0 < axialRoot₁ σ η := by linarith
  have h2_u2 : 0 < 2 - axialRoot₂ σ η := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hk1_pos : 0 < neumannEigenvalue L 1 := by rw [neumannEigenvalue_apply]; positivity
  have hdStar_pos : 0 < nonexistenceThresholdDStar σ η α β γ L := by
    rw [nonexistenceThresholdDStar_def]
    refine div_pos (lt_of_lt_of_le ?_ (le_max_left _ _)) hk1_pos
    rw [nonexistenceConstA_apply]; positivity
  obtain ⟨hu_eq, hv_eq⟩ := eq_const_of_isNeumannSteadyState_of_dStar_lt hη hσ hα hβ hγ
    (lt_trans hdStar_pos hd.1) hL (lt_min (lt_trans hd.1 hd.2) hd.1) hsol hnn x hx
  exact hne.elim (fun h ↦ h hu_eq) (fun h ↦ h hv_eq)

/-- **Remark 1 — Non-vacuity rational parameter witness** (`main.tex` lines 585–588):
at `σ = 3 / 2`, `η = 1 / 10`, `α = 1 / 5`, `β = 12 / 5`, `γ = 13 / 10`, `L = 1`, all standing
hypotheses hold and `0 < d^* < 1`, so the nonexistence interval `(d^*, 1)` of Theorem 5 is
nonempty. -/
theorem remark1_nonexistenceThresholdDStar_lt_one :
    0 < (1 / 10 : ℝ) ∧ 4 * (1 / 10 : ℝ) < 3 / 2 ∧ 0 < (1 / 5 : ℝ) ∧ 0 < (12 / 5 : ℝ) ∧
      1 < (13 / 10 : ℝ) ∧ 0 < (1 : ℝ) ∧
      0 < nonexistenceThresholdDStar (3 / 2) (1 / 10) (1 / 5) (12 / 5) (13 / 10) 1 ∧
      nonexistenceThresholdDStar (3 / 2) (1 / 10) (1 / 5) (12 / 5) (13 / 10) 1 < 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [nonexistenceThresholdDStar_def, neumannEigenvalue_apply]
    obtain ⟨_, _, hu2_half, hu1_half, _, _, _⟩ :=
      allee_roots_and_cubic (σ := 3 / 2) (η := 1 / 10) (by norm_num) (by norm_num)
    have hu1_pos : (0 : ℝ) < axialRoot₁ (3 / 2) (1 / 10) := by linarith
    have h2_u2 : (0 : ℝ) < 2 - axialRoot₂ (3 / 2) (1 / 10) := by linarith
    refine div_pos (lt_of_lt_of_le ?_ (le_max_left _ _)) (by positivity)
    rw [nonexistenceConstA_apply]; positivity
  · rw [nonexistenceThresholdDStar_def, neumannEigenvalue_apply, Nat.cast_one, one_mul, div_one]
    have hs_lt : Real.sqrt ((3 / 2 : ℝ) ^ 2 - 4 * (3 / 2) * (1 / 10)) < 13 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs_gt : (6 / 5 : ℝ) < Real.sqrt ((3 / 2 : ℝ) ^ 2 - 4 * (3 / 2) * (1 / 10)) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hu1_lt : axialRoot₁ (3 / 2) (1 / 10) < 14 / 15 := by rw [axialRoot₁_def]; linarith
    have hu2_gt : (1 / 15 : ℝ) < axialRoot₂ (3 / 2) (1 / 10) := by rw [axialRoot₂_def]; linarith
    have hu1_pos : (0 : ℝ) < axialRoot₁ (3 / 2) (1 / 10) := by rw [axialRoot₁_def]; linarith
    have hA_lt : nonexistenceConstA (3 / 2) (1 / 10) (1 / 5) (12 / 5) (13 / 10) < 9 := by
      rw [nonexistenceConstA_apply]; norm_num at *; nlinarith
    have hB_lt : nonexistenceConstB (3 / 2) (1 / 10) (1 / 5) (12 / 5) (13 / 10) < 9 := by
      rw [nonexistenceConstB_apply]; norm_num at *; nlinarith
    rw [div_lt_one (by positivity)]
    exact (max_lt hA_lt hB_lt).trans (by nlinarith [Real.pi_gt_three])

end Papers.arxiv_2302_02582
