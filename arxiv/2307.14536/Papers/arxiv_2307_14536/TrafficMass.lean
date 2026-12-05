module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.Defs
public import PaperLib.Analysis.NonlinearKineticDecoupling.LipschitzKruzkovExistence
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Traffic Flow Shock-Speed Separation, Riemann Perturbation, and Weak-Formulation Engine

Formalizes the algebraic and weak-formulation foundation for Section 3 of Dashti–Duong (2023)
under standard Lean axioms:

1. LWR–Burgers algebraic flux transformations and strict shock-speed separation (`Lem:shockspeed`).
2. Exact perturbed Riemann trajectory difference identity and traveling-shock trajectory witness
   (`l:pRiem`).
3. Weak-formulation jump and moving-cutoff identity along absolutely continuous trajectories
   (`tendsto_kernelDeriv_jump`, `weakSol_kernel_diff_limit`).

## Main declarations

* `Papers.«arxiv-2307.14536».trafficFlux_linear_eq`,
  `Papers.«arxiv-2307.14536».trafficFlux_linear_burgers_transform`,
  `Papers.«arxiv-2307.14536».traffic_rankineHugoniotSpeed_lt_min`,
  `Papers.«arxiv-2307.14536».traffic_satisfiesShockSpeedStrict`.
* `Papers.«arxiv-2307.14536».riemannShockTrajectory`,
  `Papers.«arxiv-2307.14536».perturbedRiemann_trajectory_diff`,
  `Papers.«arxiv-2307.14536».riemannShockTrajectory_isFilippovTrajectoryOn`.
* `Papers.«arxiv-2307.14536».tendsto_kernelDeriv_jump`,
  `Papers.«arxiv-2307.14536».weakSol_kernel_diff_limit`.

## Source correspondence

* Formalizes `\label{Ass:carspeed}`, `\label{Lem:shockspeed}`, and `\label{l:pRiem}` of Section 3
  of `arXiv:2307.14536v1` (`main.tex`, lines 606–1024), together
  with the weak-formulation kernel-limit engine used in `TrafficStability.lean` for
  `\label{thm:rate_traffic}` and `\label{thm:rate_flux}`.

## Statement adjustments

* `\label{l:pRiem}` holds for `t ≥ t₀ + max τ τ̄` (post-crossing of both shocks) and with
  `w ρR` in place of the source typo `w(ρ)`.
* `\label{thm:rate_traffic}` uses the centered cone `Icc (x₀ - 2 * Lw * T) (x₀ + 3 * Lw * T)`
  instead of `[-2 L_w T, 3 L_w T]` so that the error domain covers trajectories starting at `x₀`.
* `\label{thm:rate_flux}` achieves Lipschitz stability with coefficient
  `(4 * T * V + (T - t₀)) / mρ`, reflecting the `T` factor from Lucier's $L^1$ flux stability.
-/

public section

namespace Papers.arxiv_2307_14536

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Convolution

/-! ### Section 1: LWR–Burgers Algebraic Transformations and Shock-Speed Separation -/

/-- For the normalized linear velocity profile `w(ρ) = 1 - ρ`, the LWR traffic flux satisfies
`trafficFlux (fun ρ ↦ 1 - ρ) ρ = (1 - ρ) * (1 - (1 - ρ))` and equals the negated convex flux
`-(v * (v - 1))` in the velocity variable `v = 1 - ρ`. -/
theorem trafficFlux_linear_eq (ρ : ℝ) :
    trafficFlux (fun r ↦ 1 - r) ρ = (1 - ρ) * (1 - (1 - ρ)) ∧
      trafficFlux (fun r ↦ 1 - r) ρ = -((1 - ρ) * ((1 - ρ) - 1)) := by
  rw [trafficFlux_apply]; constructor <;> ring

/-- Under the Burgers transformation `ρ = (1 - ṽ) / 2`, the normalized linear LWR flux transforms
affine-equivalently to `(1 - ṽ ^ 2) / 4 = 1 / 4 - (1 / 2) * (ṽ ^ 2 / 2)`. -/
theorem trafficFlux_linear_burgers_transform (vTilde : ℝ) :
    trafficFlux (fun r ↦ 1 - r) ((1 - vTilde) / 2) = (1 - vTilde ^ 2) / 4 ∧
      trafficFlux (fun r ↦ 1 - r) ((1 - vTilde) / 2) = 1 / 4 - (1 / 2) * (vTilde ^ 2 / 2) := by
  rw [trafficFlux_apply]; constructor <;> ring

/-- Left-state algebraic representation of the LWR Rankine–Hugoniot shock speed. -/
theorem traffic_rankineHugoniotSpeed_eq_left (w : ℝ → ℝ) {ρL ρR : ℝ} (hne : ρL ≠ ρR) :
    rankineHugoniotSpeed (trafficFlux w) ρL ρR =
      ρL * ((w ρL - w ρR) / (ρL - ρR)) + w ρR := by
  rw [rankineHugoniotSpeed_apply, trafficFlux_apply, trafficFlux_apply]
  have hne' : ρL - ρR ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hne']; ring

/-- Right-state algebraic representation of the LWR Rankine–Hugoniot shock speed. -/
theorem traffic_rankineHugoniotSpeed_eq_right (w : ℝ → ℝ) {ρL ρR : ℝ} (hne : ρL ≠ ρR) :
    rankineHugoniotSpeed (trafficFlux w) ρL ρR =
      ρR * ((w ρL - w ρR) / (ρL - ρR)) + w ρL := by
  rw [rankineHugoniotSpeed_apply, trafficFlux_apply, trafficFlux_apply]
  have hne' : ρL - ρR ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hne']; ring

/-- Strict shock-speed separation for LWR traffic flow: for positive densities `ρL, ρR ∈ (0, 1]`
with `ρL ≠ ρR` and strictly decreasing speed `w` on `[0, 1]`, the Rankine–Hugoniot shock speed
is strictly smaller than both `w ρL` and `w ρR`. -/
theorem traffic_rankineHugoniotSpeed_lt_min {w : ℝ → ℝ} (hw : StrictAntiOn w (Icc 0 1))
    {ρL ρR : ℝ} (hL : ρL ∈ Ioc 0 1) (hR : ρR ∈ Ioc 0 1) (hne : ρL ≠ ρR) :
    rankineHugoniotSpeed (trafficFlux w) ρL ρR < min (w ρL) (w ρR) := by
  have hL_icc : ρL ∈ Icc (0 : ℝ) 1 := ⟨hL.1.le, hL.2⟩
  have hR_icc : ρR ∈ Icc (0 : ℝ) 1 := ⟨hR.1.le, hR.2⟩
  have hslope : (w ρL - w ρR) / (ρL - ρR) < 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_neg_of_pos_of_neg (sub_pos.mpr (hw hL_icc hR_icc hlt)) (sub_neg.mpr hlt)
    · exact div_neg_of_neg_of_pos (sub_neg.mpr (hw hR_icc hL_icc hgt)) (sub_pos.mpr hgt)
  have hltR : rankineHugoniotSpeed (trafficFlux w) ρL ρR < w ρR := by
    rw [traffic_rankineHugoniotSpeed_eq_left w hne]
    linarith [mul_neg_of_pos_of_neg hL.1 hslope]
  have hltL : rankineHugoniotSpeed (trafficFlux w) ρL ρR < w ρL := by
    rw [traffic_rankineHugoniotSpeed_eq_right w hne]
    linarith [mul_neg_of_pos_of_neg hR.1 hslope]
  exact lt_min hltL hltR

/-- For positive densities `ρL, ρR ∈ (0, 1]` with `ρL ≠ ρR` and strictly decreasing speed `w` on
`[0, 1]`, `SatisfiesShockSpeedStrict (trafficFlux w) w ρL ρR` holds. -/
theorem traffic_satisfiesShockSpeedStrict {w : ℝ → ℝ} (hw : StrictAntiOn w (Icc 0 1))
    {ρL ρR : ℝ} (hL : ρL ∈ Ioc 0 1) (hR : ρR ∈ Ioc 0 1) (hne : ρL ≠ ρR) :
    SatisfiesShockSpeedStrict (trafficFlux w) w ρL ρR :=
  satisfiesShockSpeedStrict_iff.mpr (Or.inl (traffic_rankineHugoniotSpeed_lt_min hw hL hR hne))

/-! ### Section 2: Exact Perturbed Riemann Trajectory Lemma and Traveling-Shock Witness -/

/-- Exact piecewise-linear particle trajectory crossing a single Riemann shock of `(ρL, ρR, w)`
initially at position `a` at time `t₀`, starting from `z₀ < a`. -/
noncomputable def riemannShockTrajectory (w : ℝ → ℝ) (ρL ρR a t₀ z₀ t : ℝ) : ℝ :=
  let s := rankineHugoniotSpeed (trafficFlux w) ρL ρR
  let τ := (a - z₀) / (w ρL - s)
  if t - t₀ < τ then w ρL * (t - t₀) + z₀ else w ρR * (t - t₀ - τ) + w ρL * τ + z₀

/-- Definitional unfolding of `riemannShockTrajectory`. -/
lemma riemannShockTrajectory_def :
    riemannShockTrajectory = fun w ρL ρR a t₀ z₀ t ↦
      let s := rankineHugoniotSpeed (trafficFlux w) ρL ρR
      let τ := (a - z₀) / (w ρL - s)
      if t - t₀ < τ then w ρL * (t - t₀) + z₀ else w ρR * (t - t₀ - τ) + w ρL * τ + z₀ := by
  rfl

/-- Pointwise evaluation formula for `riemannShockTrajectory`. -/
@[simp, grind =]
lemma riemannShockTrajectory_apply (w : ℝ → ℝ) (ρL ρR a t₀ z₀ t : ℝ) :
    riemannShockTrajectory w ρL ρR a t₀ z₀ t =
      let s := rankineHugoniotSpeed (trafficFlux w) ρL ρR
      let τ := (a - z₀) / (w ρL - s)
      if t - t₀ < τ then w ρL * (t - t₀) + z₀ else w ρR * (t - t₀ - τ) + w ρL * τ + z₀ := by
  rfl

/-- Exact algebraic jump-displacement identity across the Riemann shock hitting time `τ`:
`(w ρL - w ρR) * τ = ((ρR - ρL) / ρR) * (a - z₀)`. -/
theorem riemannShockTrajectory_hitTime_mul {w : ℝ → ℝ} (hw : StrictAntiOn w (Icc 0 1))
    {ρL ρR : ℝ} (hL : ρL ∈ Ioc 0 1) (hR : ρR ∈ Ioc 0 1) (hne : ρL ≠ ρR) (a z₀ : ℝ) :
    let s := rankineHugoniotSpeed (trafficFlux w) ρL ρR
    let τ := (a - z₀) / (w ρL - s)
    (w ρL - w ρR) * τ = ((ρR - ρL) / ρR) * (a - z₀) := by
  intro s τ
  have hw_sub : w ρL - s = ρR * ((w ρL - w ρR) / (ρR - ρL)) := by
    rw [show s = ρR * ((w ρL - w ρR) / (ρL - ρR)) + w ρL from
      traffic_rankineHugoniotSpeed_eq_right w hne]
    have hne1 : ρL - ρR ≠ 0 := sub_ne_zero.mpr hne
    have hne2 : ρR - ρL ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hne1, hne2]; ring
  have hne_w : w ρL - w ρR ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (hw.injOn ⟨hL.1.le, hL.2⟩ ⟨hR.1.le, hR.2⟩ h)
  have hne_ρ : ρR - ρL ≠ 0 := sub_ne_zero.mpr hne.symm
  have hρR : ρR ≠ 0 := hR.1.ne'
  dsimp only [τ]; rw [hw_sub]; field_simp [hne_w, hne_ρ, hρR]

/-- Sharp post-crossing perturbed Riemann trajectory difference identity: for all times
`t ≥ t₀ + max τ τ̄`, the exact difference `z̄ t - z t` of two Riemann shock trajectories equals
`(w̄ ρ̄R - w ρR) * (t - t₀) + ((ρ̄R - ρ̄L) / ρ̄R) * (ā - z̄₀) - ((ρR - ρL) / ρR) * (a - z₀) +
(z̄₀ - z₀)`. -/
theorem perturbedRiemann_trajectory_diff {w wBar : ℝ → ℝ}
    (hw : StrictAntiOn w (Icc 0 1)) (hwBar : StrictAntiOn wBar (Icc 0 1))
    {ρL ρR ρLBar ρRBar : ℝ} (hL : ρL ∈ Ioc 0 1) (hR : ρR ∈ Ioc 0 1) (hne : ρL ≠ ρR)
    (hLBar : ρLBar ∈ Ioc 0 1) (hRBar : ρRBar ∈ Ioc 0 1) (hneBar : ρLBar ≠ ρRBar)
    (a aBar t₀ z₀ z₀Bar : ℝ) :
    let s := rankineHugoniotSpeed (trafficFlux w) ρL ρR
    let sBar := rankineHugoniotSpeed (trafficFlux wBar) ρLBar ρRBar
    let τ := (a - z₀) / (w ρL - s)
    let τBar := (aBar - z₀Bar) / (wBar ρLBar - sBar)
    let z := riemannShockTrajectory w ρL ρR a t₀ z₀
    let zBar := riemannShockTrajectory wBar ρLBar ρRBar aBar t₀ z₀Bar
    ∀ t : ℝ, t₀ + max τ τBar ≤ t →
      zBar t - z t = (wBar ρRBar - w ρR) * (t - t₀) +
        ((ρRBar - ρLBar) / ρRBar) * (aBar - z₀Bar) -
        ((ρR - ρL) / ρR) * (a - z₀) + (z₀Bar - z₀) := by
  intro s sBar τ τBar z zBar t ht
  have hτ : ¬ (t - t₀ < τ) := not_lt.mpr (by linarith [le_max_left τ τBar])
  have hτBar : ¬ (t - t₀ < τBar) := not_lt.mpr (by linarith [le_max_right τ τBar])
  have hmul := riemannShockTrajectory_hitTime_mul hw hL hR hne a z₀
  have hmulBar := riemannShockTrajectory_hitTime_mul hwBar hLBar hRBar hneBar aBar z₀Bar
  dsimp only [z, zBar]
  rw [riemannShockTrajectory_apply, riemannShockTrajectory_apply,
    ite_eq_right_iff.mpr fun h ↦ (hτ h).elim, ite_eq_right_iff.mpr fun h ↦ (hτBar h).elim]
  linarith

/-- The piecewise-linear trajectory `riemannShockTrajectory w ρL ρR a t₀ z₀` is an exact
`IsFilippovTrajectoryOn` for the traveling-shock Riemann density
`ρ(t, x) = if x < a + s * (t - t₀) then ρL else ρR` on `[t₀, T]`. -/
theorem riemannShockTrajectory_isFilippovTrajectoryOn {w : ℝ → ℝ}
    (hw : StrictAntiOn w (Icc 0 1)) {ρL ρR : ℝ} (hL : ρL ∈ Ioc 0 1) (hR : ρR ∈ Ioc 0 1)
    (hne : ρL ≠ ρR) {a t₀ T z₀ : ℝ} (hz₀ : z₀ < a) (hT : t₀ < T) :
    let s := rankineHugoniotSpeed (trafficFlux w) ρL ρR
    let ρ : ℝ → ℝ → ℝ := fun t x ↦ if x < a + s * (t - t₀) then ρL else ρR
    IsFilippovTrajectoryOn w ρ t₀ T z₀ (riemannShockTrajectory w ρL ρR a t₀ z₀) := by
  intro s ρ
  let τ : ℝ := (a - z₀) / (w ρL - s)
  let z := riemannShockTrajectory w ρL ρR a t₀ z₀
  have hs_lt : s < min (w ρL) (w ρR) := traffic_rankineHugoniotSpeed_lt_min hw hL hR hne
  have hsL : s < w ρL := hs_lt.trans_le (min_le_left _ _)
  have hsR : s < w ρR := hs_lt.trans_le (min_le_right _ _)
  have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hz₀) (sub_pos.mpr hsL)
  have hz_t₀ : z t₀ = z₀ := by
    dsimp only [z]; rw [riemannShockTrajectory_apply]
    have h0 : t₀ - t₀ < (a - z₀) / (w ρL - rankineHugoniotSpeed (trafficFlux w) ρL ρR) := by
      simpa only [sub_self] using hτ_pos
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim]; ring
  let vel : ℝ → ℝ := fun t ↦ if t - t₀ < τ then w ρL else w ρR
  have hvel_m : Measurable vel :=
    Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
      measurable_const measurable_const
  have hvel_int : IntervalIntegrable vel volume t₀ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr <|
      (integrableOn_const (C := max |w ρL| |w ρR|) measure_Icc_lt_top.ne).mono'
        hvel_m.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
          dsimp only [vel]; rw [Real.norm_eq_abs]; split_ifs
          exacts [le_max_left _ _, le_max_right _ _])
  have hrep : ∀ t ∈ Icc t₀ T, z t = z t₀ + ∫ u in t₀..t, vel u := fun t ht ↦ by
    rw [hz_t₀]
    rcases lt_or_ge (t - t₀) τ with hlt | hge
    · have hcongr : ∫ u in t₀..t, vel u = ∫ _ in t₀..t, w ρL :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le ht.1] at hu
          exact ite_eq_left_iff.mpr fun hc ↦ (hc (by linarith [hu.2])).elim
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [z]; rw [riemannShockTrajectory_apply,
        ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; ring
    · have ht_mid : t₀ + τ ∈ Icc t₀ T := ⟨by linarith [hτ_pos.le], by linarith [ht.2]⟩
      have h1 : ∫ u in t₀..(t₀ + τ), vel u = w ρL * τ := by
        have hc : ∫ u in t₀..(t₀ + τ), vel u = ∫ _ in t₀..(t₀ + τ), w ρL := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ u : ℝ, u ≠ t₀ + τ by simp [ae_iff, measure_singleton]]
            with u hune humem
          rw [uIoc_of_le (by linarith [hτ_pos.le])] at humem
          exact ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_lt (by linarith)
            (sub_lt_sub_right (humem.2.lt_of_ne hune) t₀) |>.trans_eq (by ring))).elim
        rw [hc, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm]
      have h2 : ∫ u in (t₀ + τ)..t, vel u = w ρR * (t - t₀ - τ) := by
        have hc : ∫ u in (t₀ + τ)..t, vel u = ∫ _ in (t₀ + τ)..t, w ρR :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le (by linarith [hge])] at hu
            exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (by linarith [hu.1]) h).elim
        rw [hc, intervalIntegral.integral_const, smul_eq_mul,
          show t - (t₀ + τ) = t - t₀ - τ by ring, mul_comm]
      have hsub1 : uIcc t₀ (t₀ + τ) ⊆ uIcc t₀ T := by
        rw [uIcc_of_le (by linarith [hτ_pos.le]), uIcc_of_le hT.le]
        exact Icc_subset_Icc_right ht_mid.2
      have hsub2 : uIcc (t₀ + τ) t ⊆ uIcc t₀ T := by
        rw [uIcc_of_le (by linarith [hge]), uIcc_of_le hT.le]
        exact Icc_subset_Icc ht_mid.1 ht.2
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hvel_int.mono_set hsub1) (hvel_int.mono_set hsub2), h1, h2]
      dsimp only [z]; rw [riemannShockTrajectory_apply,
        ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hge h).elim]; ring
  have hρ_loc : ∀ u : ℝ, LocallyIntegrable (ρ u) volume := fun u ↦
    (memLp_top_of_bound ((Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable) (max |ρL| |ρR|)
      (Eventually.of_forall fun y ↦ by
        change |if y < a + s * (u - t₀) then ρL else ρR| ≤ max |ρL| |ρR|
        split_ifs; exacts [le_max_left _ _, le_max_right _ _])).locallyIntegrable le_top
  have hτ_eq : (w ρL - s) * τ = a - z₀ := mul_div_cancel₀ _ (sub_pos.mpr hsL).ne'
  refine isFilippovTrajectoryOn_iff.mpr ⟨hz_t₀,
    ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨vel, hvel_int, hrep, ?_⟩⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ t₀ + τ by simp [ae_iff, measure_singleton]] with u hune _
  rcases lt_or_gt_of_ne hune with hlt | hgt
  · have hlt' : u - t₀ < τ := by linarith
    have hz_u : z u = w ρL * (u - t₀) + z₀ := by
      dsimp only [z]; rw [riemannShockTrajectory_apply, ite_eq_left_iff.mpr fun h ↦ (h hlt').elim]
    have hfront : z u < a + s * (u - t₀) := by
      linarith [mul_lt_mul_of_pos_left hlt' (sub_pos.mpr hsL)]
    have hρ_ev : ρ u =ᶠ[𝓝 (z u)] fun _ ↦ ρL :=
      Filter.mem_of_superset (Iio_mem_nhds hfront) fun y hy ↦ by
        simp [ρ, show y < a + s * (u - t₀) from hy]
    rw [filippovVelSet_apply, (essRightTrace_of_continuousAt (hρ_loc u)
        (continuousAt_const.congr hρ_ev.symm)).trans hρ_ev.self_of_nhds,
      (essLeftTrace_of_continuousAt (hρ_loc u)
        (continuousAt_const.congr hρ_ev.symm)).trans hρ_ev.self_of_nhds,
      ODE.filippovInterval_self, mem_singleton_iff]
    simp [vel, hlt']
  · have hge' : ¬ (u - t₀ < τ) := not_lt.mpr (by linarith)
    have hz_u : z u = w ρR * (u - t₀ - τ) + w ρL * τ + z₀ := by
      dsimp only [z]; rw [riemannShockTrajectory_apply, ite_eq_right_iff.mpr fun h ↦ (hge' h).elim]
    have hfront : a + s * (u - t₀) < z u := by
      linarith [mul_pos (sub_pos.mpr hsR) (show 0 < u - t₀ - τ by linarith)]
    have hρ_ev : ρ u =ᶠ[𝓝 (z u)] fun _ ↦ ρR :=
      Filter.mem_of_superset (Ioi_mem_nhds hfront) fun y (hy : a + s * (u - t₀) < y) ↦ by
        simp [ρ, not_lt.mpr hy.le]
    rw [filippovVelSet_apply, (essRightTrace_of_continuousAt (hρ_loc u)
        (continuousAt_const.congr hρ_ev.symm)).trans hρ_ev.self_of_nhds,
      (essLeftTrace_of_continuousAt (hρ_loc u)
        (continuousAt_const.congr hρ_ev.symm)).trans hρ_ev.self_of_nhds,
      ODE.filippovInterval_self, mem_singleton_iff]
    simp [vel, hge']

/-! ### Section 3: Trajectory Mollification, Jump-Trace Limit, and Weak-Solution Passing to Limit -/

private lemma integrable_mul_comp_sub {ρ v : ℝ → ℝ} (hρ : Integrable ρ volume)
    (hv : Integrable v volume) :
    Integrable (fun p : ℝ × ℝ ↦ ρ p.2 * v (p.1 - p.2)) (volume.prod volume) := by
  have hsh : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap.comp
      (((MeasurePreserving.id volume).skew_product (continuous_snd.sub continuous_fst).measurable
        (Eventually.of_forall fun y ↦ (measurePreserving_sub_right volume y).map_eq)).comp
        Measure.measurePreserving_swap)
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ρ p.2 * v (p.1 - p.2)) (volume.prod volume) :=
    (hρ.aestronglyMeasurable.comp_snd).mul
      ((hv.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving hsh.quasiMeasurePreserving)
  refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun y ↦
    (hv.comp_sub_right y).const_mul (ρ y), ?_⟩
  have heq : (fun y : ℝ ↦ ∫ x : ℝ, ‖ρ y * v (x - y)‖) = fun y ↦ |ρ y| * ∫ w : ℝ, |v w| := by
    ext y; simp_rw [norm_mul, Real.norm_eq_abs, integral_const_mul,
      integral_sub_right_eq_self (fun x ↦ |v x|)]
  rw [heq]; exact hρ.abs.mul_const _

private lemma exists_smooth_traj_approx {z : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hz : ODE.IsAbsolutelyContinuousOn z t₀ T) :
    ∃ (z_k : ℕ → ℝ → ℝ),
      (∀ k, ContDiff ℝ ∞ (z_k k)) ∧
      TendstoUniformlyOn z_k z atTop (Icc t₀ T) ∧
      Tendsto (fun k ↦ ∫ s in Icc t₀ T, |deriv (z_k k) s - deriv z s|) atTop (𝓝 0) := by
  obtain ⟨v, hv_int, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hz
  let v_ext : ℝ → ℝ := (Icc t₀ T).indicator v
  have hv_ext_int : Integrable v_ext volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hv_int).integrable_indicator
      measurableSet_Icc
  let z_ext : ℝ → ℝ := fun t ↦ z t₀ + ∫ s in t₀..t, v_ext s
  have hz_ext_diff : ∀ a b : ℝ, z_ext b - z_ext a = ∫ s in a..b, v_ext s := fun a b ↦ by
    dsimp only [z_ext]
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
      hv_ext_int.intervalIntegrable hv_ext_int.intervalIntegrable, add_sub_cancel_left]
  have hz_ext_eq : EqOn z_ext z (Icc t₀ T) := fun t ht ↦ by
    dsimp only [z_ext]; rw [hrep t ht]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    exact indicator_of_mem (show s ∈ Icc t₀ T from ⟨hs.1.le, hs.2.trans ht.2⟩) v
  have hz_ext_cont : Continuous z_ext :=
    continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hv_ext_int.intervalIntegrable) t₀)
  let Rz : ℝ := |z t₀| + ∫ s : ℝ, |v_ext s|
  have hz_ext_bd : ∀ t : ℝ, |z_ext t| ≤ Rz := fun t ↦ by
    have hi : |∫ s in t₀..t, v_ext s| ≤ ∫ s : ℝ, |v_ext s| := by
      rw [← Real.norm_eq_abs]
      rcases le_total t₀ t with hle | hle
      · refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        rw [intervalIntegral.integral_of_le hle]
        exact setIntegral_le_integral hv_ext_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      · rw [intervalIntegral.integral_symm, norm_neg]
        refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        rw [intervalIntegral.integral_of_le hle]
        exact setIntegral_le_integral hv_ext_int.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (s := Ioc t t₀)
    dsimp only [z_ext, Rz]; exact (abs_add_le _ _).trans (by gcongr)
  let m : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
  let ρm : ℕ → ℝ → ℝ := fun k ↦ (m k).normed volume
  let z_k : ℕ → ℝ → ℝ := fun k ↦ ρm k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] z_ext
  let g_k : ℕ → ℝ → ℝ := fun k ↦ ρm k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v_ext
  have hz_k_cd : ∀ k, ContDiff ℝ ∞ (z_k k) := fun k ↦
    (m k).hasCompactSupport_normed.contDiff_convolution_left _ (m k).contDiff_normed
      hz_ext_cont.locallyIntegrable
  have hg_k_cd : ∀ k, ContDiff ℝ ∞ (g_k k) := fun k ↦
    (m k).hasCompactSupport_normed.contDiff_convolution_left _ (m k).contDiff_normed
      hv_ext_int.locallyIntegrable
  have hz_k_deriv : ∀ k s, deriv (z_k k) s = g_k k s := fun k s ↦ by
    have hftc_ab : ∀ a b : ℝ, a ≤ b → ∫ u in a..b, g_k k u = z_k k b - z_k k a := fun a b hab ↦ by
      have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ρm k p.2 * v_ext (p.1 - p.2))
          ((volume.restrict (Ioc a b)).prod volume) :=
        (integrable_mul_comp_sub (m k).integrable_normed hv_ext_int).mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)
      rw [intervalIntegral.integral_of_le hab, show ∫ u in Ioc a b, g_k k u =
          ∫ u in Ioc a b, ∫ y : ℝ, ρm k y * v_ext (u - y) from rfl,
        (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)]
      simp_rw [fun y ↦ show (∫ u in Ioc a b, ρm k y * v_ext (u - y)) =
          ρm k y * (z_ext (b - y) - z_ext (a - y)) by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_comp_sub_right v_ext y, hz_ext_diff]]
      have hiz : ∀ t : ℝ, Integrable (fun y : ℝ ↦ ρm k y * z_ext (t - y)) volume := fun t ↦
        ((m k).integrable_normed.bdd_mul
          (hz_ext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            simpa [Real.norm_eq_abs] using hz_ext_bd (t - y))).congr
          (Eventually.of_forall fun y ↦ by
            dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]; rw [mul_comm])
      rw [integral_congr_ae (Eventually.of_forall fun y ↦ mul_sub (ρm k y) _ _),
        integral_sub (hiz b) (hiz a)]; rfl
    have hftc : ∀ x : ℝ, z_k k x = z_k k 0 + ∫ u in (0 : ℝ)..x, g_k k u := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · linarith [hftc_ab 0 x hx]
      · have h1 := hftc_ab x 0 hx; rw [intervalIntegral.integral_symm] at h1; linarith
    have hd : HasDerivAt (fun x ↦ z_k k 0 + ∫ u in (0 : ℝ)..x, g_k k u) (g_k k s) s :=
      ((hasDerivAt_const s (z_k k 0)).add (intervalIntegral.integral_hasDerivAt_right
        ((hg_k_cd k).continuous.intervalIntegrable 0 s)
        (hg_k_cd k).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        (hg_k_cd k).continuous.continuousAt)).congr_deriv (zero_add _)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall hftc)).deriv
  have hunif : TendstoUniformlyOn z_k z atTop (Icc t₀ T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := t₀ - 1) (b := T + 1)).uniformContinuousOn_of_continuous
        hz_ext_cont.continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) zero_lt_one).eventually
        (gt_mem_nhds (lt_min hδ_pos zero_lt_one)))
    refine eventually_atTop.mpr ⟨K, fun k hk s hs ↦ ?_⟩
    have hrk : (m k).rOut < min δ 1 := hK k hk
    rw [← hz_ext_eq hs, dist_comm]
    refine (ContDiffBump.dist_normed_convolution_le hz_ext_cont.aestronglyMeasurable
      fun x hx ↦ ?_).trans_lt (half_lt_self hε)
    rw [mem_ball, Real.dist_eq] at hx
    have hxb := hx.trans (hrk.trans_le (min_le_right _ _))
    exact (hδ x ⟨by linarith [hs.1, (abs_lt.mp hxb).1], by linarith [hs.2, (abs_lt.mp hxb).2]⟩
      s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (by rw [Real.dist_eq]; exact hx.trans (hrk.trans_le (min_le_left _ _)))).le
  have hl1 : Tendsto (fun k ↦ ∫ s in Icc t₀ T, |deriv (z_k k) s - deriv z s|) atTop (𝓝 0) := by
    have hfull_lim : Tendsto (fun k ↦ ∫ s : ℝ, |g_k k s - v_ext s|) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
        ((Metric.tendsto_nhds.mp (tendsto_integral_norm_comp_sub hv_ext_int)) (ε / 2) (half_pos hε))
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
        ((ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) zero_lt_one).eventually
          (gt_mem_nhds hδ_pos))
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      have hint_g : Integrable (g_k k) volume :=
        (integrable_mul_comp_sub (m k).integrable_normed hv_ext_int).integral_prod_left
      have hint_maj_prod :
          Integrable (fun p : ℝ × ℝ ↦ ρm k p.2 * |v_ext (p.1 - p.2) - v_ext p.1|)
            (volume.prod volume) := by
        have h1 := integrable_mul_comp_sub (m k).integrable_normed hv_ext_int
        have h2 : Integrable (fun p : ℝ × ℝ ↦ ρm k p.2 * v_ext p.1) (volume.prod volume) :=
          (hv_ext_int.mul_prod (m k).integrable_normed).congr
            (Eventually.of_forall fun p ↦ by dsimp only; rw [mul_comm])
        refine (h1.sub h2).abs.congr (Eventually.of_forall fun p ↦ ?_)
        change |ρm k p.2 * v_ext (p.1 - p.2) - ρm k p.2 * v_ext p.1| =
          ρm k p.2 * |v_ext (p.1 - p.2) - v_ext p.1|
        rw [← mul_sub, abs_mul, abs_of_nonneg ((m k).nonneg_normed (μ := volume) p.2)]
      obtain ⟨Cρ, hCρ⟩ := ((m k).hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
        ((m k).continuous_normed (μ := volume))
      have hpw : ∀ s : ℝ, |g_k k s - v_ext s| ≤ ∫ y : ℝ, ρm k y * |v_ext (s - y) - v_ext s| :=
        fun s ↦ by
          have hint_sy : Integrable (fun y : ℝ ↦ ρm k y * v_ext (s - y)) volume :=
            (hv_ext_int.comp_sub_left s).bdd_mul
              ((m k).continuous_normed (μ := volume)).aestronglyMeasurable
              (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hCρ y)
          have hsub_eq : g_k k s - v_ext s = ∫ y : ℝ, ρm k y * (v_ext (s - y) - v_ext s) := by
            have h1 : g_k k s = ∫ y : ℝ, ρm k y * v_ext (s - y) := rfl
            have h2 : v_ext s = ∫ y : ℝ, ρm k y * v_ext s := by
              rw [integral_mul_const, (m k).integral_normed, one_mul]
            conv_lhs => rw [h1, h2, ← integral_sub hint_sy ((m k).integrable_normed.mul_const _)]
            exact integral_congr_ae (Eventually.of_forall fun y ↦ (mul_sub _ _ _).symm)
          rw [hsub_eq, ← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
            (Eventually.of_forall fun y ↦ by
              dsimp only
              rw [norm_mul, Real.norm_of_nonneg ((m k).nonneg_normed y), Real.norm_eq_abs]))
      have hint_rhs : Integrable (fun y : ℝ ↦ ρm k y * ∫ s : ℝ, |v_ext (s - y) - v_ext s|)
          volume := hint_maj_prod.integral_prod_right.congr
        (Eventually.of_forall fun y ↦ by dsimp only; exact integral_const_mul (ρm k y) _)
      have hy_bd : ∀ y : ℝ,
          ρm k y * (∫ s : ℝ, |v_ext (s - y) - v_ext s|) ≤ ρm k y * (ε / 2) := fun y ↦ by
        by_cases hy : y ∈ ball (0 : ℝ) (m k).rOut
        · have hiy := hδ (mem_ball.mp hy |>.trans (hK k hk))
          change dist (∫ x_1 : ℝ, ‖v_ext (x_1 - y) - v_ext x_1‖) 0 < ε / 2 at hiy
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hiy
          simp only [Real.norm_eq_abs] at hiy
          exact mul_le_mul_of_nonneg_left hiy.le ((m k).nonneg_normed y)
        · have h0 : ρm k y = 0 := notMem_support.mp fun hm ↦
            hy (((m k).support_normed_eq (μ := volume)).subset hm)
          simp [h0]
      calc ∫ s : ℝ, |g_k k s - v_ext s|
          ≤ ∫ y : ℝ, ρm k y * ∫ s : ℝ, |v_ext (s - y) - v_ext s| :=
            (integral_mono (hint_g.sub hv_ext_int).abs
              hint_maj_prod.integral_prod_left hpw).trans_eq
              ((integral_prod _ hint_maj_prod).symm.trans
                ((integral_prod_symm _ hint_maj_prod).trans
                (integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul (ρm k y) _))))
        _ ≤ ∫ y : ℝ, ρm k y * (ε / 2) :=
            integral_mono hint_rhs ((m k).integrable_normed.mul_const _) hy_bd
        _ = ε / 2 := by rw [integral_mul_const, (m k).integral_normed, one_mul]
        _ < ε := half_lt_self hε
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun k ↦ ?_) hfull_lim
    have hcongr : ∫ s in Icc t₀ T, |deriv (z_k k) s - deriv z s| =
        ∫ s in Icc t₀ T, |g_k k s - v_ext s| := by
      refine integral_congr_ae ?_
      filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv_int hrep,
        ae_restrict_mem measurableSet_Icc] with s hds hs
      rw [hz_k_deriv k s, hds.deriv]; simp [v_ext, indicator_of_mem hs]
    rw [hcongr]
    exact setIntegral_le_integral
      (((integrable_mul_comp_sub (m k).integrable_normed hv_ext_int).integral_prod_left).sub
        hv_ext_int).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
  exact ⟨z_k, hz_k_cd, hunif, hl1⟩

/-- Almost every positive time slice of an `L^∞` spacetime function valued a.e. in `[m, M]` is
locally integrable and valued a.e. in `[m, M]`. -/
theorem ae_slice_locallyIntegrable_and_mem_Icc {ρ : ℝ → ℝ → ℝ} {m M : ℝ}
    (hρ_m : MemLp (uncurry ρ) ∞ (volume.restrict (Ioi 0 ×ˢ univ)))
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M) :
    ∀ᵐ s ∂volume.restrict (Ioi 0),
      LocallyIntegrable (ρ s) volume ∧ ∀ᵐ x ∂volume, ρ s x ∈ Icc m M := by
  let g := hρ_m.aestronglyMeasurable.mk (uncurry ρ)
  have hg_m : Measurable g := hρ_m.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) =
      (volume.restrict (Ioi 0)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have h1 : ∀ᵐ p ∂((volume.restrict (Ioi 0)).prod volume), uncurry ρ p = g p := by
    rw [← hprod]; exact hρ_m.aestronglyMeasurable.ae_eq_mk
  have h2 : ∀ᵐ p ∂((volume.restrict (Ioi 0)).prod volume), ρ p.1 p.2 ∈ Icc m M := by
    rw [← hprod]; exact hρ_mem
  filter_upwards [Measure.ae_ae_of_ae_prod h1, Measure.ae_ae_of_ae_prod h2] with s hseq hsmem
  refine ⟨?_, hsmem⟩
  have hsm : AEStronglyMeasurable (ρ s) volume :=
    (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      (hseq.mono fun y hy ↦ hy.symm)
  refine (memLp_top_of_bound hsm (max |m| |M|) (hsmem.mono fun x hx ↦ ?_)).locallyIntegrable le_top
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le m, le_max_left |m| |M|, hx.1],
    by linarith [le_abs_self M, le_max_right |m| |M|, hx.2]⟩

/-- For a BV function `g` valued a.e. in `[m, M]` and a compactly supported kernel `ψ`
supported in `(-1, 1)`, rescaled integration around `x₀` converges as `η → 0⁺` to the weighted
combination of the left and right essential traces of `h ∘ g` at `x₀`. -/
theorem tendsto_kernelDeriv_jump {g h ψ : ℝ → ℝ} {m M x₀ : ℝ}
    (hg_loc : LocallyIntegrable g volume) (hg_tv : TauCeti.totalVariationOn volume ⊤ g < ⊤)
    (hg_mem : ∀ᵐ x ∂volume, g x ∈ Icc m M) (hh_cont : Continuous h)
    (hψ_cont : Continuous ψ) (hψ_ts : tsupport ψ ⊆ Ioo (-1) 1) :
    Tendsto (fun η : ℝ ↦ η⁻¹ * ∫ x : ℝ, h (g x) * ψ ((x - x₀) / η)) (𝓝[>] 0)
      (𝓝 (h (essLeftTrace g x₀) * (∫ y in Ioo (-1) 0, ψ y) +
        h (essRightTrace g x₀) * (∫ y in Ioo 0 1, ψ y))) := by
  let U : Set ℝ := Ioo (x₀ - 1) (x₀ + 1)
  have hUn : U ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hfinU := (TauCeti.totalVariationOn_mono
    (le_top : (⟨U, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤)).trans_lt hg_tv
  obtain ⟨gR, hgR_ae, hgR_rc, hgR_ev⟩ := TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo
    (by linarith : x₀ - 1 < x₀ + 1) (hg_loc.locallyIntegrableOn U) hfinU
  have hbv : BoundedVariationOn gR U := (hgR_ev.trans_lt hfinU).ne
  obtain ⟨lR, hlR⟩ := hbv.exists_tendsto_right x₀
  obtain ⟨lL, hlL⟩ := hbv.exists_tendsto_left x₀
  rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hUn)] at hlR hlL
  let gCut := U.indicator gR
  have heq_cut : gR =ᶠ[𝓝 x₀] gCut :=
    Filter.eventually_of_mem hUn fun _ hmem ↦ (indicator_of_mem hmem _).symm
  have hgCut_loc : LocallyIntegrable gCut volume := ((integrable_indicator_iff
    isOpen_Ioo.measurableSet).mpr <| ((hg_loc.integrableOn_isCompact isCompact_Icc).mono_set
      Ioo_subset_Icc_self).congr_fun_ae hgR_ae.symm).locallyIntegrable
  have hint_cut : ∀ a b, uIoc a b ⊆ U → ∫ y in a..b, gCut y = ∫ y in a..b, g y := fun a b hsub ↦
    intervalIntegral.integral_congr_ae <| ae_imp_of_ae_restrict <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgR_ae,
        ae_restrict_mem measurableSet_uIoc] with y hy hm
      exact (indicator_of_mem (hsub hm) _).trans hy
  have heqR : essRightTrace g x₀ = lR := essRightTrace_eq_of_tendsto <|
    (ConservationLaw.tendsto_inv_mul_intervalIntegral_add_nhdsGT hgCut_loc
      (hlR.congr' (eventually_nhdsWithin_of_eventually_nhds heq_cut))).congr' <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [hint_cut x₀ (x₀ + t) (by rw [uIoc_of_le (by linarith [ht.1])]; exact fun _ ⟨h1, h2⟩ ↦
          ⟨by linarith [ht.1, h1], by linarith [ht.2, h2]⟩)]
  have heqL : essLeftTrace g x₀ = lL := essLeftTrace_eq_of_tendsto <|
    (ConservationLaw.tendsto_inv_mul_intervalIntegral_sub_nhdsGT hgCut_loc
      (hlL.congr' (eventually_nhdsWithin_of_eventually_nhds heq_cut))).congr' <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [hint_cut (x₀ - t) x₀ (by rw [uIoc_of_le (by linarith [ht.1])]; exact fun _ ⟨h1, h2⟩ ↦
          ⟨by linarith [ht.2, h1], by linarith [ht.1, h2]⟩)]
  rw [heqL, heqR]
  have hgR_memU : ∀ x ∈ U, gR x ∈ Icc m M := fun x hx ↦ by
    have hnull : volume {z ∈ U | gR z ∉ Icc m M} = 0 := by
      have h1 : (volume.restrict U) {z : ℝ | gR z ∉ Icc m M} = 0 := by
        simpa only [ae_iff] using
          ((hgR_ae.mono fun _ h ↦ h).and (ae_restrict_of_ae hg_mem)).mono
            fun _ ⟨h1, h2⟩ ↦ h1.symm ▸ h2
      rw [Measure.restrict_apply' isOpen_Ioo.measurableSet] at h1
      exact measure_mono_null (fun z (hz : z ∈ U ∧ gR z ∉ Icc m M) ↦ And.intro hz.2 hz.1) h1
    by_contra hnot
    obtain ⟨V, hVo, hxV, hVS⟩ := mem_nhdsWithin.mp
      ((hgR_rc x hx).eventually (isClosed_Icc.isOpen_compl.mem_nhds hnot))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hVo x hxV
    let δ' := min δ (x₀ + 1 - x)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith [hx.2])
    have hsub : Ioo x (x + δ') ⊆ {z ∈ U | gR z ∉ Icc m M} := fun z hz ↦
      ⟨⟨by linarith [hx.1, hz.1], by linarith [hz.2, min_le_right δ (x₀ + 1 - x)]⟩,
        hVS ⟨hδ (mem_ball.mpr (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
                                  linarith [hz.2, min_le_left δ (x₀ + 1 - x)])), hz.1.le⟩⟩
    exact (by rw [Real.volume_Ioo, add_sub_cancel_left]; exact ENNReal.ofReal_pos.mpr hδ'_pos :
      0 < volume (Ioo x (x + δ'))).ne' (measure_mono_null hsub hnull)
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun y hy ↦ Ioo_subset_Icc_self (hψ_ts (subset_tsupport ψ hy))))
  obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont.continuousOn (s := Icc m M)
  have hchange : ∀ η ∈ Ioo (0 : ℝ) 1,
      η⁻¹ * (∫ x : ℝ, h (g x) * ψ ((x - x₀) / η)) = ∫ y : ℝ, h (gR (x₀ + η * y)) * ψ y :=
    fun η ⟨hη_pos, hη_lt1⟩ ↦ by
      have hcongr_x : ∫ x : ℝ, h (g x) * ψ ((x - x₀) / η) =
          ∫ x : ℝ, h (gR x) * ψ ((x - x₀) / η) := by
        refine integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).mp hgR_ae] with x hx
        by_cases hxU : x ∈ U
        · rw [hx hxU]
        · have hnot : (x - x₀) / η ∉ tsupport ψ := fun hm ↦ hxU (by
            have hioo := hψ_ts hm
            rw [mem_Ioo, lt_div_iff₀ hη_pos, div_lt_iff₀ hη_pos] at hioo
            exact ⟨by linarith, by linarith⟩)
          simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hcongr_x, ← integral_add_right_eq_self (fun x ↦ h (gR x) * ψ ((x - x₀) / η)) x₀]
      have heq_div : (fun x : ℝ ↦ h (gR (x + x₀)) * ψ ((x + x₀ - x₀) / η)) =
          fun x : ℝ ↦ h (gR (x₀ + η * (x / η))) * ψ (x / η) := funext fun x ↦ by
        rw [add_sub_cancel_right, mul_div_cancel₀ _ hη_pos.ne', add_comm x₀ x]
      rw [heq_div, Measure.integral_comp_div (fun y ↦ h (gR (x₀ + η * y)) * ψ y) η, smul_eq_mul,
        abs_of_pos hη_pos, ← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
  refine (tendsto_iff_seq_tendsto.mpr fun η hη ↦ ?_).congr'
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun η hη ↦ (hchange η hη).symm)
  have hη_pos : ∀ᶠ n in atTop, η n ∈ Ioo (0 : ℝ) 1 :=
    (hη.eventually self_mem_nhdsWithin).and
      (hη.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))
  have hη_lim : Tendsto η atTop (𝓝 0) := hη.mono_right nhdsWithin_le_nhds
  have hlim_fun : (h lL * ∫ y in Ioo (-1) 0, ψ y) + h lR * ∫ y in Ioo 0 1, ψ y =
      ∫ y : ℝ, ((Ioo (-1 : ℝ) 0).indicator (fun z ↦ h lL * ψ z) y +
        (Ioo (0 : ℝ) 1).indicator (fun z ↦ h lR * ψ z) y) := by
    rw [integral_add ((hψ_int.const_mul _).indicator measurableSet_Ioo)
        ((hψ_int.const_mul _).indicator measurableSet_Ioo),
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      integral_const_mul, integral_const_mul]
  rw [hlim_fun]
  have hgCut_ae : gCut =ᵐ[volume] U.indicator g := by
    rw [EventuallyEq, ae_iff]
    have hsub : {x : ℝ | gCut x ≠ U.indicator g x} ⊆ {x ∈ U | gR x ≠ g x} := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact ⟨hxU, by simpa [gCut, indicator_of_mem hxU] using hx⟩
      · exfalso; apply hx; simp [gCut, indicator_of_notMem hxU]
    exact measure_mono_null hsub (by
      simpa only [EventuallyEq, ae_restrict_iff' isOpen_Ioo.measurableSet, ae_iff, not_imp]
        using hgR_ae)
  have hgCut_aesm : AEStronglyMeasurable gCut volume :=
    (hg_loc.aestronglyMeasurable.indicator isOpen_Ioo.measurableSet).congr hgCut_ae.symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hη_pos
  suffices htail : Tendsto (fun n ↦ ∫ y : ℝ, h (gR (x₀ + η (n + N) * y)) * ψ y) atTop
      (𝓝 (∫ y : ℝ, ((Ioo (-1 : ℝ) 0).indicator (fun z ↦ h lL * ψ z) y +
        (Ioo (0 : ℝ) 1).indicator (fun z ↦ h lR * ψ z) y))) from
    (tendsto_add_atTop_iff_nat N).mp htail
  refine tendsto_integral_of_dominated_convergence (fun y ↦ Ch * |ψ y|) ?_
    (hψ_int.abs.const_mul Ch) ?_ ?_
  · intro n
    have hn := hN (n + N) (Nat.le_add_left N n)
    have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ x₀ + η (n + N) * y) volume volume :=
      (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul (μ := volume) hn.1.ne')
    refine ((hh_cont.comp_aestronglyMeasurable
      (hgCut_aesm.comp_quasiMeasurePreserving hqmp)).mul hψ_cont.aestronglyMeasurable).congr
        (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · simp [gCut, indicator_of_mem (show x₀ + η (n + N) * y ∈ U from
        ⟨by nlinarith [hy.1, hn.1, hn.2], by nlinarith [hy.2, hn.1, hn.2]⟩)]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hψ_ts hm)]
  · intro n
    have hn := hN (n + N) (Nat.le_add_left N n)
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hCh _ (hgR_memU _
          ⟨by nlinarith [hy.1, hn.1, hn.2], by nlinarith [hy.2, hn.1, hn.2]⟩)) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hψ_ts hm)]
  · filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff, measure_singleton]] with y hy0
    by_cases hy1 : y ∈ Ioo (-1 : ℝ) 1
    · have hlim_arg : Tendsto (fun n ↦ x₀ + η (n + N) * y) atTop (𝓝 x₀) := by
        simpa only [Function.comp_apply, zero_mul, add_zero] using
          (tendsto_const_nhds (x := x₀)).add
            ((hη_lim.comp (tendsto_add_atTop_nat N)).mul_const y)
      rcases lt_or_gt_of_ne hy0 with hneg | hpos
      · rw [indicator_of_mem (show y ∈ Ioo (-1 : ℝ) 0 from ⟨hy1.1, hneg⟩),
          indicator_of_notMem (show y ∉ Ioo (0 : ℝ) 1 from fun h ↦ hneg.not_ge h.1.le), add_zero]
        exact (hh_cont.continuousAt.tendsto.comp (hlL.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hlim_arg, Eventually.of_forall fun n ↦ mem_Iio.mpr (by
            have hn := hN (n + N) (Nat.le_add_left N n); nlinarith [hn.1, hneg])⟩))).mul
          tendsto_const_nhds
      · rw [indicator_of_notMem (show y ∉ Ioo (-1 : ℝ) 0 from fun h ↦ hpos.not_ge h.2.le),
          indicator_of_mem (show y ∈ Ioo (0 : ℝ) 1 from ⟨hpos, hy1.2⟩), zero_add]
        exact (hh_cont.continuousAt.tendsto.comp (hlR.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hlim_arg, Eventually.of_forall fun n ↦ mem_Ioi.mpr (by
            have hn := hN (n + N) (Nat.le_add_left N n); nlinarith [hn.1, hpos])⟩))).mul
          tendsto_const_nhds
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy1 (hψ_ts hm),
        show y ∉ Ioo (-1 : ℝ) 0 from fun h ↦ hy1 ⟨h.1, h.2.trans zero_lt_one⟩,
        show y ∉ Ioo (0 : ℝ) 1 from fun h ↦ hy1 ⟨by linarith [h.1], h.2⟩]

/-- Uniform pointwise bounds on `ρ` and `f ∘ ρ` for a spacetime function valued a.e. in `[m, M]`. -/
theorem ae_bounds_of_mem_Icc {f : ℝ → ℝ} (hf : Continuous f) {ρ : ℝ → ℝ → ℝ}
    {m M : ℝ} (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M) :
    ∃ B Cf : ℝ, 0 ≤ B ∧ 0 ≤ Cf ∧
      (∀ y ∈ Icc m M, |y| ≤ B ∧ |f y| ≤ Cf) ∧
      (∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), |ρ p.1 p.2| ≤ B ∧ |f (ρ p.1 p.2)| ≤ Cf) := by
  let B : ℝ := max |m| |M|
  have hB : 0 ≤ B := le_trans (abs_nonneg m) (le_max_left _ _)
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn (s := Icc m M)
  have hCf0 : 0 ≤ Cf := by
    by_cases hne : (Icc m M).Nonempty
    · obtain ⟨y, hy⟩ := hne; exact (norm_nonneg _).trans (hCf y hy)
    · have hv0 : volume (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
        simpa [ae_iff] using hρ_mem.mono fun p hp ↦ hne ⟨_, hp⟩
      have hpos : (0 : ℝ≥0∞) < volume (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]; norm_num
      have hsub : Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
        fun p hp ↦ ⟨mem_Ioi.mpr (zero_lt_one.trans hp.1.1), trivial⟩
      exact absurd ((measure_mono hsub).trans_eq hv0) (not_le_of_gt hpos)
  have hpt : ∀ y ∈ Icc m M, |y| ≤ B ∧ |f y| ≤ Cf := fun y hy ↦
    ⟨abs_le.mpr ⟨by linarith [neg_abs_le m, le_max_left |m| |M|, hy.1],
        by linarith [le_abs_self M, le_max_right |m| |M|, hy.2]⟩,
      by simpa [Real.norm_eq_abs] using hCf y hy⟩
  exact ⟨B, Cf, hB, hCf0, hpt, hρ_mem.mono fun p hp ↦ hpt (ρ p.1 p.2) hp⟩

private lemma weakSol_prod_split {f : ℝ → ℝ} (hf : Continuous f)
    {ρ : ℝ → ℝ → ℝ} (hρ : IsScalarWeakSol1D f ρ) {m M : ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M)
    {a b R : ℝ} (ha : 0 < a)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_ts : tsupport χ ⊆ Ioo a b)
    {θ : ℝ × ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_supp : ∀ s ∈ Icc a b, ∀ x, R < |x| → θ (s, x) = 0) :
    (∫ s in Icc a b, deriv χ s * ∫ x : ℝ, ρ s x * θ (s, x)) +
      ∫ s in Icc a b, χ s * ∫ x : ℝ,
        (ρ s x * deriv (fun τ ↦ θ (τ, x)) s + f (ρ s x) * deriv (fun y ↦ θ (s, y)) x) = 0 := by
  obtain ⟨hρ_lp, _, _, hweak_fn⟩ := isScalarWeakSol1D_iff.mp hρ
  let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * θ p
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ closedBall 0 (max R 0)
  have hK : IsCompact K := isCompact_Icc.prod (ProperSpace.isCompact_closedBall _ _)
  have hχ1 : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
  have hθ1 : ContDiff ℝ 1 θ := hθ_cd.of_le (by simp)
  have hvanish : ∀ p ∉ K, φ p = 0 ∧ deriv χ p.1 * θ p = 0 ∧
      χ p.1 * deriv (fun τ ↦ θ (τ, p.2)) p.1 = 0 ∧
      χ p.1 * deriv (fun y ↦ θ (p.1, y)) p.2 = 0 := fun p hp ↦ by
    by_cases hs : p.1 ∈ Ioo a b
    · have hx : max R 0 < |p.2| := by
        by_contra hle; push Not at hle
        exact hp ⟨Ioo_subset_Icc_self hs,
          mem_closedBall.mpr (by simpa [Real.norm_eq_abs] using hle)⟩
      have h0 := hθ_supp p.1 (Ioo_subset_Icc_self hs) p.2 (lt_of_le_of_lt (le_max_left R 0) hx)
      have hd1 : deriv (fun τ ↦ θ (τ, p.2)) p.1 = 0 := (Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦
          hθ_supp τ (Ioo_subset_Icc_self hτ) p.2 (lt_of_le_of_lt (le_max_left R 0) hx))).trans
            (deriv_const _ _)
      have hd2 : deriv (fun y ↦ θ (p.1, y)) p.2 = 0 := (Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx)
          fun y hy ↦ hθ_supp p.1 (Ioo_subset_Icc_self hs) y
            (lt_of_le_of_lt (le_max_left R 0) hy))).trans (deriv_const _ _)
      simp [φ, h0, hd1, hd2]
    · have h0 : χ =ᶠ[𝓝 p.1] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hs (hχ_ts hm)
      simp [φ, h0.eq_of_nhds, h0.deriv_eq]
  have hφ_supp : support φ ⊆ K := fun p hp ↦ by_contra fun hn ↦ hp (hvanish p hn).1
  have hφ_ts : tsupport φ ⊆ Ioi 0 ×ˢ univ :=
    (closure_minimal hφ_supp hK.isClosed).trans fun p hp ↦
      ⟨mem_Ioi.mpr (ha.trans_le hp.1.1), trivial⟩
  have hweak := hweak_fn φ ⟨(hχ_cd.comp contDiff_fst).mul hθ_cd,
    HasCompactSupport.of_support_subset_isCompact hK hφ_supp, hφ_ts⟩
  have hd_t : ∀ s x : ℝ, deriv (fun τ ↦ φ (τ, x)) s =
      deriv χ s * θ (s, x) + χ s * deriv (fun τ ↦ θ (τ, x)) s := fun s x ↦
    ((hχ1.differentiable one_ne_zero s).hasDerivAt.mul
      ((hθ1.comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero s).hasDerivAt).deriv
  have hd_x : ∀ s x : ℝ, deriv (fun y ↦ φ (s, y)) x =
      χ s * deriv (fun y ↦ θ (s, y)) x := fun s x ↦
    (((hθ1.comp (contDiff_const.prodMk contDiff_id)).differentiable
      one_ne_zero x).hasDerivAt.const_mul (χ s)).deriv
  obtain ⟨B, Cf, _, _, _, hbd⟩ := ae_bounds_of_mem_Icc hf hρ_mem
  have hsub : Icc a b ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    fun p hp ↦ ⟨mem_Ioi.mpr (ha.trans_le hp.1.1), trivial⟩
  have hprod_Icc : (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ univ) =
      (volume.restrict (Icc a b)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hbd_Icc := hprod_Icc ▸ ae_restrict_of_ae_restrict_of_subset hsub hbd
  have hρ_m : AEStronglyMeasurable (uncurry ρ) ((volume.restrict (Icc a b)).prod volume) :=
    hρ_lp.aestronglyMeasurable.mono_measure (hprod_Icc ▸ Measure.restrict_mono hsub le_rfl)
  let μp := (volume.restrict (Icc a b)).prod (volume : Measure ℝ)
  have hi_mul : ∀ {g c : ℝ × ℝ → ℝ} {C : ℝ}, AEStronglyMeasurable g μp →
      (∀ᵐ p ∂μp, |g p| ≤ C) → Continuous c → (∀ p ∉ K, c p = 0) →
      Integrable (fun p ↦ g p * c p) μp := fun {g c C} hg hgb hc hc0 ↦
    (((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      fun p hp ↦ by_contra fun hn ↦ hp (hc0 p hn))).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)).bdd_mul hg
        (hgb.mono fun p hp ↦ by simpa [Real.norm_eq_abs] using hp))
  let T₁ : ℝ × ℝ → ℝ := fun p ↦ ρ p.1 p.2 * (deriv χ p.1 * θ p)
  let T₂ : ℝ × ℝ → ℝ := fun p ↦ ρ p.1 p.2 * (χ p.1 * deriv (fun τ ↦ θ (τ, p.2)) p.1) +
    f (ρ p.1 p.2) * (χ p.1 * deriv (fun y ↦ θ (p.1, y)) p.2)
  have hi_T1 : Integrable T₁ μp := hi_mul hρ_m (hbd_Icc.mono fun _ h ↦ h.1)
    (((hχ1.continuous_deriv le_rfl).comp continuous_fst).mul hθ_cd.continuous)
    fun p hn ↦ (hvanish p hn).2.1
  have hdt_eq : (fun p : ℝ × ℝ ↦ χ p.1 * deriv (fun τ ↦ θ (τ, p.2)) p.1) =
      fun p ↦ χ p.1 * fderiv ℝ θ p (1, 0) := funext fun p ↦ by
    congr 1
    have h1 := ((hθ1.differentiable one_ne_zero p).hasFDerivAt.comp p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).hasDerivAt
    simpa [Function.comp_def] using h1.deriv
  have hdx_eq : (fun p : ℝ × ℝ ↦ χ p.1 * deriv (fun y ↦ θ (p.1, y)) p.2) =
      fun p ↦ χ p.1 * fderiv ℝ θ p (0, 1) := funext fun p ↦ by
    congr 1
    have h1 := ((hθ1.differentiable one_ne_zero p).hasFDerivAt.comp p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).hasDerivAt
    simpa [Function.comp_def] using h1.deriv
  have hi_T2 : Integrable T₂ μp :=
    (hi_mul hρ_m (hbd_Icc.mono fun _ h ↦ h.1)
      (hdt_eq ▸ (hχ_cd.continuous.comp continuous_fst).mul
        ((hθ1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun p hn ↦ (hvanish p hn).2.2.1).add
    (hi_mul (hf.comp_aestronglyMeasurable hρ_m) (hbd_Icc.mono fun _ h ↦ h.2)
      (hdx_eq ▸ (hχ_cd.continuous.comp continuous_fst).mul
        ((hθ1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun p hn ↦ (hvanish p hn).2.2.2)
  have hIcc_eq_Ioi :
      ∫ p in Ioi 0 ×ˢ univ, (ρ p.1 p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) =
      ∫ p in Icc a b ×ˢ univ, (T₁ p + T₂ p) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0 ×ˢ univ) ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b ×ˢ univ) ?_]
    · refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [T₁, T₂]; rw [hd_t, hd_x]; ring
    · intro p hp; have hv := hvanish p fun hm ↦ hp ⟨hm.1, trivial⟩
      simp [T₁, T₂, hv.2.1, hv.2.2.1, hv.2.2.2]
    · intro p hp; have hv := hvanish p fun hm ↦ hp ⟨mem_Ioi.mpr (ha.trans_le hm.1.1), trivial⟩
      rw [hd_t, hd_x, hv.2.1, hv.2.2.1, hv.2.2.2]; simp
  rw [hweak.symm, hIcc_eq_Ioi, hprod_Icc, integral_add hi_T1 hi_T2,
    integral_prod T₁ hi_T1, integral_prod T₂ hi_T2]
  have hfub1 : (∫ s in Icc a b, ∫ x : ℝ, T₁ (s, x)) =
      ∫ s in Icc a b, deriv χ s * ∫ x : ℝ, ρ s x * θ (s, x) :=
    integral_congr_ae (Eventually.of_forall fun s ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [T₁]; ring))
  have hfub2 : (∫ s in Icc a b, ∫ x : ℝ, T₂ (s, x)) =
      ∫ s in Icc a b, χ s * ∫ x : ℝ, (ρ s x * deriv (fun τ ↦ θ (τ, x)) s +
        f (ρ s x) * deriv (fun y ↦ θ (s, y)) x) :=
    integral_congr_ae (Eventually.of_forall fun s ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [T₂]; ring))
  rw [hfub1, hfub2]

/-- Strong measurability in time of spatial integrals against a moving smooth cutoff kernel. -/
theorem kernel_diff_slice_aestronglyMeasurable {ρ : ℝ → ℝ → ℝ} {a b : ℝ}
    (hρ_m : MemLp (uncurry ρ) ∞ (volume.restrict (Ioi 0 ×ˢ univ)))
    {h : ℝ → ℝ} (hh : Continuous h) {ψ₀ ψ : ℝ → ℝ} (hψ₀ : Continuous ψ₀)
    (hψ : Continuous ψ) {z : ℝ → ℝ} (hz : ContinuousOn z (Icc a b))
    (ha : 0 < a) (σ η : ℝ) :
    AEStronglyMeasurable
      (fun s ↦ ∫ x : ℝ, h (ρ s x) * (ψ₀ x + σ * ψ ((x - z s) / η)))
      (volume.restrict (Icc a b)) := by
  have hsub : Icc a b ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    fun p hp ↦ ⟨mem_Ioi.mpr (ha.trans_le hp.1.1), trivial⟩
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ univ) =
      (volume.restrict (Icc a b)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hρ_aesm : AEStronglyMeasurable (uncurry ρ) ((volume.restrict (Icc a b)).prod volume) :=
    hρ_m.aestronglyMeasurable.mono_measure (hprod ▸ Measure.restrict_mono hsub le_rfl)
  have hz_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ z p.1)
      ((volume.restrict (Icc a b)).prod volume) :=
    (hz.aemeasurable measurableSet_Icc).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  exact ((hh.comp_aestronglyMeasurable hρ_aesm).mul
    ((hψ₀.comp continuous_snd).aestronglyMeasurable.add
      ((hψ.comp_aestronglyMeasurable
        ((continuous_id.div_const η).comp_aestronglyMeasurable
          (continuous_snd.aestronglyMeasurable.sub hz_aesm))).const_mul σ))).integral_prod_right'

/-- Uniform bound for rescaled kernel integrals of bounded measurable functions. -/
theorem abs_inv_mul_kernel_integral_le {g h ψ : ℝ → ℝ} {m M Ch x₀ η : ℝ}
    (hg_mem : ∀ᵐ x ∂volume, g x ∈ Icc m M)
    (hCh : ∀ y ∈ Icc m M, |h y| ≤ Ch) (hCh0 : 0 ≤ Ch)
    (hψ_int : Integrable (fun y ↦ |ψ y|) volume) (hη : 0 < η) :
    |η⁻¹ * ∫ x : ℝ, h (g x) * ψ ((x - x₀) / η)| ≤ Ch * ∫ y : ℝ, |ψ y| := by
  have hsub_int : Integrable (fun x : ℝ ↦ |ψ ((x - x₀) / η)|) volume := by
    rw [show (fun x : ℝ ↦ |ψ ((x - x₀) / η)|) = fun x ↦ |ψ ((x + (-x₀)) / η)| from by
      ext x; rw [sub_eq_add_neg]]
    exact (hψ_int.comp_div hη.ne').comp_add_right (-x₀)
  have hnorm_le : |∫ x : ℝ, h (g x) * ψ ((x - x₀) / η)| ≤
      ∫ x : ℝ, Ch * |ψ ((x - x₀) / η)| := by
    by_cases hint : Integrable (fun x ↦ h (g x) * ψ ((x - x₀) / η)) volume
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm
        (hsub_int.const_mul Ch) (hg_mem.mono fun x hx ↦ ?_))
      dsimp only; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCh _ hx) (abs_nonneg _)
    · rw [integral_undef hint, abs_zero]
      exact integral_nonneg fun x ↦ mul_nonneg hCh0 (abs_nonneg _)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hη)]
  refine (mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hη).le).trans_eq ?_
  rw [integral_const_mul, ← integral_add_right_eq_self (fun x ↦ |ψ ((x - x₀) / η)|) x₀]
  simp_rw [add_sub_cancel_right]
  rw [Measure.integral_comp_div (fun y ↦ |ψ y|) η, smul_eq_mul, abs_of_pos hη]
  field_simp [hη.ne']

private lemma integrable_kernel_diff_slice {g h ψ₀ ψ : ℝ → ℝ} {m M Ch R₀ σ c η : ℝ}
    (hg_loc : LocallyIntegrable g volume) (hg_mem : ∀ᵐ x ∂volume, g x ∈ Icc m M)
    (hh_cont : Continuous h) (hCh : ∀ y ∈ Icc m M, |h y| ≤ Ch) (hCh0 : 0 ≤ Ch)
    (hψ₀_cont : Continuous ψ₀) (hψ_cont : Continuous ψ)
    (hψ₀_bd : ∀ x, |ψ₀ x| ≤ 1) (hψ_bd : ∃ Cψ, ∀ y, |ψ y| ≤ Cψ)
    (hR₀ : 0 ≤ R₀) (hsupp : ∀ x, R₀ < |x| → ψ₀ x + σ * ψ ((x - c) / η) = 0) :
    Integrable (fun x : ℝ ↦ h (g x) * (ψ₀ x + σ * ψ ((x - c) / η))) volume := by
  obtain ⟨Cψ, hCψ⟩ := hψ_bd
  let Mψ : ℝ := 1 + |σ| * max Cψ 0
  have hMψ : 0 ≤ Mψ := by positivity
  have hm_f : AEStronglyMeasurable
      (fun x : ℝ ↦ h (g x) * (ψ₀ x + σ * ψ ((x - c) / η))) volume :=
    (hh_cont.comp_aestronglyMeasurable hg_loc.aestronglyMeasurable).mul
      (hψ₀_cont.add ((hψ_cont.comp ((continuous_id.sub continuous_const).div_const η)).const_mul
        σ)).aestronglyMeasurable
  refine ((integrableOn_const (C := Ch * Mψ) isCompact_Icc.measure_lt_top.ne
    ).integrable_indicator measurableSet_Icc (s := Icc (-R₀) R₀)).mono' hm_f ?_
  filter_upwards [hg_mem] with x hx
  rw [Real.norm_eq_abs]
  by_cases hxS : x ∈ Icc (-R₀) R₀
  · rw [indicator_of_mem hxS, abs_mul]
    refine mul_le_mul (hCh _ hx) ((abs_add_le _ _).trans (add_le_add (hψ₀_bd x) ?_))
      (abs_nonneg _) hCh0
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hCψ _).trans (le_max_left _ _)) (abs_nonneg _)
  · have hgt : R₀ < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hxS
      rcases hxS with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [hsupp x hgt, indicator_of_notMem hxS]

private lemma abs_integral_kernel_diff_sub_le {g h ψ₀ ψ : ℝ → ℝ} {m M Ch R₀ Rz a b σ η c₀ c₁ : ℝ}
    {Lψ : ℝ≥0} (hg_loc : LocallyIntegrable g volume)
    (hg_mem : ∀ᵐ x ∂volume, g x ∈ Icc m M) (hh_cont : Continuous h)
    (hCh : ∀ y ∈ Icc m M, |h y| ≤ Ch) (hCh0 : 0 ≤ Ch)
    (hψ₀_cont : Continuous ψ₀) (hψ₀_bd : ∀ x, |ψ₀ x| ≤ 1)
    (hψ_lip : LipschitzWith Lψ ψ) (hψ_bd : ∃ Cψ, ∀ y, |ψ y| ≤ Cψ)
    (hψ_lo : ∀ y ≤ -1, ψ y = c₀) (hψ_hi : ∀ y ≥ 1, ψ y = c₁)
    (hR₀ : Rz + 1 ≤ R₀)
    (hsupp : ∀ c, |c| ≤ Rz → ∀ x, R₀ < |x| → ψ₀ x + σ * ψ ((x - c) / η) = 0)
    (ha : |a| ≤ Rz) (hb : |b| ≤ Rz) (hη : η ∈ Ioo (0 : ℝ) 1) (hσ : |σ| ≤ 1) :
    |(∫ x : ℝ, h (g x) * (ψ₀ x + σ * ψ ((x - a) / η))) -
      (∫ x : ℝ, h (g x) * (ψ₀ x + σ * ψ ((x - b) / η)))| ≤
      (2 * (Rz + 1) * Ch * (Lψ : ℝ) * η⁻¹) * |a - b| := by
  have hRz0 : 0 ≤ Rz := (abs_nonneg a).trans ha
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hia := integrable_kernel_diff_slice hg_loc hg_mem hh_cont hCh hCh0 hψ₀_cont
    hψ_lip.continuous hψ₀_bd hψ_bd hR₀0 (hsupp a ha)
  have hib := integrable_kernel_diff_slice hg_loc hg_mem hh_cont hCh hCh0 hψ₀_cont
    hψ_lip.continuous hψ₀_bd hψ_bd hR₀0 (hsupp b hb)
  rw [← integral_sub hia hib, ← Real.norm_eq_abs]
  let S : Set ℝ := Icc (-(Rz + 1)) (Rz + 1)
  have hsub_ae : ∀ᵐ x ∂volume,
      ‖h (g x) * (ψ₀ x + σ * ψ ((x - a) / η)) -
        h (g x) * (ψ₀ x + σ * ψ ((x - b) / η))‖ ≤
        S.indicator (fun _ ↦ Ch * ((Lψ : ℝ) * η⁻¹ * |a - b|)) x := by
    filter_upwards [hg_mem] with x hx
    rw [Real.norm_eq_abs, show h (g x) * (ψ₀ x + σ * ψ ((x - a) / η)) -
      h (g x) * (ψ₀ x + σ * ψ ((x - b) / η)) =
      h (g x) * (σ * (ψ ((x - a) / η) - ψ ((x - b) / η))) by ring, abs_mul, abs_mul]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      have hdl : |ψ ((x - a) / η) - ψ ((x - b) / η)| ≤ (Lψ : ℝ) * η⁻¹ * |a - b| := by
        have h1 := hψ_lip.dist_le_mul ((x - a) / η) ((x - b) / η)
        rw [Real.dist_eq, Real.dist_eq, show (x - a) / η - (x - b) / η = -(a - b) / η by ring,
          abs_div, abs_neg, abs_of_pos hη.1] at h1
        exact h1.trans_eq (by ring)
      calc |h (g x)| * (|σ| * |ψ ((x - a) / η) - ψ ((x - b) / η)|)
          ≤ Ch * (1 * ((Lψ : ℝ) * η⁻¹ * |a - b|)) :=
            mul_le_mul (hCh _ hx) (mul_le_mul hσ hdl (abs_nonneg _) zero_le_one)
              (by positivity) hCh0
        _ = Ch * ((Lψ : ℝ) * η⁻¹ * |a - b|) := by ring
    · have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
      rw [mem_Icc, not_and_or, not_le, not_le] at hxS
      rcases hxS with hlt | hgt
      · rw [hψ_lo _ ((div_le_iff₀ hη.1).mpr (by nlinarith [hη.2])),
          hψ_lo _ ((div_le_iff₀ hη.1).mpr (by nlinarith [hη.2])),
          sub_self, abs_zero, mul_zero, mul_zero,
          indicator_of_notMem (s := S) (fun hm ↦ hlt.not_ge hm.1)]
      · rw [hψ_hi _ ((le_div_iff₀ hη.1).mpr (by nlinarith [hη.2])),
          hψ_hi _ ((le_div_iff₀ hη.1).mpr (by nlinarith [hη.2])),
          sub_self, abs_zero, mul_zero, mul_zero,
          indicator_of_notMem (s := S) (fun hm ↦ hgt.not_ge hm.2)]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hia.sub hib).norm ((integrableOn_const (C := Ch * ((Lψ : ℝ) * η⁻¹ *
      |a - b|)) isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc)
      hsub_ae).trans_eq ?_)
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

/-- Weak-formulation identity for a moving smooth spatial cutoff `ψ₀ x + σ * ψ ((x - z s) / η)`
evaluated along an absolutely continuous trajectory `z` on `[a, b]`. -/
theorem weakSol_kernel_diff_limit {f : ℝ → ℝ} (hf : Continuous f)
    {ρ : ℝ → ℝ → ℝ} (hρ : IsScalarWeakSol1D f ρ) {m M : ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ Ioo a b)
    {ψ₀ ψ : ℝ → ℝ} (hψ₀_cd : ContDiff ℝ ∞ ψ₀) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ₀_bd : ∀ x, |ψ₀ x| ≤ 1)
    {Cψ Cdψ : ℝ} (hψ_bd : ∀ y, |ψ y| ≤ Cψ) (hdψ_bd : ∀ y, |deriv ψ y| ≤ Cdψ)
    {Lψ Ldψ : ℝ≥0} (hψ_lip : LipschitzWith Lψ ψ) (hdψ_lip : LipschitzWith Ldψ (deriv ψ))
    {c₀ c₁ : ℝ} (hψ_lo : ∀ y ≤ -1, ψ y = c₀) (hψ_hi : ∀ y ≥ 1, ψ y = c₁)
    (hdψ_ts : tsupport (deriv ψ) ⊆ Ioo (-1) 1)
    {z : ℝ → ℝ} (hz : ODE.IsAbsolutelyContinuousOn z a b)
    {Rz R₀ σ η : ℝ} (hz_bd : ∀ s ∈ Icc a b, |z s| ≤ Rz) (hR₀ : Rz + 2 ≤ R₀)
    (hsupp : ∀ c, |c| ≤ Rz + 1 → ∀ x, R₀ < |x| → ψ₀ x + σ * ψ ((x - c) / η) = 0)
    (hsupp_dψ₀ : ∀ x, R₀ < |x| → deriv ψ₀ x = 0)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hσ : |σ| ≤ 1)
    (hdψ₀_int : IntegrableOn (fun s ↦ χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) (Icc a b) volume) :
    (∫ s in Icc a b, deriv χ s * ∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η))) +
      ∫ s in Icc a b, χ s *
        ((∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
         σ * η⁻¹ * (∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z s) / η)) -
         σ * η⁻¹ * deriv z s * (∫ x : ℝ, ρ s x * deriv ψ ((x - z s) / η))) = 0 := by
  obtain ⟨B, Cf, hB, hCf, hpt_bd, _⟩ := ae_bounds_of_mem_Icc hf hρ_mem
  have hsub_Ioi : Icc a b ⊆ Ioi 0 := fun s hs ↦ mem_Ioi.mpr (ha.trans_le hs.1)
  have hs_slice : ∀ᵐ s ∂volume.restrict (Icc a b),
      LocallyIntegrable (ρ s) volume ∧ ∀ᵐ x ∂volume, ρ s x ∈ Icc m M :=
    ae_restrict_of_ae_restrict_of_subset hsub_Ioi
      (ae_slice_locallyIntegrable_and_mem_Icc (isScalarWeakSol1D_iff.mp hρ).1 hρ_mem)
  obtain ⟨z_k, hz_k_cd, hunif, hl1⟩ := exists_smooth_traj_approx hab.le hz
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one)
  have hz_k_bd : ∀ k ≥ K₀, ∀ s ∈ Icc a b, |z_k k s| ≤ Rz + 1 := fun k hk s hs ↦ by
    have h1 := hK₀ k hk s hs; rw [dist_comm, Real.dist_eq] at h1
    linarith [abs_sub_abs_le_abs_sub (z_k k s) (z s), hz_bd s hs]
  have hRz0 : 0 ≤ Rz + 1 := by linarith [(abs_nonneg (z a)).trans (hz_bd a ⟨le_rfl, hab.le⟩)]
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hsupp_dψ : ∀ c, |c| ≤ Rz + 1 → ∀ x, Rz + 2 < |x| → 0 + (1 : ℝ) * deriv ψ ((x - c) / η) = 0 :=
    fun c hc x hx ↦ by
      rw [zero_add, one_mul]; refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have hioo := hdψ_ts hm; rw [mem_Ioo, lt_div_iff₀ hη.1, div_lt_iff₀ hη.1] at hioo
      have := abs_le.mp hc
      rcases lt_or_ge x 0 with hn | hp
      · rw [abs_of_neg hn] at hx; linarith [hη.2]
      · rw [abs_of_nonneg hp] at hx; linarith [hη.2]
  have hdψ_lo : ∀ y ≤ -1, deriv ψ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hdψ_ts hm).1]
  have hdψ_hi : ∀ y ≥ 1, deriv ψ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hdψ_ts hm).2]
  have hdψ_int1 : Integrable (fun y : ℝ ↦ |deriv ψ y|) volume :=
    ((hψ_cd.of_le (by simp)).continuous_deriv le_rfl).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        fun y hy ↦ Ioo_subset_Icc_self (hdψ_ts (subset_tsupport _ hy))).abs
  obtain ⟨Cχ, hCχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  obtain ⟨Cdχ, hCdχ⟩ := hχ_cs.deriv.exists_bound_of_continuous
    ((hχ_cd.of_le (by simp)).continuous_deriv le_rfl)
  let Cχ0 : ℝ := max Cχ 0; let Cdχ0 : ℝ := max Cdχ 0
  have hCχ_bd : ∀ s, |χ s| ≤ Cχ0 := fun s ↦
    (Real.norm_eq_abs (χ s) ▸ hCχ s).trans (le_max_left _ _)
  have hCdχ_bd : ∀ s, |deriv χ s| ≤ Cdχ0 := fun s ↦
    (Real.norm_eq_abs (deriv χ s) ▸ hCdχ s).trans (le_max_left _ _)
  have hχ_int : IntegrableOn χ (Icc a b) volume :=
    hχ_cd.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hdχ_int : IntegrableOn (deriv χ) (Icc a b) volume :=
    ((hχ_cd.of_le (by simp)).continuous_deriv le_rfl).continuousOn.integrableOn_compact
      isCompact_Icc
  obtain ⟨vz, hvz_int, hvz_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hz
  have hdz_int : IntegrableOn (deriv z) (Icc a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hvz_int).congr_fun_ae
      ((ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hvz_int hvz_rep).mono
        fun s hs ↦ hs.deriv.symm)
  have hdzk_int : ∀ k, IntegrableOn (deriv (z_k k)) (Icc a b) volume := fun k ↦
    (((hz_k_cd k).of_le (by simp)).continuous_deriv le_rfl).continuousOn.integrableOn_compact
      isCompact_Icc
  have hz_cont := hz.continuousOn hab.le
  have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  have hdψ_cont : Continuous (deriv ψ) := hψ1.continuous_deriv le_rfl
  have hi1_fun : ∀ (z₀ : ℝ → ℝ), ContinuousOn z₀ (Icc a b) → (∀ s ∈ Icc a b, |z₀ s| ≤ Rz + 1) →
      IntegrableOn (fun s ↦ deriv χ s * ∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z₀ s) / η)))
        (Icc a b) volume := fun z₀ hz₀c hz₀b ↦ by
    let Mψ : ℝ := 2 * R₀ * B * (1 + max Cψ 0)
    refine Integrable.mono' (integrableOn_const (C := Cdχ0 * Mψ) isCompact_Icc.measure_lt_top.ne)
      (hdχ_int.aestronglyMeasurable.mul
        (kernel_diff_slice_aestronglyMeasurable (isScalarWeakSol1D_iff.mp hρ).1 continuous_id
          hψ₀_cd.continuous hψ_cd.continuous hz₀c ha σ η)) ?_
    filter_upwards [hs_slice, ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
    have hi_x := integrable_kernel_diff_slice hloc hmem continuous_id
      (fun y hy ↦ (hpt_bd y hy).1) hB
      hψ₀_cd.continuous hψ_cd.continuous hψ₀_bd ⟨Cψ, hψ_bd⟩ hR₀0 (hsupp _ (hz₀b s hs))
    rw [Real.norm_eq_abs, abs_mul]
    have hbd_x : |∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z₀ s) / η))| ≤ Mψ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hae_x : ∀ᵐ x ∂volume, ‖ρ s x * (ψ₀ x + σ * ψ ((x - z₀ s) / η))‖ ≤
          (Icc (-R₀) R₀).indicator (fun _ ↦ B * (1 + max Cψ 0)) x :=
        hmem.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          by_cases hxS : x ∈ Icc (-R₀) R₀
          · rw [indicator_of_mem hxS, abs_mul]
            refine mul_le_mul (hpt_bd _ hx).1 ((abs_add_le _ _).trans (add_le_add (hψ₀_bd x) ?_))
              (abs_nonneg _) hB
            rw [abs_mul]; exact (mul_le_mul hσ ((hψ_bd _).trans (le_max_left _ _))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          · have hgt : R₀ < |x| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hxS
              rcases hxS with hlt | hgt
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; linarith
            simp [hsupp _ (hz₀b s hs) x hgt, indicator_of_notMem hxS]
      refine (integral_mono_ae hi_x.norm ((integrableOn_const (C := B * (1 + max Cψ 0))
        isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc) hae_x).trans_eq ?_
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; dsimp [Mψ]; ring
    exact mul_le_mul (hCdχ_bd s) hbd_x (abs_nonneg _) (le_max_right _ _)
  have hi2b_fun : ∀ (z₀ : ℝ → ℝ), ContinuousOn z₀ (Icc a b) →
      IntegrableOn (fun s ↦ χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z₀ s) / η))
        (Icc a b) volume := fun z₀ hz₀c ↦ by
    refine Integrable.mono' (integrableOn_const (C := Cχ0 * (Cf * ∫ y : ℝ, |deriv ψ y|))
        isCompact_Icc.measure_lt_top.ne) (((hχ_int.aestronglyMeasurable.mul_const _).mul
        ((kernel_diff_slice_aestronglyMeasurable (isScalarWeakSol1D_iff.mp hρ).1 hf continuous_zero
          hdψ_cont hz₀c ha 1 η).congr (Eventually.of_forall fun s ↦ by simp)))) ?_
    filter_upwards [hs_slice] with s ⟨_, hmem⟩
    rw [Real.norm_eq_abs, show χ s * (σ * η⁻¹) * ∫ x, f (ρ s x) * deriv ψ ((x - z₀ s) / η) =
      χ s * σ * (η⁻¹ * ∫ x, f (ρ s x) * deriv ψ ((x - z₀ s) / η)) by ring, abs_mul, abs_mul]
    have hk := abs_inv_mul_kernel_integral_le hmem (fun y hy ↦ (hpt_bd y hy).2) hCf
      hdψ_int1 hη.1 (x₀ := z₀ s)
    exact (mul_le_mul (mul_le_mul (hCχ_bd s) hσ (abs_nonneg _) (le_max_right _ _) |>.trans_eq
      (mul_one _)) hk (abs_nonneg _) (le_max_right _ _))
  have hi2c_fun : ∀ (z₀ : ℝ → ℝ), ContinuousOn z₀ (Icc a b) →
      IntegrableOn (deriv z₀) (Icc a b) volume →
      IntegrableOn (fun s ↦ χ s * (σ * η⁻¹) * deriv z₀ s *
        ∫ x : ℝ, ρ s x * deriv ψ ((x - z₀ s) / η)) (Icc a b) volume := fun z₀ hz₀c hdz₀ ↦ by
    refine Integrable.mono' (hdz₀.abs.const_mul (Cχ0 * (B * ∫ y : ℝ, |deriv ψ y|)))
      (((hχ_int.aestronglyMeasurable.mul_const _).mul hdz₀.aestronglyMeasurable).mul
        ((kernel_diff_slice_aestronglyMeasurable (isScalarWeakSol1D_iff.mp hρ).1 continuous_id
          continuous_zero hdψ_cont hz₀c ha 1 η).congr (Eventually.of_forall fun s ↦ by simp))) ?_
    filter_upwards [hs_slice] with s ⟨_, hmem⟩
    rw [Real.norm_eq_abs,
      show χ s * (σ * η⁻¹) * deriv z₀ s * ∫ x, ρ s x * deriv ψ ((x - z₀ s) / η) =
      (χ s * σ) * (deriv z₀ s * (η⁻¹ * ∫ x, ρ s x * deriv ψ ((x - z₀ s) / η))) by ring, abs_mul,
      abs_mul, abs_mul]
    have hk := abs_inv_mul_kernel_integral_le hmem (fun y hy ↦ (hpt_bd y hy).1) hB
      hdψ_int1 hη.1 (x₀ := z₀ s) (h := id)
    exact (mul_le_mul ((mul_le_mul (hCχ_bd s) hσ (abs_nonneg _) (le_max_right _ _)).trans_eq
      (mul_one _)) (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)).trans_eq (by ring)
  have hdψ₀_cs : HasCompactSupport (deriv ψ₀) := HasCompactSupport.of_support_subset_isCompact
    (ProperSpace.isCompact_closedBall 0 R₀) fun x hx ↦
      Metric.mem_closedBall.mpr (by rw [dist_zero_right, Real.norm_eq_abs]
                                    exact le_of_not_gt fun hgt ↦ hx (hsupp_dψ₀ x hgt))
  obtain ⟨Cdψ₀, hCdψ₀⟩ := hdψ₀_cs.exists_bound_of_continuous
    ((hψ₀_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_deriv le_rfl)
  have hCdψ₀_bd : ∀ x, |deriv ψ₀ x| ≤ max Cdψ₀ 0 := fun x ↦
    (Real.norm_eq_abs (deriv ψ₀ x) ▸ hCdψ₀ x).trans (le_max_left _ _)
  have heq_k : ∀ k ≥ K₀,
      (∫ s in Icc a b, deriv χ s * ∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z_k k s) / η))) +
      ((∫ s in Icc a b, χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
       (∫ s in Icc a b, χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k k s) / η)) -
       (∫ s in Icc a b, χ s * (σ * η⁻¹) * deriv (z_k k) s *
         ∫ x : ℝ, ρ s x * deriv ψ ((x - z_k k s) / η))) = 0 := fun k hk ↦ by
    let θk : ℝ × ℝ → ℝ := fun p ↦ ψ₀ p.2 + σ * ψ ((p.2 - z_k k p.1) / η)
    have hθk_cd : ContDiff ℝ ∞ θk :=
      (hψ₀_cd.comp contDiff_snd).add
        (contDiff_const.mul
        (hψ_cd.comp ((contDiff_snd.sub ((hz_k_cd k).comp contDiff_fst)).div_const η)))
    have hsplit := weakSol_prod_split hf hρ hρ_mem ha hχ_cd hχ_ts hθk_cd
      fun s hs x hx ↦ hsupp (z_k k s) (hz_k_bd k hk s hs) x hx
    have hdt_k : ∀ s x : ℝ, deriv (fun τ ↦ θk (τ, x)) s =
        -σ * deriv (z_k k) s * (η⁻¹ * deriv ψ ((x - z_k k s) / η)) := fun s x ↦ by
      have hz1 : HasDerivAt (z_k k) (deriv (z_k k) s) s :=
        (((hz_k_cd k).of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).differentiable
          one_ne_zero s).hasDerivAt
      have h1 : HasDerivAt (fun τ ↦ θk (τ, x))
          (σ * (deriv ψ ((x - z_k k s) / η) * ((0 - deriv (z_k k) s) / η))) s :=
        (((hψ1.differentiable one_ne_zero _).hasDerivAt.comp s
          (((hasDerivAt_const s x).sub hz1).div_const η)).const_mul σ).const_add (ψ₀ x)
      exact h1.deriv.trans (by ring)
    have hdx_k : ∀ s x : ℝ, deriv (fun y ↦ θk (s, y)) x =
        deriv ψ₀ x + σ * (η⁻¹ * deriv ψ ((x - z_k k s) / η)) := fun s x ↦ by
      have hψ₀1 : HasDerivAt ψ₀ (deriv ψ₀ x) x :=
        ((hψ₀_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).differentiable one_ne_zero x).hasDerivAt
      have h1 : HasDerivAt (fun y ↦ θk (s, y))
          (deriv ψ₀ x + σ * (deriv ψ ((x - z_k k s) / η) * (1 / η))) x :=
        hψ₀1.add (((hψ1.differentiable one_ne_zero _).hasDerivAt.comp x
          (((hasDerivAt_id x).sub_const (z_k k s)).div_const η)).const_mul σ)
      exact h1.deriv.trans (by ring)
    have h2_eq : ∫ s in Icc a b, χ s * ∫ x : ℝ, (ρ s x * deriv (fun τ ↦ θk (τ, x)) s +
          f (ρ s x) * deriv (fun y ↦ θk (s, y)) x) =
        (∫ s in Icc a b, χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
        (∫ s in Icc a b, χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k k s) / η)) -
        (∫ s in Icc a b, χ s * (σ * η⁻¹) * deriv (z_k k) s *
          ∫ x : ℝ, ρ s x * deriv ψ ((x - z_k k s) / η)) := by
      have hi2b_k := hi2b_fun _ (hz_k_cd k).continuous.continuousOn
      have hi2c_k := hi2c_fun _ (hz_k_cd k).continuous.continuousOn (hdzk_int k)
      have hsub_eq : (∫ s in Icc a b, χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
            (∫ s in Icc a b, χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k k s) / η)) -
            (∫ s in Icc a b, χ s * (σ * η⁻¹) * deriv (z_k k) s *
              ∫ x : ℝ, ρ s x * deriv ψ ((x - z_k k s) / η)) =
          ∫ s in Icc a b, (χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
            (χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k k s) / η)) -
            (χ s * (σ * η⁻¹) * deriv (z_k k) s *
              ∫ x : ℝ, ρ s x * deriv ψ ((x - z_k k s) / η)) := by
        rw [← integral_add hdψ₀_int hi2b_k]
        exact (integral_sub (hdψ₀_int.add hi2b_k) hi2c_k).symm
      rw [hsub_eq]
      refine integral_congr_ae ?_
      filter_upwards [hs_slice, ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
      have hi_f0 : Integrable (fun x ↦ f (ρ s x) * deriv ψ₀ x) volume := by
        have hsm := (hf.comp_aestronglyMeasurable hloc.aestronglyMeasurable).mul
          ((hψ₀_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).continuous_deriv
            le_rfl).aestronglyMeasurable
        refine ((integrableOn_const (C := Cf * max Cdψ₀ 0) isCompact_Icc.measure_lt_top.ne
          ).integrable_indicator measurableSet_Icc (s := Icc (-R₀) R₀)).mono' hsm ?_
        filter_upwards [hmem] with x hx
        rw [Real.norm_eq_abs]
        by_cases hxS : x ∈ Icc (-R₀) R₀
        · rw [indicator_of_mem hxS, abs_mul]
          exact mul_le_mul (hpt_bd _ hx).2 (hCdψ₀_bd x) (abs_nonneg _) hCf
        · have hgt : R₀ < |x| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hxS
            rcases hxS with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          simp [hsupp_dψ₀ x hgt, indicator_of_notMem hxS]
      have hi_fdψ : Integrable (fun x ↦ f (ρ s x) * deriv ψ ((x - z_k k s) / η)) volume := by
        simpa only [Pi.zero_apply, zero_add, one_mul] using
          integrable_kernel_diff_slice hloc hmem hf
          (fun y hy ↦ (hpt_bd y hy).2) hCf continuous_zero hdψ_cont (by simp) ⟨Cdψ, hdψ_bd⟩
          hR₀0 (fun x hx ↦ hsupp_dψ _ (hz_k_bd k hk s hs) x (by linarith))
      have hi_ρdψ : Integrable (fun x ↦ ρ s x * deriv ψ ((x - z_k k s) / η)) volume := by
        simpa only [Pi.zero_apply, id_eq, zero_add, one_mul] using integrable_kernel_diff_slice hloc
          hmem continuous_id (fun y hy ↦ (hpt_bd y hy).1) hB continuous_zero hdψ_cont (by simp)
          ⟨Cdψ, hdψ_bd⟩ hR₀0 (fun x hx ↦ hsupp_dψ _ (hz_k_bd k hk s hs) x (by linarith))
      have hint_eq : ∫ x : ℝ, (ρ s x * deriv (fun τ ↦ θk (τ, x)) s +
            f (ρ s x) * deriv (fun y ↦ θk (s, y)) x) =
          (∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
          (σ * η⁻¹) * (∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k k s) / η)) -
          (σ * η⁻¹ * deriv (z_k k) s) * (∫ x : ℝ, ρ s x * deriv ψ ((x - z_k k s) / η)) := by
        have hrew : (fun x : ℝ ↦ ρ s x * deriv (fun τ ↦ θk (τ, x)) s +
              f (ρ s x) * deriv (fun y ↦ θk (s, y)) x) =
            fun x ↦ (f (ρ s x) * deriv ψ₀ x +
              (σ * η⁻¹) * (f (ρ s x) * deriv ψ ((x - z_k k s) / η))) -
              (σ * η⁻¹ * deriv (z_k k) s) * (ρ s x * deriv ψ ((x - z_k k s) / η)) := by
          ext x; rw [hdt_k, hdx_k]; ring
        have hi12 : Integrable (fun x ↦ f (ρ s x) * deriv ψ₀ x +
            (σ * η⁻¹) * (f (ρ s x) * deriv ψ ((x - z_k k s) / η))) volume :=
          hi_f0.add (hi_fdψ.const_mul _)
        rw [hrew, integral_sub hi12 (hi_ρdψ.const_mul _),
          integral_add hi_f0 (hi_fdψ.const_mul _), integral_const_mul, integral_const_mul]
      rw [hint_eq]; ring
    rw [← h2_eq, ← hsplit]
  have hη_pos : 0 < η := hη.1
  have hCχ0 : 0 ≤ Cχ0 := le_max_right _ _
  have hsup : Tendsto (fun k ↦ ⨆ s ∈ Icc a b, |z_k (k + K₀) s - z s|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun s ↦
      Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    refine lt_of_le_of_lt (ciSup_le fun s ↦ ?_) (half_lt_self hε)
    by_cases hs : s ∈ Icc a b
    · simp only [ciSup_pos hs]
      have h1 := hN (k + K₀) (by omega) s hs; rw [dist_comm, Real.dist_eq] at h1; exact h1.le
    · simp [hs]; linarith
  have hS_bd_all : ∀ k, ∀ s ∈ Icc a b,
      |z_k (k + K₀) s - z s| ≤ ⨆ t ∈ Icc a b, |z_k (k + K₀) t - z t| := fun k s hs ↦ by
    have hbdd : BddAbove (range fun t ↦ ⨆ (_ : t ∈ Icc a b), |z_k (k + K₀) t - z t|) :=
      ⟨2 * (Rz + 1), by
        rintro _ ⟨t, rfl⟩; by_cases ht : t ∈ Icc a b
        · simp only [ciSup_pos ht]
          have h1 := hz_k_bd _ (Nat.le_add_left K₀ k) t ht; have h2 := hz_bd t ht
          have h3 := abs_sub_le (z_k (k + K₀) t) 0 (z t)
          rw [sub_zero, zero_sub, abs_neg] at h3; linarith
        · simp [ht]; linarith⟩
    exact le_ciSup_of_le hbdd s (by simp [hs])
  have hlim1 : Tendsto (fun k ↦ ∫ s in Icc a b, deriv χ s *
        ∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z_k k s) / η))) atTop
      (𝓝 (∫ s in Icc a b, deriv χ s * ∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η)))) := by
    rw [← tendsto_add_atTop_iff_nat K₀, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by
        simpa only [mul_zero] using
          hsup.const_mul ((b - a) * (Cdχ0 * (2 * (Rz + 2) * B * (Lψ : ℝ) * η⁻¹))))
    have hiA := hi1_fun (z_k (k + K₀)) (hz_k_cd _).continuous.continuousOn
      (hz_k_bd _ (Nat.le_add_left K₀ k))
    have hiB := hi1_fun z hz_cont fun s hs ↦ (hz_bd s hs).trans (by linarith)
    rw [← integral_sub hiA hiB]
    refine (norm_integral_le_integral_norm _).trans ?_
    let S_k := ⨆ s ∈ Icc a b, |z_k (k + K₀) s - z s|
    refine (integral_mono_ae (hiA.sub hiB).norm
      (integrableOn_const (C := Cdχ0 * (2 * (Rz + 2) * B * (Lψ : ℝ) * η⁻¹) * S_k)
        isCompact_Icc.measure_lt_top.ne) ?_).trans_eq ?_
    · filter_upwards [hs_slice, ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have hdiff := abs_integral_kernel_diff_sub_le hloc hmem continuous_id
        (fun y hy ↦ (hpt_bd y hy).1) hB hψ₀_cd.continuous hψ₀_bd hψ_lip ⟨Cψ, hψ_bd⟩ hψ_lo hψ_hi
        (show Rz + 1 + 1 ≤ R₀ by linarith) hsupp (hz_k_bd _ (Nat.le_add_left K₀ k) s hs)
        ((hz_bd s hs).trans (by linarith)) hη hσ
      calc |deriv χ s| * |(∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z_k (k + K₀) s) / η))) -
              (∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η)))|
          ≤ Cdχ0 * ((2 * (Rz + 1 + 1) * B * (Lψ : ℝ) * η⁻¹) * |z_k (k + K₀) s - z s|) :=
            mul_le_mul (hCdχ_bd s) hdiff (abs_nonneg _) (le_max_right _ _)
        _ ≤ Cdχ0 * ((2 * (Rz + 1 + 1) * B * (Lψ : ℝ) * η⁻¹) * S_k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hS_bd_all k s hs) (by positivity)) (le_max_right _ _)
        _ = Cdχ0 * (2 * (Rz + 2) * B * (Lψ : ℝ) * η⁻¹) * S_k := by ring
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]; ring
  have hlim2b : Tendsto (fun k ↦ ∫ s in Icc a b, χ s * (σ * η⁻¹) *
        ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k k s) / η)) atTop
      (𝓝 (∫ s in Icc a b, χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z s) / η))) := by
    rw [← tendsto_add_atTop_iff_nat K₀, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by
        simpa only [mul_zero] using
          hsup.const_mul ((b - a) * (Cχ0 * η⁻¹ * (2 * (Rz + 2) * Cf * (Ldψ : ℝ) * η⁻¹))))
    have hiA := hi2b_fun (z_k (k + K₀)) (hz_k_cd _).continuous.continuousOn
    have hiB := hi2b_fun z hz_cont
    rw [← integral_sub hiA hiB]
    refine (norm_integral_le_integral_norm _).trans ?_
    let S_k := ⨆ s ∈ Icc a b, |z_k (k + K₀) s - z s|
    refine (integral_mono_ae (hiA.sub hiB).norm
      (integrableOn_const (C := Cχ0 * η⁻¹ * (2 * (Rz + 2) * Cf * (Ldψ : ℝ) * η⁻¹) * S_k)
        isCompact_Icc.measure_lt_top.ne) ?_).trans_eq ?_
    · filter_upwards [hs_slice, ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hη.1)]
      have hdiff := abs_integral_kernel_diff_sub_le (ψ₀ := fun _ ↦ 0) (σ := 1) (R₀ := Rz + 2)
        hloc hmem hf (fun y hy ↦ (hpt_bd y hy).2) hCf continuous_zero (by simp) hdψ_lip
        ⟨Cdψ, hdψ_bd⟩ hdψ_lo hdψ_hi (by linarith) hsupp_dψ
        (hz_k_bd _ (Nat.le_add_left K₀ k) s hs)
          ((hz_bd s hs).trans (by linarith)) hη (by norm_num)
      simp only [zero_add, one_mul] at hdiff
      have h1 : |χ s| * (|σ| * η⁻¹) ≤ Cχ0 * η⁻¹ := by
        have := mul_le_mul (hCχ_bd s) hσ (abs_nonneg _) (le_max_right _ _)
        rw [mul_one] at this
        calc |χ s| * (|σ| * η⁻¹) = |χ s| * |σ| * η⁻¹ := by ring
          _ ≤ Cχ0 * η⁻¹ := mul_le_mul_of_nonneg_right this (inv_pos.mpr hη.1).le
      calc |χ s| * (|σ| * η⁻¹) * |(∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k (k + K₀) s) / η)) -
              (∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z s) / η))|
          ≤ (Cχ0 * η⁻¹) * ((2 * (Rz + 1 + 1) * Cf * (Ldψ : ℝ) * η⁻¹) * |z_k (k + K₀) s - z s|) :=
            mul_le_mul h1 hdiff (abs_nonneg _) (by positivity)
        _ ≤ (Cχ0 * η⁻¹) * ((2 * (Rz + 1 + 1) * Cf * (Ldψ : ℝ) * η⁻¹) * S_k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hS_bd_all k s hs) (by positivity)) (by positivity)
        _ = Cχ0 * η⁻¹ * (2 * (Rz + 2) * Cf * (Ldψ : ℝ) * η⁻¹) * S_k := by ring
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]; ring
  have hlim2c : Tendsto (fun k ↦ ∫ s in Icc a b, χ s * (σ * η⁻¹) * deriv (z_k k) s *
        ∫ x : ℝ, ρ s x * deriv ψ ((x - z_k k s) / η)) atTop
      (𝓝 (∫ s in Icc a b, χ s * (σ * η⁻¹) * deriv z s *
        ∫ x : ℝ, ρ s x * deriv ψ ((x - z s) / η))) := by
    rw [← tendsto_add_atTop_iff_nat K₀, tendsto_iff_norm_sub_tendsto_zero]
    let C₁ : ℝ := Cχ0 * (B * ∫ y : ℝ, |deriv ψ y|)
    let C₂ : ℝ := Cχ0 * η⁻¹ * (2 * (Rz + 2) * B * (Ldψ : ℝ) * η⁻¹) * ∫ s in Icc a b, |deriv z s|
    have hl1_shift : Tendsto (fun k ↦ ∫ s in Icc a b, |deriv (z_k (k + K₀)) s - deriv z s|)
        atTop (𝓝 0) := hl1.comp (tendsto_add_atTop_nat K₀)
    have hrhs_lim : Tendsto (fun k ↦ C₁ * (∫ s in Icc a b, |deriv (z_k (k + K₀)) s - deriv z s|) +
        C₂ * (⨆ s ∈ Icc a b, |z_k (k + K₀) s - z s|)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hl1_shift.const_mul C₁).add (hsup.const_mul C₂)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs_lim
    have hiA := hi2c_fun (z_k (k + K₀)) (hz_k_cd _).continuous.continuousOn (hdzk_int _)
    have hiB := hi2c_fun z hz_cont hdz_int
    rw [← integral_sub hiA hiB]
    refine (norm_integral_le_integral_norm _).trans ?_
    let S_k := ⨆ s ∈ Icc a b, |z_k (k + K₀) s - z s|
    have hdom1 : IntegrableOn (fun s ↦ C₁ * |deriv (z_k (k + K₀)) s - deriv z s|)
        (Icc a b) volume := ((hdzk_int (k + K₀)).sub hdz_int).abs.const_mul C₁
    have hdom2 : IntegrableOn (fun s ↦
        (Cχ0 * η⁻¹ * (2 * (Rz + 2) * B * (Ldψ : ℝ) * η⁻¹) * S_k) * |deriv z s|)
        (Icc a b) volume := hdz_int.abs.const_mul _
    refine (integral_mono_ae (hiA.sub hiB).norm (hdom1.add hdom2) ?_).trans_eq ?_
    · filter_upwards [hs_slice, ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
      dsimp only [Pi.sub_apply, Pi.add_apply]
      let I_k := ∫ x : ℝ, ρ s x * deriv ψ ((x - z_k (k + K₀) s) / η)
      let I_0 := ∫ x : ℝ, ρ s x * deriv ψ ((x - z s) / η)
      rw [Real.norm_eq_abs, show χ s * (σ * η⁻¹) * deriv (z_k (k + K₀)) s * I_k -
          χ s * (σ * η⁻¹) * deriv z s * I_0 =
        (χ s * σ) * (deriv (z_k (k + K₀)) s - deriv z s) * (η⁻¹ * I_k) +
        (χ s * (σ * η⁻¹)) * deriv z s * (I_k - I_0) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul]
        have hk := abs_inv_mul_kernel_integral_le hmem (fun y hy ↦ (hpt_bd y hy).1) hB
          hdψ_int1 hη.1 (x₀ := z_k (k + K₀) s) (h := id)
        have h1 : |χ s| * |σ| ≤ Cχ0 :=
          (mul_le_mul (hCχ_bd s) hσ (abs_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
        calc |χ s| * |σ| * |deriv (z_k (k + K₀)) s - deriv z s| * |η⁻¹ * I_k|
            ≤ Cχ0 * |deriv (z_k (k + K₀)) s - deriv z s| * (B * ∫ y : ℝ, |deriv ψ y|) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hk (abs_nonneg _)
                (mul_nonneg (le_max_right _ _) (abs_nonneg _))
          _ = C₁ * |deriv (z_k (k + K₀)) s - deriv z s| := by dsimp [C₁]; ring
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hη.1)]
        have hdiff := abs_integral_kernel_diff_sub_le (ψ₀ := fun _ ↦ 0) (σ := 1) (R₀ := Rz + 2)
          hloc hmem continuous_id (fun y hy ↦ (hpt_bd y hy).1) hB continuous_zero (by simp)
          hdψ_lip ⟨Cdψ, hdψ_bd⟩ hdψ_lo hdψ_hi (by linarith) hsupp_dψ
          (hz_k_bd _ (Nat.le_add_left K₀ k) s hs)
          ((hz_bd s hs).trans (by linarith)) hη (by norm_num)
        simp only [zero_add, one_mul] at hdiff
        have h1 : |χ s| * (|σ| * η⁻¹) ≤ Cχ0 * η⁻¹ := by
          have := mul_le_mul (hCχ_bd s) hσ (abs_nonneg _) (le_max_right _ _)
          rw [mul_one] at this
          calc |χ s| * (|σ| * η⁻¹) = |χ s| * |σ| * η⁻¹ := by ring
            _ ≤ Cχ0 * η⁻¹ := mul_le_mul_of_nonneg_right this (inv_pos.mpr hη.1).le
        calc |χ s| * (|σ| * η⁻¹) * |deriv z s| * |I_k - I_0|
            ≤ (Cχ0 * η⁻¹) * |deriv z s| *
                ((2 * (Rz + 1 + 1) * B * (Ldψ : ℝ) * η⁻¹) * |z_k (k + K₀) s - z s|) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hdiff (abs_nonneg _)
                (by positivity)
          _ ≤ (Cχ0 * η⁻¹) * |deriv z s| *
                ((2 * (Rz + 1 + 1) * B * (Ldψ : ℝ) * η⁻¹) * S_k) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hS_bd_all k s hs) (by positivity)) (by positivity)
          _ = Cχ0 * η⁻¹ * (2 * (Rz + 2) * B * (Ldψ : ℝ) * η⁻¹) * S_k * |deriv z s| := by ring
    · simp only [Pi.add_apply]
      rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul]
      dsimp [C₂, S_k]; ring
  have hlim_sum := hlim1.add
    (((tendsto_const_nhds (x := ∫ s in Icc a b, χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x)).add
      hlim2b).sub hlim2c)
  have hzero : Tendsto (fun k ↦ (∫ s in Icc a b, deriv χ s *
        ∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z_k k s) / η))) +
      ((∫ s in Icc a b, χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
       (∫ s in Icc a b, χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z_k k s) / η)) -
       (∫ s in Icc a b, χ s * (σ * η⁻¹) * deriv (z_k k) s *
         ∫ x : ℝ, ρ s x * deriv ψ ((x - z_k k s) / η)))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (heq_k k hk).symm⟩)
  have hlim_eq := tendsto_nhds_unique hlim_sum hzero
  have hcomb : ∫ s in Icc a b, χ s *
        ((∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
         σ * η⁻¹ * (∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z s) / η)) -
         σ * η⁻¹ * deriv z s * (∫ x : ℝ, ρ s x * deriv ψ ((x - z s) / η))) =
      (∫ s in Icc a b, χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
      (∫ s in Icc a b, χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z s) / η)) -
      (∫ s in Icc a b, χ s * (σ * η⁻¹) * deriv z s *
        ∫ x : ℝ, ρ s x * deriv ψ ((x - z s) / η)) := by
    have hi2b_z := hi2b_fun z hz_cont
    have hi2c_z := hi2c_fun z hz_cont hdz_int
    have hi12 : IntegrableOn (fun s ↦ (χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) +
        (χ s * (σ * η⁻¹) * ∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z s) / η))) (Icc a b) volume :=
      hdψ₀_int.add hi2b_z
    rw [← integral_add hdψ₀_int hi2b_z, ← integral_sub hi12 hi2c_z]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
  rw [hcomb]; exact hlim_eq

end Papers.arxiv_2307_14536
