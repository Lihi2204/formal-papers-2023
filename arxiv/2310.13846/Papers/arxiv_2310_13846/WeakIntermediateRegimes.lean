module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, "A stabilizing effect of
   advection on planar interfaces in singularly perturbed reaction-diffusion equations",
   arXiv:2310.13846, https://arxiv.org/abs/2310.13846v1, DOI: https://doi.org/10.1137/23m1610872.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2310_13846/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2310_13846.LinearStability

import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Weak Advection and Intermediate Regimes
Sections 2.3 and 3 of Paul Carter (`arXiv:2310.13846`), proved under standard Lean axioms.
* ## Source correspondence (`main.tex` `250–265`, `277–582`):
  * Weak & intermediate ODE formulations and saddles (`main.tex:288–405`):
    `IsWeakSlowTravelingWaveSol`, `isFastTravelingWaveSol_iff_isWeakSlowTravelingWaveSol`,
    `IsWeakReducedSlowSol`, `IsWeakSingularSlowConnection`, `IsIntermediateReducedSlowSol`,
    `isIntermediateReducedSlowSol_iff_isWeakReducedSlowSol`, `IsIntermediateFastTravelingWaveSol`
    (`main.tex:378–384`), `isFastTravelingWaveSol_iff_isIntermediateFastTravelingWaveSol`
    (`main.tex:364–384`), `isIntermediateFastTravelingWaveSol_zero_r_iff` (`main.tex:302–305`,
    `378–385`), `IsIntermediateSlowTravelingWaveSol` &
    `isIntermediateFastTravelingWaveSol_iff_isIntermediateSlowTravelingWaveSol`,
    `isIntermediateSlowTravelingWaveSol_zero_r_iff`,
    `isIntermediateSlowTravelingWaveSol_zero_r_on_nullcline_iff`,
    `isIntermediateReducedSlowSol_of_isIntermediateSlowTravelingWaveSol_zero_r`
    (`main.tex:385–391`), `IsIntermediateSuperSlowSol`,
    `isIntermediateReducedSlowSol_iff_isIntermediateSuperSlowSol`,
    `isIntermediateSuperSlowSol_zero_deltaBar_iff`,
    `isIntermediateReducedSlowSol_zero_deltaBar_iff` (`main.tex:392–397`),
    `weakReducedSlow_saddle_at_steadyState`, `deriv_superSlowFlow_pos_at_steadyState`,
    `isBigO_intermediate_stable_root`.
  * Weak adjoint, jump matching, and sign criterion (`main.tex:340–353`, `417–495`):
    `reducedSlowAdjoint_elim`, `weakSlowAdjoint_solves`,
    `slowAdjoint_deriv_jump_eq_neg_fastJumpGStar`, `weak_jump_matching_alpha`,
    `slowWeightedEnergy`, `slowWeightedEnergy_pos`,
    `slowWeightedEnergy_pos_of_isWeakSingularSlowConnection`, `weakLeadingCoeff`,
    `isBigO_mul_lambdaC2_weak_of_matched`, `tendsto_mul_lambdaC2_composite_weak`,
    `tendsto_mul_lambdaC2_of_isWeakSingularSlowConnection`, `sign_weakLeadingCoeff`,
    `isWeakSingularSlowConnection_witness`.
  * Intermediate `M`, `-4/3` critical scaling, and asymptotics (`main.tex:497–581`):
    `intermediateSlowAdjoint_solves`, `intermediate_jump_matching_alpha`, `intermediateConstM`,
    `weakLeadingCoeff_eq_deltaBar_four_mul_intermediateConstM`, `deltaBar_sq_div_r_eq`,
    `sign_intermediateConstM`, `intermediateLeadingLambdaC2`, `criticalAdvectionScaling`,
    `sign_intermediateLeadingLambdaC2`, `intermediateLeadingLambdaC2_neg_of_nonpos`,
    `intermediateLeadingLambdaC2_sign_change`, `isBigO_lambdaC2_intermediate_of_matched`
    (`main.tex:540–555`), `isBigO_criticalAdvectionScaling_of_r_asymptotic` (`main.tex:568–575`,
    with `deltaBar → 0` per `main.tex:551, 567–575`).
* ## Source discrepancies: `errata_weak_jump_sign_discrepancy` (`main.tex:466`) and
  `errata_intermediate_M_unsquared_counterexample` (`main.tex:578–579`). -/

@[expose] public section
namespace Papers.arxiv_2310_13846
open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Slow/fast ODE formulations and saddle equilibria -/
section ODEFormulations
variable (F G : ℝ × ℝ → ℝ) (f fMin fPlus : ℝ → ℝ) (IMin IPlus S : Set ℝ)
/-- Slow-scale 4D traveling-wave ODE system in `ζ = δ ξ` for `r = rBar * δ` (`ν = rBar / δ`). -/
def IsWeakSlowTravelingWaveSol (δ rBar c : ℝ) (u p v q : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧ ∀ ζ, δ * deriv u ζ = p ζ ∧
    δ * deriv p ζ = -c * p ζ - F (u ζ, v ζ) ∧ deriv v ζ = q ζ ∧
    deriv q ζ = -((rBar + δ * c) * q ζ + G (u ζ, v ζ))
/-- Defining equation for `IsWeakSlowTravelingWaveSol`. -/
theorem isWeakSlowTravelingWaveSol_def (δ r c : ℝ) (u p v q : ℝ → ℝ) :
    IsWeakSlowTravelingWaveSol F G δ r c u p v q = (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧
      ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧ ∀ ζ, δ * deriv u ζ = p ζ ∧ δ * deriv p ζ = -c * p ζ -
        F (u ζ, v ζ) ∧ deriv v ζ = q ζ ∧ deriv q ζ = -((r + δ * c) * q ζ + G (u ζ, v ζ))) := rfl
@[simp, grind =] theorem isWeakSlowTravelingWaveSol_iff (δ r c : ℝ) (u p v q : ℝ → ℝ) :
    IsWeakSlowTravelingWaveSol F G δ r c u p v q ↔ ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧
      ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧ ∀ ζ, δ * deriv u ζ = p ζ ∧ δ * deriv p ζ = -c * p ζ -
        F (u ζ, v ζ) ∧ deriv v ζ = q ζ ∧ deriv q ζ = -((r + δ * c) * q ζ + G (u ζ, v ζ)) :=
  Iff.rfl
/-- Equivalence of `IsFastTravelingWaveSol` (`ν = rBar / δ`) and `IsWeakSlowTravelingWaveSol`. -/
theorem isFastTravelingWaveSol_iff_isWeakSlowTravelingWaveSol {δ : ℝ} (hδ : 0 < δ) (rBar c : ℝ)
    (u p v q : ℝ → ℝ) : IsFastTravelingWaveSol F G δ (rBar / δ) c u p v q ↔
      IsWeakSlowTravelingWaveSol F G δ rBar c (fun ζ ↦ u (ζ / δ)) (fun ζ ↦ p (ζ / δ))
        (fun ζ ↦ v (ζ / δ)) (fun ζ ↦ q (ζ / δ)) := by
  have hδ0 := hδ.ne'; have hc : ContDiff ℝ 1 fun ζ : ℝ ↦ ζ / δ := contDiff_id.div_const δ
  have hdc : ∀ {w : ℝ → ℝ}, ContDiff ℝ 1 w → ∀ ζ,
      deriv (fun s ↦ w (s / δ)) ζ = (1 / δ) * deriv w (ζ / δ) := fun hw ζ ↦ by
    simpa [Function.comp_def, mul_comm, div_eq_mul_inv] using
      (((hw.differentiable one_ne_zero).differentiableAt (x := ζ / δ)).hasDerivAt.comp ζ
        ((hasDerivAt_id' ζ).mul_const δ⁻¹)).deriv
  refine ⟨fun ⟨hu, hp, hv, hq, hode⟩ ↦ ⟨hu.comp hc, hp.comp hc, hv.comp hc, hq.comp hc,
    fun ζ ↦ ?_⟩, fun ⟨huS, hpS, hvS, hqS, hode⟩ ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hode (ζ / δ); rw [hdc hu, hdc hp, hdc hv, hdc hq, h1, h2, h3, h4]
    exact ⟨by field_simp, by field_simp, by field_simp, by field_simp; ring⟩
  · have hr : ∀ w : ℝ → ℝ, ContDiff ℝ 1 (fun ζ ↦ w (ζ / δ)) → ContDiff ℝ 1 w := fun w hw ↦
      (funext fun ξ ↦ by simp [mul_div_cancel_left₀ ξ hδ0] : (fun ξ ↦ w (δ * ξ / δ)) = w) ▸
        hw.comp (contDiff_const.mul contDiff_id)
    refine ⟨hr u huS, hr p hpS, hr v hvS, hr q hqS, fun ξ ↦ ?_⟩; obtain ⟨h1, h2, h3, h4⟩ :=
      hode (δ * ξ); simp only [hdc (hr u huS), hdc (hr p hpS), hdc (hr v hvS), hdc (hr q hqS),
      mul_div_cancel_left₀ ξ hδ0] at h1 h2 h3 h4
    refine ⟨by field_simp at h1; exact h1, by field_simp at h2; linarith,
      by rw [← h3]; field_simp, by rw [show deriv q ξ = -((rBar + δ * c) * q ξ + G (u ξ, v ξ)) *
        δ by rw [← h4]; field_simp]; field_simp; ring⟩
/-- Reduced planar slow ODE predicate `v'' + rBar * v' + G(f(v), v) = 0` on `S ⊆ ℝ`. -/
def IsWeakReducedSlowSol (rBar : ℝ) (S : Set ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 v ∧ ∀ ζ ∈ S, iteratedDeriv 2 v ζ + rBar * deriv v ζ + G (f (v ζ), v ζ) = 0
/-- Defining equation for `IsWeakReducedSlowSol`. -/
theorem isWeakReducedSlowSol_def (r : ℝ) (S : Set ℝ) (v : ℝ → ℝ) :
    IsWeakReducedSlowSol G f r S v = (ContDiff ℝ 2 v ∧
      ∀ ζ ∈ S, iteratedDeriv 2 v ζ + r * deriv v ζ + G (f (v ζ), v ζ) = 0) := rfl
@[simp, grind =] theorem isWeakReducedSlowSol_iff (r : ℝ) (S : Set ℝ) (v : ℝ → ℝ) :
    IsWeakReducedSlowSol G f r S v ↔ ContDiff ℝ 2 v ∧
      ∀ ζ ∈ S, iteratedDeriv 2 v ζ + r * deriv v ζ + G (f (v ζ), v ζ) = 0 := Iff.rfl
/-- Singular slow connection on branches `fMin`, `fPlus` meeting at `(vStar, qStar)`. -/
def IsWeakSingularSlowConnection (VMin VPlus rBar vStar qStar : ℝ) (vMin vPlus : ℝ → ℝ) : Prop :=
  vStar ∈ IMin ∩ IPlus ∧ IsWeakReducedSlowSol G fMin rBar (Iic 0) vMin ∧
    IsWeakReducedSlowSol G fPlus rBar (Ici 0) vPlus ∧ (∀ ζ ≤ 0, vMin ζ ∈ IMin) ∧
    (∀ ζ ≥ 0, vPlus ζ ∈ IPlus) ∧ vMin 0 = vStar ∧ vPlus 0 = vStar ∧ deriv vMin 0 = qStar ∧
    deriv vPlus 0 = qStar ∧ Tendsto vMin atBot (𝓝 VMin) ∧ Tendsto (deriv vMin) atBot (𝓝 0) ∧
    Tendsto vPlus atTop (𝓝 VPlus) ∧ Tendsto (deriv vPlus) atTop (𝓝 0)
/-- Defining equation for `IsWeakSingularSlowConnection`. -/
theorem isWeakSingularSlowConnection_def (VM VP r v0 q0 : ℝ) (vM vP : ℝ → ℝ) :
    IsWeakSingularSlowConnection G fMin fPlus IMin IPlus VM VP r v0 q0 vM vP =
      (v0 ∈ IMin ∩ IPlus ∧ IsWeakReducedSlowSol G fMin r (Iic 0) vM ∧
      IsWeakReducedSlowSol G fPlus r (Ici 0) vP ∧ (∀ ζ ≤ 0, vM ζ ∈ IMin) ∧
      (∀ ζ ≥ 0, vP ζ ∈ IPlus) ∧ vM 0 = v0 ∧ vP 0 = v0 ∧ deriv vM 0 = q0 ∧ deriv vP 0 = q0 ∧
      Tendsto vM atBot (𝓝 VM) ∧ Tendsto (deriv vM) atBot (𝓝 0) ∧ Tendsto vP atTop (𝓝 VP) ∧
      Tendsto (deriv vP) atTop (𝓝 0)) := rfl
@[simp, grind =] theorem isWeakSingularSlowConnection_iff (VM VP r v0 q0 : ℝ) (vM vP : ℝ → ℝ) :
    IsWeakSingularSlowConnection G fMin fPlus IMin IPlus VM VP r v0 q0 vM vP ↔
      v0 ∈ IMin ∩ IPlus ∧ IsWeakReducedSlowSol G fMin r (Iic 0) vM ∧
      IsWeakReducedSlowSol G fPlus r (Ici 0) vP ∧ (∀ ζ ≤ 0, vM ζ ∈ IMin) ∧
      (∀ ζ ≥ 0, vP ζ ∈ IPlus) ∧ vM 0 = v0 ∧ vP 0 = v0 ∧ deriv vM 0 = q0 ∧ deriv vP 0 = q0 ∧
      Tendsto vM atBot (𝓝 VM) ∧ Tendsto (deriv vM) atBot (𝓝 0) ∧ Tendsto vP atTop (𝓝 VP) ∧
      Tendsto (deriv vP) atTop (𝓝 0) := Iff.rfl
/-- Reduced slow planar system `v_τ = deltaBar² * qTilde`, `qTilde_τ = -qTilde - G(f(v), v)`. -/
def IsIntermediateReducedSlowSol (deltaBar : ℝ) (S : Set ℝ) (v qTilde : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧
    ∀ τ ∈ S, deriv v τ = deltaBar ^ 2 * qTilde τ ∧ deriv qTilde τ = -qTilde τ - G (f (v τ), v τ)
/-- Defining equation for `IsIntermediateReducedSlowSol`. -/
theorem isIntermediateReducedSlowSol_def (d : ℝ) (S : Set ℝ) (v q : ℝ → ℝ) :
    IsIntermediateReducedSlowSol G f d S v q = (ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧
      ∀ τ ∈ S, deriv v τ = d ^ 2 * q τ ∧ deriv q τ = -q τ - G (f (v τ), v τ)) := rfl
@[simp, grind =] theorem isIntermediateReducedSlowSol_iff (d : ℝ) (S : Set ℝ) (v q : ℝ → ℝ) :
    IsIntermediateReducedSlowSol G f d S v q ↔ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧
      ∀ τ ∈ S, deriv v τ = d ^ 2 * q τ ∧ deriv q τ = -q τ - G (f (v τ), v τ) := Iff.rfl
/-- Equivalence between `IsIntermediateReducedSlowSol` and `IsWeakReducedSlowSol` (`rBar = 1`). -/
theorem isIntermediateReducedSlowSol_iff_isWeakReducedSlowSol {deltaBar : ℝ} (hd : deltaBar ≠ 0)
    (v : ℝ → ℝ) : IsIntermediateReducedSlowSol G f deltaBar S v
      (fun τ ↦ (1 / deltaBar ^ 2) * deriv v τ) ↔
      IsWeakReducedSlowSol (fun p ↦ deltaBar ^ 2 * G p) f 1 S v := by
  refine ⟨fun ⟨hv1, hq1, hode⟩ ↦ ⟨by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨hv1.differentiable one_ne_zero, fun h ↦ by simp at h, by
        rw [show deriv v = fun τ ↦ deltaBar ^ 2 * ((1 / deltaBar ^ 2) * deriv v τ) from
          funext fun _ ↦ by field_simp]; exact contDiff_const.mul hq1⟩, fun τ hτ ↦ by
      have hm := congrArg (deltaBar ^ 2 * ·) (hode τ hτ).2; rw [deriv_const_mul_field] at hm
      rw [iteratedDeriv_succ, iteratedDeriv_one]; field_simp at hm; linarith⟩,
    fun ⟨hv2, hode⟩ ↦ ⟨hv2.of_le one_le_two, contDiff_const.mul (hv2.deriv' (n := 1)),
      fun τ hτ ↦ by
        have h := hode τ hτ; rw [iteratedDeriv_succ, iteratedDeriv_one, one_mul] at h
        exact ⟨by field_simp, by rw [deriv_const_mul_field]; field_simp; linarith⟩⟩⟩
/-- Rescaled intermediate 4D fast traveling-wave ODE system `\eqref{eq:fast_ii_res}` in `ξ`
(`δ = deltaBar * r`, `ν = r / δ²`, `q = deltaBar * qTilde`). -/
def IsIntermediateFastTravelingWaveSol (deltaBar r c : ℝ) (u p v qTilde : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ ξ,
    deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧
      deriv v ξ = deltaBar ^ 2 * r * qTilde ξ ∧
      deriv qTilde ξ = -r * ((1 + deltaBar ^ 2 * r * c) * qTilde ξ + G (u ξ, v ξ))
/-- Defining equation for `IsIntermediateFastTravelingWaveSol`. -/
theorem isIntermediateFastTravelingWaveSol_def (deltaBar r c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsIntermediateFastTravelingWaveSol F G deltaBar r c u p v qTilde =
      (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ ξ,
        deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧
          deriv v ξ = deltaBar ^ 2 * r * qTilde ξ ∧
          deriv qTilde ξ = -r * ((1 + deltaBar ^ 2 * r * c) * qTilde ξ + G (u ξ, v ξ))) := rfl
@[simp, grind =]
theorem isIntermediateFastTravelingWaveSol_iff (deltaBar r c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsIntermediateFastTravelingWaveSol F G deltaBar r c u p v qTilde ↔
      ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ ξ,
        deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧
          deriv v ξ = deltaBar ^ 2 * r * qTilde ξ ∧
          deriv qTilde ξ = -r * ((1 + deltaBar ^ 2 * r * c) * qTilde ξ + G (u ξ, v ξ)) := Iff.rfl
/-- Equivalence of `IsFastTravelingWaveSol` (`δ = deltaBar * r`, `ν = r / δ²`,
`q = deltaBar * qTilde`) and `IsIntermediateFastTravelingWaveSol`. -/
theorem isFastTravelingWaveSol_iff_isIntermediateFastTravelingWaveSol {δ ν deltaBar r : ℝ}
    (hr : 0 < r) (hd : 0 < deltaBar) (hδ : δ = deltaBar * r) (hν : ν = r / δ ^ 2) (c : ℝ)
    (u p v qTilde : ℝ → ℝ) :
    IsFastTravelingWaveSol F G δ ν c u p v (fun ξ ↦ deltaBar * qTilde ξ) ↔
      IsIntermediateFastTravelingWaveSol F G deltaBar r c u p v qTilde := by
  have hd0 : deltaBar ≠ 0 := hd.ne'; have hr0 : r ≠ 0 := hr.ne'
  have hδ0 : δ ≠ 0 := hδ ▸ mul_ne_zero hd0 hr0
  have hcd_iff : ContDiff ℝ 1 (fun ξ ↦ deltaBar * qTilde ξ) ↔ ContDiff ℝ 1 qTilde :=
    ⟨fun h ↦ (show qTilde = fun ξ ↦ deltaBar⁻¹ * (deltaBar * qTilde ξ) from funext fun ξ ↦ by
        field_simp [hd0]) ▸ contDiff_const.mul h, fun h ↦ contDiff_const.mul h⟩
  refine ⟨fun ⟨hu, hp, hv, hq, hode⟩ ↦ ⟨hu, hp, hv, hcd_iff.mp hq, fun ξ ↦ ?_⟩,
    fun ⟨hu, hp, hv, hq, hode⟩ ↦ ⟨hu, hp, hv, hcd_iff.mpr hq, fun ξ ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hode ξ
    rw [deriv_const_mul_field] at h4
    refine ⟨h1, h2, by rw [h3, hδ]; ring, ?_⟩
    apply mul_left_cancel₀ hd0
    dsimp only at h4; rw [h4, hν, hδ]; field_simp [hd0, hr0]; ring
  · obtain ⟨h1, h2, h3, h4⟩ := hode ξ
    refine ⟨h1, h2, by rw [h3, hδ]; ring, ?_⟩
    dsimp only; rw [deriv_const_mul_field, h4, hν, hδ]; field_simp [hd0, hr0]; ring
/-- Fast-layer limit (`r = 0`) of `IsIntermediateFastTravelingWaveSol`: slow variables
`(v, qTilde)` are frozen at constants `(v₀, q₀)` and `(u, p)` solves the layer ODE. -/
theorem isIntermediateFastTravelingWaveSol_zero_r_iff (deltaBar c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsIntermediateFastTravelingWaveSol F G deltaBar 0 c u p v qTilde ↔
      ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ∃ v₀ q₀ : ℝ,
        v = (fun _ ↦ v₀) ∧ qTilde = (fun _ ↦ q₀) ∧
          ∀ ξ, deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v₀) := by
  refine ⟨fun ⟨hu, hp, hv, hq, hode⟩ ↦ ?_, fun ⟨hu, hp, v₀, q₀, hv, hq, hode⟩ ↦ ?_⟩
  · have hv0 : ∀ ξ, v ξ = v 0 := fun ξ ↦
      is_const_of_deriv_eq_zero (hv.differentiable one_ne_zero)
        (fun s ↦ by simpa using (hode s).2.2.1) ξ 0
    have hq0 : ∀ ξ, qTilde ξ = qTilde 0 := fun ξ ↦
      is_const_of_deriv_eq_zero (hq.differentiable one_ne_zero)
        (fun s ↦ by simpa using (hode s).2.2.2) ξ 0
    refine ⟨hu, hp, v 0, qTilde 0, funext hv0, funext hq0, fun ξ ↦ ?_⟩
    obtain ⟨h1, h2, _, _⟩ := hode ξ; rw [hv0 ξ] at h2; exact ⟨h1, h2⟩
  · subst hv; subst hq
    refine ⟨hu, hp, contDiff_const, contDiff_const, fun ξ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hode ξ; exact ⟨h1, h2, by simp, by simp⟩
/-- Intermediate-regime slow-scale 4D traveling-wave ODE system in `τ = r ξ`. -/
def IsIntermediateSlowTravelingWaveSol (deltaBar r c : ℝ) (u p v qTilde : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τ,
    r * deriv u τ = p τ ∧ r * deriv p τ = -c * p τ - F (u τ, v τ) ∧
      deriv v τ = deltaBar ^ 2 * qTilde τ ∧
      deriv qTilde τ = -((1 + deltaBar ^ 2 * r * c) * qTilde τ + G (u τ, v τ))
/-- Defining equation for `IsIntermediateSlowTravelingWaveSol`. -/
theorem isIntermediateSlowTravelingWaveSol_def (deltaBar r c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsIntermediateSlowTravelingWaveSol F G deltaBar r c u p v qTilde =
      (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τ,
        r * deriv u τ = p τ ∧ r * deriv p τ = -c * p τ - F (u τ, v τ) ∧
          deriv v τ = deltaBar ^ 2 * qTilde τ ∧
          deriv qTilde τ = -((1 + deltaBar ^ 2 * r * c) * qTilde τ + G (u τ, v τ))) := rfl
@[simp, grind =]
theorem isIntermediateSlowTravelingWaveSol_iff (deltaBar r c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsIntermediateSlowTravelingWaveSol F G deltaBar r c u p v qTilde ↔
      ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τ,
        r * deriv u τ = p τ ∧ r * deriv p τ = -c * p τ - F (u τ, v τ) ∧
          deriv v τ = deltaBar ^ 2 * qTilde τ ∧
          deriv qTilde τ = -((1 + deltaBar ^ 2 * r * c) * qTilde τ + G (u τ, v τ)) := Iff.rfl
/-- For `r ≠ 0`, slow-time rescaling `τ = r ξ` identifies `IsIntermediateFastTravelingWaveSol`
with `IsIntermediateSlowTravelingWaveSol`. -/
theorem isIntermediateFastTravelingWaveSol_iff_isIntermediateSlowTravelingWaveSol
    {r : ℝ} (hr : r ≠ 0) (deltaBar c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsIntermediateFastTravelingWaveSol F G deltaBar r c u p v qTilde ↔
      IsIntermediateSlowTravelingWaveSol F G deltaBar r c (fun τ ↦ u (τ / r))
        (fun τ ↦ p (τ / r)) (fun τ ↦ v (τ / r)) (fun τ ↦ qTilde (τ / r)) := by
  have hc : ContDiff ℝ 1 fun τ : ℝ ↦ τ / r := contDiff_id.div_const r
  have hdc : ∀ {w : ℝ → ℝ}, ContDiff ℝ 1 w → ∀ τ,
      deriv (fun s ↦ w (s / r)) τ = (1 / r) * deriv w (τ / r) := fun hw τ ↦ by
    simpa [Function.comp_def, mul_comm, div_eq_mul_inv] using
      (((hw.differentiable one_ne_zero).differentiableAt (x := τ / r)).hasDerivAt.comp τ
        ((hasDerivAt_id' τ).mul_const r⁻¹)).deriv
  refine ⟨fun ⟨hu, hp, hv, hq, hode⟩ ↦ ⟨hu.comp hc, hp.comp hc, hv.comp hc, hq.comp hc,
    fun τ ↦ ?_⟩, fun ⟨huS, hpS, hvS, hqS, hode⟩ ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hode (τ / r); rw [hdc hu, hdc hp, hdc hv, hdc hq, h1, h2, h3, h4]
    exact ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
  · have hback : ∀ w : ℝ → ℝ, ContDiff ℝ 1 (fun τ ↦ w (τ / r)) → ContDiff ℝ 1 w := fun w hw ↦
      (funext fun ξ ↦ by simp [mul_div_cancel_left₀ ξ hr] : (fun ξ ↦ w (r * ξ / r)) = w) ▸
        hw.comp (contDiff_const.mul contDiff_id)
    refine ⟨hback u huS, hback p hpS, hback v hvS, hback qTilde hqS, fun ξ ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hode (r * ξ)
    simp only [hdc (hback u huS), hdc (hback p hpS), hdc (hback v hvS), hdc (hback qTilde hqS),
      mul_div_cancel_left₀ ξ hr] at h1 h2 h3 h4
    refine ⟨by field_simp at h1; exact h1, by field_simp at h2; linarith,
      by rw [show deriv v ξ = deltaBar ^ 2 * qTilde ξ * r by rw [← h3]; field_simp]; ring, ?_⟩
    have h4' : deriv qTilde ξ = -((1 + deltaBar ^ 2 * r * c) * qTilde ξ + G (u ξ, v ξ)) * r := by
      rw [← h4]; field_simp
    rw [h4']; ring
/-- Singular `r = 0` limit of `IsIntermediateSlowTravelingWaveSol` restricting to the critical
manifold `{p = 0, F(u, v) = 0}` with planar reduced flow. -/
theorem isIntermediateSlowTravelingWaveSol_zero_r_iff (deltaBar c : ℝ) (u p v qTilde : ℝ → ℝ) :
    IsIntermediateSlowTravelingWaveSol F G deltaBar 0 c u p v qTilde ↔
      ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τ,
        p τ = 0 ∧ F (u τ, v τ) = 0 ∧ deriv v τ = deltaBar ^ 2 * qTilde τ ∧
          deriv qTilde τ = -qTilde τ - G (u τ, v τ) := by
  refine ⟨fun ⟨hu, hp, hv, hq, hode⟩ ↦ ⟨hu, hp, hv, hq, fun τ ↦ ?_⟩,
    fun ⟨hu, hp, hv, hq, hode⟩ ↦ ⟨hu, hp, hv, hq, fun τ ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hode τ
    have hp0 : p τ = 0 := by linarith
    refine ⟨hp0, by rw [hp0] at h2; linarith, h3, by rw [h4]; ring⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hode τ
    exact ⟨by simp [h1], by simp [h1, h2], h3, by rw [h4]; ring⟩
/-- Super-slow planar system in `τTilde = deltaBar² τ`: `v_{τTilde} = qTilde`,
`deltaBar² * qTilde_{τTilde} = -qTilde - G(f(v), v)` (`main.tex:392–397`). -/
def IsIntermediateSuperSlowSol (deltaBar : ℝ) (S : Set ℝ) (v qTilde : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τTilde ∈ S,
    deriv v τTilde = qTilde τTilde ∧
    deltaBar ^ 2 * deriv qTilde τTilde = -qTilde τTilde - G (f (v τTilde), v τTilde)
/-- Defining equation for `IsIntermediateSuperSlowSol`. -/
theorem isIntermediateSuperSlowSol_def (deltaBar : ℝ) (S : Set ℝ) (v qTilde : ℝ → ℝ) :
    IsIntermediateSuperSlowSol G f deltaBar S v qTilde =
      (ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τTilde ∈ S,
        deriv v τTilde = qTilde τTilde ∧
        deltaBar ^ 2 * deriv qTilde τTilde = -qTilde τTilde - G (f (v τTilde), v τTilde)) := rfl
@[simp, grind =]
theorem isIntermediateSuperSlowSol_iff (deltaBar : ℝ) (S : Set ℝ) (v qTilde : ℝ → ℝ) :
    IsIntermediateSuperSlowSol G f deltaBar S v qTilde ↔
      ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τTilde ∈ S,
        deriv v τTilde = qTilde τTilde ∧
        deltaBar ^ 2 * deriv qTilde τTilde = -qTilde τTilde - G (f (v τTilde), v τTilde) := Iff.rfl
/-- For `deltaBar ≠ 0`, super-slow time rescaling `τTilde = deltaBar² τ` identifies
`IsIntermediateReducedSlowSol` with `IsIntermediateSuperSlowSol`. -/
theorem isIntermediateReducedSlowSol_iff_isIntermediateSuperSlowSol {deltaBar : ℝ}
    (hd : deltaBar ≠ 0) (v qTilde : ℝ → ℝ) :
    IsIntermediateReducedSlowSol G f deltaBar S v qTilde ↔
      IsIntermediateSuperSlowSol G f deltaBar ((fun τTilde ↦ τTilde / deltaBar ^ 2) ⁻¹' S)
        (fun τTilde ↦ v (τTilde / deltaBar ^ 2)) (fun τTilde ↦ qTilde (τTilde / deltaBar ^ 2)) := by
  have hd2 : deltaBar ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hc : ContDiff ℝ 1 fun τTilde : ℝ ↦ τTilde / deltaBar ^ 2 :=
    contDiff_id.div_const (deltaBar ^ 2)
  have hdc : ∀ {w : ℝ → ℝ}, ContDiff ℝ 1 w → ∀ τTilde,
      deriv (fun s ↦ w (s / deltaBar ^ 2)) τTilde =
        (1 / deltaBar ^ 2) * deriv w (τTilde / deltaBar ^ 2) := fun hw τTilde ↦ by
    have hd_comp := (((hw.differentiable one_ne_zero).differentiableAt
      (x := τTilde / deltaBar ^ 2)).hasDerivAt.comp τTilde
      ((hasDerivAt_id' τTilde).div_const (deltaBar ^ 2))).deriv
    rw [Function.comp_def] at hd_comp; rw [hd_comp, mul_comm]
  refine ⟨fun ⟨hv, hq, hode⟩ ↦ ⟨hv.comp hc, hq.comp hc, fun τTilde hτTilde ↦ ?_⟩,
    fun ⟨hvS, hqS, hode⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hode (τTilde / deltaBar ^ 2) hτTilde
    rw [hdc hv, hdc hq, h1, h2]; exact ⟨by field_simp, by field_simp⟩
  · have hback : ∀ w : ℝ → ℝ, ContDiff ℝ 1 (fun τTilde ↦ w (τTilde / deltaBar ^ 2)) →
        ContDiff ℝ 1 w := fun w hw ↦
      (funext fun τ ↦ by simp [mul_div_cancel_left₀ τ hd2] :
        (fun τ ↦ w (deltaBar ^ 2 * τ / deltaBar ^ 2)) = w) ▸
        hw.comp (contDiff_const.mul contDiff_id)
    refine ⟨hback v hvS, hback qTilde hqS, fun τ hτ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hode (deltaBar ^ 2 * τ) (by simpa [mul_div_cancel_left₀ τ hd2] using hτ)
    simp only [hdc (hback v hvS), hdc (hback qTilde hqS), mul_div_cancel_left₀ τ hd2] at h1 h2
    exact ⟨by field_simp at h1; linarith, by field_simp at h2; linarith⟩
/-- Critical-manifold limit (`deltaBar = 0`) of `IsIntermediateSuperSlowSol`, giving
`qTilde = -G(f(v), v)` and the super-slow flow `v_{τTilde} = -G(f(v), v)`
(`\eqref{eq:fast_ii_reduced_reduced}`). -/
theorem isIntermediateSuperSlowSol_zero_deltaBar_iff (v qTilde : ℝ → ℝ) :
    IsIntermediateSuperSlowSol G f 0 S v qTilde ↔
      ContDiff ℝ 1 v ∧ ContDiff ℝ 1 qTilde ∧ ∀ τTilde ∈ S,
        qTilde τTilde = -G (f (v τTilde), v τTilde) ∧
        deriv v τTilde = -G (f (v τTilde), v τTilde) := by
  refine ⟨fun ⟨hv, hq, hode⟩ ↦ ⟨hv, hq, fun τTilde hτ ↦ ?_⟩,
    fun ⟨hv, hq, hode⟩ ↦ ⟨hv, hq, fun τTilde hτ ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hode τTilde hτ
    have hqeq : qTilde τTilde = -G (f (v τTilde), v τTilde) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h2
      linarith
    exact ⟨hqeq, hqeq ▸ h1⟩
  · obtain ⟨h1, h2⟩ := hode τTilde hτ
    exact ⟨h2.trans h1.symm, by simp [h1]⟩
/-- At `deltaBar = 0` in slow time `τ`, `IsIntermediateReducedSlowSol` on `ℝ` freezes `v = v₀`
and relaxes `qTilde` toward the critical manifold `qTilde = -G(f(v₀), v₀)`. -/
theorem isIntermediateReducedSlowSol_zero_deltaBar_iff (v qTilde : ℝ → ℝ) :
    IsIntermediateReducedSlowSol G f 0 univ v qTilde ↔
      ContDiff ℝ 1 qTilde ∧ ∃ v₀ : ℝ, v = (fun _ ↦ v₀) ∧
        ∀ τ, deriv qTilde τ = -qTilde τ - G (f v₀, v₀) := by
  refine ⟨fun ⟨hv, hq, hode⟩ ↦ ?_, fun ⟨hq, v₀, hv, hode⟩ ↦ ?_⟩
  · have hv0 : ∀ τ, v τ = v 0 := fun τ ↦
      is_const_of_deriv_eq_zero (hv.differentiable one_ne_zero)
        (fun s ↦ by simpa using (hode s (mem_univ s)).1) τ 0
    exact ⟨hq, v 0, funext hv0, fun τ ↦ by
      have h2 := (hode τ (mem_univ τ)).2; rwa [hv0 τ] at h2⟩
  · subst hv
    exact ⟨contDiff_const, hq, fun τ _ ↦ ⟨by simp, hode τ⟩⟩
end ODEFormulations
/-- Extracting `IsIntermediateReducedSlowSol` on `S` from an `r = 0` slow traveling-wave solution
lying on the branch `u = f(v)`. -/
theorem isIntermediateReducedSlowSol_of_isIntermediateSlowTravelingWaveSol_zero_r
    {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ} {deltaBar c : ℝ} {u p v qTilde : ℝ → ℝ}
    (hsol : IsIntermediateSlowTravelingWaveSol F G deltaBar 0 c u p v qTilde)
    (hu : ∀ τ ∈ S, u τ = f (v τ)) :
    IsIntermediateReducedSlowSol G f deltaBar S v qTilde := by
  rw [isIntermediateSlowTravelingWaveSol_zero_r_iff] at hsol
  exact ⟨hsol.2.2.1, hsol.2.2.2.1, fun τ hτ ↦
    ⟨(hsol.2.2.2.2 τ).2.2.1, by rw [← hu τ hτ]; exact (hsol.2.2.2.2 τ).2.2.2⟩⟩
/-- Exact equivalence between `IsIntermediateSlowTravelingWaveSol` at `r = 0` on the branch
`u = f(v)`, `p = 0` (`M₀^±`) and `IsIntermediateReducedSlowSol` (`\eqref{eq:fast_ii_reduced}`). -/
theorem isIntermediateSlowTravelingWaveSol_zero_r_on_nullcline_iff
    {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} (hf : IsNullclineBranch F f I)
    (hI : IsOpen I) {deltaBar c : ℝ} {v qTilde : ℝ → ℝ} (hvI : ∀ τ, v τ ∈ I) :
    IsIntermediateSlowTravelingWaveSol F G deltaBar 0 c (fun τ ↦ f (v τ)) (fun _ ↦ 0) v qTilde ↔
      IsIntermediateReducedSlowSol G f deltaBar univ v qTilde := by
  rw [isIntermediateSlowTravelingWaveSol_zero_r_iff, isIntermediateReducedSlowSol_iff]
  refine ⟨fun ⟨_, _, hv, hq, hode⟩ ↦ ⟨hv, hq, fun τ _ ↦ ⟨(hode τ).2.2.1, (hode τ).2.2.2⟩⟩,
    fun ⟨hv, hq, hode⟩ ↦ ⟨contDiff_iff_contDiffAt.mpr fun τ ↦
        (hf.1.contDiffAt (hI.mem_nhds (hvI τ))).comp τ hv.contDiffAt,
      contDiff_const, hv, hq, fun τ ↦
        ⟨rfl, (hf.2 (v τ) (hvI τ)).1, hode τ (mem_univ τ)⟩⟩⟩
section SaddleAndSuperSlow
variable {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} {U₀ V₀ : ℝ}
/-- Saddle hyperbolicity of `(V₀, 0)` for the reduced planar slow flow at a steady state. -/
theorem weakReducedSlow_saddle_at_steadyState (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hf : IsNullclineBranch F f I) (hI : I ∈ 𝓝 V₀) (hfV : f V₀ = U₀)
    (hbs : IsBistableSteadyState F G U₀ V₀) (rBar : ℝ) :
    IsWeakReducedSlowSol G f rBar univ (fun _ ↦ V₀) ∧ deriv (fun v ↦ G (f v, v)) V₀ < 0 ∧
      fastLayerRootMinus rBar (deriv (fun v ↦ G (f v, v)) V₀) < 0 ∧
      0 < fastLayerRootPlus rBar (deriv (fun v ↦ G (f v, v)) V₀) ∧
      (fastLayerRootMinus rBar (deriv (fun v ↦ G (f v, v)) V₀)) ^ 2 + rBar *
        fastLayerRootMinus rBar (deriv (fun v ↦ G (f v, v)) V₀) + deriv (fun v ↦ G (f v, v)) V₀ =
        0 ∧ (fastLayerRootPlus rBar (deriv (fun v ↦ G (f v, v)) V₀)) ^ 2 + rBar *
        fastLayerRootPlus rBar (deriv (fun v ↦ G (f v, v)) V₀) + deriv (fun v ↦ G (f v, v)) V₀ =
        0 := by
  have hκ := (deriv_reducedSlowG_neg hF hG hf hI hfV hbs).2
  obtain ⟨hm, hp, eqm, eqp⟩ := fastLayerRoots_saddle rBar hκ
  exact ⟨⟨contDiff_const, fun _ _ ↦ by simp [iteratedDeriv_const, deriv_const', hfV, hbs.1.2]⟩,
    hκ, hm, hp, eqm, eqp⟩
/-- Repelling property of bistable steady states on the super-slow flow `v_{τ̃} = -G(f(v), v)`. -/
theorem deriv_superSlowFlow_pos_at_steadyState (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hf : IsNullclineBranch F f I) (hI : I ∈ 𝓝 V₀) (hfV : f V₀ = U₀)
    (hbs : IsBistableSteadyState F G U₀ V₀) :
    -G (f V₀, V₀) = 0 ∧ deriv (fun v ↦ -G (f v, v)) V₀ = -deriv (fun v ↦ G (f v, v)) V₀ ∧
      0 < deriv (fun v ↦ -G (f v, v)) V₀ := by
  have hneg : deriv (fun v ↦ -G (f v, v)) V₀ = -deriv (fun v ↦ G (f v, v)) V₀ := deriv.neg
  exact ⟨by simp [hfV, hbs.1.2], hneg,
    by linarith [(deriv_reducedSlowG_neg hF hG hf hI hfV hbs).2]⟩
end SaddleAndSuperSlow
/-- Stable-root expansion `fastLayerRootMinus 1 (deltaBar² * κ)` around `-1 + deltaBar² * κ`. -/
theorem isBigO_intermediate_stable_root {κ : ℝ} (hκ : κ < 0) :
    (∀ deltaBar : ℝ, fastLayerRootMinus 1 (deltaBar ^ 2 * κ) < 0) ∧
      (fun deltaBar : ℝ ↦ fastLayerRootMinus 1 (deltaBar ^ 2 * κ) - (-1 + deltaBar ^ 2 * κ))
        =O[𝓝 0] (fun deltaBar : ℝ ↦ deltaBar ^ 4) := by
  refine ⟨fun d ↦ by
      rw [fastLayerRootMinus_def]; linarith [Real.sqrt_nonneg (1 - 4 * (d ^ 2 * κ))],
    (IsBigOWith.of_bound (c := κ ^ 2) (Filter.Eventually.of_forall fun d ↦ ?_)).isBigO⟩
  set x : ℝ := d ^ 2 * κ; have hx := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hκ.le
  have h1 : 1 ≤ Real.sqrt (1 - 4 * x) := Real.one_le_sqrt.mpr (by linarith)
  have hsq : Real.sqrt (1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt (by linarith)
  rw [show fastLayerRootMinus 1 x - (-1 + x) = 2 * x ^ 2 / (1 - 2 * x + Real.sqrt (1 - 4 * x)) by
    rw [fastLayerRootMinus_def, eq_div_iff (by linarith)]; nlinarith, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * x ^ 2),
    abs_of_pos (by linarith : 0 < 1 - 2 * x + Real.sqrt (1 - 4 * x)),
    abs_of_nonneg (by positivity : 0 ≤ d ^ 4), show κ ^ 2 * d ^ 4 = x ^ 2 by dsimp [x]; ring]
  exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg x])
/-! ### 2. Weak-advection adjoint, jump matching, leading-order `λ_{c,2}`, and sign criterion -/
/-- Algebraic elimination of `u` in the reduced slow adjoint system when `partialU F ≠ 0`. -/
theorem reducedSlowAdjoint_elim (F G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (rBar v u w w' w'' : ℝ)
    (hFu : partialU F (f v) v ≠ 0) :
    (partialU F (f v) v * u + partialU G (f v) v * w = 0 ∧
        w'' - rBar * w' + partialV F (f v) v * u + partialV G (f v) v * w = 0) ↔
      (u = -(partialU G (f v) v / partialU F (f v) v) * w ∧
        w'' - rBar * w' + reducedSlowSlope F G f v * w = 0) := by
  rw [reducedSlowSlope_def]; refine ⟨fun ⟨h1, h2⟩ ↦ ?_,
    fun ⟨hu, h2⟩ ↦ ⟨by rw [hu]; field_simp; ring, by rw [hu]; linarith⟩⟩
  have hu : u = -(partialU G (f v) v / partialU F (f v) v) * w := by field_simp; linarith
  exact ⟨hu, by rw [hu] at h2; linarith⟩
/-- Exact reduced slow adjoint solution `w(ζ) := α * exp(rBar * ζ) * v'(ζ)` on `S`. -/
theorem weakSlowAdjoint_solves {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {I S : Set ℝ} {rBar α : ℝ}
    {v : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hf : IsNullclineBranch F f I)
    (hv : ContDiff ℝ 3 v) (hS : UniqueDiffOn ℝ S) (hI : ∀ ζ ∈ S, I ∈ 𝓝 (v ζ))
    (hode : ∀ ζ ∈ S, iteratedDeriv 2 v ζ + rBar * deriv v ζ + G (f (v ζ), v ζ) = 0) :
    ContDiff ℝ 2 (fun ζ ↦ α * Real.exp (rBar * ζ) * deriv v ζ) ∧ ∀ ζ ∈ S,
      iteratedDeriv 2 (fun s ↦ α * Real.exp (rBar * s) * deriv v s) ζ -
        rBar * deriv (fun s ↦ α * Real.exp (rBar * s) * deriv v s) ζ +
        reducedSlowSlope F G f (v ζ) * (α * Real.exp (rBar * ζ) * deriv v ζ) = 0 := by
  let w : ℝ → ℝ := fun s ↦ α * Real.exp (rBar * s) * deriv v s
  refine ⟨(contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
    (hv.deriv' (n := 2)), fun ζ hζ ↦ ?_⟩
  have he : ∀ s, HasDerivAt (fun t ↦ α * Real.exp (rBar * t)) (α * rBar * Real.exp (rBar * s)) s :=
    fun s ↦ by simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
      ((Real.hasDerivAt_exp (rBar * s)).comp s (hasDerivAt_const_mul rBar (x := s))).const_mul α
  have hdv : ∀ s, HasDerivAt (deriv v) (iteratedDeriv 2 v s) s := fun s ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      ((hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).differentiable_deriv_two s).hasDerivAt
  have hdv2 : HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v ζ) ζ := by
    have h := (hv.differentiable_iteratedDeriv' 2 ζ).hasDerivAt; rwa [← iteratedDeriv_succ] at h
  have hw1 : deriv w = fun s ↦ α * Real.exp (rBar * s) * (rBar * deriv v s +
      iteratedDeriv 2 v s) := funext fun s ↦ by rw [((he s).fun_mul (hdv s)).deriv]; ring
  have hGp := hasDerivAt_comp_pair hG
    ((hf.1.contDiffAt (hI ζ hζ)).differentiableAt one_ne_zero).hasDerivAt (hasDerivAt_id' (v ζ))
  have hGc : HasDerivAt (fun s ↦ G (f (v s), v s))
      (reducedSlowSlope F G f (v ζ) * deriv v ζ) ζ := by
    simpa [Function.comp_def] using (deriv_reducedSlowG_eq hF hG hf (hI ζ hζ) ▸ hGp.deriv ▸ hGp
      ).comp ζ ((hv.differentiable (by norm_num)).differentiableAt (x := ζ)).hasDerivAt
  have hode3 := UniqueDiffWithinAt.eq_deriv S (hS ζ hζ)
    ((hdv2.fun_add ((hdv ζ).const_mul rBar)).fun_add hGc).hasDerivWithinAt
    ((hasDerivWithinAt_const ζ S (0 : ℝ)).congr (fun s hs ↦ hode s hs) (hode ζ hζ))
  change iteratedDeriv 2 w ζ - rBar * deriv w ζ + reducedSlowSlope F G f (v ζ) * w ζ = 0
  rw [iteratedDeriv_succ, iteratedDeriv_one, hw1,
    ((he ζ).fun_mul (((hdv ζ).const_mul rBar).fun_add hdv2)).deriv]
  dsimp [w]; linear_combination α * Real.exp (rBar * ζ) * hode3
section JumpMatching
variable {F G : ℝ × ℝ → ℝ} {rBar vStar cStar uMin uPlus : ℝ} {fMin fPlus uStar vMin vPlus : ℝ → ℝ}
/-- Derivative jump of `ζ ↦ exp(rBar * ζ) * v'(ζ)` across `ζ = 0` equals `-fastJumpGStar`. -/
theorem slowAdjoint_deriv_jump_eq_neg_fastJumpGStar (hvMin : ContDiff ℝ 2 vMin)
    (hvPlus : ContDiff ℝ 2 vPlus) (hv0Min : vMin 0 = vStar) (hv0Plus : vPlus 0 = vStar)
    (hd0 : deriv vMin 0 = deriv vPlus 0) (hfMin : fMin vStar = uMin)
    (hfPlus : fPlus vStar = uPlus)
    (hodeMin : iteratedDeriv 2 vMin 0 + rBar * deriv vMin 0 + G (fMin (vMin 0), vMin 0) = 0)
    (hodePlus : iteratedDeriv 2 vPlus 0 + rBar * deriv vPlus 0 +
      G (fPlus (vPlus 0), vPlus 0) = 0) :
    deriv (fun ζ ↦ Real.exp (rBar * ζ) * deriv vPlus ζ) 0 -
        deriv (fun ζ ↦ Real.exp (rBar * ζ) * deriv vMin ζ) 0 =
        iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0 ∧
      iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0 = -fastJumpGStar G vStar uMin uPlus := by
  have hd : ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → deriv (fun ζ ↦ Real.exp (rBar * ζ) * deriv v ζ) 0 =
      rBar * deriv v 0 + iteratedDeriv 2 v 0 := fun v hv ↦ by simpa [iteratedDeriv_succ,
    iteratedDeriv_one] using (((Real.hasDerivAt_exp (rBar * 0)).comp (0 : ℝ)
      (hasDerivAt_const_mul rBar (x := (0 : ℝ)))).congr_deriv (by simp)
      |>.fun_mul (hv.differentiable_deriv_two 0).hasDerivAt).deriv
  rw [hv0Min, hfMin] at hodeMin; rw [hv0Plus, hfPlus, ← hd0] at hodePlus
  rw [hd vMin hvMin, hd vPlus hvPlus, ← hd0, fastJumpGStar_def]; exact ⟨by ring, by linarith⟩
/-- Under `IsNondegenerateJump`, `vPlus''(0) - vMin''(0) ≠ fastJumpGStar G vStar uMin uPlus`. -/
theorem errata_weak_jump_sign_discrepancy (hvMin : ContDiff ℝ 2 vMin)
    (hvPlus : ContDiff ℝ 2 vPlus) (hv0Min : vMin 0 = vStar) (hv0Plus : vPlus 0 = vStar)
    (hd0 : deriv vMin 0 = deriv vPlus 0) (hfMin : fMin vStar = uMin)
    (hfPlus : fPlus vStar = uPlus)
    (hodeMin : iteratedDeriv 2 vMin 0 + rBar * deriv vMin 0 + G (fMin (vMin 0), vMin 0) = 0)
    (hodePlus : iteratedDeriv 2 vPlus 0 + rBar * deriv vPlus 0 +
      G (fPlus (vPlus 0), vPlus 0) = 0) (hG : IsNondegenerateJump G vStar uMin uPlus) :
    iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0 ≠ fastJumpGStar G vStar uMin uPlus :=
  slowAdjoint_deriv_jump_eq_neg_fastJumpGStar hvMin hvPlus hv0Min hv0Plus hd0 hfMin hfPlus hodeMin
    hodePlus |>.2 ▸ fun h ↦ ((isNondegenerateJump_iff ..).mp hG) (by linarith)
/-- Fast-field slope jump for `v^A` and jump-matching formula `α = αStar * (F_* / G_*)`. -/
theorem weak_jump_matching_alpha {δ αStar α slopeMin slopePlus : ℝ} {vAFast : ℝ → ℝ} (hδ : δ ≠ 0)
    (hvAFast : ContDiff ℝ 2 vAFast) (hodeFast : ∀ ξ, iteratedDeriv 2 vAFast ξ =
      -δ ^ 2 * αStar * (partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ))
    (hbot : Tendsto (deriv vAFast) atBot (𝓝 slopeMin))
    (htop : Tendsto (deriv vAFast) atTop (𝓝 slopePlus)) (hint : Integrable
      (fun ξ ↦ partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ))
    (hvMin : ContDiff ℝ 2 vMin) (hvPlus : ContDiff ℝ 2 vPlus) (hv0Min : vMin 0 = vStar)
    (hv0Plus : vPlus 0 = vStar) (hd0 : deriv vMin 0 = deriv vPlus 0) (hfMin : fMin vStar = uMin)
    (hfPlus : fPlus vStar = uPlus)
    (hodeMin : iteratedDeriv 2 vMin 0 + rBar * deriv vMin 0 + G (fMin (vMin 0), vMin 0) = 0)
    (hodePlus : iteratedDeriv 2 vPlus 0 + rBar * deriv vPlus 0 +
      G (fPlus (vPlus 0), vPlus 0) = 0)
    (hmatch : slopePlus - slopeMin =
      δ ^ 2 * α * (iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0))
    (hG : IsNondegenerateJump G vStar uMin uPlus) :
    slopePlus - slopeMin = -δ ^ 2 * αStar * fastIntegralFStar F vStar cStar uStar ∧
      α = αStar * (fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus) := by
  have hftc := integral_of_hasDerivAt_of_tendsto (fun ξ ↦ ((hvAFast.differentiable_deriv_two
    ξ).hasDerivAt).congr_deriv (by rw [← iteratedDeriv_one (f := vAFast), ← iteratedDeriv_succ,
      hodeFast ξ])) (hint.const_mul (-δ ^ 2 * αStar)) hbot htop
  rw [integral_const_mul, ← fastIntegralFStar_def] at hftc
  rw [← hftc, (slowAdjoint_deriv_jump_eq_neg_fastJumpGStar hvMin hvPlus hv0Min hv0Plus hd0
    hfMin hfPlus hodeMin hodePlus).2] at hmatch
  exact ⟨hftc.symm, by rw [mul_div_assoc', eq_div_iff ((isNondegenerateJump_iff ..).mp hG)]
                       exact mul_left_cancel₀ (pow_ne_zero 2 hδ) (by linarith)⟩
end JumpMatching
/-- Slow-field weighted derivative energy on `(-∞, 0]` and `[0, +∞)`. -/
noncomputable def slowWeightedEnergy (rBar : ℝ) (vMin vPlus : ℝ → ℝ) : ℝ :=
  (∫ ζ in Iic 0, Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2) +
    (∫ ζ in Ici 0, Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2)
/-- Defining equation for `slowWeightedEnergy`. -/
theorem slowWeightedEnergy_def (r : ℝ) (vM vP : ℝ → ℝ) : slowWeightedEnergy r vM vP =
    (∫ ζ in Iic 0, Real.exp (r * ζ) * (deriv vM ζ) ^ 2) +
      (∫ ζ in Ici 0, Real.exp (r * ζ) * (deriv vP ζ) ^ 2) := rfl
/-- Leading-order asymptotic coefficient of `δ * λ_{c,2}` in the weak-advection regime. -/
noncomputable def weakLeadingCoeff (F G : ℝ × ℝ → ℝ) (vStar cStar uMin uPlus rBar : ℝ)
    (uStar vMin vPlus : ℝ → ℝ) : ℝ :=
  -(fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus) *
    (slowWeightedEnergy rBar vMin vPlus / fastNormIntegral cStar uStar)
/-- Defining equation for `weakLeadingCoeff`. -/
theorem weakLeadingCoeff_def (F G : ℝ × ℝ → ℝ) (v0 c0 uM uP r : ℝ) (u0 vM vP : ℝ → ℝ) :
    weakLeadingCoeff F G v0 c0 uM uP r u0 vM vP = -(fastIntegralFStar F v0 c0 u0 /
      fastJumpGStar G v0 uM uP) * (slowWeightedEnergy r vM vP / fastNormIntegral c0 u0) := rfl
section WeakAsymptotics
variable {F G : ℝ × ℝ → ℝ} {vStar cStar uMin uPlus rBar αStar α : ℝ} {uStar vMin vPlus : ℝ → ℝ}
/-- Matched-asymptotic expansion and limit of `δ * λ_{c,2}` in the weak-advection regime. -/
theorem isBigO_mul_lambdaC2_weak_of_matched {u_h v_h uA vA : ℝ → ℝ → ℝ} (hαStar : αStar ≠ 0)
    (hN : 0 < fastNormIntegral cStar uStar)
    (hα : α = αStar * (fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus))
    (hintU : ∀ᶠ δ in 𝓝[>] 0, Integrable (fun ξ ↦ deriv (u_h δ) ξ * uA δ ξ))
    (hintV : ∀ᶠ δ in 𝓝[>] 0, Integrable (fun ξ ↦ deriv (v_h δ) ξ * vA δ ξ))
    (hIu : (fun δ ↦ (∫ ξ, deriv (u_h δ) ξ * uA δ ξ) - αStar * fastNormIntegral cStar uStar)
      =O[𝓝[>] 0] id)
    (hIv : (fun δ ↦ (∫ ξ, deriv (v_h δ) ξ * vA δ ξ) - δ * α * slowWeightedEnergy rBar vMin vPlus)
      =O[𝓝[>] 0] (fun δ ↦ δ ^ ((3 : ℝ) / 2))) :
    (fun δ ↦ δ * lambdaC2 δ (u_h δ) (v_h δ) (uA δ) (vA δ) -
        weakLeadingCoeff F G vStar cStar uMin uPlus rBar uStar vMin vPlus)
        =O[𝓝[>] 0] (fun δ ↦ δ ^ ((1 : ℝ) / 2)) ∧
      Tendsto (fun δ ↦ δ * lambdaC2 δ (u_h δ) (v_h δ) (uA δ) (vA δ)) (𝓝[>] 0)
        (𝓝 (weakLeadingCoeff F G vStar cStar uMin uPlus rBar uStar vMin vPlus)) := by
  set N := fastNormIntegral cStar uStar; set S := slowWeightedEnergy rBar vMin vPlus
  set W := weakLeadingCoeff F G vStar cStar uMin uPlus rBar uStar vMin vPlus
  set Iu : ℝ → ℝ := fun δ ↦ ∫ ξ, deriv (u_h δ) ξ * uA δ ξ
  set Iv : ℝ → ℝ := fun δ ↦ ∫ ξ, deriv (v_h δ) ξ * vA δ ξ
  have hαN : αStar * N ≠ 0 := mul_ne_zero hαStar hN.ne'
  have hW : -α * S / (αStar * N) = W := by
    dsimp [W]; rw [weakLeadingCoeff_def, hα]
    set rt := fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus
    change -(αStar * rt) * S / (αStar * N) = -rt * (S / N); field_simp
  have hrpow : ∀ {p q : ℝ}, p ≤ q → (fun δ : ℝ ↦ δ ^ q) =O[𝓝[>] 0] (fun δ : ℝ ↦ δ ^ p) :=
    fun hpq ↦ (IsBigOWith.of_bound (c := 1) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hp, hl⟩
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
        abs_of_pos (Real.rpow_pos_of_pos hp _)]; exact Real.rpow_le_rpow_of_exponent_ge hp hl.le
        hpq)).isBigO
  have h1s : (fun δ : ℝ ↦ δ ^ (1 : ℝ)) =ᶠ[𝓝[>] 0] id :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ _ ↦ Real.rpow_one δ
  have hId_half := (hrpow (by norm_num : (1 : ℝ) / 2 ≤ 1)).congr' h1s EventuallyEq.rfl
  have hId_0 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hEv_div : (fun δ ↦ (Iv δ - δ * α * S) / δ) =O[𝓝[>] 0] (fun δ ↦ δ ^ ((1 : ℝ) / 2)) := by
    obtain ⟨C, _, hC⟩ := hIv.exists_pos; rw [isBigOWith_iff] at hC
    refine (IsBigOWith.of_bound (c := C) ?_).isBigO
    filter_upwards [self_mem_nhdsWithin, hC] with δ (hp : 0 < δ) hb
    rw [show δ ^ ((3 : ℝ) / 2) = δ * δ ^ ((1 : ℝ) / 2) by rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2
      by norm_num, Real.rpow_add hp, Real.rpow_one], Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hp] at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith
  have hDen : (fun δ ↦ Iu δ + Iv δ - αStar * N) =O[𝓝[>] 0] id := ((hIu.add (hIv.trans ((hrpow
    (by norm_num : (1 : ℝ) ≤ 3 / 2)).congr' EventuallyEq.rfl h1s))).add ((isBigO_refl id
    (𝓝[>] (0 : ℝ))).const_mul_left (α * S))).congr' (Filter.Eventually.of_forall fun _ ↦ by
    dsimp [id]; ring) EventuallyEq.rfl
  have hDen_lim : Tendsto (fun δ ↦ Iu δ + Iv δ) (𝓝[>] 0) (𝓝 (αStar * N)) := by
    simpa using (hDen.trans_tendsto hId_0).add_const (αStar * N)
  have hNum : (fun δ ↦ -(δ * Iu δ + (Iv δ - δ * α * S) / δ) + α * S / (αStar * N) *
      (Iu δ + Iv δ - αStar * N)) =O[𝓝[>] 0] (fun δ ↦ δ ^ ((1 : ℝ) / 2)) :=
    ((((hId_half.mul (((hIu.trans_tendsto hId_0).add_const (αStar * N)).isBigO_one ℝ)).congr'
          EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ mul_one _)).add
        hEv_div).neg_left.add ((hDen.trans hId_half).const_mul_left
        (α * S / (αStar * N)))).congr' (Filter.Eventually.of_forall fun _ ↦ by
      dsimp [id]; ring) EventuallyEq.rfl
  have hBigO : (fun δ ↦ δ * lambdaC2 δ (u_h δ) (v_h δ) (uA δ) (vA δ) - W) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ ((1 : ℝ) / 2)) := by
    refine ((hNum.mul ((hDen_lim.inv₀ hαN).isBigO_one ℝ)).congr' EventuallyEq.rfl
      (Filter.Eventually.of_forall fun _ ↦ mul_one _)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hintU, hintV, hDen_lim.eventually_ne hαN] with δ
      (hδ_pos : 0 < δ) hiU hiV hden_ne
    have hnum_int : ∫ ξ, (deriv (u_h δ) ξ * uA δ ξ + (1 / δ ^ 2) * deriv (v_h δ) ξ * vA δ ξ) =
        Iu δ + (1 / δ ^ 2) * Iv δ := by
      rw [integral_add hiU ((hiV.const_mul (1 / δ ^ 2)).congr (Filter.Eventually.of_forall
        fun ξ ↦ (mul_assoc (1 / δ ^ 2) (deriv (v_h δ) ξ) (vA δ ξ)).symm)), ← integral_const_mul]
      exact congrArg (Iu δ + ·) (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
    change (-(δ * Iu δ + (Iv δ - δ * α * S) / δ) + α * S / (αStar * N) *
        (Iu δ + Iv δ - αStar * N)) * (Iu δ + Iv δ)⁻¹ =
      δ * lambdaC2 δ (u_h δ) (v_h δ) (uA δ) (vA δ) - W
    rw [lambdaC2_def, hnum_int, integral_add hiU hiV, ← hW]
    set D : ℝ := Iu δ + Iv δ; field_simp [hden_ne, hαN, hδ_pos.ne']; dsimp [D]; ring
  have hrpow0 : Tendsto (fun δ : ℝ ↦ δ ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0)
  exact ⟨hBigO, by simpa using (hBigO.trans_tendsto hrpow0).add_const W⟩
/-- Exact `C¹` differentiability and `δ → 0⁺` limit of `δ * λ_{c,2}` for the composite slow/fast
profile `if ξ < 0 then vMin (δ * ξ) else vPlus (δ * ξ)` and composite adjoint. -/
theorem tendsto_mul_lambdaC2_composite_weak (hαStar : αStar ≠ 0)
    (hN : 0 < fastNormIntegral cStar uStar)
    (hα : α = αStar * (fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus))
    (hvMin : Differentiable ℝ vMin) (hvPlus : Differentiable ℝ vPlus) (hv0 : vMin 0 = vPlus 0)
    (hd0 : deriv vMin 0 = deriv vPlus 0)
    (hintFast : Integrable (fun ξ ↦ Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2))
    (hintMin : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2) (Iic 0))
    (hintPlus : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2) (Ici 0)) :
    (∀ δ ξ : ℝ, HasDerivAt (fun s ↦ if s < 0 then vMin (δ * s) else vPlus (δ * s))
        (δ * if ξ < 0 then deriv vMin (δ * ξ) else deriv vPlus (δ * ξ)) ξ) ∧
      Tendsto (fun δ ↦ δ * lambdaC2 δ uStar
          (fun ξ ↦ if ξ < 0 then vMin (δ * ξ) else vPlus (δ * ξ))
          (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (fun ξ ↦ δ * α * Real.exp
            (rBar * (δ * ξ)) * (if ξ < 0 then deriv vMin (δ * ξ) else deriv vPlus (δ * ξ))))
        (𝓝[>] 0) (𝓝 (weakLeadingCoeff F G vStar cStar uMin uPlus rBar uStar vMin vPlus)) := by
  let vComp : ℝ → ℝ → ℝ := fun δ ξ ↦ if ξ < 0 then vMin (δ * ξ) else vPlus (δ * ξ)
  let vAComp : ℝ → ℝ → ℝ := fun δ ξ ↦ δ * α * Real.exp (rBar * (δ * ξ)) *
    (if ξ < 0 then deriv vMin (δ * ξ) else deriv vPlus (δ * ξ))
  have hd : ∀ (δ : ℝ) (v : ℝ → ℝ), Differentiable ℝ v → ∀ s, HasDerivAt (fun t ↦ v (δ * t))
      (δ * deriv v (δ * s)) s := fun δ v hv s ↦ by
    simpa [Function.comp_def, mul_comm] using
      (hv (δ * s)).hasDerivAt.comp s (hasDerivAt_const_mul δ (x := s))
  have hcomp_deriv : ∀ δ ξ : ℝ, HasDerivAt (vComp δ)
      (δ * if ξ < 0 then deriv vMin (δ * ξ) else deriv vPlus (δ * ξ)) ξ := fun δ ξ ↦ by
    rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hneg h]; exact (hd δ vMin hvMin ξ
        ).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by
        simp [vComp, mem_Iio.mp hs])
    · simp only [lt_irrefl, ↓reduceIte, mul_zero]; exact hasDerivWithinAt_univ.mp
        (Iic_union_Ici (a := (0 : ℝ)) ▸ (hd0 ▸ (mul_zero δ ▸ (hd δ vMin hvMin 0).hasDerivWithinAt
          ).congr (fun s hs ↦ by
            dsimp [vComp]; rcases lt_or_eq_of_le hs with h | rfl <;> simp [*])
          (by simp [vComp, hv0])).union ((mul_zero δ ▸ (hd δ vPlus hvPlus 0).hasDerivWithinAt
          ).congr (fun s hs ↦ by simp [vComp, not_lt.mpr hs]) (by simp [vComp])))
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.not_gt]; exact (hd δ vPlus hvPlus ξ
        ).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by
        simp [vComp, (mem_Ioi.mp hs).not_gt])
  have hInt : ∀ {δ : ℝ}, 0 < δ → Integrable (fun ξ ↦ deriv (vComp δ) ξ * vAComp δ ξ) ∧
      (∫ ξ, deriv (vComp δ) ξ * vAComp δ ξ) = δ * α * slowWeightedEnergy rBar vMin vPlus :=
    fun {δ} hδ ↦ by
      let gMin := fun ζ ↦ Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2
      let gPlus := fun ζ ↦ Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2
      have hhl : ∀ (g : ℝ → ℝ) (T : Set ℝ), MeasurableSet T → (fun ξ : ℝ ↦ δ * ξ) ⁻¹' T = T →
          IntegrableOn g T → IntegrableOn (fun ξ ↦ g (δ * ξ)) T ∧
            ∫ ξ in T, g (δ * ξ) = δ⁻¹ * ∫ ζ in T, g ζ := fun g T hT hpre hg ↦ by
        have hi : T.indicator (fun ξ ↦ g (δ * ξ)) = fun ξ ↦ (T.indicator g) (δ * ξ) :=
          funext fun _ ↦ by rw [← indicator_comp_right, Function.comp_def, hpre]
        exact ⟨(integrable_indicator_iff hT).mp (hi ▸ ((integrable_indicator_iff hT).mpr hg
          ).comp_mul_left' hδ.ne'), by rw [← integral_indicator hT, ← integral_indicator hT, hi,
          Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul]⟩
      have hpreM : (fun ξ : ℝ ↦ δ * ξ) ⁻¹' Iic 0 = Iic 0 := by
        ext ξ; simp only [mem_preimage, mem_Iic]
        exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hδ,
          fun h ↦ mul_nonpos_of_nonneg_of_nonpos hδ.le h⟩
      have hpreP : (fun ξ : ℝ ↦ δ * ξ) ⁻¹' Ici 0 = Ici 0 := by
        ext ξ; simp only [mem_preimage, mem_Ici]
        exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hδ,
          fun h ↦ mul_nonneg hδ.le h⟩
      obtain ⟨hiM, heqM⟩ := hhl gMin (Iic 0) measurableSet_Iic hpreM hintMin
      obtain ⟨hiP, heqP⟩ := hhl gPlus (Ici 0) measurableSet_Ici hpreP hintPlus
      have hL : EqOn (fun ξ ↦ if ξ < 0 then gMin (δ * ξ) else gPlus (δ * ξ)) (fun ξ ↦
          gMin (δ * ξ)) (Iio 0) := fun _ hξ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hξ) h
      have hR : EqOn (fun ξ ↦ if ξ < 0 then gMin (δ * ξ) else gPlus (δ * ξ)) (fun ξ ↦
          gPlus (δ * ξ)) (Ici 0) :=
        fun _ hξ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_Ici.mp hξ).not_gt
      have hi_p : Integrable (fun ξ ↦ if ξ < 0 then gMin (δ * ξ) else gPlus (δ * ξ)) :=
        integrableOn_univ.mp (Iio_union_Ici (a := (0 : ℝ)) ▸ ((hiM.mono_set
          Iio_subset_Iic_self).congr_fun hL.symm measurableSet_Iio).union (hiP.congr_fun hR.symm
          measurableSet_Ici))
      have hs := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hi_p
      rw [compl_Iio, setIntegral_congr_fun measurableSet_Iio hL, ← integral_Iic_eq_integral_Iio,
        heqM, setIntegral_congr_fun measurableSet_Ici hR, heqP] at hs
      have h_pt : ∀ ξ, deriv (vComp δ) ξ * vAComp δ ξ =
          δ ^ 2 * α * (if ξ < 0 then gMin (δ * ξ) else gPlus (δ * ξ)) := fun ξ ↦ by
        rw [(hcomp_deriv δ ξ).deriv]; dsimp [vAComp, gMin, gPlus]; split_ifs <;> ring
      exact ⟨(hi_p.const_mul (δ ^ 2 * α)).congr (Filter.Eventually.of_forall fun ξ ↦
        (h_pt ξ).symm), by rw [integral_congr_ae (Filter.Eventually.of_forall h_pt),
          integral_const_mul, ← hs, slowWeightedEnergy_def]; change _ = δ * α *
          ((∫ ζ in Iic 0, gMin ζ) + ∫ ζ in Ici 0, gPlus ζ); field_simp⟩
  have hFast : (fun ξ ↦ deriv uStar ξ * (αStar * fastAdjointKernel cStar uStar ξ)) = fun ξ ↦
      αStar * (Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2) := funext fun ξ ↦ by
    rw [fastAdjointKernel_def]; ring
  refine ⟨hcomp_deriv, (isBigO_mul_lambdaC2_weak_of_matched (u_h := fun _ ↦ uStar) (v_h := vComp)
    (uA := fun _ ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (vA := vAComp)
    hαStar hN hα (Filter.Eventually.of_forall fun _ ↦ hFast ▸ hintFast.const_mul αStar)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦ (hInt hδ).1)
    (by simp only [hFast, integral_const_mul, ← fastNormIntegral_def, sub_self]
        exact isBigO_zero _ _) ((isBigO_zero _ (𝓝[>] 0)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ show (0 : ℝ) =
        (∫ ξ, deriv (vComp δ) ξ * vAComp δ ξ) - δ * α * slowWeightedEnergy rBar vMin vPlus by
        rw [(hInt hδ).2, sub_self]) EventuallyEq.rfl)).2⟩
end WeakAsymptotics
private lemma sign_neg_div_mul_pos {a b p : ℝ} (hb : b ≠ 0) (hp : 0 < p) :
    Real.sign (-(a / b) * p) = -(Real.sign a * Real.sign b) := by
  have hm : ∀ x y : ℝ, Real.sign (x * y) = Real.sign x * Real.sign y := fun x y ↦ by
    obtain hn | rfl | hp := lt_trichotomy x 0 <;> obtain gn | rfl | gp := lt_trichotomy y 0 <;>
      simp [*, Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
        mul_neg_of_pos_of_neg]
  obtain hbn | hbp := hb.lt_or_gt <;> rw [neg_mul, Real.sign_neg, hm, div_eq_mul_inv, hm,
    Real.sign_of_pos hp, mul_one]
  · rw [Real.sign_of_neg (inv_lt_zero.mpr hbn), Real.sign_of_neg hbn]
  · rw [Real.sign_of_pos (inv_pos.mpr hbp), Real.sign_of_pos hbp]
/-- Weak-advection asymptotic stability sign criterion in terms of `F_*` and `G_*`. -/
theorem sign_weakLeadingCoeff {F G : ℝ × ℝ → ℝ} {vStar cStar uMin uPlus rBar : ℝ}
    {uStar vMin vPlus : ℝ → ℝ} (hN : 0 < fastNormIntegral cStar uStar)
    (hS : 0 < slowWeightedEnergy rBar vMin vPlus) (hG : IsNondegenerateJump G vStar uMin uPlus) :
    Real.sign (weakLeadingCoeff F G vStar cStar uMin uPlus rBar uStar vMin vPlus) =
      -(Real.sign (fastIntegralFStar F vStar cStar uStar) *
        Real.sign (fastJumpGStar G vStar uMin uPlus)) :=
  weakLeadingCoeff_def .. ▸
    sign_neg_div_mul_pos ((isNondegenerateJump_iff ..).mp hG) (div_pos hS hN)
/-- Strict positivity of `slowWeightedEnergy` when at least one branch derivative is nonzero and
the weighted squared derivatives are integrable. -/
theorem slowWeightedEnergy_pos {rBar : ℝ} {vMin vPlus : ℝ → ℝ}
    (hvMin : Continuous (deriv vMin)) (hvPlus : Continuous (deriv vPlus))
    (hintMin : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2) (Iic 0))
    (hintPlus : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2) (Ici 0))
    (hne : (∃ ζ ≤ 0, deriv vMin ζ ≠ 0) ∨ (∃ ζ ≥ 0, deriv vPlus ζ ≠ 0)) :
    0 < slowWeightedEnergy rBar vMin vPlus := by
  let gMin := fun ζ ↦ Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2
  let gPlus := fun ζ ↦ Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2
  have hgM_nn : ∀ ζ, 0 ≤ gMin ζ := fun ζ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hgP_nn : ∀ ζ, 0 ≤ gPlus ζ := fun ζ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hM_nn : 0 ≤ ∫ ζ in Iic 0, gMin ζ := setIntegral_nonneg measurableSet_Iic fun ζ _ ↦ hgM_nn ζ
  have hP_nn : 0 ≤ ∫ ζ in Ici 0, gPlus ζ :=
    setIntegral_nonneg measurableSet_Ici fun ζ _ ↦ hgP_nn ζ
  rw [slowWeightedEnergy_def]
  rcases hne with ⟨ζ₀, hζ₀, hd⟩ | ⟨ζ₀, hζ₀, hd⟩
  · have hg_pos : 0 < gMin ζ₀ := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hd)
    have hg_cont : Continuous gMin :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hvMin.pow 2)
    have hM_pos : 0 < ∫ ζ in Iic 0, gMin ζ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hgM_nn) hintMin]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((hg_cont.tendsto ζ₀).eventually (Ioi_mem_nhds hg_pos))
      have hsub : Ioo (ζ₀ - δ) ζ₀ ⊆ Function.support gMin ∩ Iic 0 := fun ζ ⟨h1, h2⟩ ↦
        ⟨ne_of_gt (hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)),
          h2.le.trans hζ₀⟩
      have hvol : 0 < volume (Ioo (ζ₀ - δ) ζ₀) := by rw [Real.volume_Ioo]; simp [hδ_pos]
      exact hvol.trans_le (measure_mono hsub)
    linarith
  · have hg_pos : 0 < gPlus ζ₀ := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hd)
    have hg_cont : Continuous gPlus :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hvPlus.pow 2)
    have hP_pos : 0 < ∫ ζ in Ici 0, gPlus ζ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hgP_nn) hintPlus]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((hg_cont.tendsto ζ₀).eventually (Ioi_mem_nhds hg_pos))
      have hsub : Ioo ζ₀ (ζ₀ + δ) ⊆ Function.support gPlus ∩ Ici 0 := fun ζ ⟨h1, h2⟩ ↦
        ⟨ne_of_gt (hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)),
          hζ₀.trans h1.le⟩
      have hvol : 0 < volume (Ioo ζ₀ (ζ₀ + δ)) := by rw [Real.volume_Ioo]; simp [hδ_pos]
      exact hvol.trans_le (measure_mono hsub)
    linarith
/-- Any `IsWeakSingularSlowConnection` connecting distinct steady values `VMin ≠ VPlus` with
integrable weighted squared derivatives has strictly positive `slowWeightedEnergy`. -/
theorem slowWeightedEnergy_pos_of_isWeakSingularSlowConnection {G : ℝ × ℝ → ℝ}
    {fMin fPlus : ℝ → ℝ} {IMin IPlus : Set ℝ} {VMin VPlus rBar vStar qStar : ℝ}
    {vMin vPlus : ℝ → ℝ}
    (hconn : IsWeakSingularSlowConnection G fMin fPlus IMin IPlus VMin VPlus rBar vStar qStar
      vMin vPlus) (hV : VMin ≠ VPlus)
    (hintMin : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2) (Iic 0))
    (hintPlus : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2) (Ici 0)) :
    0 < slowWeightedEnergy rBar vMin vPlus := by
  have hvMin1 := hconn.2.1.1.of_le one_le_two
  have hvPlus1 := hconn.2.2.1.1.of_le one_le_two
  refine slowWeightedEnergy_pos hvMin1.continuous_deriv_one hvPlus1.continuous_deriv_one
    hintMin hintPlus ?_
  by_contra hnone
  push Not at hnone
  obtain ⟨hM0, hP0⟩ := hnone
  have hM_mono : MonotoneOn vMin (Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0) hvMin1.continuous.continuousOn
      (hvMin1.differentiable one_ne_zero).differentiableOn fun ζ hζ ↦ by
        rw [hM0 ζ (interior_subset hζ)]
  have hM_anti : AntitoneOn vMin (Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0) hvMin1.continuous.continuousOn
      (hvMin1.differentiable one_ne_zero).differentiableOn fun ζ hζ ↦ by
        rw [hM0 ζ (interior_subset hζ)]
  have hP_mono : MonotoneOn vPlus (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hvPlus1.continuous.continuousOn
      (hvPlus1.differentiable one_ne_zero).differentiableOn fun ζ hζ ↦ by
        rw [hP0 ζ (interior_subset hζ)]
  have hP_anti : AntitoneOn vPlus (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hvPlus1.continuous.continuousOn
      (hvPlus1.differentiable one_ne_zero).differentiableOn fun ζ hζ ↦ by
        rw [hP0 ζ (interior_subset hζ)]
  have hM_eq : ∀ ζ ≤ 0, vMin ζ = vStar := fun ζ hζ ↦ by
    rw [← hconn.2.2.2.2.2.1]
    exact le_antisymm (hM_mono hζ (mem_Iic.mpr le_rfl) hζ)
      (hM_anti hζ (mem_Iic.mpr le_rfl) hζ)
  have hP_eq : ∀ ζ ≥ 0, vPlus ζ = vStar := fun ζ hζ ↦ by
    rw [← hconn.2.2.2.2.2.2.1]
    exact le_antisymm (hP_anti (mem_Ici.mpr le_rfl) hζ hζ)
      (hP_mono (mem_Ici.mpr le_rfl) hζ hζ)
  have hVM : VMin = vStar := tendsto_nhds_unique hconn.2.2.2.2.2.2.2.2.2.1
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Iic_mem_atBot 0)
      fun ζ hζ ↦ (hM_eq ζ hζ).symm))
  have hVP : VPlus = vStar := tendsto_nhds_unique hconn.2.2.2.2.2.2.2.2.2.2.2.1
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ici_mem_atTop 0)
      fun ζ hζ ↦ (hP_eq ζ hζ).symm))
  exact hV (hVM.trans hVP.symm)
/-- Wiring a singular slow connection `IsWeakSingularSlowConnection` to `weak_jump_matching_alpha`
and `tendsto_mul_lambdaC2_composite_weak` to obtain jump matching and the `δ → 0⁺` asymptotic
limit of `δ * λ_{c,2}`. -/
theorem tendsto_mul_lambdaC2_of_isWeakSingularSlowConnection {F G : ℝ × ℝ → ℝ}
    {fMin fPlus uStar vMin vPlus vAFast : ℝ → ℝ} {IMin IPlus : Set ℝ}
    {VMin VPlus rBar vStar qStar cStar uMin uPlus δ αStar α slopeMin slopePlus : ℝ}
    (hconn : IsWeakSingularSlowConnection G fMin fPlus IMin IPlus VMin VPlus rBar vStar qStar
      vMin vPlus) (hδ : δ ≠ 0) (hαStar : αStar ≠ 0) (hN : 0 < fastNormIntegral cStar uStar)
    (hvAFast : ContDiff ℝ 2 vAFast) (hodeFast : ∀ ξ, iteratedDeriv 2 vAFast ξ =
      -δ ^ 2 * αStar * (partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ))
    (hbot : Tendsto (deriv vAFast) atBot (𝓝 slopeMin))
    (htop : Tendsto (deriv vAFast) atTop (𝓝 slopePlus))
    (hintF : Integrable
      (fun ξ ↦ partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ))
    (hfMin : fMin vStar = uMin) (hfPlus : fPlus vStar = uPlus)
    (hmatch : slopePlus - slopeMin =
      δ ^ 2 * α * (iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0))
    (hG : IsNondegenerateJump G vStar uMin uPlus)
    (hintFast : Integrable (fun ξ ↦ Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2))
    (hintMin : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2) (Iic 0))
    (hintPlus : IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2) (Ici 0)) :
    iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0 = -fastJumpGStar G vStar uMin uPlus ∧
      slopePlus - slopeMin = -δ ^ 2 * αStar * fastIntegralFStar F vStar cStar uStar ∧
      α = αStar * (fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus) ∧
      (∀ δ' ξ : ℝ, HasDerivAt (fun s ↦ if s < 0 then vMin (δ' * s) else vPlus (δ' * s))
        (δ' * if ξ < 0 then deriv vMin (δ' * ξ) else deriv vPlus (δ' * ξ)) ξ) ∧
      Tendsto (fun δ' ↦ δ' * lambdaC2 δ' uStar
          (fun ξ ↦ if ξ < 0 then vMin (δ' * ξ) else vPlus (δ' * ξ))
          (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (fun ξ ↦ δ' * α * Real.exp
            (rBar * (δ' * ξ)) * (if ξ < 0 then deriv vMin (δ' * ξ) else deriv vPlus (δ' * ξ))))
        (𝓝[>] 0) (𝓝 (weakLeadingCoeff F G vStar cStar uMin uPlus rBar uStar vMin vPlus)) := by
  have hvMin2 := hconn.2.1.1
  have hvPlus2 := hconn.2.2.1.1
  have hv0M := hconn.2.2.2.2.2.1
  have hv0P := hconn.2.2.2.2.2.2.1
  have hd0 : deriv vMin 0 = deriv vPlus 0 :=
    hconn.2.2.2.2.2.2.2.1.trans hconn.2.2.2.2.2.2.2.2.1.symm
  have hodeM := hconn.2.1.2 0 le_rfl
  have hodeP := hconn.2.2.1.2 0 le_rfl
  have hjump := (slowAdjoint_deriv_jump_eq_neg_fastJumpGStar hvMin2 hvPlus2 hv0M hv0P hd0
    hfMin hfPlus hodeM hodeP).2
  obtain ⟨hslope, hα⟩ := weak_jump_matching_alpha hδ hvAFast hodeFast hbot htop hintF hvMin2
    hvPlus2 hv0M hv0P hd0 hfMin hfPlus hodeM hodeP hmatch hG
  obtain ⟨hcomp, hlim⟩ := tendsto_mul_lambdaC2_composite_weak hαStar hN hα
    (hvMin2.differentiable (by norm_num)) (hvPlus2.differentiable (by norm_num))
    (hv0M.trans hv0P.symm) hd0 hintFast hintMin hintPlus
  exact ⟨hjump, hslope, hα, hcomp, hlim⟩
private lemma allee_huxley_fast_data :
    let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * (p.1 - p.2) * (1 - p.1)
    ContDiff ℝ ∞ F ∧
      (∀ u v, partialU F u v = -3 * u ^ 2 + 2 * (1 + v) * u - v) ∧
      (∀ u v, partialV F u v = -u * (1 - u)) ∧
      IsFastHeteroclinicOrbit F (1 / 2) 0 0 1 ODE.huxleyWave ∧
      0 < fastNormIntegral 0 ODE.huxleyWave ∧
      fastIntegralFStar F (1 / 2) 0 ODE.huxleyWave = -1 / 6 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * (p.1 - p.2) * (1 - p.1)
  have hpUF : ∀ u v, partialU F u v = -3 * u ^ 2 + 2 * (1 + v) * u - v := fun u v ↦
    (ODE.hasDerivAt_alleeCubic v u).deriv
  have hpVF : ∀ u v, partialV F u v = -u * (1 - u) := fun u v ↦ (((hasDerivAt_const_mul (-u *
    (1 - u)) (x := v)).add_const (u ^ 2 * (1 - u))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [F]; ring)).deriv
  have hdbot : Tendsto (deriv ODE.huxleyWave) atBot (𝓝 0) := by
    simpa using ((ODE.tendsto_huxleyWave_atBot.mul
      (tendsto_const_nhds.sub ODE.tendsto_huxleyWave_atBot)).div_const (Real.sqrt 2)).congr
      fun s ↦ (ODE.deriv_huxleyWave s).symm
  have hdtop : Tendsto (deriv ODE.huxleyWave) atTop (𝓝 0) := by
    simpa using ((ODE.tendsto_huxleyWave_atTop.mul
      (tendsto_const_nhds.sub ODE.tendsto_huxleyWave_atTop)).div_const (Real.sqrt 2)).congr
      fun s ↦ (ODE.deriv_huxleyWave s).symm
  have hu2 : ContDiff ℝ 2 ODE.huxleyWave := ODE.huxleyWave_def ▸ (contDiff_const.add
    (Real.contDiff_exp.comp (contDiff_id.neg.div_const _))).inv
      fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne'
  let dH : ℝ → ℝ := fun ξ ↦ ODE.huxleyWave ξ * (1 - ODE.huxleyWave ξ) * deriv ODE.huxleyWave ξ
  have hHd : ∀ ξ, HasDerivAt (fun s ↦ (ODE.huxleyWave s) ^ 2 / 2 - (ODE.huxleyWave s) ^ 3 / 3)
      (dH ξ) ξ := fun ξ ↦ by
    have ha := (ODE.hasDerivAt_huxleyWave ξ).congr_deriv (ODE.deriv_huxleyWave ξ).symm
    exact ((ha.pow 2).div_const 2 |>.fun_sub ((ha.pow 3).div_const 3)).congr_deriv
      (by dsimp [dH]; ring)
  have hdH_c : Continuous dH := ((hu2.of_le one_le_two).continuous.mul (continuous_const.sub
    (hu2.of_le one_le_two).continuous)).mul (hu2.of_le one_le_two).continuous_deriv_one
  have hH_int : ∫ ξ, dH ξ = 1 / 6 := ((integral_of_hasDerivAt_of_tendsto hHd
    (integrable_of_intervalIntegral_norm_bounded 1 (fun _ ↦ hdH_c.integrableOn_Ioc)
      tendsto_neg_atTop_atBot (fun ⦃U⦄ hU ↦ hU) (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with x _
        rw [intervalIntegral.integral_congr fun y _ ↦ (Real.norm_eq_abs _).trans (abs_of_pos
            (mul_pos (mul_pos (ODE.huxleyWave_mem_Ioo y).1 (sub_pos.mpr
              (ODE.huxleyWave_mem_Ioo y).2)) (ODE.deriv_huxleyWave_pos y))),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hHd y)
            (hdH_c.intervalIntegrable _ _)]
        obtain ⟨h0a, _⟩ := ODE.huxleyWave_mem_Ioo x; set ua := ODE.huxleyWave x
        obtain ⟨_, h1b⟩ := ODE.huxleyWave_mem_Ioo (-x); set ub := ODE.huxleyWave (-x)
        nlinarith [pow_pos h0a 3, sq_nonneg (ua - 1),
          mul_nonneg (sq_nonneg ub) (show 0 ≤ 3 - 2 * ub by linarith)]))
    (((ODE.tendsto_huxleyWave_atBot.pow 2).div_const 2).sub ((ODE.tendsto_huxleyWave_atBot.pow 3
      ).div_const 3)) (((ODE.tendsto_huxleyWave_atTop.pow 2).div_const 2).sub
      ((ODE.tendsto_huxleyWave_atTop.pow 3).div_const 3)))).trans (by norm_num)
  have hN_pos : 0 < fastNormIntegral 0 ODE.huxleyWave := by
    rw [fastNormIntegral_def, show (fun ξ ↦ Real.exp (0 * ξ) * (deriv ODE.huxleyWave ξ) ^ 2) =
        fun ξ ↦ (Real.sqrt 2)⁻¹ * dH ξ from funext fun ξ ↦ by
      simp only [zero_mul, Real.exp_zero, one_mul, sq]
      change deriv ODE.huxleyWave ξ * deriv ODE.huxleyWave ξ =
        (Real.sqrt 2)⁻¹ * (ODE.huxleyWave ξ * (1 - ODE.huxleyWave ξ) * deriv ODE.huxleyWave ξ)
      rw [ODE.deriv_huxleyWave ξ]; ring, integral_const_mul, hH_int]; positivity
  have hFStar : fastIntegralFStar F (1 / 2) 0 ODE.huxleyWave = -1 / 6 := by
    rw [fastIntegralFStar_def, show (fun ξ ↦ partialV F (ODE.huxleyWave ξ) (1 / 2) *
        Real.exp (0 * ξ) * deriv ODE.huxleyWave ξ) = fun ξ ↦ -dH ξ from funext fun ξ ↦ by
      rw [hpVF]; simp only [zero_mul, Real.exp_zero, mul_one]; dsimp [dH]; ring,
      integral_neg, hH_int]; norm_num
  exact ⟨(contDiff_fst.mul (contDiff_fst.sub contDiff_snd)).mul (contDiff_const.sub contDiff_fst),
    hpUF, hpVF, ⟨hu2, fun ξ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one,
      (ODE.hasDerivAt_deriv_huxleyWave ξ).deriv]; dsimp [F]; ring, ODE.tendsto_huxleyWave_atBot,
      ODE.tendsto_huxleyWave_atTop, hdbot, hdtop⟩,
    hN_pos, hFStar⟩
/-- Concrete zero-`sorry` non-vacuity witness for `IsBistableNullclineBranches`,
`IsWeakSingularSlowConnection`, and strict positivity of `slowWeightedEnergy` on a smooth
cubic-affine bistable system with exponential slow branches matching at `0`. -/
theorem isWeakSingularSlowConnection_witness :
    ∃ (F G : ℝ × ℝ → ℝ) (UMin VMin UPlus VPlus rBar vStar qStar cStar : ℝ)
      (fMin fPlus uStar vMin vPlus : ℝ → ℝ) (IMin IPlus : Set ℝ),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ 0 < rBar ∧
      IsBistableNullclineBranches F G UMin VMin UPlus VPlus fMin fPlus IMin IPlus ∧
      IsFastHeteroclinicOrbit F vStar cStar UMin UPlus uStar ∧
      IsNondegenerateJump G vStar UMin UPlus ∧ 0 < fastNormIntegral cStar uStar ∧
      IsWeakSingularSlowConnection G fMin fPlus IMin IPlus VMin VPlus rBar vStar qStar vMin
        vPlus ∧
      IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vMin ζ) ^ 2) (Iic 0) ∧
      IntegrableOn (fun ζ ↦ Real.exp (rBar * ζ) * (deriv vPlus ζ) ^ 2) (Ici 0) ∧
      0 < slowWeightedEnergy rBar vMin vPlus ∧
      Real.sign (weakLeadingCoeff F G vStar cStar UMin UPlus rBar uStar vMin vPlus) = 1 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * (p.1 - p.2) * (1 - p.1)
  let G : ℝ × ℝ → ℝ := fun p ↦ p.1 / 2 + 1 / 10 - p.2
  let vMin : ℝ → ℝ := fun ζ ↦ 1 / 10 + (2 / 5) * Real.exp (ζ / 2)
  let vPlus : ℝ → ℝ := fun ζ ↦ 3 / 5 - (1 / 10) * Real.exp (-2 * ζ)
  obtain ⟨hF_cd, hpUF, hpVF, hhet, hN_pos, hFStar⟩ := allee_huxley_fast_data
  have hpUG : ∀ u v, partialU G u v = 1 / 2 := fun u v ↦
    ((((hasDerivAt_id' u).div_const 2).add_const (1 / 10 : ℝ)).sub_const v).deriv
  have hpVG : ∀ u v, partialV G u v = -1 := fun u v ↦ by
    rw [partialV_def]; exact ((hasDerivAt_id' v).const_sub (u / 2 + 1 / 10)).deriv
  have hGStar : fastJumpGStar G (1 / 2) 0 1 = 1 / 2 := by rw [fastJumpGStar_def]; norm_num [G]
  have hG_nd : IsNondegenerateJump G (1 / 2) 0 1 :=
    isNondegenerateJump_iff .. |>.mpr (by rw [hGStar]; norm_num)
  have hdM : deriv vMin = fun ζ ↦ (1 / 5) * Real.exp (ζ / 2) := funext fun ζ ↦
    ((((Real.hasDerivAt_exp (ζ / 2)).comp ζ ((hasDerivAt_id' ζ).div_const 2)).const_mul
      (2 / 5 : ℝ)).const_add (1 / 10 : ℝ) |>.congr_deriv (by ring)).deriv
  have hdP : deriv vPlus = fun ζ ↦ (1 / 5) * Real.exp (-2 * ζ) := funext fun ζ ↦
    ((((Real.hasDerivAt_exp (-2 * ζ)).comp ζ (hasDerivAt_const_mul (-2 : ℝ) (x := ζ))).const_mul
      (1 / 10 : ℝ)).const_sub (3 / 5 : ℝ) |>.congr_deriv (by ring)).deriv
  have hvM_cd : ContDiff ℝ 2 vMin := contDiff_const.add (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_id.div_const 2)))
  have hvP_cd : ContDiff ℝ 2 vPlus := contDiff_const.sub (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hintM : IntegrableOn (fun ζ ↦ Real.exp ((3 / 2) * ζ) * (deriv vMin ζ) ^ 2) (Iic 0) := by
    have heq : (fun ζ ↦ Real.exp ((3 / 2) * ζ) * (deriv vMin ζ) ^ 2) =
        fun ζ ↦ (1 / 25 : ℝ) * Real.exp ((5 / 2) * ζ) := funext fun ζ ↦ by
      rw [hdM, show (5 / 2 : ℝ) * ζ = (3 / 2) * ζ + (ζ / 2 + ζ / 2) by ring, Real.exp_add,
        Real.exp_add]; ring
    rw [heq]; exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 5 / 2) 0).const_mul _
  have hintP : IntegrableOn (fun ζ ↦ Real.exp ((3 / 2) * ζ) * (deriv vPlus ζ) ^ 2) (Ici 0) := by
    have heq : (fun ζ ↦ Real.exp ((3 / 2) * ζ) * (deriv vPlus ζ) ^ 2) =
        fun ζ ↦ (1 / 25 : ℝ) * Real.exp (-5 / 2 * ζ) := funext fun ζ ↦ by
      rw [hdP, show -5 / 2 * ζ = (3 / 2) * ζ + (-2 * ζ + -2 * ζ) by ring, Real.exp_add,
        Real.exp_add]; ring
    rw [heq, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-5 : ℝ) / 2 < 0) 0).const_mul _
  have hconn : IsWeakSingularSlowConnection G (fun _ ↦ 0) (fun _ ↦ 1) (Ioo 0 1) (Ioo 0 1)
      (1 / 10) (3 / 5) (3 / 2) (1 / 2) (1 / 5) vMin vPlus := by
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨hvM_cd, fun ζ _ ↦ ?_⟩, ⟨hvP_cd, fun ζ _ ↦ ?_⟩,
      fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, by norm_num [vMin], by norm_num [vPlus],
      by rw [hdM]; norm_num, by rw [hdP]; norm_num, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hdM]
      have h2 := (((Real.hasDerivAt_exp (ζ / 2)).comp ζ
        ((hasDerivAt_id' ζ).div_const 2)).const_mul (1 / 5 : ℝ)).deriv
      simp only [Function.comp_def] at h2; rw [h2]; dsimp [G, vMin]; ring
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hdP]
      have h2 := (((Real.hasDerivAt_exp (-2 * ζ)).comp ζ
        (hasDerivAt_const_mul (-2 : ℝ) (x := ζ))).const_mul (1 / 5 : ℝ)).deriv
      simp only [Function.comp_def] at h2; rw [h2]; dsimp [G, vPlus]; ring
    · have hp := Real.exp_pos (ζ / 2)
      have hl : Real.exp (ζ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp [vMin]; exact ⟨by linarith, by linarith⟩
    · have hp := Real.exp_pos (-2 * ζ)
      have hl : Real.exp (-2 * ζ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp [vPlus]; exact ⟨by linarith, by linarith⟩
    · have hbot : Tendsto (fun ζ : ℝ ↦ Real.exp (ζ / 2)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num))
      simpa [vMin] using (tendsto_const_nhds (x := (1 / 10 : ℝ))).add (hbot.const_mul (2 / 5 : ℝ))
    · have hbot : Tendsto (fun ζ : ℝ ↦ Real.exp (ζ / 2)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num))
      rw [hdM]; simpa using hbot.const_mul (1 / 5 : ℝ)
    · have htop : Tendsto (fun ζ : ℝ ↦ Real.exp (-2 * ζ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
      simpa [vPlus] using (tendsto_const_nhds (x := (3 / 5 : ℝ))).sub (htop.const_mul (1 / 10 : ℝ))
    · have htop : Tendsto (fun ζ : ℝ ↦ Real.exp (-2 * ζ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
      rw [hdP]; simpa using htop.const_mul (1 / 5 : ℝ)
  have hS_pos : 0 < slowWeightedEnergy (3 / 2) vMin vPlus :=
    slowWeightedEnergy_pos_of_isWeakSingularSlowConnection hconn (by norm_num) hintM hintP
  refine ⟨F, G, 0, 1 / 10, 1, 3 / 5, 3 / 2, 1 / 2, 1 / 5, 0, fun _ ↦ 0, fun _ ↦ 1,
    ODE.huxleyWave, vMin, vPlus, Ioo 0 1, Ioo 0 1, hF_cd,
    ((contDiff_fst.div_const 2).add contDiff_const).sub contDiff_snd, by norm_num,
    ⟨⟨⟨by norm_num [F], by norm_num [G]⟩, by rw [hpUF]; norm_num, by rw [hpVG]; norm_num,
        by rw [hpUF, hpVF, hpUG, hpVG]; norm_num⟩,
     ⟨⟨by norm_num [F], by norm_num [G]⟩, by rw [hpUF]; norm_num, by rw [hpVG]; norm_num,
        by rw [hpUF, hpVF, hpUG, hpVG]; norm_num⟩,
     ⟨contDiffOn_const, fun v hv ↦ ⟨by dsimp [F]; ring, by rw [hpUF]; linarith [hv.1]⟩⟩,
     ⟨contDiffOn_const, fun v hv ↦ ⟨by dsimp [F]; ring, by rw [hpUF]; linarith [hv.2]⟩⟩,
     ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, rfl, rfl,
     ⟨1 / 2, by norm_num, by norm_num⟩⟩,
    hhet, hG_nd, hN_pos, hconn, hintM, hintP, hS_pos,
    by rw [sign_weakLeadingCoeff hN_pos hS_pos hG_nd, hFStar, hGStar,
         Real.sign_of_neg (by norm_num), Real.sign_of_pos (by norm_num)]; norm_num⟩
/-! ### 3. Intermediate regime `M`, `-4/3` critical scaling, and sign criterion -/
/-- Exact reduced slow adjoint solution `w(τ) := r * α * exp(τ) * v'(τ)` in `τ = r ξ`. -/
theorem intermediateSlowAdjoint_solves {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {I S : Set ℝ}
    {deltaBar r α : ℝ} {v : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hf : IsNullclineBranch F f I) (hv : ContDiff ℝ 3 v) (hS : UniqueDiffOn ℝ S)
    (hI : ∀ τ ∈ S, I ∈ 𝓝 (v τ))
    (hode : ∀ τ ∈ S, iteratedDeriv 2 v τ + deriv v τ + deltaBar ^ 2 * G (f (v τ), v τ) = 0) :
    ContDiff ℝ 2 (fun τ ↦ r * α * Real.exp τ * deriv v τ) ∧ ∀ τ ∈ S,
      iteratedDeriv 2 (fun s ↦ r * α * Real.exp s * deriv v s) τ -
        deriv (fun s ↦ r * α * Real.exp s * deriv v s) τ +
        deltaBar ^ 2 * reducedSlowSlope F G f (v τ) * (r * α * Real.exp τ * deriv v τ) = 0 := by
  have hsol := weakSlowAdjoint_solves (rBar := 1) (α := r * α) hF (contDiff_const.mul hG) hf hv hS
    hI (fun τ hτ ↦ by simpa using hode τ hτ)
  have hslope : ∀ u, reducedSlowSlope F (fun p ↦ deltaBar ^ 2 * G p) f u =
      deltaBar ^ 2 * reducedSlowSlope F G f u := fun u ↦ by
    simp only [reducedSlowSlope_def, partialU_const_mul, partialV_const_mul]; ring
  exact ⟨by simpa using hsol.1, fun τ hτ ↦ by
    simpa [one_mul, hslope (v τ), mul_assoc] using hsol.2 τ hτ⟩
/-- Jump-matching across `τ = 0` in the intermediate regime (`δ = deltaBar * r`). -/
theorem intermediate_jump_matching_alpha {F G : ℝ × ℝ → ℝ}
    {deltaBar r vStar cStar uMin uPlus αStar α slopeMin slopePlus : ℝ}
    {fMin fPlus uStar vMin vPlus vAFast : ℝ → ℝ} (hd : deltaBar ≠ 0) (hr : r ≠ 0)
    (hvAFast : ContDiff ℝ 2 vAFast) (hodeFast : ∀ ξ, iteratedDeriv 2 vAFast ξ = -deltaBar ^ 2 *
      r ^ 2 * αStar * (partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ))
    (hbot : Tendsto (deriv vAFast) atBot (𝓝 slopeMin))
    (htop : Tendsto (deriv vAFast) atTop (𝓝 slopePlus)) (hint : Integrable
      (fun ξ ↦ partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ))
    (hvMin : ContDiff ℝ 2 vMin) (hvPlus : ContDiff ℝ 2 vPlus) (hv0Min : vMin 0 = vStar)
    (hv0Plus : vPlus 0 = vStar) (hd0 : deriv vMin 0 = deriv vPlus 0) (hfMin : fMin vStar = uMin)
    (hfPlus : fPlus vStar = uPlus)
    (hodeMin : iteratedDeriv 2 vMin 0 + deriv vMin 0 +
      deltaBar ^ 2 * G (fMin (vMin 0), vMin 0) = 0)
    (hodePlus : iteratedDeriv 2 vPlus 0 + deriv vPlus 0 +
      deltaBar ^ 2 * G (fPlus (vPlus 0), vPlus 0) = 0)
    (hmatch : slopePlus - slopeMin =
      r ^ 2 * α * (iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0))
    (hG : IsNondegenerateJump G vStar uMin uPlus) :
    iteratedDeriv 2 vPlus 0 - iteratedDeriv 2 vMin 0 =
        -deltaBar ^ 2 * fastJumpGStar G vStar uMin uPlus ∧
      α = αStar * (fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus) := by
  have hGmul : fastJumpGStar (fun p ↦ deltaBar ^ 2 * G p) vStar uMin uPlus =
      deltaBar ^ 2 * fastJumpGStar G vStar uMin uPlus := by simp only [fastJumpGStar_def]; ring
  have hw := weak_jump_matching_alpha (G := fun p ↦ deltaBar ^ 2 * G p) (δ := r) (rBar := 1)
    (αStar := deltaBar ^ 2 * αStar) hr hvAFast (fun ξ ↦ by rw [hodeFast ξ]; ring) hbot htop hint
    hvMin hvPlus hv0Min hv0Plus hd0 hfMin hfPlus (by simpa using hodeMin)
    (by simpa using hodePlus) hmatch (isNondegenerateJump_iff .. |>.mpr (hGmul ▸
      mul_ne_zero (pow_ne_zero 2 hd) ((isNondegenerateJump_iff ..).mp hG)))
  rw [hv0Min, hfMin] at hodeMin; rw [hv0Plus, hfPlus, ← hd0] at hodePlus
  exact ⟨by rw [fastJumpGStar_def]; linarith, by rw [hw.2, hGmul]; field_simp⟩
/-- Order-one constant `M` governing the intermediate-regime stability criterion. -/
noncomputable def intermediateConstM (F G : ℝ × ℝ → ℝ) (vStar cStar uMin uPlus : ℝ)
    (fMin uStar vMin : ℝ → ℝ) : ℝ :=
  -(fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar uMin uPlus) *
    ((∫ τ in Iic 0, Real.exp τ * (G (fMin (vMin τ), vMin τ)) ^ 2) / fastNormIntegral cStar uStar)
/-- Defining equation for `intermediateConstM`. -/
theorem intermediateConstM_def (F G : ℝ × ℝ → ℝ) (v0 c0 uM uP : ℝ) (fM u0 vM : ℝ → ℝ) :
    intermediateConstM F G v0 c0 uM uP fM u0 vM = -(fastIntegralFStar F v0 c0 u0 /
      fastJumpGStar G v0 uM uP) * ((∫ τ in Iic 0, Real.exp τ * (G (fM (vM τ), vM τ)) ^ 2) /
        fastNormIntegral c0 u0) := rfl
/-- Super-slow manifold reduction of `weakLeadingCoeff` at `rBar = 1` to `deltaBar⁴ * M`. -/
theorem weakLeadingCoeff_eq_deltaBar_four_mul_intermediateConstM
    (F G : ℝ × ℝ → ℝ) (vStar cStar uMin uPlus deltaBar : ℝ) (fMin uStar vMin vPlus : ℝ → ℝ)
    (hMin : ∀ τ ≤ 0, deriv vMin τ = -deltaBar ^ 2 * G (fMin (vMin τ), vMin τ))
    (hPlus : ∀ τ ≥ 0, deriv vPlus τ = 0) :
    weakLeadingCoeff F G vStar cStar uMin uPlus 1 uStar vMin vPlus =
      deltaBar ^ 4 * intermediateConstM F G vStar cStar uMin uPlus fMin uStar vMin := by
  have hP0 : ∫ τ in Ici 0, Real.exp (1 * τ) * (deriv vPlus τ) ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by rw [hPlus τ hτ]; simp
  rw [weakLeadingCoeff_def, slowWeightedEnergy_def, intermediateConstM_def, hP0, add_zero, show
    ∫ τ in Iic 0, Real.exp (1 * τ) * (deriv vMin τ) ^ 2 = deltaBar ^ 4 *
      ∫ τ in Iic 0, Real.exp τ * (G (fMin (vMin τ), vMin τ)) ^ 2 by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Iic fun τ hτ ↦ by
        rw [one_mul, hMin τ hτ]; ring]; ring
/-- Parameter scaling identity `deltaBar ^ 2 / r = 1 / (δ ^ 4 * ν ^ 3)` for `r = δ² ν`. -/
theorem deltaBar_sq_div_r_eq {δ ν r deltaBar : ℝ} (hr : r = δ ^ 2 * ν) (hδ_eq : δ = deltaBar * r)
    (hδ : δ ≠ 0) (hν : ν ≠ 0) : deltaBar ^ 2 / r = 1 / (δ ^ 4 * ν ^ 3) := by
  have hr_ne : r ≠ 0 := hr ▸ mul_ne_zero (pow_ne_zero 2 hδ) hν
  rw [show deltaBar = δ / r by field_simp [hr_ne]; linarith, hr]; field_simp
/-- Sign of the intermediate-regime constant `M` in terms of `F_*` and `G_*`. -/
theorem sign_intermediateConstM {F G : ℝ × ℝ → ℝ} {vStar cStar uMin uPlus : ℝ}
    {fMin uStar vMin : ℝ → ℝ} (hN : 0 < fastNormIntegral cStar uStar)
    (hI : 0 < ∫ τ in Iic 0, Real.exp τ * (G (fMin (vMin τ), vMin τ)) ^ 2)
    (hG : IsNondegenerateJump G vStar uMin uPlus) :
    Real.sign (intermediateConstM F G vStar cStar uMin uPlus fMin uStar vMin) =
      -(Real.sign (fastIntegralFStar F vStar cStar uStar) *
        Real.sign (fastJumpGStar G vStar uMin uPlus)) :=
  intermediateConstM_def .. ▸
    sign_neg_div_mul_pos ((isNondegenerateJump_iff ..).mp hG) (div_pos hI hN)
/-- Smooth bistable reaction-diffusion-advection counterexample separating `M` from its un-squared
integral variant. -/
theorem errata_intermediate_M_unsquared_counterexample :
    ∃ (F G : ℝ × ℝ → ℝ) (UMin VMin UPlus VPlus vStar cStar : ℝ)
      (fMin fPlus uStar vMin : ℝ → ℝ) (IMin IPlus : Set ℝ), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      IsBistableNullclineBranches F G UMin VMin UPlus VPlus fMin fPlus IMin IPlus ∧
      IsFastHeteroclinicOrbit F vStar cStar UMin UPlus uStar ∧
      IsNondegenerateJump G vStar UMin UPlus ∧ 0 < fastNormIntegral cStar uStar ∧
      IsWeakReducedSlowSol (fun p ↦ 2 * G p) fMin 1 (Iic 0) vMin ∧
      Tendsto vMin atBot (𝓝 VMin) ∧ vMin 0 = vStar ∧
      (∀ τ ≤ 0, vMin τ ∈ IMin ∧ G (fMin (vMin τ), vMin τ) < 0) ∧
      Real.sign (intermediateConstM F G vStar cStar UMin UPlus fMin uStar vMin) = 1 ∧
      Real.sign (-(fastIntegralFStar F vStar cStar uStar / fastJumpGStar G vStar UMin UPlus) *
        ((∫ τ in Iic 0, Real.exp τ * G (fMin (vMin τ), vMin τ)) /
          fastNormIntegral cStar uStar)) = -1 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * (p.1 - p.2) * (1 - p.1)
  let G : ℝ × ℝ → ℝ := fun p ↦ p.1 / 2 + 1 / 4 - p.2
  let vMin : ℝ → ℝ := fun τ ↦ 1 / 4 + (1 / 4) * Real.exp τ
  obtain ⟨hF_cd, hpUF, hpVF, hhet, hN_pos, hFStar⟩ := allee_huxley_fast_data
  have hpUG : ∀ u v, partialU G u v = 1 / 2 := fun u v ↦
    ((((hasDerivAt_id' u).div_const 2).add_const (1 / 4 : ℝ)).sub_const v).deriv
  have hpVG : ∀ u v, partialV G u v = -1 := fun u v ↦ by
    rw [partialV_def]; exact ((hasDerivAt_id' v).const_sub (u / 2 + 1 / 4)).deriv
  have hGStar : fastJumpGStar G (1 / 2) 0 1 = 1 / 2 := by rw [fastJumpGStar_def]; norm_num [G]
  have hG_nd : IsNondegenerateJump G (1 / 2) 0 1 :=
    isNondegenerateJump_iff .. |>.mpr (by rw [hGStar]; norm_num)
  have hexpIic : ∀ c : ℝ, 0 < c → ∫ τ in Iic 0, Real.exp (c * τ) = c⁻¹ := fun c hc ↦ by
    rw [integral_exp_mul_Iic hc 0]; simp
  have hsq : ∫ τ in Iic 0, Real.exp τ * (G (0, vMin τ)) ^ 2 = 1 / 48 := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun τ _ ↦ show Real.exp τ * (G (0, vMin τ)) ^ 2 =
        (1 / 16 : ℝ) * Real.exp (3 * τ) by
        rw [show (3 : ℝ) * τ = τ + τ + τ by ring, Real.exp_add, Real.exp_add]
        dsimp [G, vMin]; ring), integral_const_mul, hexpIic 3 (by norm_num)]; norm_num
  have hunsq : ∫ τ in Iic 0, Real.exp τ * G (0, vMin τ) = -1 / 8 := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun τ _ ↦ show Real.exp τ * G (0, vMin τ) =
        (-1 / 4 : ℝ) * Real.exp (2 * τ) by
        rw [show (2 : ℝ) * τ = τ + τ by ring, Real.exp_add]; dsimp [G, vMin]; ring),
      integral_const_mul, hexpIic 2 (by norm_num)]; norm_num
  refine ⟨F, G, 0, 1 / 4, 1, 3 / 4, 1 / 2, 0, fun _ ↦ 0, fun _ ↦ 1, ODE.huxleyWave, vMin, Ioo 0 1,
    Ioo 0 1, hF_cd, ((contDiff_fst.div_const 2).add contDiff_const).sub contDiff_snd,
    ⟨⟨⟨by norm_num [F], by norm_num [G]⟩, by rw [hpUF]; norm_num, by rw [hpVG]; norm_num,
        by rw [hpUF, hpVF, hpUG, hpVG]; norm_num⟩,
     ⟨⟨by norm_num [F], by norm_num [G]⟩, by rw [hpUF]; norm_num, by rw [hpVG]; norm_num,
        by rw [hpUF, hpVF, hpUG, hpVG]; norm_num⟩,
     ⟨contDiffOn_const, fun v hv ↦ ⟨by dsimp [F]; ring, by rw [hpUF]; linarith [hv.1]⟩⟩,
     ⟨contDiffOn_const, fun v hv ↦ ⟨by dsimp [F]; ring, by rw [hpUF]; linarith [hv.2]⟩⟩,
     by norm_num, by norm_num, rfl, rfl, ⟨1 / 2, by norm_num, by norm_num⟩⟩,
    hhet, hG_nd, hN_pos, ⟨contDiff_const.add (contDiff_const.mul Real.contDiff_exp), fun τ _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv vMin = fun s ↦ (1 / 4) * Real.exp s
        from funext fun s ↦ (((Real.hasDerivAt_exp s).const_mul (1 / 4 : ℝ)).const_add _).deriv,
        deriv_const_mul_field, Real.deriv_exp]; dsimp [G, vMin]; ring⟩,
    by simpa [vMin] using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add
         (Real.tendsto_exp_atBot.const_mul (1 / 4 : ℝ)), by norm_num [vMin], fun τ hτ ↦ by
      have hp := Real.exp_pos τ; have hl := Real.exp_le_one_iff.mpr hτ; dsimp [vMin, G]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    by rw [sign_intermediateConstM hN_pos (by rw [hsq]; norm_num) hG_nd, hFStar, hGStar,
         Real.sign_of_neg (by norm_num), Real.sign_of_pos (by norm_num)]; norm_num,
    by rw [hFStar, hGStar, hunsq]; exact Real.sign_of_neg
         (by nlinarith [div_neg_of_neg_of_pos (by norm_num : (-1 / 8 : ℝ) < 0) hN_pos])⟩
section IntermediateScaling
variable (M δ ν : ℝ)
/-- Leading-order formula `-1 + M / (δ ^ 4 * ν ^ 3)` for `λ_{c,2}` in the intermediate regime. -/
noncomputable def intermediateLeadingLambdaC2 : ℝ := -1 + M / (δ ^ 4 * ν ^ 3)
/-- Defining equation for `intermediateLeadingLambdaC2`. -/
theorem intermediateLeadingLambdaC2_def : intermediateLeadingLambdaC2 M δ ν =
    -1 + M / (δ ^ 4 * ν ^ 3) := rfl
/-- Critical advection-scaling curve `ν_crit(δ) := M ^ (1 / 3) * δ ^ (-4 / 3)`. -/
noncomputable def criticalAdvectionScaling : ℝ := M ^ ((1 : ℝ) / 3) * δ ^ (-(4 : ℝ) / 3)
/-- Defining equation for `criticalAdvectionScaling`. -/
theorem criticalAdvectionScaling_def : criticalAdvectionScaling M δ =
    M ^ ((1 : ℝ) / 3) * δ ^ (-(4 : ℝ) / 3) := rfl
end IntermediateScaling
/-- Sign criterion and `(deltaBar, r)`-form equivalence for `intermediateLeadingLambdaC2`. -/
theorem sign_intermediateLeadingLambdaC2 (M : ℝ) {δ ν r deltaBar : ℝ} (hr : r = δ ^ 2 * ν)
    (hδ_eq : δ = deltaBar * r) (hδ : δ ≠ 0) (hν : ν ≠ 0) :
    -1 + (deltaBar ^ 2 / r) * M = intermediateLeadingLambdaC2 M δ ν ∧
      Real.sign (intermediateLeadingLambdaC2 M δ ν) = Real.sign (-1 + M / (δ ^ 4 * ν ^ 3)) := by
  rw [deltaBar_sq_div_r_eq hr hδ_eq hδ hν, intermediateLeadingLambdaC2_def]; exact ⟨by ring, rfl⟩
/-- Leading-order transverse stability throughout the intermediate regime when `M ≤ 0`. -/
theorem intermediateLeadingLambdaC2_neg_of_nonpos {M δ ν : ℝ} (hM : M ≤ 0) (hδ : 0 < δ)
    (hν : 0 < ν) : intermediateLeadingLambdaC2 M δ ν < 0 ∧
      Real.sign (intermediateLeadingLambdaC2 M δ ν) = -1 := by
  have hneg : intermediateLeadingLambdaC2 M δ ν < 0 := by
    rw [intermediateLeadingLambdaC2_def]
    linarith [div_nonpos_of_nonpos_of_nonneg hM (by positivity : 0 ≤ δ ^ 4 * ν ^ 3)]
  exact ⟨hneg, Real.sign_of_neg hneg⟩
/-- Critical `-4/3` sign-change theorem across `criticalAdvectionScaling M δ` when `0 < M`. -/
theorem intermediateLeadingLambdaC2_sign_change {M δ ν : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hν : 0 < ν) : 0 < criticalAdvectionScaling M δ ∧
      (0 < intermediateLeadingLambdaC2 M δ ν ↔ ν < criticalAdvectionScaling M δ) ∧
      (intermediateLeadingLambdaC2 M δ ν = 0 ↔ ν = criticalAdvectionScaling M δ) ∧
      (intermediateLeadingLambdaC2 M δ ν < 0 ↔ criticalAdvectionScaling M δ < ν) ∧
      (∀ s : ℝ, deriv (fun t ↦ Real.log (criticalAdvectionScaling M (Real.exp t))) s =
        -(4 : ℝ) / 3) := by
  set νc := criticalAdvectionScaling M δ; have hν3 : 0 < ν ^ 3 := by positivity
  have hνc_cube : νc ^ 3 = M / δ ^ 4 := by
    dsimp [νc]; rw [criticalAdvectionScaling_def, mul_pow, show (M ^ ((1 : ℝ) / 3)) ^ 3 = M by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num, show (δ ^ (-(4 : ℝ) / 3)) ^ 3 =
      (δ ^ 4)⁻¹ by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, show -(4 : ℝ) / 3 * (3 : ℕ) =
        -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ.le, Real.rpow_natCast], div_eq_mul_inv]
  have hrw : intermediateLeadingLambdaC2 M δ ν = (νc ^ 3 - ν ^ 3) / ν ^ 3 := by
    rw [intermediateLeadingLambdaC2_def, hνc_cube]; field_simp; ring
  have hm := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  refine ⟨mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hδ _),
    by rw [hrw, div_pos_iff_of_pos_right hν3, sub_pos, hm.lt_iff_lt],
    by rw [hrw, div_eq_zero_iff, or_iff_left hν3.ne', sub_eq_zero, eq_comm, hm.injective.eq_iff],
    by rw [hrw, div_neg_iff]; exact ⟨fun h ↦ h.elim (fun ⟨_, hb⟩ ↦ by linarith) fun ⟨hl, _⟩ ↦
      hm.lt_iff_lt.mp (sub_neg.mp hl), fun hlt ↦ Or.inr ⟨sub_neg.mpr (hm.lt_iff_lt.mpr hlt),
      hν3⟩⟩, fun s ↦ by
      rw [show (fun t : ℝ ↦ Real.log (criticalAdvectionScaling M (Real.exp t))) = fun t ↦
          Real.log (M ^ ((1 : ℝ) / 3)) + (-(4 : ℝ) / 3) * t from funext fun t ↦ by
        rw [criticalAdvectionScaling_def, Real.log_mul (Real.rpow_pos_of_pos hM _).ne'
          (Real.rpow_pos_of_pos (Real.exp_pos t) _).ne', Real.log_rpow (Real.exp_pos t),
          Real.log_exp]]
      exact ((hasDerivAt_const_mul (-(4 : ℝ) / 3) (x := s)).const_add _).deriv⟩
/-- Intermediate-regime asymptotic formula for `λ_{c,2}` from matched fast and slow adjoint
inner-product expansions (`main.tex:540–555`). -/
theorem isBigO_lambdaC2_intermediate_of_matched {ι : Type*} {l : Filter ι}
    {F G : ℝ × ℝ → ℝ} {vStar cStar uMin uPlus αStar : ℝ} {fMin uStar vMin : ℝ → ℝ}
    {δ ν r deltaBar : ι → ℝ} {u_h v_h uA vA : ι → ℝ → ℝ}
    (hαStar : αStar ≠ 0) (hN : 0 < fastNormIntegral cStar uStar)
    (hδ_pos : ∀ᶠ i in l, 0 < δ i) (hr_pos : ∀ᶠ i in l, 0 < r i)
    (hd_pos : ∀ᶠ i in l, 0 < deltaBar i)
    (hr_eq : ∀ᶠ i in l, r i = (δ i) ^ 2 * ν i)
    (hδ_eq : ∀ᶠ i in l, δ i = deltaBar i * r i)
    (hr_lim : Tendsto r l (𝓝 0)) (hd_lim : Tendsto deltaBar l (𝓝 0))
    (herr1 : Tendsto (fun i ↦ (deltaBar i) ^ 2 / Real.sqrt (r i)) l (𝓝 0))
    (herr2 : Tendsto (fun i ↦ (deltaBar i) ^ 4 / r i) l (𝓝 0))
    (hintU : ∀ᶠ i in l, Integrable (fun ξ ↦ deriv (u_h i) ξ * uA i ξ))
    (hintV : ∀ᶠ i in l, Integrable (fun ξ ↦ deriv (v_h i) ξ * vA i ξ))
    (hIu : (fun i ↦ (∫ ξ, deriv (u_h i) ξ * uA i ξ) - αStar * fastNormIntegral cStar uStar)
      =O[l] r)
    (hIv : (fun i ↦ (1 / (δ i) ^ 2) * (∫ ξ, deriv (v_h i) ξ * vA i ξ) +
        ((deltaBar i) ^ 2 / r i) * αStar *
          intermediateConstM F G vStar cStar uMin uPlus fMin uStar vMin *
          fastNormIntegral cStar uStar)
      =O[l] (fun i ↦ (deltaBar i) ^ 2 / Real.sqrt (r i) + (deltaBar i) ^ 4 / r i)) :
    (fun i ↦ lambdaC2 (δ i) (u_h i) (v_h i) (uA i) (vA i) -
        intermediateLeadingLambdaC2
          (intermediateConstM F G vStar cStar uMin uPlus fMin uStar vMin) (δ i) (ν i))
      =O[l] (fun i ↦ (deltaBar i) ^ 2 / Real.sqrt (r i) + (deltaBar i) ^ 4 / r i) := by
  set M := intermediateConstM F G vStar cStar uMin uPlus fMin uStar vMin
  set N := fastNormIntegral cStar uStar
  set Iu : ι → ℝ := fun i ↦ ∫ ξ, deriv (u_h i) ξ * uA i ξ
  set Iv : ι → ℝ := fun i ↦ ∫ ξ, deriv (v_h i) ξ * vA i ξ
  set J : ι → ℝ := fun i ↦ (1 / (δ i) ^ 2) * Iv i
  set Δu : ι → ℝ := fun i ↦ Iu i - αStar * N
  set Δv : ι → ℝ := fun i ↦ J i + ((deltaBar i) ^ 2 / r i) * αStar * M * N
  set err : ι → ℝ := fun i ↦ (deltaBar i) ^ 2 / Real.sqrt (r i) + (deltaBar i) ^ 4 / r i
  have hαN : αStar * N ≠ 0 := mul_ne_zero hαStar hN.ne'
  have hr_le1 : ∀ᶠ i in l, r i ≤ 1 := hr_lim.eventually (Iic_mem_nhds zero_lt_one)
  have hd_le1 : ∀ᶠ i in l, deltaBar i ≤ 1 := hd_lim.eventually (Iic_mem_nhds zero_lt_one)
  have herr_nn : ∀ᶠ i in l, 0 ≤ err i := by
    filter_upwards [hr_pos, hd_pos] with i hrp hdp; dsimp [err]; positivity
  have hIv_lim : Tendsto Iv l (𝓝 0) := by
    have hΔv0 : Tendsto Δv l (𝓝 0) := hIv.trans_tendsto (by simpa using herr1.add herr2)
    have hlim : Tendsto (fun i ↦ -αStar * M * N * (deltaBar i) ^ 4 * r i +
        ((deltaBar i) ^ 2 * (r i) ^ 2) * Δv i) l (𝓝 0) := by
      simpa using (((((hd_lim.pow 4).const_mul (-αStar * M * N)).mul hr_lim)).add
        (((hd_lim.pow 2).mul (hr_lim.pow 2)).mul hΔv0))
    refine hlim.congr' ?_
    filter_upwards [hδ_pos, hr_pos, hd_pos, hδ_eq] with i hδp hrp hdp hδe
    dsimp [Iv, J, Δv]; rw [hδe]; field_simp [hδp.ne', hrp.ne', hdp.ne']; ring
  have hDen_lim : Tendsto (fun i ↦ Iu i + Iv i) l (𝓝 (αStar * N)) := by
    have hIu_lim0 : Tendsto (fun i ↦ Δu i + αStar * N) l (𝓝 (αStar * N)) := by
      simpa using (hIu.trans_tendsto hr_lim).add_const (αStar * N)
    have hIu_lim : Tendsto Iu l (𝓝 (αStar * N)) :=
      hIu_lim0.congr (fun i ↦ by dsimp [Δu]; ring)
    simpa using hIu_lim.add hIv_lim
  have hTerm2 : (fun i ↦ (deltaBar i) ^ 4 * r i) =O[l] err :=
    (IsBigOWith.of_bound (c := 1) (by
      filter_upwards [hr_pos, hd_pos, hr_le1, herr_nn] with i hrp hdp hr1 henn
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg henn]
      have hrl : (deltaBar i) ^ 4 * r i ≤ (deltaBar i) ^ 4 / r i := (le_div_iff₀ hrp).mpr (by
        calc (deltaBar i) ^ 4 * r i * r i = (deltaBar i) ^ 4 * (r i) ^ 2 := by ring
          _ ≤ (deltaBar i) ^ 4 * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hrp.le hr1) (by positivity)
          _ = (deltaBar i) ^ 4 := mul_one _)
      exact hrl.trans (le_add_of_nonneg_left (by positivity)))).isBigO
  have hTerm3 : (fun i ↦ (deltaBar i) ^ 2 * (r i) ^ 2 * Δv i) =O[l] err := by
    have h0 := ((hd_lim.pow 2).mul (hr_lim.pow 2)).isBigO_one ℝ
    simpa [mul_one] using h0.mul hIv
  have hTerm4 : (fun i ↦ ((deltaBar i) ^ 2 / r i) * Δu i) =O[l] err := by
    obtain ⟨C, hC_pos, hC⟩ := hIu.exists_pos; rw [isBigOWith_iff] at hC
    refine (IsBigOWith.of_bound (c := C) ?_).isBigO
    filter_upwards [hr_pos, hd_pos, hr_le1, herr_nn, hC] with i hrp hdp hr1 henn hbi
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (pow_pos hdp 2) hrp),
      abs_of_nonneg henn]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrp] at hbi
    have hs1 : Real.sqrt (r i) ≤ 1 := Real.sqrt_le_one.mpr hr1
    have hsqp : 0 < Real.sqrt (r i) := Real.sqrt_pos.mpr hrp
    have hle_err : (deltaBar i) ^ 2 ≤ err i :=
      calc (deltaBar i) ^ 2 ≤ (deltaBar i) ^ 2 / Real.sqrt (r i) :=
            (le_div_iff₀ hsqp).mpr (mul_le_of_le_one_right (by positivity) hs1)
        _ ≤ err i := le_add_of_nonneg_right (by positivity)
    calc ((deltaBar i) ^ 2 / r i) * |Δu i|
          ≤ ((deltaBar i) ^ 2 / r i) * (C * r i) :=
            mul_le_mul_of_nonneg_left hbi (div_nonneg (sq_nonneg _) hrp.le)
      _ = C * (deltaBar i) ^ 2 := by field_simp [hrp.ne']
      _ ≤ C * err i := mul_le_mul_of_nonneg_left hle_err hC_pos.le
  have hTerm5 : (fun i ↦ (deltaBar i) ^ 6) =O[l] err :=
    (IsBigOWith.of_bound (c := 1) (by
      filter_upwards [hr_pos, hd_pos, hr_le1, hd_le1, herr_nn] with i hrp hdp hr1 hd1 henn
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg henn]
      have hs1 : Real.sqrt (r i) ≤ 1 := Real.sqrt_le_one.mpr hr1
      have hsqp : 0 < Real.sqrt (r i) := Real.sqrt_pos.mpr hrp
      have hd4 : (deltaBar i) ^ 4 ≤ 1 := pow_le_one₀ hdp.le hd1
      calc (deltaBar i) ^ 6 = (deltaBar i) ^ 4 * (deltaBar i) ^ 2 := by ring
        _ ≤ 1 * (deltaBar i) ^ 2 := mul_le_mul_of_nonneg_right hd4 (sq_nonneg _)
        _ = (deltaBar i) ^ 2 := one_mul _
        _ ≤ (deltaBar i) ^ 2 / Real.sqrt (r i) :=
            (le_div_iff₀ hsqp).mpr (mul_le_of_le_one_right (by positivity) hs1)
        _ ≤ err i := le_add_of_nonneg_right (by positivity))).isBigO
  have hTerm6 : (fun i ↦ (deltaBar i) ^ 4 * r i * Δv i) =O[l] err := by
    have h0 := ((hd_lim.pow 4).mul hr_lim).isBigO_one ℝ
    simpa [mul_one] using h0.mul hIv
  have hNum : (fun i ↦ -(1 - (δ i) ^ 2) * J i -
      ((deltaBar i) ^ 2 / r i) * M * (Iu i + Iv i)) =O[l] err := by
    have hbig : (fun i ↦ -Δv i - αStar * M * N * ((deltaBar i) ^ 4 * r i) +
        ((deltaBar i) ^ 2 * (r i) ^ 2 * Δv i) - M * (((deltaBar i) ^ 2 / r i) * Δu i) +
        αStar * M ^ 2 * N * (deltaBar i) ^ 6 - M * ((deltaBar i) ^ 4 * r i * Δv i)) =O[l] err :=
      ((((hIv.neg_left.sub (hTerm2.const_mul_left _)).add hTerm3).sub
        (hTerm4.const_mul_left _)).add (hTerm5.const_mul_left _)).sub (hTerm6.const_mul_left _)
    refine hbig.congr' ?_ EventuallyEq.rfl
    filter_upwards [hr_pos, hδ_eq] with i hrp hδe
    dsimp [Δu, Δv, J]; rw [hδe]; field_simp [hrp.ne']; ring
  refine (hNum.mul ((hDen_lim.inv₀ hαN).isBigO_one ℝ)).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [hδ_pos, hr_pos, hd_pos, hr_eq, hδ_eq, hintU, hintV,
    hDen_lim.eventually_ne hαN] with i hδp hrp hdp hre hδe hiU hiV hden_ne
  have hν_ne : ν i ≠ 0 := by
    intro hν0; rw [hν0, mul_zero] at hre; exact hrp.ne' hre
  have hden_int : ∫ ξ, (deriv (u_h i) ξ * uA i ξ + deriv (v_h i) ξ * vA i ξ) = Iu i + Iv i :=
    integral_add hiU hiV
  rw [lambdaC2_eq_neg_one_sub hδp.ne' hiU hiV (hden_int ▸ hden_ne), hden_int,
    ← (sign_intermediateLeadingLambdaC2 M hre hδe hδp.ne' hν_ne).1]
  dsimp [J]; field_simp [hδp.ne', hden_ne]; ring
/-- Critical `-4/3` advection scaling asymptotic `ν / (M^{1/3} δ^{-4/3}) = 1 + O(δ^{2/3})`
along the sign-change curve `r = M deltaBar² + O(deltaBar⁴)` as `deltaBar → 0` (`main.tex:569–575`).
Note: `Tendsto deltaBar l (𝓝 0)` is included explicitly because `r - M * deltaBar² = O(deltaBar⁴)`
with `δ → 0` alone permits `deltaBar` bounded away from `0` (e.g. `deltaBar ≡ 1`, `r = δ → 0`). -/
theorem isBigO_criticalAdvectionScaling_of_r_asymptotic {ι : Type*} {l : Filter ι}
    {M : ℝ} (hM : 0 < M) {δ ν r deltaBar : ι → ℝ}
    (hδ_pos : ∀ᶠ i in l, 0 < δ i) (hd_pos : ∀ᶠ i in l, 0 < deltaBar i)
    (hr_eq : ∀ᶠ i in l, r i = (δ i) ^ 2 * ν i)
    (hδ_eq : ∀ᶠ i in l, δ i = deltaBar i * r i)
    (hd_lim : Tendsto deltaBar l (𝓝 0))
    (hr_asymp : (fun i ↦ r i - M * (deltaBar i) ^ 2) =O[l] (fun i ↦ (deltaBar i) ^ 4)) :
    (fun i ↦ ν i / criticalAdvectionScaling M (δ i) - 1) =O[l]
      (fun i ↦ (δ i) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C, hC_pos, hC⟩ := hr_asymp.exists_pos; rw [isBigOWith_iff] at hC
  have hC0 : Tendsto (fun i ↦ C * (deltaBar i) ^ 2) l (𝓝 0) := by
    simpa using (hd_lim.pow 2).const_mul C
  have hsmall : ∀ᶠ i in l, C * (deltaBar i) ^ 2 ≤ M / 2 :=
    hC0.eventually (Iic_mem_nhds (by positivity : 0 < M / 2))
  refine (IsBigOWith.of_bound (c := (C / M) * (2 / M) ^ ((2 : ℝ) / 3)) ?_).isBigO
  filter_upwards [hδ_pos, hd_pos, hr_eq, hδ_eq, hC, hsmall] with i hδp hdp hre hδe hbi hsm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hδp _)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdp 4)] at hbi
  have hr_low : (M / 2) * (deltaBar i) ^ 2 ≤ r i := by
    have hle : C * (deltaBar i) ^ 4 ≤ (M / 2) * (deltaBar i) ^ 2 := by
      calc C * (deltaBar i) ^ 4 = (C * (deltaBar i) ^ 2) * (deltaBar i) ^ 2 := by ring
        _ ≤ (M / 2) * (deltaBar i) ^ 2 := mul_le_mul_of_nonneg_right hsm (sq_nonneg _)
    linarith [(abs_sub_le_iff.mp hbi).2]
  have hd3_le : (deltaBar i) ^ 3 ≤ (2 / M) * δ i := by
    have hmul : (M / 2) * (deltaBar i) ^ 3 ≤ δ i := by
      calc (M / 2) * (deltaBar i) ^ 3 = deltaBar i * ((M / 2) * (deltaBar i) ^ 2) := by ring
        _ ≤ deltaBar i * r i := mul_le_mul_of_nonneg_left hr_low hdp.le
        _ = δ i := hδe.symm
    calc (deltaBar i) ^ 3 = (2 / M) * ((M / 2) * (deltaBar i) ^ 3) := by field_simp [hM.ne']
      _ ≤ (2 / M) * δ i := mul_le_mul_of_nonneg_left hmul (by positivity)
  set a : ℝ := deltaBar i
  set b : ℝ := (δ i / M) ^ ((1 : ℝ) / 3)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (div_pos hδp hM) _
  have hb3 : b ^ 3 = δ i / M := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hδp hM).le]; norm_num
  have hcrit : criticalAdvectionScaling M (δ i) = (b * δ i)⁻¹ := by
    rw [criticalAdvectionScaling_def, show b = (δ i) ^ ((1 : ℝ) / 3) / M ^ ((1 : ℝ) / 3) from
      Real.div_rpow hδp.le hM.le ((1 : ℝ) / 3), div_mul_eq_mul_div, inv_div]
    have hpow : (δ i) ^ ((1 : ℝ) / 3) * δ i * (δ i) ^ (-(4 : ℝ) / 3) = 1 := by
      calc (δ i) ^ ((1 : ℝ) / 3) * δ i * (δ i) ^ (-(4 : ℝ) / 3)
            = (δ i) ^ ((1 : ℝ) / 3) * (δ i) ^ (1 : ℝ) * (δ i) ^ (-(4 : ℝ) / 3) := by
              rw [Real.rpow_one]
        _ = (δ i) ^ (((1 : ℝ) / 3 + 1) + (-(4 : ℝ) / 3)) := by
              rw [← Real.rpow_add hδp, ← Real.rpow_add hδp]
        _ = 1 := by norm_num
    rw [eq_div_iff (by positivity : (δ i) ^ ((1 : ℝ) / 3) * δ i ≠ 0)]
    calc M ^ ((1 : ℝ) / 3) * (δ i) ^ (-(4 : ℝ) / 3) * ((δ i) ^ ((1 : ℝ) / 3) * δ i)
          = M ^ ((1 : ℝ) / 3) * ((δ i) ^ ((1 : ℝ) / 3) * δ i * (δ i) ^ (-(4 : ℝ) / 3)) := by
            ring
      _ = M ^ ((1 : ℝ) / 3) := by rw [hpow, mul_one]
  have hν_eq : ν i = (a * δ i)⁻¹ := by
    have hmul : ν i * (a * δ i) = 1 := mul_left_cancel₀ hδp.ne' (by
      calc δ i * (ν i * (a * δ i)) = a * ((δ i) ^ 2 * ν i) := by ring
        _ = a * r i := by rw [← hre]
        _ = δ i * 1 := by rw [← hδe, mul_one])
    exact eq_inv_of_mul_eq_one_left hmul
  have hratio : ν i / criticalAdvectionScaling M (δ i) - 1 = (b - a) / a := by
    rw [hν_eq, hcrit]; field_simp [hdp.ne', hδp.ne']
  have ha3_sub : a ^ 3 - b ^ 3 = -a * (r i - M * a ^ 2) / M := by
    rw [hb3, hδe]; field_simp [hM.ne']; ring
  have hfactor : |b - a| * a ^ 2 ≤ |a ^ 3 - b ^ 3| := by
    rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul, abs_sub_comm b a]
    exact mul_le_mul_of_nonneg_left
      ((by nlinarith [mul_pos hdp hb_pos, sq_nonneg b] : a ^ 2 ≤ a ^ 2 + a * b + b ^ 2).trans
        (le_abs_self _)) (abs_nonneg _)
  have hba : |(b - a) / a| ≤ (C / M) * a ^ 2 := by
    rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have hdiv : |b - a| * a ^ 2 ≤ (C / M) * a ^ 2 * a ^ 3 := by
      calc |b - a| * a ^ 2 ≤ |a ^ 3 - b ^ 3| := hfactor
        _ = a * |r i - M * a ^ 2| / M := by
              rw [ha3_sub, abs_div, abs_mul, abs_neg, abs_of_pos hdp, abs_of_pos hM]
        _ ≤ a * (C * a ^ 4) / M :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbi hdp.le) hM.le
        _ = (C / M) * a ^ 2 * a ^ 3 := by ring
    exact le_of_mul_le_mul_right (by nlinarith : |b - a| * a ^ 2 ≤ (C / M * a ^ 2 * a) * a ^ 2)
      (pow_pos hdp 2)
  have hm := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have ha2_le : a ^ 2 ≤ (2 / M) ^ ((2 : ℝ) / 3) * (δ i) ^ ((2 : ℝ) / 3) := hm.le_iff_le.mp (by
    have hcube : ((2 / M) ^ ((2 : ℝ) / 3) * (δ i) ^ ((2 : ℝ) / 3)) ^ 3 =
        ((2 / M) * δ i) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hδp.le, show ((2 : ℝ) / 3 * (3 : ℕ)) = 2 by norm_num, Real.rpow_two,
        Real.rpow_two, ← mul_pow]
    rw [hcube, show (a ^ 2) ^ 3 = (a ^ 3) ^ 2 by ring]
    exact pow_le_pow_left₀ (pow_nonneg hdp.le 3) hd3_le 2)
  rw [hratio]
  exact hba.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha2_le (div_nonneg hC_pos.le hM.le))
end Papers.arxiv_2310_13846
