module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iasson Karafyllis, Filippos Vokos, and Miroslav Krstic, "Feedback Stabilization of Tank-Liquid
System with Robustness to Surface Tension", arXiv:2301.01688 (2023-01-04),
https://arxiv.org/abs/2301.01688v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_01688.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Tank-Liquid System: State Bounds, Region of Attraction, and Neighbourhood Inclusion

Pointwise state bounds and Lyapunov sublevel estimates for Karafyllis, Vokos, and Krstic (2023),
*Feedback Stabilization of Tank-Liquid System with Robustness to Surface Tension*
(`arXiv:2301.01688`), Sections 3.1–3.2 and Section 4:

1. **Energy and CLF coercivity**: `lyapV_split_eq`, `lyapV_ge_gravity_add_viscous`,
   and surface-tension potential bounds.
2. **Lemma 1 (`lemma1_bounds`)**: pointwise upper and lower liquid-level bounds
   `Q₁(V(ξ, w, h, v)) ≤ h(x) ≤ Q₂(V(ξ, w, h, v))` for all `(ξ, w, h, v) ∈ S` and `x ∈ [0, L]`.
3. **Remark 1 (`remark1_boundQ1_pos`)**: strict positivity `0 < Q₁(s)` for
   `0 ≤ s < max (θ₁, θ₂, θ₃)`.
4. **Spill-free invariance `(27)` and `(30)`**: `state_bounds_of_lt_radius`,
   `memX_of_lt_radius`, and `memX_of_memXV`.
5. **Proposition 1 (`proposition1_lyapV_le`)**: quadratic-plus-linear upper bound
   `V(ξ, w, h, v) ≤ C₁ ‖(ξ, w, h - h* χ_{[0, L]}, v)‖_X² + C₂ ‖(ξ, w, h - h* χ_{[0, L]}, v)‖_X`
   showing that `X_V(r)` (`r > 0`) contains an `X`-neighbourhood of equilibrium.

## Main declarations

* `Papers.arxiv_2301_01688.TankParameters.lyapV_split_eq`
* `Papers.arxiv_2301_01688.TankParameters.hasDerivAt_funcG_neg`,
  `Papers.arxiv_2301_01688.TankParameters.contDiffOn_funcG`
* `Papers.arxiv_2301_01688.TankParameters.lemma1_bounds`
* `Papers.arxiv_2301_01688.TankParameters.remark1_boundQ1_pos`,
  `Papers.arxiv_2301_01688.TankParameters.remark1_boundQ1_lyapV_pos`
* `Papers.arxiv_2301_01688.TankParameters.state_bounds_of_lt_radius`
* `Papers.arxiv_2301_01688.TankParameters.memX_of_memXV`
* `Papers.arxiv_2301_01688.TankParameters.prop1C1`,
  `Papers.arxiv_2301_01688.TankParameters.prop1C2`
* `Papers.arxiv_2301_01688.TankParameters.proposition1_lyapV_le`
* `Papers.arxiv_2301_01688.TankParameters.exists_ball_subset_memXV`,
  `Papers.arxiv_2301_01688.TankParameters.dist_toTankAmbient_eq_tankNormX`,
  `Papers.arxiv_2301_01688.TankParameters.exists_ambient_ball_subset_memXV`

## Source correspondence

* `main.tex`: Section 3.1 Lemma 1 (,
  `(23)`), Remark 1, Section 3.2 `(27)` and `(30)`,
  Proposition 1 (, `(31)`), and Section 4 proofs.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_01688

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval NNReal Real Topology

namespace TankParameters

local instance instIsFiniteMeasureIoo {L : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 1. Coercivity Lower Bounds and Sobolev Helpers for `MemS` -/

section Helpers

variable {P : TankParameters}

private lemma memS_min_h_pos {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    ∃ m₀ > 0, ∀ x ∈ Icc 0 P.L, m₀ ≤ h x := by
  have hne : (Icc 0 P.L).Nonempty := ⟨0, left_mem_Icc.2 P.L_pos.le⟩
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hs.h_cont
  exact ⟨h x₀, hs.h_pos x₀ hx₀, fun x hx ↦ hx₀_min hx⟩

private lemma memS_max_h_pos {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    ∃ M₀ > 0, ∀ x ∈ Icc 0 P.L, h x ≤ M₀ := by
  have hne : (Icc 0 P.L).Nonempty := ⟨0, left_mem_Icc.2 P.L_pos.le⟩
  obtain ⟨x₁, hx₁, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hs.h_cont
  exact ⟨h x₁, hs.h_pos x₁ hx₁, fun x hx ↦ hx₁_max hx⟩

/-- Interval integrability of `h⁻¹ * (deriv h)^2` on `[0, L]` for any state in `S`. -/
theorem MemS.intervalIntegrable_inv_h_mul_deriv_h_sq {ξ w : ℝ} {h v : ℝ → ℝ}
    (hs : P.MemS ξ w h v) :
    IntervalIntegrable (fun x ↦ (h x)⁻¹ * deriv h x ^ 2) volume 0 P.L := by
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := memS_min_h_pos hs
  have hm : AEStronglyMeasurable (fun x ↦ (h x)⁻¹ * deriv h x ^ 2)
      (volume.restrict (Ι 0 P.L)) := by
    have hm_inv : AEStronglyMeasurable (fun x ↦ (h x)⁻¹) (volume.restrict (Ι 0 P.L)) := by
      rw [uIoc_of_le P.L_pos.le]
      exact ((hs.h_cont.inv₀ fun x hx ↦ (hs.h_pos x hx).ne').mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos hs.h_w1p.choose
      hs.h_cont hs.h_w1p.choose_spec
    have hm_dh : AEStronglyMeasurable (deriv h) (volume.restrict (Ι 0 P.L)) := by
      rw [uIoc_of_le P.L_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (Lp.memLp (TauCeti.W1p.gradient hs.h_w1p.choose)).aestronglyMeasurable.congr h_ae.symm
    exact hm_inv.mul (hm_dh.pow 2)
  refine (hs.intervalIntegrable_deriv_h_sq.const_mul m₀⁻¹).mono_fun hm ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with x hx
  have hxI : x ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hx
  have hpos := hs.h_pos x hxI
  have hinv : (h x)⁻¹ ≤ m₀⁻¹ := (inv_le_inv₀ hpos hm₀_pos).2 (hm₀ x hxI)
  have hnn1 : 0 ≤ (h x)⁻¹ * deriv h x ^ 2 := mul_nonneg (inv_nonneg.2 hpos.le) (sq_nonneg _)
  have hnn2 : 0 ≤ m₀⁻¹ * deriv h x ^ 2 := mul_nonneg (inv_nonneg.2 hm₀_pos.le) (sq_nonneg _)
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- Expanded decomposition of the Control Lyapunov Functional `V` from `(18)`–`(20)`. -/
theorem lyapV_split_eq (P : TankParameters) (q k δ ξ w : ℝ) {h v : ℝ → ℝ} :
    P.lyapV q k δ ξ w h v =
      (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) +
        ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
        (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) +
        (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2 := by
  rw [lyapV_def, energyE_def, energyW_def]
  ring

/-- Coercivity lower bound combining kinetic energy in `E` and viscous energy in `W`. -/
theorem kinetic_plus_viscous_lower_bound {δ : ℝ} (hδ : 0 ≤ δ) {ξ w : ℝ} {h v : ℝ → ℝ}
    (hs : P.MemS ξ w h v) :
    (δ * P.μ ^ 2 / (2 * (1 + δ))) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) ≤
      (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) := by
  have h1δ : 0 < 1 + δ := by linarith
  have hi1 : IntervalIntegrable (fun x ↦ h x * v x ^ 2) volume 0 P.L :=
    hs.intervalIntegrable_h_mul_v_sq
  have hi2 : IntervalIntegrable (fun x ↦ (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2)
      volume 0 P.L := hs.intervalIntegrable_inv_h_mul_phi_sq
  have hi3 : IntervalIntegrable (fun x ↦ (h x)⁻¹ * deriv h x ^ 2) volume 0 P.L :=
    hs.intervalIntegrable_inv_h_mul_deriv_h_sq
  have hlhs_eq :
      (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) =
      ∫ x in (0 : ℝ)..P.L,
        ((δ / 2) * (h x * v x ^ 2) +
          (1 / 2 : ℝ) * ((h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
  have hrhs_eq :
      (δ * P.μ ^ 2 / (2 * (1 + δ))) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) =
      ∫ x in (0 : ℝ)..P.L, (δ * P.μ ^ 2 / (2 * (1 + δ))) * ((h x)⁻¹ * deriv h x ^ 2) :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [hlhs_eq, hrhs_eq]
  refine intervalIntegral.integral_mono_on P.L_pos.le (hi3.const_mul _)
    ((hi1.const_mul _).add (hi2.const_mul _)) fun x hx ↦ ?_
  have hpos : 0 < h x := hs.h_pos x hx
  have halg :
      (δ / 2) * (h x * v x ^ 2) +
        (1 / 2 : ℝ) * ((h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) -
        (δ * P.μ ^ 2 / (2 * (1 + δ))) * ((h x)⁻¹ * deriv h x ^ 2) =
      (1 + δ) / (2 * h x) * (h x * v x + P.μ / (1 + δ) * deriv h x) ^ 2 := by
    field_simp [hpos.ne', h1δ.ne']
    ring
  have hnonneg : 0 ≤ (1 + δ) / (2 * h x) * (h x * v x + P.μ / (1 + δ) * deriv h x) ^ 2 := by
    positivity
  linarith [halg, hnonneg]

/-- Surface-tension integral bound `∫₀ᴸ (√(1 + (h')²) - 1) dx ≤ V / (σ (δ + 1))`. -/
theorem integral_sqrt_one_add_deriv_sq_sub_one_le_of_lyapV {q k δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1) ≤
      P.lyapV q k δ ξ w h v / (P.σ * (δ + 1)) := by
  have h1 : 0 ≤ (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) :=
    mul_nonneg (div_nonneg hδ zero_le_two)
      (intervalIntegral.integral_nonneg P.L_pos.le fun x hx ↦
        mul_nonneg (hs.h_pos x hx).le (sq_nonneg _))
  have h2 : 0 ≤ (1 / 2 : ℝ) *
      (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg P.L_pos.le fun x hx ↦
        mul_nonneg (inv_nonneg.2 (hs.h_pos x hx).le) (sq_nonneg _))
  have h3 : 0 ≤ ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) P.g_pos.le) zero_le_two)
      (intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _)
  have h4 : 0 ≤ (q * k ^ 2 / 2) * ξ ^ 2 := by positivity
  have h5 : 0 ≤ (q / 2) * (w + k * ξ) ^ 2 := by positivity
  have hle : (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) ≤
      P.lyapV q k δ ξ w h v := by
    rw [lyapV_split_eq P q k δ ξ w]
    linarith
  have hden : 0 < P.σ * (δ + 1) := mul_pos P.sigma_pos (by linarith)
  exact (le_div_iff₀ hden).2 (by simpa only [mul_comm] using hle)

/-- Joint coercivity bound of gravity and viscous energy in terms of `V`. -/
theorem lyapV_ge_gravity_add_viscous {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
        (δ * P.μ ^ 2 / (2 * (1 + δ))) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) ≤
      P.lyapV q k δ ξ w h v := by
  have hkv := kinetic_plus_viscous_lower_bound hδ hs
  have h3 :
      0 ≤ (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) := by
    refine mul_nonneg (mul_nonneg P.sigma_pos.le (by linarith)) ?_
    refine intervalIntegral.integral_nonneg P.L_pos.le fun x _ ↦ ?_
    have hge : 1 ≤ Real.sqrt (1 + deriv h x ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [sq_nonneg (deriv h x)]
    linarith
  have h4 : 0 ≤ (q * k ^ 2 / 2) * ξ ^ 2 := by positivity
  have h5 : 0 ≤ (q / 2) * (w + k * ξ) ^ 2 := by positivity
  rw [lyapV_split_eq P q k δ ξ w]
  linarith

private lemma intervalIntegral_sq_integral_mul_le {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioc 0 L)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioc 0 L)))
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 L) :
    (∫ x in (0 : ℝ)..L, f x * g x) ^ 2 ≤
      (∫ x in (0 : ℝ)..L, f x ^ 2) * (∫ x in (0 : ℝ)..L, g x ^ 2) := by
  have hf_lp : MemLp f 2 (volume.restrict (Ioc 0 L)) :=
    (memLp_two_iff_integrable_sq hf_m).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).1 hf2)
  have hg_lp : MemLp g 2 (volume.restrict (Ioc 0 L)) :=
    (memLp_two_iff_integrable_sq hg_m).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).1 hg2)
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_of_le hL.le]
  exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_lp hg_lp

end Helpers

/-! ### 2. Lemma 1: Pointwise Liquid-Level Bounds `Q₁(V) ≤ h(x) ≤ Q₂(V)` -/

section Lemma1

variable {P : TankParameters}

/-- Uniform deviation bound `|h(x) - h*| ≤ ∫₀ᴸ |h'(y)| dy` for `h ∈ S`. -/
theorem abs_h_sub_hStar_le_integral_abs_deriv {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v)
    {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    |h x - P.hStar| ≤ ∫ y in (0 : ℝ)..P.L, |deriv h y| := by
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := hs.exists_eq_hStar
  set u := hs.h_w1p.choose
  have hu_ae := hs.h_w1p.choose_spec
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub P.L_pos u
    ⟨xStar, hxStar⟩ ⟨x, hx⟩
  have hx_eq :
      TauCeti.W1p.intervalRepresentativeL P.L_pos u ⟨x, hx⟩ = h x :=
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn P.L_pos u hs.h_cont hu_ae hx
  have hxStar_rep :
      TauCeti.W1p.intervalRepresentativeL P.L_pos u ⟨xStar, hxStar⟩ = P.hStar := by
    rw [TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn P.L_pos u hs.h_cont hu_ae
      hxStar, hxStar_eq]
  have hdiff : h x - P.hStar = ∫ y in xStar..x, TauCeti.W1p.gradient u y := by
    rw [hftc, hx_eq, hxStar_rep]
  have hd_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos u hs.h_cont hu_ae
  have hgrad1 : IntervalIntegrable (fun y ↦ |TauCeti.W1p.gradient u y|) volume 0 P.L := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le P.L_pos.le).2 ?_
    exact ((Lp.memLp (TauCeti.W1p.gradient u)).integrable one_le_two).norm
  have hsub : uIoc xStar x ⊆ Ioc 0 P.L :=
    Ioc_subset_Ioc (le_min hxStar.1 hx.1) (max_le hxStar.2 hx.2)
  have hI_eq : ∫ y in (0 : ℝ)..P.L, |TauCeti.W1p.gradient u y| =
      ∫ y in (0 : ℝ)..P.L, |deriv h y| := by
    rw [intervalIntegral.integral_of_le P.L_pos.le, intervalIntegral.integral_of_le P.L_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hd_ae.symm.mono fun y hy ↦ congrArg abs hy)
  calc |h x - P.hStar|
      = ‖∫ y in xStar..x, TauCeti.W1p.gradient u y‖ := by rw [hdiff, Real.norm_eq_abs]
    _ ≤ ∫ y in Ι xStar x, ‖TauCeti.W1p.gradient u y‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ y in Ioc 0 P.L, ‖TauCeti.W1p.gradient u y‖ :=
        setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.L_pos.le).1 hgrad1)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hy ↦ hsub hy)
    _ = ∫ y in (0 : ℝ)..P.L, |TauCeti.W1p.gradient u y| := by
        rw [intervalIntegral.integral_of_le P.L_pos.le]
        simp only [Real.norm_eq_abs]
    _ = ∫ y in (0 : ℝ)..P.L, |deriv h y| := hI_eq

private lemma abs_funcG_le_integral_psi {P : TankParameters} {ξ w : ℝ}
    {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    |P.funcG (h x)| ≤ ∫ y in (0 : ℝ)..P.L, (|h y - P.hStar| / Real.sqrt (h y)) * |deriv h y| := by
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := hs.exists_eq_hStar
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := memS_min_h_pos hs
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := memS_max_h_pos hs
  set u := hs.h_w1p.choose
  have hu_ae := hs.h_w1p.choose_spec
  let F : ℝ → ℝ :=
    fun y ↦ TauCeti.W1p.intervalRepresentativeL P.L_pos u (projIcc 0 P.L P.L_pos.le y)
  have hF_eq : ∀ y ∈ Icc 0 P.L, F y = h y := fun y hy ↦ by
    dsimp only [F]
    rw [projIcc_of_mem P.L_pos.le hy]
    exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn P.L_pos u hs.h_cont hu_ae hy
  have hF_range : ∀ y, F y ∈ Icc m₀ M₀ := fun y ↦ by
    have hp := (projIcc 0 P.L P.L_pos.le y).2
    have heq : F y = h (projIcc 0 P.L P.L_pos.le y) :=
      TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn P.L_pos u
        hs.h_cont hu_ae hp
    rw [heq]
    exact ⟨hm₀ _ hp, hM₀ _ hp⟩
  have hF_ac : AbsolutelyContinuousOnInterval F 0 P.L :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL P.L_pos u
  let K : ℝ≥0 := ⟨(M₀ + P.hStar) / Real.sqrt m₀, by
    have := P.hStar_pos.le
    positivity⟩
  have hG_lip : LipschitzOnWith K P.funcG (Icc m₀ M₀) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc m₀ M₀)
      (f' := fun y ↦ |y - P.hStar| / Real.sqrt y) ?_ ?_
    · intro y hy
      exact (P.hasDerivAt_funcG_pos (hm₀_pos.trans_le hy.1)).hasDerivWithinAt
    · intro y hy
      rw [Real.nnNorm_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
      change |y - P.hStar| / Real.sqrt y ≤ (M₀ + P.hStar) / Real.sqrt m₀
      have hnum : |y - P.hStar| ≤ M₀ + P.hStar := by
        rw [abs_le]
        have := hm₀_pos.trans_le hy.1
        constructor <;> linarith [hy.2, P.hStar_pos]
      have hden : Real.sqrt m₀ ≤ Real.sqrt y := Real.sqrt_le_sqrt hy.1
      have hm_sq : 0 < Real.sqrt m₀ := Real.sqrt_pos.2 hm₀_pos
      exact div_le_div₀ (add_nonneg hM₀_pos.le P.hStar_pos.le) hnum hm_sq hden
  have hGF_ac : AbsolutelyContinuousOnInterval (P.funcG ∘ F) 0 P.L :=
    hG_lip.comp_absolutelyContinuousOnInterval (fun y _ ↦ hF_range y) hF_ac
  have hsub_uIcc : uIcc xStar x ⊆ uIcc 0 P.L := by
    rw [uIcc_of_le P.L_pos.le]
    exact uIcc_subset_Icc hxStar hx
  have hGF_sub : AbsolutelyContinuousOnInterval (P.funcG ∘ F) xStar x := hGF_ac.mono hsub_uIcc
  have hF_deriv := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL P.L_pos u
  let Φ : ℝ → ℝ := fun y ↦ (|F y - P.hStar| / Real.sqrt (F y)) * TauCeti.W1p.gradient u y
  have hGF_deriv : ∀ᵐ y, y ∈ uIoc xStar x → HasDerivAt (P.funcG ∘ F) (Φ y) y := by
    filter_upwards [hF_deriv] with y hy hy_mem
    have hy_uIoc : y ∈ uIoc 0 P.L := by
      rw [uIoc_of_le P.L_pos.le]
      exact Ioc_subset_Ioc (le_min hxStar.1 hx.1) (max_le hxStar.2 hx.2) hy_mem
    have hFy_pos : 0 < F y := hm₀_pos.trans_le (hF_range y).1
    exact (P.hasDerivAt_funcG_pos hFy_pos).comp y (hy hy_uIoc)
  have hftc := hGF_sub.integral_eq_sub_of_ae_hasDerivAt hGF_deriv
  have hGx : P.funcG (h x) = ∫ y in xStar..x, Φ y := by
    change ∫ y in xStar..x, Φ y = P.funcG (F x) - P.funcG (F xStar) at hftc
    rw [hF_eq x hx, hF_eq xStar hxStar, hxStar_eq, P.funcG_hStar, sub_zero] at hftc
    exact hftc.symm
  have hd_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos u hs.h_cont hu_ae
  let ψ : ℝ → ℝ := fun y ↦ (|h y - P.hStar| / Real.sqrt (h y)) * |deriv h y|
  have hΦ_ae : (fun y ↦ |Φ y|) =ᵐ[volume.restrict (Ioc 0 P.L)] ψ := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hd_ae, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    have hy_eq : F y = h y := hF_eq y (Ioo_subset_Icc_self hyI)
    simp only [Φ, ψ, abs_mul, hy_eq, hy, abs_div, abs_abs,
      abs_of_nonneg (Real.sqrt_nonneg (h y))]
  have hψ_int : IntervalIntegrable ψ volume 0 P.L := by
    have hsq1 := hs.intervalIntegrable_h_sub_hStar_sq
    have hm_sqrt_inv : AEStronglyMeasurable (fun y ↦ (Real.sqrt (h y))⁻¹)
        (volume.restrict (Ioc 0 P.L)) := by
      have hc : ContinuousOn (fun y ↦ (Real.sqrt (h y))⁻¹) (Icc 0 P.L) :=
        (Real.continuous_sqrt.comp_continuousOn hs.h_cont).inv₀ fun y hy ↦
          (Real.sqrt_pos.2 (hs.h_pos y hy)).ne'
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hm_abs : AEStronglyMeasurable (fun y ↦ |h y - P.hStar|)
        (volume.restrict (Ioc 0 P.L)) :=
      (((hs.h_cont.sub continuousOn_const).abs).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    have hm_dh : AEStronglyMeasurable (fun y ↦ |deriv h y|) (volume.restrict (Ioc 0 P.L)) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact continuous_abs.comp_aestronglyMeasurable
        ((Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable.congr hd_ae.symm)
    have h1 : IntervalIntegrable (fun y ↦ (|h y - P.hStar| * (Real.sqrt (h y))⁻¹) ^ 2)
        volume 0 P.L := by
      refine (hsq1.const_mul m₀⁻¹).mono_fun ?_ ?_
      · rw [uIoc_of_le P.L_pos.le]
        exact (hm_abs.mul hm_sqrt_inv).pow 2
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with y hy
        have hyI : y ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hy
        have hpos := hs.h_pos y hyI
        have hdiv :
            (|h y - P.hStar| * (Real.sqrt (h y))⁻¹) ^ 2 = (h y)⁻¹ * (h y - P.hStar) ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le, sq_abs]; ring
        have hle : (h y)⁻¹ * (h y - P.hStar) ^ 2 ≤ m₀⁻¹ * (h y - P.hStar) ^ 2 :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hpos hm₀_pos).2 (hm₀ y hyI)) (sq_nonneg _)
        simp only [Real.norm_eq_abs, hdiv,
          abs_of_nonneg (mul_nonneg (inv_nonneg.2 hpos.le) (sq_nonneg _)),
          abs_of_nonneg (mul_nonneg (inv_nonneg.2 hm₀_pos.le) (sq_nonneg _))]
        exact hle
    have h2 : IntervalIntegrable (fun y ↦ |deriv h y| ^ 2) volume 0 P.L := by
      simpa only [sq_abs] using hs.intervalIntegrable_deriv_h_sq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le P.L_pos.le] at h1 h2 ⊢
    have hlp1 : MemLp (fun y ↦ |h y - P.hStar| * (Real.sqrt (h y))⁻¹) 2
        (volume.restrict (Ioc 0 P.L)) :=
      (memLp_two_iff_integrable_sq (hm_abs.mul hm_sqrt_inv)).2 h1
    have hlp2 : MemLp (fun y ↦ |deriv h y|) 2 (volume.restrict (Ioc 0 P.L)) :=
      (memLp_two_iff_integrable_sq hm_dh).2 h2
    exact (hlp1.integrable_mul hlp2).congr (Eventually.of_forall fun _ ↦ by
      simp only [Pi.mul_apply, ψ, div_eq_mul_inv])
  have hΦ_norm : IntervalIntegrable (fun y ↦ ‖Φ y‖) volume 0 P.L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le P.L_pos.le]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le P.L_pos.le).1 hψ_int |>.congr
      (hΦ_ae.symm.mono fun _ hy ↦ by simpa only [Real.norm_eq_abs] using hy)
  have hsub : uIoc xStar x ⊆ Ioc 0 P.L :=
    Ioc_subset_Ioc (le_min hxStar.1 hx.1) (max_le hxStar.2 hx.2)
  calc |P.funcG (h x)|
      = ‖∫ y in xStar..x, Φ y‖ := by rw [hGx, Real.norm_eq_abs]
    _ ≤ ∫ y in Ι xStar x, ‖Φ y‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ y in Ioc 0 P.L, ‖Φ y‖ :=
        setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.L_pos.le).1 hΦ_norm)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hy ↦ hsub hy)
    _ = ∫ y in (0 : ℝ)..P.L, ψ y := by
        rw [intervalIntegral.integral_of_le P.L_pos.le]
        refine integral_congr_ae ?_
        filter_upwards [hΦ_ae] with y hy
        simpa only [Real.norm_eq_abs] using hy

private lemma abs_funcG_le_of_memS {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) {ξ w : ℝ}
    {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    |P.funcG (h x)| ≤ P.constC δ * P.lyapV q k δ ξ w h v := by
  let ψ : ℝ → ℝ := fun y ↦ (|h y - P.hStar| / Real.sqrt (h y)) * |deriv h y|
  have hG_int_le : |P.funcG (h x)| ≤ ∫ y in (0 : ℝ)..P.L, ψ y :=
    abs_funcG_le_integral_psi hs hx
  set u := hs.h_w1p.choose
  have hu_ae := hs.h_w1p.choose_spec
  have hd_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos u hs.h_cont hu_ae
  have hcs :
      (∫ y in (0 : ℝ)..P.L, ψ y) ^ 2 ≤
        (∫ y in (0 : ℝ)..P.L, (h y - P.hStar) ^ 2) *
          (∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2) := by
    have hm1 : AEStronglyMeasurable (fun y ↦ |h y - P.hStar|) (volume.restrict (Ioc 0 P.L)) :=
      (((hs.h_cont.sub continuousOn_const).abs).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    have hm_inv_sqrt : AEStronglyMeasurable (fun y ↦ (Real.sqrt (h y))⁻¹)
        (volume.restrict (Ioc 0 P.L)) :=
      (((Real.continuous_sqrt.comp_continuousOn hs.h_cont).inv₀ fun y hy ↦
        (Real.sqrt_pos.2 (hs.h_pos y hy)).ne').mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    have hm_dh : AEStronglyMeasurable (fun y ↦ |deriv h y|) (volume.restrict (Ioc 0 P.L)) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact continuous_abs.comp_aestronglyMeasurable
        ((Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable.congr hd_ae.symm)
    have hm2 : AEStronglyMeasurable (fun y ↦ (Real.sqrt (h y))⁻¹ * |deriv h y|)
        (volume.restrict (Ioc 0 P.L)) := hm_inv_sqrt.mul hm_dh
    have hinv_sq : IntervalIntegrable (fun y ↦ ((Real.sqrt (h y))⁻¹ * |deriv h y|) ^ 2)
        volume 0 P.L := by
      refine hs.intervalIntegrable_inv_h_mul_deriv_h_sq.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with y hy
      have hyI : y ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hy
      rw [mul_pow, inv_pow, Real.sq_sqrt (hs.h_pos y hyI).le, sq_abs]
    have hcs0 := intervalIntegral_sq_integral_mul_le P.L_pos hm1 hm2
      (by simpa only [sq_abs] using hs.intervalIntegrable_h_sub_hStar_sq) hinv_sq
    have hL_eq : ∫ y in (0 : ℝ)..P.L, ψ y =
        ∫ y in (0 : ℝ)..P.L, |h y - P.hStar| * ((Real.sqrt (h y))⁻¹ * |deriv h y|) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [ψ]
      ring
    have hR1_eq : ∫ y in (0 : ℝ)..P.L, |h y - P.hStar| ^ 2 =
        ∫ y in (0 : ℝ)..P.L, (h y - P.hStar) ^ 2 := by
      simp only [sq_abs]
    have hR2_eq : ∫ y in (0 : ℝ)..P.L, ((Real.sqrt (h y))⁻¹ * |deriv h y|) ^ 2 =
        ∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ ?_)
      have hyI : y ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hy
      rw [mul_pow, inv_pow, Real.sq_sqrt (hs.h_pos y hyI).le, sq_abs]
    rwa [← hL_eq, hR1_eq, hR2_eq] at hcs0
  set A := ∫ y in (0 : ℝ)..P.L, (h y - P.hStar) ^ 2
  set B := ∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2
  set V := P.lyapV q k δ ξ w h v
  have hcoerc := lyapV_ge_gravity_add_viscous (k := k) hq hδ.le hs
  change ((δ + 1) * P.g / 2) * A + (δ * P.μ ^ 2 / (2 * (1 + δ))) * B ≤ V at hcoerc
  set X := ((δ + 1) * P.g / 2) * A
  set Y := (δ * P.μ ^ 2 / (2 * (1 + δ))) * B
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg P.L_pos.le fun y hy ↦
    mul_nonneg (inv_nonneg.2 (hs.h_pos y hy).le) (sq_nonneg _)
  have hX_nn : 0 ≤ X := mul_nonneg (by have := P.g_pos; positivity) hA_nn
  have hY_nn : 0 ≤ Y := mul_nonneg (by have := P.mu_pos; positivity) hB_nn
  have hXY : 4 * (X * Y) ≤ V ^ 2 := by
    have h1 : 4 * (X * Y) ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have h2 : (X + Y) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (add_nonneg hX_nn hY_nn) hcoerc 2
    exact h1.trans h2
  have hprod_eq : 4 * (X * Y) = (δ * P.g * P.μ ^ 2) * (A * B) := by
    have h1δ : 1 + δ ≠ 0 := by linarith
    dsimp only [X, Y]
    field_simp [h1δ]
    ring
  rw [hprod_eq] at hXY
  have hc_sq : P.constC δ ^ 2 * (δ * P.g * P.μ ^ 2) = 1 := by
    rw [constC_def]
    have h1 : 0 < δ * P.g := mul_pos hδ P.g_pos
    have hsq : Real.sqrt (δ * P.g) ^ 2 = δ * P.g := Real.sq_sqrt h1.le
    have hμ : P.μ ≠ 0 := P.mu_pos.ne'
    have hsq0 : Real.sqrt (δ * P.g) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    field_simp [hμ, hsq0]
    rw [hsq]
  have hψ_sq_le : (∫ y in (0 : ℝ)..P.L, ψ y) ^ 2 ≤ (P.constC δ * V) ^ 2 := by
    calc (∫ y in (0 : ℝ)..P.L, ψ y) ^ 2 ≤ A * B := hcs
      _ = P.constC δ ^ 2 * ((δ * P.g * P.μ ^ 2) * (A * B)) := by
          calc A * B = 1 * (A * B) := (one_mul _).symm
            _ = (P.constC δ ^ 2 * (δ * P.g * P.μ ^ 2)) * (A * B) := by rw [hc_sq]
            _ = P.constC δ ^ 2 * ((δ * P.g * P.μ ^ 2) * (A * B)) := by ring
      _ ≤ P.constC δ ^ 2 * V ^ 2 := mul_le_mul_of_nonneg_left hXY (sq_nonneg _)
      _ = (P.constC δ * V) ^ 2 := by ring
  have hV_nn : 0 ≤ V := P.lyapV_nonneg hq hδ.le hs
  have hcV_nn : 0 ≤ P.constC δ * V := mul_nonneg (P.constC_pos hδ).le hV_nn
  have hψ_nn : 0 ≤ ∫ y in (0 : ℝ)..P.L, ψ y :=
    intervalIntegral.integral_nonneg P.L_pos.le fun y _ ↦
      mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hψ_le : ∫ y in (0 : ℝ)..P.L, ψ y ≤ P.constC δ * V := by
    nlinarith [hψ_sq_le, hψ_nn, hcV_nn]
  exact hG_int_le.trans hψ_le

private lemma abs_h_sub_hStar_le_N1_P1 {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) {ξ w : ℝ}
    {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    |h x - P.hStar| ≤
      Real.sqrt (2 * P.m * (1 + δ) * P.lyapV q k δ ξ w h v / (δ * P.μ ^ 2)) := by
  have h1 := abs_h_sub_hStar_le_integral_abs_deriv hs hx
  have hm1 : AEStronglyMeasurable (fun y ↦ Real.sqrt (h y)) (volume.restrict (Ioc 0 P.L)) :=
    ((Real.continuous_sqrt.comp_continuousOn hs.h_cont).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos hs.h_w1p.choose
    hs.h_cont hs.h_w1p.choose_spec
  have hm_dh : AEStronglyMeasurable (fun y ↦ |deriv h y|) (volume.restrict (Ioc 0 P.L)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact continuous_abs.comp_aestronglyMeasurable
      ((Lp.memLp (TauCeti.W1p.gradient hs.h_w1p.choose)).aestronglyMeasurable.congr hd_ae.symm)
  have hm_inv_sqrt : AEStronglyMeasurable (fun y ↦ (Real.sqrt (h y))⁻¹)
      (volume.restrict (Ioc 0 P.L)) :=
    (((Real.continuous_sqrt.comp_continuousOn hs.h_cont).inv₀ fun y hy ↦
      (Real.sqrt_pos.2 (hs.h_pos y hy)).ne').mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hm2 : AEStronglyMeasurable (fun y ↦ |deriv h y| * (Real.sqrt (h y))⁻¹)
      (volume.restrict (Ioc 0 P.L)) := hm_dh.mul hm_inv_sqrt
  have hsq1 : IntervalIntegrable (fun y ↦ Real.sqrt (h y) ^ 2) volume 0 P.L := by
    refine (hs.h_cont.intervalIntegrable_of_Icc P.L_pos.le).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with y hy
    have hyI : y ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hy
    exact (Real.sq_sqrt (hs.h_pos y hyI).le).symm
  have hsq2 :
      IntervalIntegrable (fun y ↦ (|deriv h y| * (Real.sqrt (h y))⁻¹) ^ 2) volume 0 P.L := by
    refine hs.intervalIntegrable_inv_h_mul_deriv_h_sq.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with y hy
    have hyI : y ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hy
    rw [mul_pow, inv_pow, Real.sq_sqrt (hs.h_pos y hyI).le, sq_abs, mul_comm]
  have hcs0 := intervalIntegral_sq_integral_mul_le P.L_pos hm1 hm2 hsq1 hsq2
  have hL_eq : ∫ y in (0 : ℝ)..P.L, Real.sqrt (h y) * (|deriv h y| * (Real.sqrt (h y))⁻¹) =
      ∫ y in (0 : ℝ)..P.L, |deriv h y| := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hyI : y ∈ Icc 0 P.L := uIcc_of_le P.L_pos.le ▸ hy
    have hsqrt_ne : Real.sqrt (h y) ≠ 0 := (Real.sqrt_pos.2 (hs.h_pos y hyI)).ne'
    field_simp [hsqrt_ne]
  have hR1_eq : ∫ y in (0 : ℝ)..P.L, Real.sqrt (h y) ^ 2 = P.m := by
    rw [← hs.mass_eq]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    exact Real.sq_sqrt (hs.h_pos y (uIcc_of_le P.L_pos.le ▸ hy)).le
  have hR2_eq : ∫ y in (0 : ℝ)..P.L, (|deriv h y| * (Real.sqrt (h y))⁻¹) ^ 2 =
      ∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ ?_)
    have hyI : y ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hy
    rw [mul_pow, inv_pow, Real.sq_sqrt (hs.h_pos y hyI).le, sq_abs, mul_comm]
  rw [hL_eq, hR1_eq, hR2_eq] at hcs0
  have hcoerc := lyapV_ge_gravity_add_viscous (k := k) hq hδ.le hs
  have hgrav_nn : 0 ≤ ((δ + 1) * P.g / 2) * (∫ y in (0 : ℝ)..P.L, (h y - P.hStar) ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) P.g_pos.le) zero_le_two)
      (intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _)
  have hB_le : (δ * P.μ ^ 2 / (2 * (1 + δ))) * (∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2) ≤
      P.lyapV q k δ ξ w h v := by linarith
  have hc_pos : 0 < δ * P.μ ^ 2 / (2 * (1 + δ)) := by
    have := P.mu_pos; positivity
  have hB_bound : ∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2 ≤
      2 * (1 + δ) * P.lyapV q k δ ξ w h v / (δ * P.μ ^ 2) := by
    have h' : ∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2 ≤
        P.lyapV q k δ ξ w h v / (δ * P.μ ^ 2 / (2 * (1 + δ))) := (le_div_iff₀' hc_pos).2 hB_le
    refine h'.trans_eq ?_
    have h1δ : 1 + δ ≠ 0 := by linarith
    have hμ : P.μ ≠ 0 := P.mu_pos.ne'
    field_simp [hδ.ne', hμ, h1δ]
  have hsq_le : (∫ y in (0 : ℝ)..P.L, |deriv h y|) ^ 2 ≤
      2 * P.m * (1 + δ) * P.lyapV q k δ ξ w h v / (δ * P.μ ^ 2) := by
    calc (∫ y in (0 : ℝ)..P.L, |deriv h y|) ^ 2
        ≤ P.m * (∫ y in (0 : ℝ)..P.L, (h y)⁻¹ * deriv h y ^ 2) := hcs0
      _ ≤ P.m * (2 * (1 + δ) * P.lyapV q k δ ξ w h v / (δ * P.μ ^ 2)) :=
          mul_le_mul_of_nonneg_left hB_bound P.m_pos.le
      _ = 2 * P.m * (1 + δ) * P.lyapV q k δ ξ w h v / (δ * P.μ ^ 2) := by ring
  have hsqrt_le : ∫ y in (0 : ℝ)..P.L, |deriv h y| ≤
      Real.sqrt (2 * P.m * (1 + δ) * P.lyapV q k δ ξ w h v / (δ * P.μ ^ 2)) := by
    have hV_nn := P.lyapV_nonneg (k := k) hq hδ.le hs
    rw [Real.le_sqrt (intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ abs_nonneg _)
      (by have := P.m_pos; have := P.mu_pos; positivity)]
    exact hsq_le
  exact h1.trans hsqrt_le

private lemma abs_h_sub_hStar_le_N2_P2 {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) {ξ w : ℝ}
    {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    |h x - P.hStar| ≤
      Real.sqrt ((P.lyapV q k δ ξ w h v / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2) := by
  have h1 := abs_h_sub_hStar_le_integral_abs_deriv hs hx
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 2 + 1) - 1
  let φ' : ℝ → ℝ := fun s ↦ s / Real.sqrt (s ^ 2 + 1)
  let φ'' : ℝ → ℝ := fun s ↦ 1 / ((s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_deriv1 :
      ∀ s ∈ interior (univ : Set ℝ), HasDerivWithinAt φ (φ' s) (interior univ) s := by
    intro s _
    have hs1 : 0 < s ^ 2 + 1 := by positivity
    have hs2 : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.2 hs1
    have hd := (((hasDerivAt_pow 2 s).add_const 1).sqrt hs1.ne').sub_const 1
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp only [φ']
    field_simp [hs2.ne']
    ring
  have hφ_deriv2 :
      ∀ s ∈ interior (univ : Set ℝ), HasDerivWithinAt φ' (φ'' s) (interior univ) s := by
    intro s _
    have hs1 : 0 < s ^ 2 + 1 := by positivity
    have hs2 : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.2 hs1
    have hd_den : HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + 1)) (s / Real.sqrt (s ^ 2 + 1)) s := by
      have hd0 := ((hasDerivAt_pow 2 s).add_const 1).sqrt hs1.ne'
      refine hd0.congr_deriv ?_
      field_simp [hs2.ne']
      ring
    have hd := HasDerivAt.fun_div (hasDerivAt_id' s) hd_den hs2.ne'
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp only [φ'']
    have hsq : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hs1.le
    field_simp [hs2.ne', hs1.ne']
    nlinarith [hsq]
  have hφ_convex : ConvexOn ℝ univ φ :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ hφ_cont.continuousOn hφ_deriv1 hφ_deriv2
      fun s _ ↦ by dsimp only [φ'']; positivity
  have hjensen := hφ_convex.map_set_average_le (μ := volume) (t := Ioc 0 P.L)
    (f := fun y ↦ |deriv h y|) hφ_cont.continuousOn isClosed_univ
    (by simp [Real.volume_Ioc, P.L_pos]) (measure_Ioc_lt_top.ne)
    (Eventually.of_forall fun _ ↦ mem_univ _) hs.intervalIntegrable_deriv_h.norm.1
    (by
      have h_eq : (φ ∘ fun y ↦ |deriv h y|) = fun y ↦ Real.sqrt (1 + deriv h y ^ 2) - 1 := by
        ext y
        simp only [Function.comp_apply, φ, sq_abs, add_comm]
      rw [h_eq]
      exact hs.intervalIntegrable_sqrt_one_add_deriv_sq_sub_one.1)
  have h_avg1 : ⨍ y in Ioc 0 P.L, |deriv h y| = (∫ y in (0 : ℝ)..P.L, |deriv h y|) / P.L := by
    rw [setAverage_eq, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [P.L_pos]), sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le P.L_pos.le, div_eq_inv_mul]
  have h_avg2 :
      ⨍ y in Ioc 0 P.L, φ |deriv h y| =
        (∫ y in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h y ^ 2) - 1)) / P.L := by
    rw [setAverage_eq, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [P.L_pos]), sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le P.L_pos.le, div_eq_inv_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [φ, sq_abs, add_comm]
  rw [h_avg1, h_avg2] at hjensen
  have hst := integral_sqrt_one_add_deriv_sq_sub_one_le_of_lyapV (k := k) hq hδ hs
  have hst_div :
      (∫ y in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h y ^ 2) - 1)) / P.L ≤
        P.lyapV q k δ ξ w h v / (P.σ * (δ + 1)) / P.L :=
    div_le_div_of_nonneg_right hst P.L_pos.le
  set I := ∫ y in (0 : ℝ)..P.L, |deriv h y|
  set V := P.lyapV q k δ ξ w h v
  have h_phi_le : Real.sqrt ((I / P.L) ^ 2 + 1) - 1 ≤ V / (P.σ * (δ + 1)) / P.L :=
    (hjensen : φ (I / P.L) ≤ _).trans hst_div
  have h_sqrt_le : Real.sqrt ((I / P.L) ^ 2 + 1) ≤ V / (P.σ * (δ + 1)) / P.L + 1 := by linarith
  have h_sq_le : (I / P.L) ^ 2 + 1 ≤ (V / (P.σ * (δ + 1)) / P.L + 1) ^ 2 :=
    (Real.sqrt_le_iff.1 h_sqrt_le).2
  have hL_sq_pos : 0 < P.L ^ 2 := sq_pos_of_pos P.L_pos
  have hI_sq : I ^ 2 ≤ (V / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h_sq_le hL_sq_pos.le
    have hL_eq1 : P.L ^ 2 * ((I / P.L) ^ 2 + 1) = I ^ 2 + P.L ^ 2 := by
      field_simp [P.L_pos.ne']
    have hL_eq2 : P.L ^ 2 * (V / (P.σ * (δ + 1)) / P.L + 1) ^ 2 =
        (V / (P.σ * (δ + 1)) + P.L) ^ 2 := by
      field_simp [P.L_pos.ne']
    linarith [hmul, hL_eq1, hL_eq2]
  have hI_le : I ≤ Real.sqrt ((V / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2) := by
    rw [Real.le_sqrt (intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ abs_nonneg _)
      (by
        have hV_nn : 0 ≤ V := P.lyapV_nonneg hq hδ hs
        have hσ_pos : 0 < P.σ * (δ + 1) := mul_pos P.sigma_pos (by linarith)
        have hsum : P.L ≤ V / (P.σ * (δ + 1)) + P.L := by linarith [div_nonneg hV_nn hσ_pos.le]
        nlinarith [P.L_pos])]
    exact hI_sq
  exact h1.trans hI_le

/-- **Lemma 1 (`lemma1`, `(23)`)**: For `0 ≤ q`, `0 < δ`, and any state `(ξ, w, h, v) ∈ S`,
the liquid height satisfies `Q₁(V(ξ, w, h, v)) ≤ h(x) ≤ Q₂(V(ξ, w, h, v))` for all `x ∈ [0, L]`.
Takes `0 ≤ q` (sharper than `0 < q`) and omits `0 < k` because the estimate does not depend on
the sign or nonvanishing of `k`. -/
theorem lemma1_bounds {P : TankParameters} {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    P.boundQ1 δ (P.lyapV q k δ ξ w h v) ≤ h x ∧
      h x ≤ P.boundQ2 δ (P.lyapV q k δ ξ w h v) := by
  set V := P.lyapV q k δ ξ w h v
  have hG := abs_funcG_le_of_memS (k := k) hq hδ hs hx
  rw [abs_le] at hG
  have hG_lo : P.funcGInv (-P.constC δ * V) ≤ h x := by
    rw [P.funcGInv_le_iff, neg_mul]
    exact hG.1
  have hG_hi : h x ≤ P.funcGInv (P.constC δ * V) := by
    rw [P.le_funcGInv_iff]
    exact hG.2
  have hNP1 := abs_h_sub_hStar_le_N1_P1 (k := k) hq hδ hs hx
  rw [abs_le] at hNP1
  have hN1 : P.boundN1 δ V ≤ h x := by rw [P.boundN1_def]; linarith [hNP1.1]
  have hP1 : h x ≤ P.boundP1 δ V := by rw [P.boundP1_def]; linarith [hNP1.2]
  have hNP2 := abs_h_sub_hStar_le_N2_P2 (k := k) hq hδ.le hs hx
  rw [abs_le] at hNP2
  have hN2 : P.boundN2 δ V ≤ h x := by rw [P.boundN2_def]; linarith [hNP2.1]
  have hP2 : h x ≤ P.boundP2 δ V := by rw [P.boundP2_def]; linarith [hNP2.2]
  rw [P.boundQ1_def, P.boundQ2_def]
  exact ⟨max_le hG_lo (max_le hN1 hN2), le_min hG_hi (le_min hP1 hP2)⟩

/-- Classical derivative of `P.funcG` on `(-∞, 0)` equals `1`. -/
theorem hasDerivAt_funcG_neg {h : ℝ} (hh : h < 0) : HasDerivAt P.funcG 1 h := by
  have hnhds : P.funcG =ᶠ[𝓝 h] fun y ↦ -(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar + y := by
    filter_upwards [Iio_mem_nhds hh] with y hy
    exact P.funcG_of_nonpos hy.le
  exact ((hasDerivAt_id' h).const_add
    (-(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar)).congr_of_eventuallyEq hnhds

/-- Continuous differentiability `G ∈ C¹((-∞, 0) ∪ (0, +∞))` from `main.tex` line 225. -/
theorem contDiffOn_funcG (P : TankParameters) : ContDiffOn ℝ 1 P.funcG ({0}ᶜ : Set ℝ) := by
  have hneg : ContDiffOn ℝ 1 P.funcG (Iio 0) :=
    (contDiff_const.add contDiff_id).contDiffOn.congr fun y hy ↦ P.funcG_of_nonpos hy.le
  have hpos : ContDiffOn ℝ 1 P.funcG (Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun y hy ↦ (P.hasDerivAt_funcG_pos hy).differentiableAt.differentiableWithinAt, ?_⟩
    have hcont : ContinuousOn (fun y : ℝ ↦ |y - P.hStar| / Real.sqrt y) (Ioi 0) := by
      refine ContinuousOn.div (by fun_prop) Real.continuous_sqrt.continuousOn fun y hy ↦ ?_
      exact (Real.sqrt_pos.2 hy).ne'
    refine hcont.congr fun y hy ↦ ?_
    rw [derivWithin_of_isOpen isOpen_Ioi hy, (P.hasDerivAt_funcG_pos hy).deriv]
  have huniv : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
    ext y
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt]
  rw [huniv]
  intro y hy
  rcases hy with hy_neg | hy_pos
  · exact (hneg.contDiffAt (isOpen_Iio.mem_nhds hy_neg)).contDiffWithinAt
  · exact (hpos.contDiffAt (isOpen_Ioi.mem_nhds hy_pos)).contDiffWithinAt

end Lemma1

/-! ### 3. Remark 1, State Space Inclusion `(27)`–`(30)`, and Proposition 1 -/

section StateBounds

variable {P : TankParameters}

private lemma mul_max_nonneg {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · simp [max_eq_right h, mul_le_mul_of_nonneg_left h ha]
  · simp [max_eq_left h, mul_le_mul_of_nonneg_left h ha]

/-- **Remark 1 (`remark1`)**: If `δ > 0` and `0 ≤ s < max (θ₁(δ), θ₂(δ), θ₃(δ))`, then
`0 < Q₁(s)`. -/
theorem remark1_boundQ1_pos {P : TankParameters} {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hlt : s < max (P.theta1 δ) (max (P.theta2 δ) (P.theta3 δ))) :
    0 < P.boundQ1 δ s := by
  rw [P.boundQ1_def]
  rcases lt_max_iff.1 hlt with h1 | h23
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [P.lt_funcGInv_iff, P.funcG_zero,
      show -(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar =
        -((4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar) by ring,
      neg_mul, neg_lt_neg_iff]
    rw [P.theta1_def] at h1
    have hμ := P.mu_pos
    have hsq : 0 < Real.sqrt (δ * P.g) := Real.sqrt_pos.2 (mul_pos hδ P.g_pos)
    have hsq_eq : Real.sqrt (δ * P.g * P.hStar) = Real.sqrt (δ * P.g) * Real.sqrt P.hStar :=
      Real.sqrt_mul (mul_pos hδ P.g_pos).le P.hStar
    have hlt' : s < (4 / 3 : ℝ) * P.μ * P.hStar * (Real.sqrt (δ * P.g) * Real.sqrt P.hStar) := by
      rwa [← hsq_eq]
    rw [P.constC_def, one_div, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ (mul_pos hμ hsq)]
    linarith [hlt']
  · rcases lt_max_iff.1 h23 with h2 | h3
    · refine lt_of_lt_of_le ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      rw [P.boundN1_def, sub_pos, Real.sqrt_lt' P.hStar_pos]
      rw [P.theta2_def] at h2
      have h1δ : 0 < 1 + δ := by linarith
      have hden : 0 < δ * P.μ ^ 2 := mul_pos hδ (sq_pos_of_pos P.mu_pos)
      rw [div_lt_iff₀ hden]
      have hm_eq : P.m = P.hStar * P.L := P.hStar_mul_L.symm
      rw [hm_eq]
      have hden2 : 0 < 2 * P.L * (1 + δ) := mul_pos (mul_pos zero_lt_two P.L_pos) h1δ
      have h2' : s * (2 * P.L * (1 + δ)) < P.μ ^ 2 * P.hStar * δ := (lt_div_iff₀ hden2).1 h2
      have h2'' :
          (s * (2 * P.L * (1 + δ))) * P.hStar < (P.μ ^ 2 * P.hStar * δ) * P.hStar :=
        mul_lt_mul_of_pos_right h2' P.hStar_pos
      linarith [h2'']
    · refine lt_of_lt_of_le ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [P.boundN2_def, sub_pos, Real.sqrt_lt' P.hStar_pos]
      rw [P.theta3_def] at h3
      have hσ_pos : 0 < P.σ * (δ + 1) := mul_pos P.sigma_pos (by linarith)
      have hdiv : s / (P.σ * (δ + 1)) < Real.sqrt (P.hStar ^ 2 + P.L ^ 2) - P.L :=
        (div_lt_iff₀' hσ_pos).2 h3
      have hsum : s / (P.σ * (δ + 1)) + P.L < Real.sqrt (P.hStar ^ 2 + P.L ^ 2) := by linarith
      have hsum_nn : 0 ≤ s / (P.σ * (δ + 1)) + P.L :=
        add_nonneg (div_nonneg hs hσ_pos.le) P.L_pos.le
      have hsq_lt : (s / (P.σ * (δ + 1)) + P.L) ^ 2 < Real.sqrt (P.hStar ^ 2 + P.L ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hsum hsum_nn (by norm_num)
      rw [Real.sq_sqrt (by positivity)] at hsq_lt
      linarith [hsq_lt]

/-- **Remark 1 (`remark1`) on `S`**: For `0 ≤ q`, `0 < δ`, and `(ξ, w, h, v) ∈ S` with
`V(ξ, w, h, v) < max (θ₁(δ), θ₂(δ), θ₃(δ))`, we have `0 < Q₁(V(ξ, w, h, v))`. -/
theorem remark1_boundQ1_lyapV_pos {P : TankParameters} {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v)
    (hlt : P.lyapV q k δ ξ w h v < max (P.theta1 δ) (max (P.theta2 δ) (P.theta3 δ))) :
    0 < P.boundQ1 δ (P.lyapV q k δ ξ w h v) :=
  P.remark1_boundQ1_pos hδ (P.lyapV_nonneg hq hδ.le hs) hlt

private lemma radius_le_max_thetas {δ : ℝ} (hδ : 0 < δ) :
    P.radius δ ≤ max (P.theta1 δ) (max (P.theta2 δ) (P.theta3 δ)) := by
  have hμ := P.mu_pos
  have hg := P.g_pos
  have hh := P.hStar_pos
  have h1 : P.radius δ ≤
      (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) * P.zeta2 δ := by
    rw [P.radius_def]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg (by positivity) P.sub_hStar_pos.le)
  have hz2_eq :
      (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) * P.zeta2 δ =
        max (P.theta1 δ) (max (P.theta2 δ) (P.theta3 δ)) := by
    rw [P.zeta2_def]
    have hH : P.Hmax - P.hStar ≠ 0 := P.sub_hStar_pos.ne'
    have hcoef_nn : 0 ≤ (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * P.hStar := by
      positivity
    have hmul_eq :
        (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) *
            ((P.hStar / (P.Hmax - P.hStar)) * max 2 (max (P.delta1 δ) (P.delta2 δ))) =
          ((2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * P.hStar) *
            max 2 (max (P.delta1 δ) (P.delta2 δ)) := by
      field_simp [hH]
    rw [hmul_eq, mul_max_nonneg hcoef_nn, mul_max_nonneg hcoef_nn]
    have ht1 : (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * P.hStar * 2 = P.theta1 δ := by
      rw [P.theta1_def]; ring
    have ht2 :
        (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * P.hStar * P.delta1 δ = P.theta2 δ := by
      rw [P.delta1_def, P.theta2_def]
      have hsq_eq : Real.sqrt (δ * P.g * P.hStar) = Real.sqrt δ * Real.sqrt (P.g * P.hStar) := by
        rw [mul_assoc, Real.sqrt_mul hδ.le (P.g * P.hStar)]
      rw [hsq_eq]
      have hsq_gh : Real.sqrt (P.g * P.hStar) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos P.g_pos P.hStar_pos)).ne'
      have hsq_d : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have h1δ : 1 + δ ≠ 0 := by linarith
      field_simp [P.L_pos.ne', hsq_gh, h1δ]
      rw [hsq_d]; norm_num
    have ht3 :
        (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * P.hStar * P.delta2 δ = P.theta3 δ := by
      rw [P.delta2_def, P.theta3_def]
      have hL := P.L_pos
      have hsq1 : Real.sqrt (δ * P.g * P.hStar) = Real.sqrt (δ * P.g) * Real.sqrt P.hStar :=
        Real.sqrt_mul (mul_pos hδ P.g_pos).le P.hStar
      rw [hsq1]
      have hsq_dg : Real.sqrt (δ * P.g) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hδ P.g_pos)).ne'
      have hsq_h : Real.sqrt P.hStar ^ 2 = P.hStar := Real.sq_sqrt P.hStar_pos.le
      have hadd_pos : 0 < Real.sqrt (P.hStar ^ 2 + P.L ^ 2) + P.L := by positivity
      have hsub_eq :
          (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) - P.L) * (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) + P.L) =
            P.hStar ^ 2 := by
        have hs : Real.sqrt (P.hStar ^ 2 + P.L ^ 2) ^ 2 = P.hStar ^ 2 + P.L ^ 2 :=
          Real.sq_sqrt (by positivity)
        nlinarith [hs]
      field_simp [P.mu_pos.ne', hsq_dg, hadd_pos.ne']
      calc Real.sqrt P.hStar ^ 2 * P.hStar * P.σ
          = P.σ * P.hStar ^ 2 := by rw [hsq_h]; ring
        _ = P.σ * ((Real.sqrt (P.hStar ^ 2 + P.L ^ 2) - P.L) *
              (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) + P.L)) := by
            congr 1; exact hsub_eq.symm
        _ = P.σ * (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) + P.L) *
              (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) - P.L) := by ring
    rw [ht1, ht2, ht3]
  exact h1.trans_eq hz2_eq

/-- Strict upper height bound `Q₂(s) < Hmax` for `0 ≤ s < R`. -/
theorem boundQ2_lt_Hmax_of_lt_radius {P : TankParameters} {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s)
    (hsR : s < P.radius δ) : P.boundQ2 δ s < P.Hmax := by
  have hμ := P.mu_pos
  have hg := P.g_pos
  have hh := P.hStar_pos
  have hL := P.L_pos
  have h1 :
      s < (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) * P.zeta1 δ :=
    lt_of_lt_of_le hsR (by
      rw [P.radius_def]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _)
        (mul_nonneg (by positivity) P.sub_hStar_pos.le))
  have hcoef_nn : 0 ≤ (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) :=
    mul_nonneg (by positivity) P.sub_hStar_pos.le
  rw [P.zeta1_def, mul_max_nonneg hcoef_nn, mul_max_nonneg hcoef_nn] at h1
  rw [P.boundQ2_def]
  rcases lt_max_iff.1 h1 with hg1 | hg23
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [P.funcGInv_lt_iff, P.funcG_of_hStar_le P.hStar_lt_Hmax.le]
    rw [P.gamma1_def] at hg1
    have hH_pos : 0 < P.Hmax := P.Hmax_pos
    have hsH : 0 < Real.sqrt P.Hmax := Real.sqrt_pos.2 hH_pos
    have hsh : 0 < Real.sqrt P.hStar := Real.sqrt_pos.2 hh
    have hsqH : Real.sqrt P.Hmax ^ 2 = P.Hmax := Real.sq_sqrt hH_pos.le
    have hsqh : Real.sqrt P.hStar ^ 2 = P.hStar := Real.sq_sqrt hh.le
    have hdiv : Real.sqrt (P.Hmax / P.hStar) = Real.sqrt P.Hmax / Real.sqrt P.hStar :=
      Real.sqrt_div hH_pos.le P.hStar
    have hgamma1_eq :
        (2 / 3 : ℝ) * Real.sqrt P.hStar * (P.Hmax - P.hStar) *
            (Real.sqrt (P.Hmax / P.hStar) -
              2 * Real.sqrt P.hStar / (Real.sqrt P.Hmax + Real.sqrt P.hStar)) =
          (2 / 3 : ℝ) * (Real.sqrt P.Hmax - Real.sqrt P.hStar) ^ 2 *
            (Real.sqrt P.Hmax + 2 * Real.sqrt P.hStar) := by
      rw [hdiv]
      have hadd_ne : Real.sqrt P.Hmax + Real.sqrt P.hStar ≠ 0 := by positivity
      field_simp [hsh.ne', hadd_ne]
      nlinarith [hsqH, hsqh]
    have hsq_eq : Real.sqrt (δ * P.g * P.hStar) = Real.sqrt (δ * P.g) * Real.sqrt P.hStar :=
      Real.sqrt_mul (mul_pos hδ P.g_pos).le P.hStar
    have hprod_eq :
        (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) *
            (Real.sqrt (P.Hmax / P.hStar) -
              2 * Real.sqrt P.hStar / (Real.sqrt P.Hmax + Real.sqrt P.hStar)) =
          (P.μ * Real.sqrt (δ * P.g)) *
            ((2 / 3 : ℝ) * (Real.sqrt P.Hmax - Real.sqrt P.hStar) ^ 2 *
              (Real.sqrt P.Hmax + 2 * Real.sqrt P.hStar)) := by
      rw [← hgamma1_eq, hsq_eq]
      ring
    rw [hprod_eq] at hg1
    rw [P.constC_def, one_div, mul_comm, ← div_eq_mul_inv,
      div_lt_iff₀ (mul_pos P.mu_pos (Real.sqrt_pos.2 (mul_pos hδ P.g_pos)))]
    linarith [hg1]
  · rcases lt_max_iff.1 hg23 with hg2 | hg3
    · refine lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
      rw [P.boundP1_def, ← lt_sub_iff_add_lt', Real.sqrt_lt' P.sub_hStar_pos]
      rw [P.gamma2_def] at hg2
      have hsq_eq : Real.sqrt (δ * P.g * P.hStar) = Real.sqrt δ * Real.sqrt (P.g * P.hStar) := by
        rw [mul_assoc, Real.sqrt_mul hδ.le _]
      rw [hsq_eq] at hg2
      have hprod_eq :
          (2 * P.μ * (Real.sqrt δ * Real.sqrt (P.g * P.hStar)) / 3) * (P.Hmax - P.hStar) *
              (3 * P.μ * Real.sqrt δ * (P.Hmax - P.hStar) /
                (4 * P.m * (1 + δ) * Real.sqrt (P.g * P.hStar))) =
            P.μ ^ 2 * δ * (P.Hmax - P.hStar) ^ 2 / (2 * P.m * (1 + δ)) := by
        have hsq_gh : Real.sqrt (P.g * P.hStar) ≠ 0 :=
          (Real.sqrt_pos.2 (mul_pos P.g_pos P.hStar_pos)).ne'
        have hsq_d : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
        have h1δ : 1 + δ ≠ 0 := by linarith
        field_simp [P.m_pos.ne', hsq_gh, h1δ]
        nlinarith [hsq_d]
      rw [hprod_eq] at hg2
      have hden1 : 0 < 2 * P.m * (1 + δ) := by have := P.m_pos; positivity
      have hden2 : 0 < δ * P.μ ^ 2 := mul_pos hδ (sq_pos_of_pos P.mu_pos)
      have h2' : s * (2 * P.m * (1 + δ)) < P.μ ^ 2 * δ * (P.Hmax - P.hStar) ^ 2 :=
        (lt_div_iff₀ hden1).1 hg2
      rw [div_lt_iff₀ hden2]
      linarith [h2']
    · refine lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
      rw [P.boundP2_def, ← lt_sub_iff_add_lt', Real.sqrt_lt' P.sub_hStar_pos]
      rw [P.gamma3_def] at hg3
      have hden_pos : 0 < 2 * P.μ * Real.sqrt (δ * P.g * P.hStar) * (P.Hmax - P.hStar) := by
        have := P.sub_hStar_pos; positivity
      have hprod_eq :
          (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) *
              (3 * P.σ * (δ + 1) * (Real.sqrt (P.L ^ 2 + (P.Hmax - P.hStar) ^ 2) - P.L) /
                (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) * (P.Hmax - P.hStar))) =
            P.σ * (δ + 1) * (Real.sqrt (P.L ^ 2 + (P.Hmax - P.hStar) ^ 2) - P.L) := by
        have h1δ : δ + 1 ≠ 0 := by linarith
        field_simp [hden_pos.ne', P.sub_hStar_pos.ne']
      rw [hprod_eq] at hg3
      have hσ_pos : 0 < P.σ * (δ + 1) := mul_pos P.sigma_pos (by linarith)
      have hdiv :
          s / (P.σ * (δ + 1)) < Real.sqrt (P.L ^ 2 + (P.Hmax - P.hStar) ^ 2) - P.L :=
        (div_lt_iff₀' hσ_pos).2 hg3
      have hsum :
          s / (P.σ * (δ + 1)) + P.L < Real.sqrt (P.L ^ 2 + (P.Hmax - P.hStar) ^ 2) := by
        linarith
      have hsum_nn : 0 ≤ s / (P.σ * (δ + 1)) + P.L :=
        add_nonneg (div_nonneg hs hσ_pos.le) P.L_pos.le
      have hsq_lt :
          (s / (P.σ * (δ + 1)) + P.L) ^ 2 <
            Real.sqrt (P.L ^ 2 + (P.Hmax - P.hStar) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hsum hsum_nn (by norm_num)
      rw [Real.sq_sqrt (by positivity)] at hsq_lt
      linarith [hsq_lt]

/-- **Spill-free height enclosure `(27)`**: if `(ξ, w, h, v) ∈ S` and `V(ξ, w, h, v) < R`, then
`0 < Q₁(V) ≤ h(x) ≤ Q₂(V) < Hmax` for all `x ∈ [0, L]`. -/
theorem state_bounds_of_lt_radius {P : TankParameters} {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v)
    (hV : P.lyapV q k δ ξ w h v < P.radius δ) {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    0 < P.boundQ1 δ (P.lyapV q k δ ξ w h v) ∧
      P.boundQ1 δ (P.lyapV q k δ ξ w h v) ≤ h x ∧
      h x ≤ P.boundQ2 δ (P.lyapV q k δ ξ w h v) ∧
      P.boundQ2 δ (P.lyapV q k δ ξ w h v) < P.Hmax := by
  have hV_nn : 0 ≤ P.lyapV q k δ ξ w h v := P.lyapV_nonneg hq hδ.le hs
  have hQ1 : 0 < P.boundQ1 δ (P.lyapV q k δ ξ w h v) :=
    P.remark1_boundQ1_pos hδ hV_nn (hV.trans_le (P.radius_le_max_thetas hδ))
  obtain ⟨hlo, hhi⟩ := P.lemma1_bounds (k := k) hq hδ hs hx
  have hQ2 : P.boundQ2 δ (P.lyapV q k δ ξ w h v) < P.Hmax :=
    P.boundQ2_lt_Hmax_of_lt_radius hδ hV_nn hV
  exact ⟨hQ1, hlo, hhi, hQ2⟩

/-- Any state in `S` with `V < R` belongs to the spill-free state space `X`. -/
theorem memX_of_lt_radius {P : TankParameters} {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v)
    (hV : P.lyapV q k δ ξ w h v < P.radius δ) :
    P.MemX ξ w h v := by
  refine (P.memX_def).2 ⟨hs, fun x hx ↦ ?_⟩
  obtain ⟨_, _, hhi, hQ2⟩ := P.state_bounds_of_lt_radius hq hδ hs hV hx
  exact hhi.trans_lt hQ2

/-- **Sublevel state-space inclusion `(30)`**: `X_V(r) ⊆ X` for all `r ∈ [0, R)`. -/
theorem memX_of_memXV {P : TankParameters} {q k δ r : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hr : r < P.radius δ) {ξ w : ℝ} {h v : ℝ → ℝ} (hxv : P.MemXV q k δ r ξ w h v) :
    P.MemX ξ w h v :=
  P.memX_of_lt_radius hq hδ (memXV_memS hxv) ((memXV_lyapV_le hxv).trans_lt hr)

/-- Quadratic coefficient `C₁` in Proposition 1. -/
def prop1C1 (P : TankParameters) (q k δ ε : ℝ) : ℝ :=
  max (P.μ ^ 2 / (P.hStar - ε * Real.sqrt P.L))
    (max ((δ + 1) / 2 * P.g) (max ((δ + 2) * P.Hmax / 2) (max q (3 * q * k ^ 2 / 2))))

/-- Unfolding identity for `TankParameters.prop1C1`. -/
theorem prop1C1_def (P : TankParameters) (q k δ ε : ℝ) :
    P.prop1C1 q k δ ε =
      max (P.μ ^ 2 / (P.hStar - ε * Real.sqrt P.L))
        (max ((δ + 1) / 2 * P.g) (max ((δ + 2) * P.Hmax / 2) (max q (3 * q * k ^ 2 / 2)))) :=
  rfl

/-- Linear coefficient `C₂ = σ (δ + 1) √L` in Proposition 1. -/
def prop1C2 (P : TankParameters) (δ : ℝ) : ℝ := P.σ * (δ + 1) * Real.sqrt P.L

/-- Unfolding identity for `TankParameters.prop1C2`. -/
theorem prop1C2_def (P : TankParameters) (δ : ℝ) :
    P.prop1C2 δ = P.σ * (δ + 1) * Real.sqrt P.L := rfl

private lemma viscous_energy_le {P : TankParameters} {ξ w : ℝ} {h v : ℝ → ℝ}
    (hs : P.MemS ξ w h v) :
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) ≤
      (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
        P.μ ^ 2 * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) := by
  have hi_v := hs.intervalIntegrable_h_mul_v_sq
  have hi_inv_dh2 := hs.intervalIntegrable_inv_h_mul_deriv_h_sq
  have hi_phi := hs.intervalIntegrable_inv_h_mul_phi_sq
  have hrhs_eq :
      (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
        P.μ ^ 2 * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) =
      ∫ x in (0 : ℝ)..P.L, (h x * v x ^ 2 + P.μ ^ 2 * ((h x)⁻¹ * deriv h x ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi_v (hi_inv_dh2.const_mul _)]
  rw [← intervalIntegral.integral_const_mul, hrhs_eq]
  refine intervalIntegral.integral_mono_on P.L_pos.le (hi_phi.const_mul _)
    (hi_v.add (hi_inv_dh2.const_mul _)) fun x hx ↦ ?_
  have hpos := hs.h_pos x hx
  have hsq : (h x * v x + P.μ * deriv h x) ^ 2 ≤
      2 * (h x * v x) ^ 2 + 2 * (P.μ * deriv h x) ^ 2 := by
    nlinarith [sq_nonneg (h x * v x - P.μ * deriv h x)]
  calc (1 / 2 : ℝ) * ((h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2)
      ≤ (1 / 2 : ℝ) * ((h x)⁻¹ * (2 * (h x * v x) ^ 2 + 2 * (P.μ * deriv h x) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hpos.le))
          (by norm_num)
    _ = h x * v x ^ 2 + P.μ ^ 2 * ((h x)⁻¹ * deriv h x ^ 2) := by
        field_simp [hpos.ne']

private lemma prop1_pointwise_bounds {P : TankParameters} {ε ξ w : ℝ} {h v : ℝ → ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < min P.hStar (P.Hmax - P.hStar) / Real.sqrt P.L)
    (hs : P.MemS ξ w h v) (hnorm : tankNormX P.L 0 w (fun x ↦ h x - P.hEq x) v ≤ ε) :
    0 < P.hStar - ε * Real.sqrt P.L ∧
      (∫ x in (0 : ℝ)..P.L, |deriv h x| ≤
        Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2)) ∧
      ∀ x ∈ Icc 0 P.L, P.hStar - ε * Real.sqrt P.L ≤ h x ∧ h x ≤ P.Hmax := by
  have hsqL_pos : 0 < Real.sqrt P.L := Real.sqrt_pos.2 P.L_pos
  have hε_sqrt_lt : ε * Real.sqrt P.L < min P.hStar (P.Hmax - P.hStar) :=
    (lt_div_iff₀ hsqL_pos).1 hε_lt
  have hlow_pos : 0 < P.hStar - ε * Real.sqrt P.L := by
    linarith [hε_sqrt_lt.trans_le (min_le_left _ _)]
  have hhigh_lt : P.hStar + ε * Real.sqrt P.L < P.Hmax := by
    linarith [hε_sqrt_lt.trans_le (min_le_right _ _)]
  have hcs_dh : ∫ x in (0 : ℝ)..P.L, |deriv h x| ≤
      Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
    have hcs0 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun x ↦ |deriv h x|)
      P.L_pos.le (by simpa only [sq_abs] using hs.intervalIntegrable_deriv_h_sq)
    simpa only [sub_zero, sq_abs] using hcs0
  have hdh_sq_le_eps : ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 ≤ ε ^ 2 := by
    have hn_sq := pow_le_pow_left₀ (tankNormX_nonneg _ _ _ _ _) hnorm 2
    rw [tankNormX_sq P.L_pos.le, tankNormXSq_sub_hEq] at hn_sq
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 :=
      intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..P.L, v x ^ 2 :=
      intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
    linarith [sq_nonneg w, h1, h2]
  have hdh_sqrt_le : Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) ≤ ε :=
    Real.sqrt_le_iff.2 ⟨hε_pos.le, hdh_sq_le_eps⟩
  refine ⟨hlow_pos, hcs_dh, fun x hx ↦ ?_⟩
  have hdev := abs_h_sub_hStar_le_integral_abs_deriv hs hx
  have hbd : |h x - P.hStar| ≤ ε * Real.sqrt P.L :=
    hdev.trans (hcs_dh.trans (by
      calc Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2)
          ≤ Real.sqrt P.L * ε := mul_le_mul_of_nonneg_left hdh_sqrt_le hsqL_pos.le
        _ = ε * Real.sqrt P.L := mul_comm _ _))
  rw [abs_le] at hbd
  exact ⟨by linarith [hbd.1], by linarith [hbd.2, hhigh_lt]⟩

private lemma prop1_step_bound {P : TankParameters} {q k δ ε : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hε_pos : 0 < ε) (hε_lt : ε < min P.hStar (P.Hmax - P.hStar) / Real.sqrt P.L)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v)
    (hnorm : tankNormX P.L 0 w (fun x ↦ h x - P.hEq x) v ≤ ε) :
    P.lyapV q k δ ξ w h v ≤
      ((δ + 2) * P.Hmax / 2) * (∫ x in (0 : ℝ)..P.L, v x ^ 2) +
        q * w ^ 2 + (3 * q * k ^ 2 / 2) * ξ ^ 2 +
        (P.μ ^ 2 / (P.hStar - ε * Real.sqrt P.L)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
        ((δ + 1) / 2 * P.g) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
        P.prop1C2 δ * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
  obtain ⟨hlow_pos, hcs_dh, hpt⟩ := prop1_pointwise_bounds hε_pos hε_lt hs hnorm
  have hi_v := hs.intervalIntegrable_h_mul_v_sq
  have hi_v2 : IntervalIntegrable (fun x ↦ v x ^ 2) volume 0 P.L :=
    (hs.v_cont.pow 2).intervalIntegrable_of_Icc P.L_pos.le
  have hi_dh2 := hs.intervalIntegrable_deriv_h_sq
  have hi_inv_dh2 := hs.intervalIntegrable_inv_h_mul_deriv_h_sq
  have h_visc_le := viscous_energy_le hs
  have h_kin_le :
      ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 ≤ P.Hmax * ∫ x in (0 : ℝ)..P.L, v x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on P.L_pos.le hi_v (hi_v2.const_mul _) fun x hx ↦
      mul_le_mul_of_nonneg_right (hpt x hx).2 (sq_nonneg _)
  have h_dh_inv_le :
      ∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2 ≤
        (P.hStar - ε * Real.sqrt P.L)⁻¹ * ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.L_pos.le hi_inv_dh2 (hi_dh2.const_mul _)
      fun x hx ↦ ?_
    have hinv : (h x)⁻¹ ≤ (P.hStar - ε * Real.sqrt P.L)⁻¹ :=
      (inv_le_inv₀ (hs.h_pos x hx) hlow_pos).2 (hpt x hx).1
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have h_st_le :
      ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1) ≤
        Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
    have h1 : ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1) ≤
        ∫ x in (0 : ℝ)..P.L, |deriv h x| := by
      refine intervalIntegral.integral_mono_on P.L_pos.le
        hs.intervalIntegrable_sqrt_one_add_deriv_sq_sub_one hs.intervalIntegrable_deriv_h.norm
        fun x _ ↦ ?_
      have hsq : Real.sqrt (1 + deriv h x ^ 2) ≤ 1 + |deriv h x| := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [abs_nonneg (deriv h x), sq_abs (deriv h x)]
      linarith
    exact h1.trans hcs_dh
  have h_quad : (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2 ≤
      (3 * q * k ^ 2 / 2) * ξ ^ 2 + q * w ^ 2 := by
    have hwk : (w + k * ξ) ^ 2 ≤ 2 * w ^ 2 + 2 * (k * ξ) ^ 2 := by
      nlinarith [sq_nonneg (w - k * ξ)]
    have hmul := mul_le_mul_of_nonneg_left hwk (div_nonneg hq zero_le_two)
    linarith [hmul]
  rw [lyapV_split_eq P q k δ ξ w, prop1C2_def]
  have h_split_kin :
      (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) + (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) =
        ((δ + 2) / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) := by ring
  have h_kin_mul :
      ((δ + 2) / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) ≤
        ((δ + 2) * P.Hmax / 2) * (∫ x in (0 : ℝ)..P.L, v x ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left h_kin_le (by linarith : 0 ≤ (δ + 2) / 2)
    linarith [h2]
  have h_visc_mul :
      P.μ ^ 2 * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) ≤
        (P.μ ^ 2 / (P.hStar - ε * Real.sqrt P.L)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left h_dh_inv_le (sq_nonneg P.μ)
    simpa only [div_eq_mul_inv, mul_assoc] using h2
  have h_st_mul :
      (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) ≤
        P.σ * (δ + 1) * Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
    have h1d : 0 ≤ P.σ * (δ + 1) := mul_nonneg P.sigma_pos.le (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h_st_le h1d
    linarith [h2]
  have h_g_eq : ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) =
      ((δ + 1) / 2 * P.g) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) := by ring
  linarith [h_visc_le, h_split_kin, h_kin_mul, h_visc_mul, h_st_mul, h_quad, h_g_eq]

/-- **Proposition 1 (`proposition1`, `(31)`)**: If `(ξ, w, h, v) ∈ S` satisfies
`‖(0, w, h - h* χ_{[0, L]}, v)‖_X ≤ ε < min (h*, Hmax - h*) / √L`, then
`V(ξ, w, h, v) ≤ C₁ ‖(ξ, w, h - h* χ_{[0, L]}, v)‖_X² + C₂ ‖(ξ, w, h - h* χ_{[0, L]}, v)‖_X`. -/
theorem proposition1_lyapV_le {P : TankParameters} {q k δ ε : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hε_pos : 0 < ε) (hε_lt : ε < min P.hStar (P.Hmax - P.hStar) / Real.sqrt P.L)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v)
    (hnorm : tankNormX P.L 0 w (fun x ↦ h x - P.hEq x) v ≤ ε) :
    P.lyapV q k δ ξ w h v ≤
      P.prop1C1 q k δ ε * tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v ^ 2 +
        P.prop1C2 δ * tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v := by
  have hV_step := prop1_step_bound (k := k) hq hδ hε_pos hε_lt hs hnorm
  set N := tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v
  set C1 := P.prop1C1 q k δ ε
  have hC1_def := P.prop1C1_def q k δ ε
  have hN_sq : N ^ 2 = ξ ^ 2 + w ^ 2 + (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
      (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) + (∫ x in (0 : ℝ)..P.L, v x ^ 2) := by
    dsimp only [N]
    rw [tankNormX_sq P.L_pos.le, tankNormXSq_sub_hEq]
  have hdh_le_N : Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) ≤ N := by
    refine Real.sqrt_le_iff.2 ⟨tankNormX_nonneg _ _ _ _ _, ?_⟩
    rw [hN_sq]
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 :=
      intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..P.L, v x ^ 2 :=
      intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
    linarith [sq_nonneg ξ, sq_nonneg w, h1, h2]
  have hc_dh : P.μ ^ 2 / (P.hStar - ε * Real.sqrt P.L) ≤ C1 := by
    dsimp only [C1]; rw [hC1_def]; exact le_max_left _ _
  have hc_h : (δ + 1) / 2 * P.g ≤ C1 := by
    dsimp only [C1]; rw [hC1_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hc_v : (δ + 2) * P.Hmax / 2 ≤ C1 := by
    dsimp only [C1]; rw [hC1_def]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc_w : q ≤ C1 := by
    dsimp only [C1]; rw [hC1_def]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hc_xi : 3 * q * k ^ 2 / 2 ≤ C1 := by
    dsimp only [C1]; rw [hC1_def]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h_nn_v : 0 ≤ ∫ x in (0 : ℝ)..P.L, v x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have h_nn_dh : 0 ≤ ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have h_nn_h : 0 ≤ ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have hC2_nn : 0 ≤ P.prop1C2 δ := by
    rw [prop1C2_def]
    exact mul_nonneg (mul_nonneg P.sigma_pos.le (by linarith)) (Real.sqrt_nonneg _)
  calc P.lyapV q k δ ξ w h v
      ≤ ((δ + 2) * P.Hmax / 2) * (∫ x in (0 : ℝ)..P.L, v x ^ 2) +
          q * w ^ 2 + (3 * q * k ^ 2 / 2) * ξ ^ 2 +
          (P.μ ^ 2 / (P.hStar - ε * Real.sqrt P.L)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
          ((δ + 1) / 2 * P.g) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
          P.prop1C2 δ * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := hV_step
    _ ≤ C1 * (∫ x in (0 : ℝ)..P.L, v x ^ 2) +
          C1 * w ^ 2 + C1 * ξ ^ 2 +
          C1 * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
          C1 * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
          P.prop1C2 δ * N := by
        have hv1 := mul_le_mul_of_nonneg_right hc_v h_nn_v
        have hw1 := mul_le_mul_of_nonneg_right hc_w (sq_nonneg w)
        have hxi1 := mul_le_mul_of_nonneg_right hc_xi (sq_nonneg ξ)
        have hdh1 := mul_le_mul_of_nonneg_right hc_dh h_nn_dh
        have hh1 := mul_le_mul_of_nonneg_right hc_h h_nn_h
        have hlin := mul_le_mul_of_nonneg_left hdh_le_N hC2_nn
        linarith [hv1, hw1, hxi1, hdh1, hh1, hlin]
    _ = C1 * N ^ 2 + P.prop1C2 δ * N := by rw [hN_sq]; ring

/-- **Neighbourhood inclusion in `X_V(r)` (`main.tex` lines 317, 371)**: For any `q ≥ 0`, `δ ≥ 0`,
and `r > 0`, the sublevel set `X_V(r)` contains an `X`-ball of radius `ρ > 0` around the
equilibrium `(0, 0, h* χ_{[0, L]}, 0)` intersected with `S`. -/
theorem exists_ball_subset_memXV {P : TankParameters} {q k δ r : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hr : 0 < r) :
    ∃ ρ > 0, ∀ {ξ w : ℝ} {h v : ℝ → ℝ}, P.MemS ξ w h v →
      tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v ≤ ρ → P.MemXV q k δ r ξ w h v := by
  have hmin_pos : 0 < min P.hStar (P.Hmax - P.hStar) := lt_min P.hStar_pos P.sub_hStar_pos
  have hsqL_pos : 0 < Real.sqrt P.L := Real.sqrt_pos.2 P.L_pos
  let ε : ℝ := min P.hStar (P.Hmax - P.hStar) / (2 * Real.sqrt P.L)
  have hε_pos : 0 < ε := div_pos hmin_pos (mul_pos zero_lt_two hsqL_pos)
  have hε_lt : ε < min P.hStar (P.Hmax - P.hStar) / Real.sqrt P.L := by
    have hdiv_pos : 0 < min P.hStar (P.Hmax - P.hStar) / Real.sqrt P.L :=
      div_pos hmin_pos hsqL_pos
    have hε_eq : ε = (min P.hStar (P.Hmax - P.hStar) / Real.sqrt P.L) / 2 := by
      dsimp only [ε]
      ring
    linarith
  let C1 : ℝ := P.prop1C1 q k δ ε
  let C2 : ℝ := P.prop1C2 δ
  have hC1_nn : 0 ≤ C1 := by
    dsimp only [C1]
    rw [P.prop1C1_def]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    have := P.g_pos
    positivity
  have hC2_nn : 0 ≤ C2 := by
    dsimp only [C2]
    rw [P.prop1C2_def]
    have := P.sigma_pos
    positivity
  have hden_pos : 0 < C1 + C2 + 1 := by linarith
  let ρ : ℝ := min ε (min 1 (r / (C1 + C2 + 1)))
  refine ⟨ρ, lt_min hε_pos (lt_min zero_lt_one (div_pos hr hden_pos)), ?_⟩
  intro ξ w h v hs hnorm
  set N : ℝ := tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v
  have hN_nn : 0 ≤ N := tankNormX_nonneg _ _ _ _ _
  have hN_eps : N ≤ ε := hnorm.trans (min_le_left _ _)
  have hN_one : N ≤ 1 := hnorm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hN_r : N ≤ r / (C1 + C2 + 1) := hnorm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnorm0 : tankNormX P.L 0 w (fun x ↦ h x - P.hEq x) v ≤ ε := by
    have hsq_le :
        tankNormXSq P.L 0 w (fun x ↦ h x - P.hEq x) v ≤
          tankNormXSq P.L ξ w (fun x ↦ h x - P.hEq x) v := by
      rw [tankNormXSq_def, tankNormXSq_def]
      linarith [sq_nonneg ξ]
    exact (Real.sqrt_le_sqrt hsq_le).trans hN_eps
  have hV_le : P.lyapV q k δ ξ w h v ≤ r := by
    have hprop := P.proposition1_lyapV_le (k := k) hq hδ hε_pos hε_lt hs hnorm0
    have hN_sq : N ^ 2 ≤ N := by nlinarith
    have hquad : C1 * N ^ 2 ≤ C1 * N := mul_le_mul_of_nonneg_left hN_sq hC1_nn
    have hlin : C1 * N + C2 * N ≤ (C1 + C2 + 1) * N := by linarith
    have hr_le : (C1 + C2 + 1) * N ≤ r := (le_div_iff₀' hden_pos).1 hN_r
    linarith
  exact ⟨hs, hV_le⟩

/-- Subtraction compatibility for `TankParameters.toTankAmbient`. -/
theorem toTankAmbient_sub (P : TankParameters) (ξ₁ w₁ ξ₂ w₂ : ℝ) (h₁ v₁ h₂ v₂ : ℝ → ℝ)
    (hh₁ : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h₁)
    (hv₁ : ContinuousOn v₁ (Icc 0 P.L))
    (hh₂ : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h₂)
    (hv₂ : ContinuousOn v₂ (Icc 0 P.L))
    (hh_sub : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] fun x ↦ h₁ x - h₂ x)
    (hv_sub : ContinuousOn (fun x ↦ v₁ x - v₂ x) (Icc 0 P.L)) :
    P.toTankAmbient ξ₁ w₁ h₁ v₁ hh₁ hv₁ - P.toTankAmbient ξ₂ w₂ h₂ v₂ hh₂ hv₂ =
      P.toTankAmbient (ξ₁ - ξ₂) (w₁ - w₂) (fun x ↦ h₁ x - h₂ x) (fun x ↦ v₁ x - v₂ x)
        hh_sub hv_sub := by
  rw [TankParameters.toTankAmbient_def, TankParameters.toTankAmbient_def,
    TankParameters.toTankAmbient_def, tankAmbientMk_def, tankAmbientMk_def, tankAmbientMk_def]
  simp only [← WithLp.toLp_sub, Prod.mk_sub_mk]
  congr 4
  · apply TauCeti.W1p.ext_value
    apply MeasureTheory.Lp.ext
    filter_upwards [TauCeti.W1p.value_sub_ae hh₁.choose hh₂.choose,
      hh₁.choose_spec, hh₂.choose_spec, hh_sub.choose_spec] with x hsub h1 h2 hs
    rw [hsub, Pi.sub_apply, h1, h2, hs]

/-- Metric distance in `TankAmbient P.L = ℝ² × H¹(0, L) × L²(0, L)` agrees with `tankNormX`. -/
theorem dist_toTankAmbient_eq_tankNormX (P : TankParameters) (ξ₁ w₁ ξ₂ w₂ : ℝ)
    (h₁ v₁ h₂ v₂ : ℝ → ℝ)
    (hc₁ : ContinuousOn h₁ (Icc 0 P.L))
    (hh₁ : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h₁)
    (hv₁ : ContinuousOn v₁ (Icc 0 P.L))
    (hc₂ : ContinuousOn h₂ (Icc 0 P.L))
    (hh₂ : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h₂)
    (hv₂ : ContinuousOn v₂ (Icc 0 P.L)) :
    dist (P.toTankAmbient ξ₁ w₁ h₁ v₁ hh₁ hv₁) (P.toTankAmbient ξ₂ w₂ h₂ v₂ hh₂ hv₂) =
      tankNormX P.L (ξ₁ - ξ₂) (w₁ - w₂) (fun x ↦ h₁ x - h₂ x) (fun x ↦ v₁ x - v₂ x) := by
  have hh_sub : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] fun x ↦ h₁ x - h₂ x := by
    refine ⟨hh₁.choose - hh₂.choose, ?_⟩
    filter_upwards [TauCeti.W1p.value_sub_ae hh₁.choose hh₂.choose,
      hh₁.choose_spec, hh₂.choose_spec] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rw [dist_eq_norm,
    P.toTankAmbient_sub ξ₁ w₁ ξ₂ w₂ h₁ v₁ h₂ v₂ hh₁ hv₁ hh₂ hv₂ hh_sub (hv₁.sub hv₂),
    P.norm_toTankAmbient_eq_tankNormX (ξ₁ - ξ₂) (w₁ - w₂) (fun x ↦ h₁ x - h₂ x)
      (fun x ↦ v₁ x - v₂ x) (hc₁.sub hc₂) hh_sub (hv₁.sub hv₂)]

/-- **Ambient metric-ball inclusion in `X_V(r)` (`main.tex` lines 317, 371)**: for `q ≥ 0`,
`δ ≥ 0`, and `r > 0`, every state `(ξ, w, h, v) ∈ S` within `TankAmbient`-distance `ρ` of the
equilibrium `(0, 0, h* χ_{[0, L]}, 0)` lies in `X_V(r)`. -/
theorem exists_ambient_ball_subset_memXV {P : TankParameters} {q k δ r : ℝ}
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hr : 0 < r) :
    ∃ ρ > 0, ∀ {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v),
      dist (P.toTankAmbient ξ w h v hs.h_w1p hs.v_cont)
        (P.toTankAmbient 0 0 P.hEq 0 P.equilibrium_memS.h_w1p P.equilibrium_memS.v_cont) ≤ ρ →
        P.MemXV q k δ r ξ w h v := by
  obtain ⟨ρ, hρ_pos, hball⟩ := P.exists_ball_subset_memXV (k := k) hq hδ hr
  refine ⟨ρ, hρ_pos, fun {ξ w h v} hs hdist ↦ ?_⟩
  rw [P.dist_toTankAmbient_eq_tankNormX ξ w 0 0 h v P.hEq 0 hs.h_cont hs.h_w1p hs.v_cont
    P.equilibrium_memS.h_cont P.equilibrium_memS.h_w1p P.equilibrium_memS.v_cont] at hdist
  have hnorm_eq :
      tankNormX P.L (ξ - 0) (w - 0) (fun x ↦ h x - P.hEq x) (fun x ↦ v x - (0 : ℝ → ℝ) x) =
        tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v := by
    simp only [sub_zero, Pi.zero_apply]
  rw [hnorm_eq] at hdist
  exact hball hs hdist

end StateBounds

end TankParameters

end Papers.arxiv_2301_01688
