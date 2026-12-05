module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, Onur Baysal, Alexandre
   Kawano, "Reconstruction of shear force in Atomic Force Microscopy from measured displacement
   of the cone-shaped cantilever tip", arXiv:2306.03037 (v1), https://arxiv.org/abs/2306.03037.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03037.AprioriEstimates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Theorem 1 and Corollary 1: Energy and Tip Trace Estimates

Formalizes Theorem 1 and Corollary 1 in Section 3 of Hasanov, Baysal, and Kawano
(`arXiv:2306.03037v1`).

## Main declarations

* `Papers.arxiv_2306_03037.WeakBeamSolution.apriori_bending_sup_bound`: first estimate of
  Theorem 1, bounding `sup_{t ∈ [0, T]} ‖u_{xx}(·, t)‖²_{L²(0, ℓ)}`.
* `Papers.arxiv_2306_03037.WeakBeamSolution.apriori_bending_L2_bound`: second estimate of
  Theorem 1, bounding `‖u_{xx}‖²_{L²(0, T; L²(0, ℓ))}`.
* `Papers.arxiv_2306_03037.WeakBeamSolution.apriori_vel_L2_bound`: third estimate of
  Theorem 1, bounding `‖u_t‖²_{L²(0, T; L²(0, ℓ))}`.
* `Papers.arxiv_2306_03037.WeakBeamSolution.apriori_vel_sup_bound`: supplementary
  pointwise-in-time `L^∞(0, T; L^2(0, ℓ))` velocity bound derived from `\label{14}` (line 279),
  bounding `sup_{t ∈ [0, T]} ‖u_t(·, t)‖²_{L²(0, ℓ)}`.
* `Papers.arxiv_2306_03037.WeakBeamSolution.apriori_bendRate_L2_bound`: fourth estimate of
  Theorem 1, bounding `‖u_{xxt}‖²_{L²(0, T; L²(0, ℓ))}`.
* `Papers.arxiv_2306_03037.WeakBeamSolution.theorem1_apriori_estimates`: bundled Theorem 1.
* `Papers.arxiv_2306_03037.WeakBeamSolution.corollary1_tipDisp_H1_bound` (and supplementary
  small-`T` bound `corollary1_tipDisp_H1_bound_scaled`): Corollary 1 bounding `‖u(ℓ, ·;
  g)‖²_{H¹(0, T)}` for all `T > 0`.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`, Section 3):
  * Theorem 1: `apriori_bending_sup_bound`,
    `apriori_bending_L2_bound`, `apriori_vel_L2_bound`, `apriori_bendRate_L2_bound`,
    `theorem1_apriori_estimates`.
  * Main integral inequality consequence (`\label{14}`, line 279): `apriori_vel_sup_bound`
    (supplementary pointwise-in-time `L^∞(0, T; L^2(0, ℓ))` velocity bound).
  * Corollary 1: `corollary1_tipDisp_L2_bound`,
    `corollary1_tipVel_L2_bound`, `corollary1_tipDisp_H1_bound` (and supplementary small-`T`
    bounds `corollary1_tipDisp_L2_bound_scaled`, `corollary1_tipDisp_H1_bound_scaled`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Real Topology

section Theorem1AndCorollary1

private lemma integrableOn_lp_sq_interval {a b : ℝ}
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x ↦ f x ^ 2) (Ioo a b) volume := by
  have h : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma intervalIntegrable_eval_sq_sub {T : ℝ} {hT : 0 < T} (w : H1ZeroTime T hT)
    (s : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ w.eval (projIcc 0 T hT.le τ) ^ 2) volume 0 s :=
  (((TauCeti.W1p.intervalRepresentativeL (p := 2) hT (w : H1Time T)).continuous.comp
    continuous_projIcc).pow 2).intervalIntegrable 0 s

private lemma viscousRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * u.vel s x ^ 2 := by
  rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
  refine integral_nonneg_of_ae ?_
  filter_upwards [beam.hμ_bounds] with x hx
  exact mul_nonneg (beam.hμ₀.trans hx.1) (sq_nonneg _)

private lemma kelvinVoigtRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * u.bendRate s x ^ 2 := by
  rw [intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo]
  refine integral_nonneg_of_ae ?_
  filter_upwards [beam.hκ_bounds] with x hx
  exact mul_nonneg (beam.hκ₀.le.trans hx.1) (sq_nonneg _)

private lemma integral_viscousRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ τ in (0 : ℝ)..s.1,
      ∫ x in (0 : ℝ)..beam.ℓ,
        beam.μ x * u.vel (projIcc 0 beam.T beam.hT.le τ) x ^ 2 :=
  intervalIntegral.integral_nonneg s.2.1 fun _ _ ↦ viscousRate_nonneg u _

private lemma integral_kelvinVoigtRate_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (s : Icc 0 beam.T) :
    0 ≤ ∫ τ in (0 : ℝ)..s.1,
      ∫ x in (0 : ℝ)..beam.ℓ,
        beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2 :=
  intervalIntegral.integral_nonneg s.2.1 fun _ _ ↦ kelvinVoigtRate_nonneg u _

private lemma baseFactor_nonneg (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) :
    0 ≤ beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
      ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  have h0 := beam.constC0Sq_pos
  have hθ := beam.tipMomentCoeffSq_nonneg
  have hgi : 0 ≤ ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 :=
    intervalIntegral.integral_nonneg beam.hT.le fun _ _ ↦ sq_nonneg _
  positivity

/-- First estimate of Theorem 1 (`\label{11}`, first bound):
`sup_{t ∈ [0, T]} ∫_0^ℓ u_{xx}²(x, t) dx ≤ C_1² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.apriori_bending_sup_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T) :
    ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2 ≤
      beam.constC1Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  have hg := u.gronwall_bending_bound t
  have hbase_nn := baseFactor_nonneg beam g
  have hexp : Real.exp t.1 ≤ beam.constCeSq := Real.exp_le_exp.2 t.2.2
  calc
    ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2 ≤
        beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
          (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) * Real.exp t.1 := hg
    _ ≤ beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
          (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) * beam.constCeSq :=
        mul_le_mul_of_nonneg_left hexp hbase_nn
    _ = beam.constC1Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
        rw [CantileverBeam.constC1Sq_def]
        ring

private lemma apriori_bending_L2_exp_sub_one {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ,
        (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 ≤
      beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
        (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) * (beam.constCeSq - 1) := by
  set B : ℝ := beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
    ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2) volume 0 beam.T :=
    (u.continuous_bendingEnergy.comp continuous_projIcc).intervalIntegrable 0 beam.T
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ B * Real.exp t) volume 0 beam.T :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 beam.T
  have hmono : ∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ,
        (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 ≤
      ∫ t in (0 : ℝ)..beam.T, B * Real.exp t := by
    refine intervalIntegral.integral_mono_on beam.hT.le hint_lhs hint_rhs fun t ht ↦ ?_
    simpa only [projIcc_of_mem beam.hT.le ht] using u.gronwall_bending_bound ⟨t, ht⟩
  have hexp_int : ∫ t in (0 : ℝ)..beam.T, B * Real.exp t = B * (beam.constCeSq - 1) := by
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    rfl
  linarith

/-- Second estimate of Theorem 1 (`\label{11}`, second bound):
`∫_0^T ∫_0^ℓ u_{xx}²(x, t) dx dt ≤ C_2² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.apriori_bending_L2_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ,
        (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 ≤
      beam.constC2Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  set B : ℝ := beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
    ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2
  have hB_nn : 0 ≤ B := baseFactor_nonneg beam g
  have hsub := apriori_bending_L2_exp_sub_one u
  calc
    ∫ t in (0 : ℝ)..beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 ≤
        B * (beam.constCeSq - 1) := hsub
    _ ≤ B * (1 + beam.constCeSq) :=
        mul_le_mul_of_nonneg_left (by linarith) hB_nn
    _ = beam.constC2Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
        dsimp only [B]
        rw [CantileverBeam.constC2Sq_def]
        ring

private lemma main_rhs_le_constC2Sq {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T) :
    (beam.r₀ / 2) * (∫ τ in (0 : ℝ)..t.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) +
      (beam.r₀ / 2) * beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
        (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) ≤
    (beam.r₀ / 2) * beam.constC2Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  set B : ℝ := beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
    ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2
  have hB_nn : 0 ≤ B := baseFactor_nonneg beam g
  have hint_bend : IntervalIntegrable
      (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) volume 0 beam.T :=
    (u.continuous_bendingEnergy.comp continuous_projIcc).intervalIntegrable 0 beam.T
  have hsub_le : ∫ τ in (0 : ℝ)..t.1,
      ∫ x in (0 : ℝ)..beam.ℓ,
        (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2 ≤
      ∫ τ in (0 : ℝ)..beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2 := by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le beam.hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le).1 hint_bend)
      (Eventually.of_forall fun _ ↦
        intervalIntegral.integral_nonneg beam.hℓ.le fun _ _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hmem ↦ Ioo_subset_Ioo_right t.2.2 hmem)
  have hL2 := apriori_bending_L2_exp_sub_one u
  have hhalf_nn : 0 ≤ beam.r₀ / 2 := (half_pos beam.hr₀).le
  have hstep1 :
      (beam.r₀ / 2) * (∫ τ in (0 : ℝ)..t.1,
          ∫ x in (0 : ℝ)..beam.ℓ,
            (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) ≤
        (beam.r₀ / 2) * (B * (beam.constCeSq - 1)) :=
    mul_le_mul_of_nonneg_left (hsub_le.trans hL2) hhalf_nn
  have hstep2 : (beam.r₀ / 2) * (B * beam.constCeSq) ≤
      (beam.r₀ / 2) * (B * (1 + beam.constCeSq)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB_nn) hhalf_nn
  have halg2 : (beam.r₀ / 2) * (B * (1 + beam.constCeSq)) =
      (beam.r₀ / 2) * beam.constC2Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
    dsimp only [B]
    rw [CantileverBeam.constC2Sq_def]
    ring
  linarith

/-- Supplementary pointwise-in-time `L^∞(0, T; L^2(0, ℓ))` velocity bound derived from the main
integral inequality (`\label{14}`, Section 3, line 279):
`sup_{t ∈ [0, T]} ∫_0^ℓ u_t²(x, t) dx ≤ (r_0 / (2 ρ_0)) C_2² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.apriori_vel_sup_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) (t : Icc 0 beam.T) :
    ∫ x in (0 : ℝ)..beam.ℓ, u.vel t x ^ 2 ≤
      (beam.r₀ / (2 * beam.ρ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  have hmain := u.main_integral_inequality t
  have hcurv_nn : 0 ≤ (beam.r₀ / 2) *
      ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2 :=
    mul_nonneg (half_pos beam.hr₀).le
      (intervalIntegral.integral_nonneg beam.hℓ.le fun _ _ ↦ sq_nonneg _)
  have hμ_nn := integral_viscousRate_nonneg u t
  have hκ_nn := integral_kelvinVoigtRate_nonneg u t
  have hrhs := main_rhs_le_constC2Sq u t
  have hρ_mul : beam.ρ₀ * (∫ x in (0 : ℝ)..beam.ℓ, u.vel t x ^ 2) ≤
      beam.ρ₀ * ((beam.r₀ / (2 * beam.ρ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) := by
    have hρ₀ := beam.hρ₀
    have halg : beam.ρ₀ * ((beam.r₀ / (2 * beam.ρ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) =
        (beam.r₀ / 2) * beam.constC2Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
      field_simp
    linarith
  exact le_of_mul_le_mul_left hρ_mul beam.hρ₀

/-- Third estimate of Theorem 1 (`\label{11}`, third bound, `AH-OB-AK-AFM2023.tex:209`):
`∫_0^T ∫_0^ℓ u_t²(x, t) dx dt ≤ (r_0 / (2 ρ_0)) C_2² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.apriori_vel_L2_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ,
        u.vel (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
      (beam.r₀ / (2 * beam.ρ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  set B : ℝ := beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
    ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2
  have hpt : ∀ t ∈ Icc (0 : ℝ) beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ, u.vel (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
        (beam.r₀ / (2 * beam.ρ₀)) * B * Real.exp t := by
    intro t ht
    let s : Icc 0 beam.T := ⟨t, ht⟩
    rw [projIcc_of_mem beam.hT.le ht]
    change ∫ x in (0 : ℝ)..beam.ℓ, u.vel s x ^ 2 ≤
      (beam.r₀ / (2 * beam.ρ₀)) * B * Real.exp s.1
    have hint_lhs : IntervalIntegrable
        (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) volume 0 s.1 :=
      (u.continuous_bendingEnergy.comp continuous_projIcc).intervalIntegrable 0 s.1
    have hint_rhs : IntervalIntegrable (fun τ : ℝ ↦ B * Real.exp τ) volume 0 s.1 :=
      (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 s.1
    have hbend_sub : ∫ τ in (0 : ℝ)..s.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2 ≤
        B * (Real.exp s.1 - 1) := by
      have hmono : ∫ τ in (0 : ℝ)..s.1,
          ∫ x in (0 : ℝ)..beam.ℓ,
            (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2 ≤
          ∫ τ in (0 : ℝ)..s.1, B * Real.exp τ := by
        refine intervalIntegral.integral_mono_on s.2.1 hint_lhs hint_rhs fun τ hτ ↦ ?_
        have hτT : τ ∈ Icc (0 : ℝ) beam.T := ⟨hτ.1, hτ.2.trans s.2.2⟩
        simpa only [projIcc_of_mem beam.hT.le hτT] using u.gronwall_bending_bound ⟨τ, hτT⟩
      have hexp_int : ∫ τ in (0 : ℝ)..s.1, B * Real.exp τ = B * (Real.exp s.1 - 1) := by
        rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
      linarith
    have hmain := u.main_integral_inequality s
    have hcurv_nn : 0 ≤ (beam.r₀ / 2) *
        ∫ x in (0 : ℝ)..beam.ℓ, (u.disp s).curvature x ^ 2 :=
      mul_nonneg (half_pos beam.hr₀).le
        (intervalIntegral.integral_nonneg beam.hℓ.le fun _ _ ↦ sq_nonneg _)
    have hμ_nn := integral_viscousRate_nonneg u s
    have hκ_nn := integral_kelvinVoigtRate_nonneg u s
    have hhalf_nn : 0 ≤ beam.r₀ / 2 := (half_pos beam.hr₀).le
    have hbend_mul : (beam.r₀ / 2) * (∫ τ in (0 : ℝ)..s.1,
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le τ)).curvature x ^ 2) ≤
        (beam.r₀ / 2) * (B * (Real.exp s.1 - 1)) :=
      mul_le_mul_of_nonneg_left hbend_sub hhalf_nn
    have hρ_mul : beam.ρ₀ * (∫ x in (0 : ℝ)..beam.ℓ, u.vel s x ^ 2) ≤
        beam.ρ₀ * ((beam.r₀ / (2 * beam.ρ₀)) * B * Real.exp s.1) := by
      have hρ₀ := beam.hρ₀
      have halg2 : beam.ρ₀ * ((beam.r₀ / (2 * beam.ρ₀)) * B * Real.exp s.1) =
          (beam.r₀ / 2) * (B * (Real.exp s.1 - 1)) + (beam.r₀ / 2) * B := by
        field_simp
        ring
      linarith
    exact le_of_mul_le_mul_left hρ_mul beam.hρ₀
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        u.vel (projIcc 0 beam.T beam.hT.le t) x ^ 2) volume 0 beam.T :=
    (u.continuous_velEnergy.comp continuous_projIcc).intervalIntegrable 0 beam.T
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (beam.r₀ / (2 * beam.ρ₀)) * B * Real.exp t) volume 0 beam.T :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 beam.T
  have hmono : ∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ,
        u.vel (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
      ∫ t in (0 : ℝ)..beam.T, (beam.r₀ / (2 * beam.ρ₀)) * B * Real.exp t :=
    intervalIntegral.integral_mono_on beam.hT.le hint_lhs hint_rhs hpt
  have hexp_int : ∫ t in (0 : ℝ)..beam.T, (beam.r₀ / (2 * beam.ρ₀)) * B * Real.exp t =
      (beam.r₀ / (2 * beam.ρ₀)) * B * (beam.constCeSq - 1) := by
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    rfl
  have hcoeff_nn : 0 ≤ (beam.r₀ / (2 * beam.ρ₀)) * B := by
    have hr₀ := beam.hr₀
    have hρ₀ := beam.hρ₀
    have hB_nn : 0 ≤ B := baseFactor_nonneg beam g
    positivity
  calc
    ∫ t in (0 : ℝ)..beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ,
          u.vel (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
        (beam.r₀ / (2 * beam.ρ₀)) * B * (beam.constCeSq - 1) := by linarith
    _ ≤ (beam.r₀ / (2 * beam.ρ₀)) * B * (1 + beam.constCeSq) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
    _ = (beam.r₀ / (2 * beam.ρ₀)) * beam.constC2Sq *
          ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
        dsimp only [B]
        rw [CantileverBeam.constC2Sq_def]
        ring

/-- Fourth estimate of Theorem 1 (`\label{11}`, fourth bound):
`∫_0^T ∫_0^ℓ u_{xxt}²(x, t) dx dt ≤ (r_0 / (4 κ_0)) C_2² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.apriori_bendRate_L2_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ,
        u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
      (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  let tT : Icc 0 beam.T := ⟨beam.T, right_mem_Icc.2 beam.hT.le⟩
  have hmain := u.main_integral_inequality tT
  have hvel_nn : 0 ≤ beam.ρ₀ * ∫ x in (0 : ℝ)..beam.ℓ, u.vel tT x ^ 2 :=
    mul_nonneg beam.hρ₀.le (intervalIntegral.integral_nonneg beam.hℓ.le fun _ _ ↦ sq_nonneg _)
  have hcurv_nn : 0 ≤ (beam.r₀ / 2) *
      ∫ x in (0 : ℝ)..beam.ℓ, (u.disp tT).curvature x ^ 2 :=
    mul_nonneg (half_pos beam.hr₀).le
      (intervalIntegral.integral_nonneg beam.hℓ.le fun _ _ ↦ sq_nonneg _)
  have hμ_nn := integral_viscousRate_nonneg u tT
  have hrhs := main_rhs_le_constC2Sq u tT
  have hκ_slice : ∀ τ : ℝ,
      beam.κ₀ * ∫ x in (0 : ℝ)..beam.ℓ,
        u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2 ≤
      ∫ x in (0 : ℝ)..beam.ℓ,
        beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le τ) x ^ 2 := by
    intro τ
    let s : Icc 0 beam.T := projIcc 0 beam.T beam.hT.le τ
    have hint_br : IntervalIntegrable (fun x : ℝ ↦ u.bendRate s x ^ 2) volume 0 beam.ℓ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).2
        (integrableOn_lp_sq_interval (u.bendRate s))
    have hint_κbr : IntervalIntegrable
        (fun x : ℝ ↦ beam.κ x * u.bendRate s x ^ 2) volume 0 beam.ℓ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le]
      refine ((integrableOn_lp_sq_interval (u.bendRate s)).bdd_mul (c := beam.κ₁)
        beam.hκ_meas ?_)
      filter_upwards [beam.hκ_bounds] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (beam.hκ₀.le.trans hx.1)]
      exact hx.2
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).1 (hint_br.const_mul beam.κ₀))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hℓ.le).1 hint_κbr) ?_
    filter_upwards [beam.hκ_bounds] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  have hκ_int :
      beam.κ₀ * ∫ t in (0 : ℝ)..beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ,
          u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
      ∫ t in (0 : ℝ)..beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ,
          beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hint_l : IntervalIntegrable
        (fun t : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
          u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2) volume 0 beam.T :=
      (u.continuous_bendRateEnergy.comp continuous_projIcc).intervalIntegrable 0 beam.T
    have hint_r : IntervalIntegrable
        (fun t : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
          beam.κ x * u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2) volume 0 beam.T :=
      (u.continuous_kelvinVoigtRate.comp continuous_projIcc).intervalIntegrable 0 beam.T
    refine intervalIntegral.integral_mono_on beam.hT.le (hint_l.const_mul beam.κ₀) hint_r
      fun τ _ ↦ hκ_slice τ
  have hκ₀ := beam.hκ₀
  have h2κ : 0 < 2 * beam.κ₀ := by positivity
  have hmul : (2 * beam.κ₀) * (∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ,
        u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2) ≤
      (2 * beam.κ₀) * ((beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) := by
    have halg : (2 * beam.κ₀) * ((beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) =
        (beam.r₀ / 2) * beam.constC2Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
      field_simp
      ring
    dsimp only [tT] at hmain hvel_nn hcurv_nn hμ_nn hrhs
    linarith
  exact le_of_mul_le_mul_left hmul h2κ

/-- **Theorem 1**:
Under the basic conditions, every weak solution `u(·, ·; g)` satisfies all four
a priori energy bounds in terms of `‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.theorem1_apriori_estimates {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    (∀ t : Icc 0 beam.T,
        ∫ x in (0 : ℝ)..beam.ℓ, (u.disp t).curvature x ^ 2 ≤
          beam.constC1Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) ∧
      (∫ t in (0 : ℝ)..beam.T,
          ∫ x in (0 : ℝ)..beam.ℓ,
            (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 ≤
        beam.constC2Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) ∧
      (∫ t in (0 : ℝ)..beam.T,
          ∫ x in (0 : ℝ)..beam.ℓ,
            u.vel (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
        (beam.r₀ / (2 * beam.ρ₀)) * beam.constC2Sq *
          ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) ∧
      (∫ t in (0 : ℝ)..beam.T,
          ∫ x in (0 : ℝ)..beam.ℓ,
            u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2 ≤
        (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
          ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) :=
  ⟨u.apriori_bending_sup_bound, u.apriori_bending_L2_bound,
    u.apriori_vel_L2_bound, u.apriori_bendRate_L2_bound⟩

/-- Supplementary `T`-scaled tip displacement `L²(0, T)` trace bound (valid for all `T > 0`,
and sharper than `corollary1_tipDisp_L2_bound` for small `T`):
`‖u(ℓ, ·; g)‖²_{L²(0, T)} ≤ T (ℓ³ / 3) C_1² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.corollary1_tipDisp_L2_bound_scaled {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∫ t in (0 : ℝ)..beam.T, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2 ≤
      beam.T * ((beam.ℓ ^ 3 / 3) * beam.constC1Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) beam.T,
      u.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2 ≤
        (beam.ℓ ^ 3 / 3) * beam.constC1Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
    intro t ht
    let s : Icc 0 beam.T := ⟨t, ht⟩
    have hs_eq : projIcc 0 beam.T beam.hT.le t = s := projIcc_of_mem beam.hT.le ht
    rw [hs_eq, u.tipDisp_eq s]
    have h1 := (u.disp s).tipDisp_sq_le
    have h2 := u.apriori_bending_sup_bound s
    have hℓ := beam.hℓ
    have hℓ3 : 0 ≤ beam.ℓ ^ 3 / 3 := by positivity
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hℓ3).trans_eq (by ring))
  have hint := intervalIntegral.integral_mono_on beam.hT.le
    (intervalIntegrable_eval_sq_sub u.tipDisp beam.T)
    (intervalIntegrable_const (c := (beam.ℓ ^ 3 / 3) * beam.constC1Sq *
      ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2))
    hpt
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hint

/-- Tip displacement `L²(0, T)` trace bound (Corollary 1, first intermediate estimate,
for all `T > 0`): `‖u(ℓ, ·; g)‖²_{L²(0, T)} ≤ (ℓ³ / 3) C_1² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.corollary1_tipDisp_L2_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∫ t in (0 : ℝ)..beam.T, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2 ≤
      (beam.ℓ ^ 3 / 3) * beam.constC1Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) beam.T,
      u.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2 ≤
        (beam.ℓ ^ 3 / 3) *
          ∫ x in (0 : ℝ)..beam.ℓ,
            (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 := by
    intro t ht
    rw [projIcc_of_mem beam.hT.le ht, u.tipDisp_eq ⟨t, ht⟩]
    exact (u.disp ⟨t, ht⟩).tipDisp_sq_le
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (beam.ℓ ^ 3 / 3) *
        ∫ x in (0 : ℝ)..beam.ℓ,
          (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2)
      volume 0 beam.T :=
    ((u.continuous_bendingEnergy.comp continuous_projIcc).const_mul
      (beam.ℓ ^ 3 / 3)).intervalIntegrable 0 beam.T
  have hint := intervalIntegral.integral_mono_on beam.hT.le
    (intervalIntegrable_eval_sq_sub u.tipDisp beam.T) hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hint
  set B : ℝ := beam.constC0Sq * (1 + beam.tipMomentCoeffSq) *
    ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2
  have hB_nn : 0 ≤ B := baseFactor_nonneg beam g
  have hsub : ∫ t in (0 : ℝ)..beam.T,
      ∫ x in (0 : ℝ)..beam.ℓ, (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 ≤
      B * beam.constCeSq :=
    (apriori_bending_L2_exp_sub_one u).trans
      (mul_le_mul_of_nonneg_left (by linarith) hB_nn)
  have hℓ := beam.hℓ
  have hℓ3_nn : 0 ≤ beam.ℓ ^ 3 / 3 := by positivity
  calc
    ∫ t in (0 : ℝ)..beam.T, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2 ≤
        (beam.ℓ ^ 3 / 3) * ∫ t in (0 : ℝ)..beam.T,
          ∫ x in (0 : ℝ)..beam.ℓ,
            (u.disp (projIcc 0 beam.T beam.hT.le t)).curvature x ^ 2 :=
      hint
    _ ≤ (beam.ℓ ^ 3 / 3) * (B * beam.constCeSq) :=
      mul_le_mul_of_nonneg_left hsub hℓ3_nn
    _ = (beam.ℓ ^ 3 / 3) * beam.constC1Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
      dsimp only [B]
      rw [CantileverBeam.constC1Sq_def]
      ring

/-- Tip velocity `L²(0, T)` trace bound (Corollary 1, second intermediate estimate):
`‖u_t(ℓ, ·; g)‖²_{L²(0, T)} ≤ (ℓ³ / 3) (r_0 / (4 κ_0)) C_2² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.corollary1_tipVel_L2_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ∫ t in (0 : ℝ)..beam.T, u.tipDisp.deriv t ^ 2 ≤
      (beam.ℓ ^ 3 / 3) * (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ u.tipDisp.deriv t ^ 2) volume 0 beam.T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le).2
      (integrableOn_lp_sq_interval u.tipDisp.deriv)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (beam.ℓ ^ 3 / 3) * ∫ x in (0 : ℝ)..beam.ℓ,
        u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2) volume 0 beam.T :=
    ((u.continuous_bendRateEnergy.comp continuous_projIcc).const_mul
      (beam.ℓ ^ 3 / 3)).intervalIntegrable 0 beam.T
  have hae : ∫ t in (0 : ℝ)..beam.T, u.tipDisp.deriv t ^ 2 ≤
      ∫ t in (0 : ℝ)..beam.T,
        (beam.ℓ ^ 3 / 3) * ∫ x in (0 : ℝ)..beam.ℓ,
          u.bendRate (projIcc 0 beam.T beam.hT.le t) x ^ 2 := by
    rw [intervalIntegral.integral_of_le beam.hT.le, intervalIntegral.integral_of_le beam.hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le).1 hint_lhs)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le).1 hint_rhs)
      u.tipVel_sq_ae_le
  rw [intervalIntegral.integral_const_mul] at hae
  have h4 := u.apriori_bendRate_L2_bound
  have hℓ := beam.hℓ
  have hℓ3_nn : 0 ≤ beam.ℓ ^ 3 / 3 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h4 hℓ3_nn
  linarith [show (beam.ℓ ^ 3 / 3) * ((beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
      ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) =
      (beam.ℓ ^ 3 / 3) * (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 by ring]

/-- Supplementary `T`-scaled `H¹(0, T)` trace bound for the tip displacement output `u(ℓ, ·; g)`
(valid for all `T > 0`, and sharper than `corollary1_tipDisp_H1_bound` for small `T`):
`‖u(ℓ, ·; g)‖²_{H¹(0, T)} ≤ (ℓ³ / 3) (T C_1² + (r_0 / (4 κ_0)) C_2²) ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.corollary1_tipDisp_H1_bound_scaled {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ‖(u.tipDisp : H1Time beam.T)‖ ^ 2 ≤
      (beam.ℓ ^ 3 / 3) * (beam.T * beam.constC1Sq +
        (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq) *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  have hnorm := TauCeti.W1p.norm_sq_eq_intervalIntegral_intervalRepresentativeL beam.hT
    (u.tipDisp : H1Time beam.T)
  have hadd := intervalIntegral.integral_add
    (intervalIntegrable_eval_sq_sub u.tipDisp beam.T)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le).2
      (integrableOn_lp_sq_interval u.tipDisp.deriv))
  have hdisp := u.corollary1_tipDisp_L2_bound_scaled
  have hvel := u.corollary1_tipVel_L2_bound
  have hsplit : ‖(u.tipDisp : H1Time beam.T)‖ ^ 2 =
      (∫ t in (0 : ℝ)..beam.T, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2) +
        (∫ t in (0 : ℝ)..beam.T, u.tipDisp.deriv t ^ 2) := by
    rw [hnorm]
    exact hadd
  linarith [hsplit, show beam.T * ((beam.ℓ ^ 3 / 3) * beam.constC1Sq *
      ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) +
      (beam.ℓ ^ 3 / 3) * (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 =
      (beam.ℓ ^ 3 / 3) * (beam.T * beam.constC1Sq +
        (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq) *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 by ring]

/-- **Corollary 1**:
Under the basic conditions, for all `T > 0`,
`‖u(ℓ, ·; g)‖²_{H¹(0, T)} ≤ C_3² ‖g'‖²_{L²(0, T)}`. -/
theorem WeakBeamSolution.corollary1_tipDisp_H1_bound {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    {g : H1ZeroTime beam.T beam.hT} (u : WeakBeamSolution beam V g) :
    ‖(u.tipDisp : H1Time beam.T)‖ ^ 2 ≤
      beam.constC3Sq * ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 := by
  have hnorm := TauCeti.W1p.norm_sq_eq_intervalIntegral_intervalRepresentativeL beam.hT
    (u.tipDisp : H1Time beam.T)
  have hadd := intervalIntegral.integral_add
    (intervalIntegrable_eval_sq_sub u.tipDisp beam.T)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le).2
      (integrableOn_lp_sq_interval u.tipDisp.deriv))
  have hdisp := u.corollary1_tipDisp_L2_bound
  have hvel := u.corollary1_tipVel_L2_bound
  have hsplit : ‖(u.tipDisp : H1Time beam.T)‖ ^ 2 =
      (∫ t in (0 : ℝ)..beam.T, u.tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2) +
        (∫ t in (0 : ℝ)..beam.T, u.tipDisp.deriv t ^ 2) := by
    rw [hnorm]
    exact hadd
  rw [CantileverBeam.constC3Sq_def]
  linarith [show (beam.ℓ ^ 3 / 3) * beam.constC1Sq * (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) +
      (beam.ℓ ^ 3 / 3) * (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq *
        (∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2) =
      (beam.ℓ ^ 3 / 3) * (beam.constC1Sq + (beam.r₀ / (4 * beam.κ₀)) * beam.constC2Sq) *
        ∫ τ in (0 : ℝ)..beam.T, g.deriv τ ^ 2 by ring]

end Theorem1AndCorollary1

end Papers.arxiv_2306_03037
