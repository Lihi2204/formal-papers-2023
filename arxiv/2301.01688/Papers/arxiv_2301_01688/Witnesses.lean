module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iasson Karafyllis, Filippos Vokos, and Miroslav Krstic, "Feedback Stabilization of Tank-Liquid
System with Robustness to Surface Tension", arXiv:2301.01688 (2023-01-04),
https://arxiv.org/abs/2301.01688v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_01688.Stabilization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic

/-!
# Tank-Liquid System: Concrete Intended-Domain Witnesses and Non-Vacuity

Concrete, non-degenerate inhabitants of the physical parameters, state spaces `S`, `X`, `X_V(r)`,
ambient Hilbert space `TankAmbient`, feedback law, and joint hypotheses of Theorem 1 for
Karafyllis, Vokos, and Krstic (2023), *Feedback Stabilization of Tank-Liquid System with
Robustness to Surface Tension* (`arXiv:2301.01688`):

1. **Physical and controller parameters**: `sampleTankParameters` (`L = g = μ = σ = m = 1`,
   `Hmax = 2`) with `(ω, q, δ, r, k) = (1, 1, 1, 1/2, 1/100)` jointly satisfying `r ∈ [0, R)` and
   `k < q θ(r)`.
2. **Non-trivial wavy state**: `(sampleXi, sampleW, sampleH, sampleV)` with
   `sampleH x = 1 + (1 / 100) cos (π x)` and `sampleV x = (1 / 100) sin (π x)` satisfying mass
   conservation, zero wall velocities, `90°` contact angles at both walls, wall-level asymmetry
   `h(L) ≠ h(0)`, nonzero stabilizing feedback, positive distance from equilibrium in `TankAmbient`,
   and membership in `X_V(1/2) ⊆ X` via Proposition 1.
3. **Closed-loop Theorem 1 witness**: joint instantiation of `theorem1_stabilization` on the
   concrete parameter tuple and equilibrium trajectory.

## Main declarations

* `Papers.arxiv_2301_01688.sampleTankParameters`
* `Papers.arxiv_2301_01688.sample_radius_gt_half`,
  `Papers.arxiv_2301_01688.sample_theta_gain_lt`
* `Papers.arxiv_2301_01688.sampleXi`, `Papers.arxiv_2301_01688.sampleW`,
  `Papers.arxiv_2301_01688.sampleH`, `Papers.arxiv_2301_01688.sampleV`
* `Papers.arxiv_2301_01688.sample_memXV`, `Papers.arxiv_2301_01688.sample_memX`,
  `Papers.arxiv_2301_01688.sample_feedbackLaw_ne_zero`
* `Papers.arxiv_2301_01688.sample_theorem1_equilibrium_witness`,
  `Papers.arxiv_2301_01688.TankParameters.const_xi_classicalSolution`

## Source correspondence

* Non-vacuity and intended-domain verification for `TankParameters`, `MemS`, `MemX`, `MemXV`,
  Proposition 1, and Theorem 1 of `main.tex`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_01688

open MeasureTheory Set intervalIntegral

/-! ### 1. Sample Physical Parameters and Theorem 1 Gain Condition -/

/-- Concrete unit-scale physical parameters (`L = g = μ = σ = m = 1`, `Hmax = 2`). -/
def sampleTankParameters : TankParameters where
  L := 1
  g := 1
  μ := 1
  σ := 1
  m := 1
  Hmax := 2
  L_pos := zero_lt_one
  g_pos := zero_lt_one
  mu_pos := zero_lt_one
  sigma_pos := zero_lt_one
  m_pos := zero_lt_one
  hStar_lt_Hmax := by norm_num

private lemma sampleTankParameters_L : sampleTankParameters.L = 1 := rfl
private lemma sampleTankParameters_g : sampleTankParameters.g = 1 := rfl
private lemma sampleTankParameters_mu : sampleTankParameters.μ = 1 := rfl
private lemma sampleTankParameters_sigma : sampleTankParameters.σ = 1 := rfl
private lemma sampleTankParameters_m : sampleTankParameters.m = 1 := rfl
private lemma sampleTankParameters_Hmax : sampleTankParameters.Hmax = 2 := rfl

@[simp]
theorem sampleTankParameters_hStar : sampleTankParameters.hStar = 1 := by
  rw [TankParameters.hStar_def, sampleTankParameters_m, sampleTankParameters_L]
  norm_num

/-- For `sampleTankParameters` and `δ = 1`, the Lyapunov region radius `R` exceeds `1 / 2`. -/
theorem sample_radius_gt_half : (1 / 2 : ℝ) < sampleTankParameters.radius 1 := by
  have h_sqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hγ3 : (6 / 5 : ℝ) < sampleTankParameters.gamma3 1 := by
    rw [TankParameters.gamma3_def, sampleTankParameters_hStar, sampleTankParameters_L,
      sampleTankParameters_g, sampleTankParameters_mu, sampleTankParameters_sigma,
      sampleTankParameters_Hmax]
    norm_num
    linarith [h_sqrt2]
  have hζ1 : (6 / 5 : ℝ) < sampleTankParameters.zeta1 1 := by
    rw [TankParameters.zeta1_def]
    exact hγ3.trans_le (le_trans (le_max_right _ _) (le_max_right _ _))
  have hζ2 : (6 / 5 : ℝ) < sampleTankParameters.zeta2 1 := by
    rw [TankParameters.zeta2_def, sampleTankParameters_hStar, sampleTankParameters_Hmax]
    norm_num
  have hmin : (6 / 5 : ℝ) < min (sampleTankParameters.zeta1 1) (sampleTankParameters.zeta2 1) :=
    lt_min hζ1 hζ2
  rw [TankParameters.radius_def, sampleTankParameters_hStar, sampleTankParameters_g,
    sampleTankParameters_mu, sampleTankParameters_Hmax]
  norm_num
  linarith

/-- Lower surface-tension bound `Q₁(1 / 2) ≥ 1 / 4` at `δ = 1` for `sampleTankParameters`. -/
theorem sample_boundQ1_ge_quarter : (1 / 4 : ℝ) ≤ sampleTankParameters.boundQ1 1 (1 / 2) := by
  rw [TankParameters.boundQ1_def]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [TankParameters.boundN2_def, sampleTankParameters_hStar, sampleTankParameters_L,
    sampleTankParameters_sigma]
  have hsq : Real.sqrt (((1 / 2 : ℝ) / (1 * (1 + 1)) + 1) ^ 2 - 1 ^ 2) = 3 / 4 := by
    rw [show (((1 / 2 : ℝ) / (1 * (1 + 1)) + 1) ^ 2 - 1 ^ 2) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  linarith

/-- For `(ω, q, δ, r, k) = (1, 1, 1, 1 / 2, 1 / 100)`, the gain condition `k < q θ(r)` holds. -/
theorem sample_theta_gain_lt : (1 / 100 : ℝ) < 1 * sampleTankParameters.theta 1 1 (1 / 2) := by
  have hQ1 : (1 / 4 : ℝ) ≤ sampleTankParameters.boundQ1 1 (1 / 2) := sample_boundQ1_ge_quarter
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [one_mul, TankParameters.theta_def, sampleTankParameters_L, sampleTankParameters_g,
    sampleTankParameters_mu, sampleTankParameters_m, sampleTankParameters_Hmax]
  have hden : 0 < 1 * 1 * 1 * Real.pi ^ 2 * sampleTankParameters.boundQ1 1 (1 / 2) +
      2 * 1 * 1 * (1 * 1 * 1 * 2 * (1 + 1) ^ 2 +
        2 * 1 ^ 2 * 1 * Real.pi ^ 2 * sampleTankParameters.boundQ1 1 (1 / 2)) := by
    nlinarith [hpi2, hQ1]
  rw [lt_div_iff₀ hden]
  nlinarith [hpi2, hQ1]

/-! ### 2. Non-Trivial Wavy State in `X_V(1 / 2) ⊆ X` -/

/-- Initial tank displacement `ξ₀ = 1 / 100`. -/
def sampleXi : ℝ := 1 / 100

/-- Initial tank velocity `w₀ = 1 / 100`. -/
def sampleW : ℝ := 1 / 100

/-- Non-flat capillary free-surface profile `h₀(x) = 1 + (1 / 100) cos(π x)` satisfying `90°`
contact angles at `x = 0` and `x = 1`. -/
def sampleH (x : ℝ) : ℝ := 1 + (1 / 100 : ℝ) * Real.cos (Real.pi * x)

/-- Nonzero fluid velocity profile `v₀(x) = (1 / 100) sin(π x)` vanishing at both tank walls. -/
def sampleV (x : ℝ) : ℝ := (1 / 100 : ℝ) * Real.sin (Real.pi * x)

/-- Derivative formula `h₀'(x) = -(π / 100) sin(π x)`. -/
theorem sampleH_deriv (x : ℝ) :
    deriv sampleH x = -(Real.pi / 100) * Real.sin (Real.pi * x) := by
  have hd : HasDerivAt sampleH (-(Real.pi / 100) * Real.sin (Real.pi * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id' x).const_mul Real.pi
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
    have hfull := (hcos.const_mul (1 / 100 : ℝ)).const_add 1
    refine hfull.congr_deriv ?_
    ring
  exact hd.deriv

/-- Left contact-angle boundary condition `h₀'(0) = 0`. -/
theorem sampleH_deriv_zero : deriv sampleH 0 = 0 := by
  rw [sampleH_deriv]
  simp

/-- Right contact-angle boundary condition `h₀'(L) = 0`. -/
theorem sampleH_deriv_L : deriv sampleH sampleTankParameters.L = 0 := by
  rw [sampleH_deriv, sampleTankParameters_L]
  simp

/-- Asymmetry between left and right wall levels `h₀(L) ≠ h₀(0)`. -/
theorem sampleH_boundary_ne : sampleH sampleTankParameters.L ≠ sampleH 0 := by
  rw [sampleTankParameters_L]
  dsimp [sampleH]
  simp
  norm_num

/-- Pointwise enclosure `99 / 100 ≤ sampleH x ≤ 101 / 100`. -/
theorem sampleH_bounds (x : ℝ) : (99 / 100 : ℝ) ≤ sampleH x ∧ sampleH x ≤ (101 / 100 : ℝ) := by
  dsimp [sampleH]
  constructor <;> linarith [Real.neg_one_le_cos (Real.pi * x), Real.cos_le_one (Real.pi * x)]

/-- Total mass of `sampleH` on `[0, 1]` equals `sampleTankParameters.m = 1`. -/
theorem sampleH_mass :
    ∫ x in (0 : ℝ)..sampleTankParameters.L, sampleH x = sampleTankParameters.m := by
  rw [sampleTankParameters_L, sampleTankParameters_m]
  let F : ℝ → ℝ := fun x ↦ x + (1 / (100 * Real.pi)) * Real.sin (Real.pi * x)
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (sampleH x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id' x).const_mul Real.pi
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
        (Real.cos (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
    have hfull := (hasDerivAt_id' x).add (hsin.const_mul (1 / (100 * Real.pi)))
    refine hfull.congr_deriv ?_
    dsimp [sampleH]
    field_simp [Real.pi_ne_zero]
  have hcont : Continuous sampleH := by
    unfold sampleH
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.continuousOn.intervalIntegrable]
  dsimp [F]
  simp

/-- The wavy state `(sampleXi, sampleW, sampleH, sampleV)` belongs to `S`. -/
theorem sample_memS : sampleTankParameters.MemS sampleXi sampleW sampleH sampleV := by
  have hc_h : ContinuousOn sampleH (Icc 0 sampleTankParameters.L) :=
    (by unfold sampleH; fun_prop : Continuous sampleH).continuousOn
  have hc_v : ContinuousOn sampleV (Icc 0 sampleTankParameters.L) :=
    (by unfold sampleV; fun_prop : Continuous sampleV).continuousOn
  have hw1p : ∃ u : TauCeti.W1p volume ⟨Ioo 0 sampleTankParameters.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 sampleTankParameters.L)] sampleH := by
    obtain ⟨u, hu, -⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc sampleTankParameters.L_pos
      ((by unfold sampleH; fun_prop : ContDiff ℝ 1 sampleH).contDiffOn)
    exact ⟨u, hu⟩
  refine ⟨hc_h, fun x _ ↦ by linarith [(sampleH_bounds x).1], hw1p, hc_v, sampleH_mass, ?_, ?_⟩
  · simp [sampleV]
  · simp [sampleV, sampleTankParameters_L]

private theorem sample_normX_centered_sq_le :
    tankNormXSq sampleTankParameters.L 0 sampleW
      (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV ≤ 19 / 10000 := by
  have hsq_eq := tankNormXSq_sub_hEq sampleTankParameters 0 sampleW sampleH sampleV
  have h1 : ∫ x in (0 : ℝ)..sampleTankParameters.L, (sampleH x - sampleTankParameters.hStar) ^ 2 ≤
      1 / 10000 := by
    rw [sampleTankParameters_hStar]
    have hc : ContinuousOn (fun x ↦ (sampleH x - 1) ^ 2) (Icc 0 sampleTankParameters.L) :=
      (sample_memS.h_cont.sub continuousOn_const).pow 2
    have hle : ∫ x in (0 : ℝ)..sampleTankParameters.L, (sampleH x - 1) ^ 2 ≤
        ∫ _ in (0 : ℝ)..sampleTankParameters.L, (1 / 10000 : ℝ) := by
      refine intervalIntegral.integral_mono_on sampleTankParameters.L_pos.le
        (hc.intervalIntegrable_of_Icc sampleTankParameters.L_pos.le) intervalIntegrable_const
        fun x _ ↦ ?_
      dsimp [sampleH]
      have hcos := Real.cos_sq_le_one (Real.pi * x)
      nlinarith
    simpa [sampleTankParameters_L] using hle
  have h2 : ∫ x in (0 : ℝ)..sampleTankParameters.L, deriv sampleH x ^ 2 ≤ 16 / 10000 := by
    have hle : ∫ x in (0 : ℝ)..sampleTankParameters.L, deriv sampleH x ^ 2 ≤
        ∫ _ in (0 : ℝ)..sampleTankParameters.L, (16 / 10000 : ℝ) := by
      refine intervalIntegral.integral_mono_on sampleTankParameters.L_pos.le
        sample_memS.intervalIntegrable_deriv_h_sq intervalIntegrable_const fun x _ ↦ ?_
      rw [sampleH_deriv]
      have hsin := Real.sin_sq_le_one (Real.pi * x)
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_gt_three, Real.pi_lt_four]
      nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
    simpa [sampleTankParameters_L] using hle
  have h3 : ∫ x in (0 : ℝ)..sampleTankParameters.L, sampleV x ^ 2 ≤ 1 / 10000 := by
    have hc : ContinuousOn (fun x ↦ sampleV x ^ 2) (Icc 0 sampleTankParameters.L) :=
      sample_memS.v_cont.pow 2
    have hle : ∫ x in (0 : ℝ)..sampleTankParameters.L, sampleV x ^ 2 ≤
        ∫ _ in (0 : ℝ)..sampleTankParameters.L, (1 / 10000 : ℝ) := by
      refine intervalIntegral.integral_mono_on sampleTankParameters.L_pos.le
        (hc.intervalIntegrable_of_Icc sampleTankParameters.L_pos.le) intervalIntegrable_const
        fun x _ ↦ ?_
      dsimp [sampleV]
      have hsin := Real.sin_sq_le_one (Real.pi * x)
      nlinarith
    simpa [sampleTankParameters_L] using hle
  rw [hsq_eq]
  dsimp [sampleW]
  linarith

private theorem sample_normX_centered_le :
    tankNormX sampleTankParameters.L 0 sampleW
      (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV ≤ 1 / 10 := by
  rw [tankNormX_def, Real.sqrt_le_iff]
  exact ⟨by norm_num, sample_normX_centered_sq_le.trans (by norm_num)⟩

private theorem sample_normX_le :
    tankNormX sampleTankParameters.L sampleXi sampleW
      (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV ≤ 1 / 10 := by
  have h0_sq := sample_normX_centered_sq_le
  have hdiff :
      tankNormXSq sampleTankParameters.L sampleXi sampleW
          (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV -
        tankNormXSq sampleTankParameters.L 0 sampleW
          (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV = sampleXi ^ 2 := by
    rw [tankNormXSq_sub_hEq, tankNormXSq_sub_hEq]
    ring
  rw [tankNormX_def, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  dsimp [sampleXi] at hdiff ⊢
  linarith [h0_sq, hdiff]

/-- By Proposition 1, `(sampleXi, sampleW, sampleH, sampleV)` lies in `X_V(1 / 2)`. -/
theorem sample_memXV :
    sampleTankParameters.MemXV 1 (1 / 100) 1 (1 / 2) sampleXi sampleW sampleH sampleV := by
  refine ⟨sample_memS, ?_⟩
  have hε_lt : (1 / 10 : ℝ) < min sampleTankParameters.hStar
      (sampleTankParameters.Hmax - sampleTankParameters.hStar) /
        Real.sqrt sampleTankParameters.L := by
    rw [sampleTankParameters_hStar, sampleTankParameters_L, sampleTankParameters_Hmax]
    norm_num
  have hprop := sampleTankParameters.proposition1_lyapV_le (q := 1) (k := 1 / 100) (δ := 1)
    (ε := 1 / 10) zero_le_one zero_le_one (by norm_num) hε_lt sample_memS sample_normX_centered_le
  have hC1 : sampleTankParameters.prop1C1 1 (1 / 100) 1 (1 / 10) ≤ 3 := by
    rw [TankParameters.prop1C1_def, sampleTankParameters_hStar, sampleTankParameters_L,
      sampleTankParameters_g, sampleTankParameters_mu, sampleTankParameters_Hmax]
    norm_num
  have hC2 : sampleTankParameters.prop1C2 1 = 2 := by
    rw [TankParameters.prop1C2_def, sampleTankParameters_L, sampleTankParameters_sigma]
    norm_num
  set N := tankNormX sampleTankParameters.L sampleXi sampleW
    (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV
  have hN_nn : 0 ≤ N := tankNormX_nonneg _ _ _ _ _
  have hN_le : N ≤ 1 / 10 := sample_normX_le
  have hN2_le : N ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hN_nn hN_le 2
  have hC1_mul : sampleTankParameters.prop1C1 1 (1 / 100) 1 (1 / 10) * N ^ 2 ≤
      3 * (1 / 10 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg N]
  have hC2_mul : sampleTankParameters.prop1C2 1 * N ≤ 2 * (1 / 10 : ℝ) := by
    rw [hC2]; linarith
  linarith [hprop, hC1_mul, hC2_mul]

/-- The wavy state `(sampleXi, sampleW, sampleH, sampleV)` belongs to the spill-free space `X`. -/
theorem sample_memX :
    sampleTankParameters.MemX sampleXi sampleW sampleH sampleV :=
  sampleTankParameters.memX_of_memXV zero_le_one zero_lt_one sample_radius_gt_half sample_memXV

/-- The wavy state has strictly positive `X`-distance from equilibrium. -/
theorem sample_tankNormX_pos :
    0 < tankNormX sampleTankParameters.L sampleXi sampleW
      (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV := by
  rw [tankNormX_def, Real.sqrt_pos, tankNormXSq_sub_hEq]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..sampleTankParameters.L,
      (sampleH x - sampleTankParameters.hStar) ^ 2 :=
    intervalIntegral.integral_nonneg sampleTankParameters.L_pos.le fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..sampleTankParameters.L, deriv sampleH x ^ 2 :=
    intervalIntegral.integral_nonneg sampleTankParameters.L_pos.le fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..sampleTankParameters.L, sampleV x ^ 2 :=
    intervalIntegral.integral_nonneg sampleTankParameters.L_pos.le fun _ _ ↦ sq_nonneg _
  dsimp [sampleXi]
  linarith [sq_nonneg sampleW, h1, h2, h3]

/-- The canonical embedding of the centered wavy state into `TankAmbient 1` is nonzero. -/
theorem sample_toTankAmbient_norm_pos :
    0 < ‖sampleTankParameters.toTankAmbient sampleXi sampleW
      (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV
      sample_memS.h_sub_hEq_w1p sample_memS.v_cont‖ := by
  rw [sampleTankParameters.norm_toTankAmbient_eq_tankNormX sampleXi sampleW
    (fun x ↦ sampleH x - sampleTankParameters.hEq x) sampleV
    (sample_memS.h_cont.sub sampleTankParameters.continuousOn_hEq)
    sample_memS.h_sub_hEq_w1p sample_memS.v_cont]
  exact sample_tankNormX_pos

/-- The feedback control evaluates to a strictly nonzero value on the wavy state. -/
theorem sample_feedbackLaw_ne_zero :
    sampleTankParameters.feedbackLaw 1 1 (1 / 100) 1 sampleH sampleV sampleXi sampleW ≠ 0 := by
  rw [TankParameters.feedbackLaw_def]
  have h_abs_int :
      |∫ x in (0 : ℝ)..sampleTankParameters.L, sampleH x * sampleV x| ≤ 101 / 10000 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := sampleTankParameters.L) (f := fun x ↦ sampleH x * sampleV x) (C := 101 / 10000)
      fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hh : |sampleH x| ≤ 101 / 100 :=
          abs_le.2 ⟨by linarith [(sampleH_bounds x).1], (sampleH_bounds x).2⟩
        have hv : |sampleV x| ≤ 1 / 100 := by
          dsimp [sampleV]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
          nlinarith [Real.abs_sin_le_one (Real.pi * x)]
        nlinarith [abs_nonneg (sampleH x), abs_nonneg (sampleV x)]
    simpa [sampleTankParameters_L, Real.norm_eq_abs] using hnorm
  have h_wall : sampleH sampleTankParameters.L - sampleH 0 = -2 / 100 := by
    rw [sampleTankParameters_L]
    dsimp [sampleH]
    simp
    norm_num
  have h_neg : (1 + 1) * (∫ x in (0 : ℝ)..sampleTankParameters.L, sampleH x * sampleV x) +
      sampleTankParameters.μ * (sampleH sampleTankParameters.L - sampleH 0) -
        1 * (sampleW + (1 / 100) * sampleXi) < 0 := by
    rw [h_wall, sampleTankParameters_mu]
    dsimp [sampleW, sampleXi]
    linarith [(abs_le.1 h_abs_int).2]
  exact ne_of_gt (by linarith)

/-! ### 3. Joint Theorem 1 Witness on the Equilibrium Solution -/

/-- Joint instantiation of Theorem 1 on `sampleTankParameters` with `(ω, k, q, δ, r) =
`(1, 1 / 100, 1, 1, 1 / 2)` applied to the equilibrium classical solution. -/
theorem sample_theorem1_equilibrium_witness :
    ∃ M > 0, ∃ lam > 0, ∀ t ≥ 0,
      sampleTankParameters.MemXV 1 (1 / 100) 1 (1 / 2) 0 0 sampleTankParameters.hEq 0 ∧
        tankNormX sampleTankParameters.L 0 0
          (fun x ↦ sampleTankParameters.hEq x - sampleTankParameters.hEq x) 0 ≤
          M * Real.exp (-lam * t) *
            tankNormX sampleTankParameters.L 0 0
              (fun x ↦ sampleTankParameters.hEq x - sampleTankParameters.hEq x) 0 := by
  obtain ⟨M, hM, lam, hlam, hstab⟩ := sampleTankParameters.theorem1_stabilization
    (ω := 1) (k := 1 / 100) (q := 1) (δ := 1) (r := 1 / 2)
    zero_lt_one (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    sample_radius_gt_half sample_theta_gain_lt
  have hfb : ∀ t > 0, (0 : ℝ → ℝ) t = sampleTankParameters.feedbackLaw 1 1 (1 / 100) 1
      sampleTankParameters.hEq 0 0 0 := by
    intro t _
    rw [TankParameters.feedbackLaw_def,
      sampleTankParameters.hEq_apply_mem (right_mem_Icc.2 sampleTankParameters.L_pos.le),
      sampleTankParameters.hEq_apply_mem (left_mem_Icc.2 sampleTankParameters.L_pos.le)]
    simp
  refine ⟨M, hM, lam, hlam, fun t ht ↦ ?_⟩
  exact hstab sampleTankParameters.equilibrium_classicalSolution hfb
    (sampleTankParameters.equilibrium_memXV (by norm_num)) t ht

/-- **Galilean uniform-translation classical solutions**: For every initial offset `ξ₀ : ℝ`
and constant tank velocity `w₀ : ℝ`, the moving-tank trajectory
`(ξ(t) = ξ₀ + w₀ t, w(t) ≡ w₀, h(t, x) ≡ h* χ_{[0, L]}, v(t, x) ≡ 0)` with zero control
`f(t) ≡ 0` is a classical solution of the open-loop tank-liquid system. -/
theorem TankParameters.galilean_classicalSolution (P : TankParameters) (ξ₀ w₀ : ℝ) :
    P.IsTankClassicalSolution (fun t ↦ ξ₀ + w₀ * t) (fun _ ↦ w₀) (fun _ ↦ P.hEq)
      (fun _ _ ↦ 0) 0 := by
  have heq := P.equilibrium_classicalSolution
  refine
    { xi_contDiff := by fun_prop
      w_contDiff := contDiffOn_const
      h_contDiff_base := heq.h_contDiff_base
      h_pos := heq.h_pos
      h_contDiff_int := heq.h_contDiff_int
      v_cont := heq.v_cont
      v_contDiff_space := heq.v_contDiff_space
      v_slice_contDiff := heq.v_slice_contDiff
      f_cont := heq.f_cont
      ode_xi := fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ ξ₀ + w₀ * s) w₀ t := by
          simpa using ((hasDerivAt_id' t).const_mul w₀).const_add ξ₀
        exact hd.hasDerivWithinAt
      ode_w := fun t _ ↦ by
        change HasDerivWithinAt (fun _ : ℝ ↦ w₀) (-((0 : ℝ → ℝ) t)) (Ici 0) t
        simpa only [Pi.zero_apply, neg_zero] using hasDerivWithinAt_const t (Ici 0) w₀
      mass_pde := heq.mass_pde
      mom_pde := heq.mom_pde
      v_bc_left := heq.v_bc_left
      v_bc_right := heq.v_bc_right
      mass_const := heq.mass_const
      hx_bc_left := heq.hx_bc_left
      hx_bc_right := heq.hx_bc_right }

/-- Concrete moving-tank classical solution (`ξ(t) = t`, `w(t) = 1`) on `sampleTankParameters`. -/
theorem sample_galilean_classicalSolution :
    sampleTankParameters.IsTankClassicalSolution (fun t ↦ 0 + 1 * t) (fun _ ↦ 1)
      (fun _ ↦ sampleTankParameters.hEq) (fun _ _ ↦ 0) 0 :=
  sampleTankParameters.galilean_classicalSolution 0 1

/-- **Open-loop continuum of equilibria (`(14)`–`(15)` at `main.tex` lines 173–178)**: For every
constant target offset `ξ₀ ∈ ℝ`, the stationary state
`(ξ(t) ≡ ξ₀, w(t) ≡ 0, h(t, x) ≡ h* χ_{[0, L]}, v(t, x) ≡ 0)` is a classical solution of the
open-loop system (`f(t) ≡ 0`). -/
theorem TankParameters.const_xi_classicalSolution (P : TankParameters) (ξ₀ : ℝ) :
    P.IsTankClassicalSolution (fun _ ↦ ξ₀) 0 (fun _ ↦ P.hEq) (fun _ _ ↦ 0) 0 := by
  have h := P.galilean_classicalSolution ξ₀ 0
  simpa only [zero_mul, add_zero, Pi.zero_def] using h

end Papers.arxiv_2301_01688
