module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Three-Dimensional Radial Integrals and Super-Exponential Series Bounds

This module formalizes the three-dimensional radial integrals over balls, spherical shells, and
ball complements in `ℝ³` (`Vec3 := EuclideanSpace ℝ (Fin 3)`), together with the finite-sum norm
squared inequalities and super-exponential product decay bounds used in Mads J. Damgaard's proof
of the self-adjointness of a simplified Dirac interaction operator without cutoffs
(arXiv:2311.12870v4).

## Main declarations

* `Papers.«arxiv-2311.12870».Vec3`: the three-dimensional Euclidean momentum carrier
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2311.12870».ball3`, `closedBall3`, `annulus3`, `shellIoo3`, `shellIcc3`:
  origin-centered balls, annuli, and open/closed radial shells in `Vec3`.
* `Papers.«arxiv-2311.12870».integral_radial_vec3`, `integrable_radial_vec3_iff`: reduction of
  3D radial integrals on `Vec3` to 1D integrals on `(0, ∞)` with weight `4π r²`.
* `Papers.«arxiv-2311.12870».integral_shellIoo3_inv_norm_cube`,
  `integral_exp_shell_inv_norm_cube`: exact radial integrals of `‖k‖⁻³` over spherical shells.
* `Papers.«arxiv-2311.12870».integral_compl_ball3_one_inv_norm_fifth`: exact radial integral
  `∫_{B_{1,3}ᶜ} ‖k‖⁻⁵ dk = 2π`.
* `Papers.«arxiv-2311.12870».integral_weight_inv_norm`,
  `integral_compl_ball3_weight_inv_norm`: exact radial integrals of `((‖k‖² + 1)⁴ ‖k‖)⁻¹` on `ℝ³`
  (`2π / 3 < 2π`) and on `(ball3 R)ᶜ` (`2π / (3 (R² + 1)³)`).
* `Papers.«arxiv-2311.12870».integral_weight_inv_norm_sq_le`,
  `integral_weight_inv_norm_sq_lt`: radial integral bounds for `((‖k‖² + 1)⁴ ‖k‖²)⁻¹` (`≤ 4π + π/12`
  and `< 5π`).
* `Papers.«arxiv-2311.12870».integral_ball3_inv_norm`, `integral_shellIoo3_inv_norm`,
  `integral_shellIcc3_inv_norm`, `integral_unitShell_inv_norm`, `integral_exp_shell_inv_norm`:
  exact radial integrals and lower bounds for `‖k‖⁻¹`.
* `Papers.«arxiv-2311.12870».norm_sum_sq_le_card_mul_sum_norm_sq`,
  `norm_sum_sq_le_card_sq_mul_sum_norm_sq`: finite-sum norm squared inequalities.
* `Papers.«arxiv-2311.12870».decayProd`, `constC1`, `constC2`,
  `tsum_weighted_decayProd_le_constC1`, `tsum_decayProd_le_constC2`: super-exponential product
  decay factors and uniform series bounds across all base sectors `m : ℕ`.

## Source correspondence

* Section 5, Eq. `\label{E_n_over_k_n_to_the_3rd_integral}`:
  `integrableOn_inv_norm_cube_shellIoo3`, `integral_shellIoo3_inv_norm_cube`,
  `integral_exp_shell_inv_norm_cube`, `integral_indicator_exp_shell_inv_norm_cube`.
* Section 5, Eq. `\label{k_5_integral}`:
  `integrableOn_inv_norm_fifth_compl_ball3`, `integral_compl_ball3_one_inv_norm_fifth`,
  `integral_indicator_compl_ball3_one_inv_norm_fifth`, `integrableOn_inv_norm_fifth_shellIoo3`,
  `integral_shellIoo3_inv_norm_fifth_le_inv_sq`, `integral_shellIoo3_inv_norm_fifth_le`.
* Section 5, Eq. `\label{k_4_1_integral}` and Section 6 tail decay:
  `integrable_weight_inv_norm`, `integral_weight_inv_norm`, `integral_weight_inv_norm_lt`,
  `integral_compl_ball3_weight_inv_norm`.
* Section 5, Eq. `\label{k_4_2_integral}`:
  `integrable_weight_inv_norm_sq`, `integral_weight_inv_norm_sq_le`,
  `integral_weight_inv_norm_sq_lt`.
* Section 5, Footnote 2 and Section 7, Footnote 3:
  `norm_sum_sq_le_card_mul_sum_norm_sq`, `norm_sum_sq_le_card_sq_mul_sum_norm_sq`.
* Section 5, Eqs. `\label{chi_n_norm_bound}`, `\label{A_l_less_than_n_chi_n_j_norm_bound}`,
  `\label{A_l_less_than_n_chi_n_j_norm_bound_simult}` and Section 6, Eqs.
  `\label{chi_norm_bound}`, `\label{chi_norm_bound_simult}`:
  `decayProd`, `summable_decayProd`, `summable_weighted_decayProd`, `constC1`, `constC2`,
  `tsum_weighted_decayProd_le_constC1`, `tsum_decayProd_le_constC2`.
* Section 7, lines 1776–1796, 1945–2005, 2108–2135:
  `integrableOn_inv_norm_ball3`, `integral_ball3_inv_norm`, `integrableOn_inv_norm_shellIoo3`,
  `integrableOn_inv_norm_shellIcc3`, `integral_shellIoo3_inv_norm`, `integral_shellIcc3_inv_norm`,
  `integral_unitShell_inv_norm`, `integral_exp_shell_inv_norm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_12870

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

/-! ### 1. Three-dimensional Euclidean carrier and radial sets -/

/-- Three-dimensional Euclidean space `ℝ³`, serving as the single-particle momentum space. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The open origin-centered ball `B_{R,3}` of radius `R` in `ℝ³`. -/
def ball3 (R : ℝ) : Set Vec3 := Metric.ball 0 R

/-- The closed origin-centered ball of radius `R` in `ℝ³`. -/
def closedBall3 (R : ℝ) : Set Vec3 := Metric.closedBall 0 R

/-- The half-open origin-centered spherical annulus `B_{R,3} \ B_{r,3}` in `ℝ³`. -/
def annulus3 (r R : ℝ) : Set Vec3 := Metric.ball 0 R \ Metric.ball 0 r

/-- The open spherical shell `{k ∈ ℝ³ | a < ‖k‖ < b}`. -/
def shellIoo3 (a b : ℝ) : Set Vec3 := {k : Vec3 | a < ‖k‖ ∧ ‖k‖ < b}

/-- The closed spherical shell `{k ∈ ℝ³ | a ≤ ‖k‖ ≤ b}`. -/
def shellIcc3 (a b : ℝ) : Set Vec3 := {k : Vec3 | a ≤ ‖k‖ ∧ ‖k‖ ≤ b}

theorem ball3_def (R : ℝ) : ball3 R = Metric.ball 0 R := by rfl

theorem closedBall3_def (R : ℝ) : closedBall3 R = Metric.closedBall 0 R := by rfl

theorem annulus3_def (r R : ℝ) : annulus3 r R = Metric.ball 0 R \ Metric.ball 0 r := by rfl

theorem shellIoo3_def (a b : ℝ) : shellIoo3 a b = {k : Vec3 | a < ‖k‖ ∧ ‖k‖ < b} := by rfl

theorem shellIcc3_def (a b : ℝ) : shellIcc3 a b = {k : Vec3 | a ≤ ‖k‖ ∧ ‖k‖ ≤ b} := by rfl

@[simp, grind =]
theorem mem_ball3_iff (R : ℝ) (k : Vec3) : k ∈ ball3 R ↔ ‖k‖ < R := by
  simp [ball3]

@[simp, grind =]
theorem mem_closedBall3_iff (R : ℝ) (k : Vec3) : k ∈ closedBall3 R ↔ ‖k‖ ≤ R := by
  simp [closedBall3]

@[simp, grind =]
theorem mem_annulus3_iff (r R : ℝ) (k : Vec3) : k ∈ annulus3 r R ↔ ‖k‖ < R ∧ r ≤ ‖k‖ := by
  simp [annulus3]

@[simp, grind =]
theorem mem_shellIoo3_iff (a b : ℝ) (k : Vec3) : k ∈ shellIoo3 a b ↔ a < ‖k‖ ∧ ‖k‖ < b :=
  Iff.rfl

@[simp, grind =]
theorem mem_shellIcc3_iff (a b : ℝ) (k : Vec3) : k ∈ shellIcc3 a b ↔ a ≤ ‖k‖ ∧ ‖k‖ ≤ b :=
  Iff.rfl

theorem measurableSet_ball3 (R : ℝ) : MeasurableSet (ball3 R) :=
  measurableSet_ball

theorem measurableSet_closedBall3 (R : ℝ) : MeasurableSet (closedBall3 R) :=
  measurableSet_closedBall

theorem measurableSet_annulus3 (r R : ℝ) : MeasurableSet (annulus3 r R) :=
  measurableSet_ball.diff measurableSet_ball

theorem measurableSet_shellIoo3 (a b : ℝ) : MeasurableSet (shellIoo3 a b) := by
  change MeasurableSet ((fun k : Vec3 ↦ ‖k‖) ⁻¹' Ioo a b)
  exact measurableSet_Ioo.preimage continuous_norm.measurable

theorem measurableSet_shellIcc3 (a b : ℝ) : MeasurableSet (shellIcc3 a b) := by
  change MeasurableSet ((fun k : Vec3 ↦ ‖k‖) ⁻¹' Icc a b)
  exact measurableSet_Icc.preimage continuous_norm.measurable

private theorem finrank_vec3 : Module.finrank ℝ Vec3 = 3 := by
  simp [Vec3]

/-- The real Lebesgue volume of the unit ball in `Vec3` is `4π / 3`. -/
theorem volume_real_unitBall3 :
    (volume : Measure Vec3).real (Metric.ball (0 : Vec3) 1) = 4 * Real.pi / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three (0 : Vec3) 1]
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hpi]
  ring

/-! ### 2. General 3D radial integral reduction on `Vec3` -/

/-- Polar-coordinate reduction of a radial integral on `Vec3 = ℝ³` to `(0, ∞)` with weight
`4π r²`. -/
theorem integral_radial_vec3 (f : ℝ → ℝ) :
    (∫ k : Vec3, f ‖k‖) = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure Vec3) f, finrank_vec3,
    volume_real_unitBall3]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one]
  ring

/-- Polar-coordinate integrability criterion for a radial function on `Vec3 = ℝ³`. -/
theorem integrable_radial_vec3_iff {f : ℝ → ℝ} :
    Integrable (fun k : Vec3 ↦ f ‖k‖) ↔ IntegrableOn (fun r : ℝ ↦ r ^ 2 * f r) (Set.Ioi 0) := by
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure Vec3) (f := f), finrank_vec3]
  simp only [Nat.add_one_sub_one, smul_eq_mul]

private theorem integrableOn_radial_preimage_iff {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    IntegrableOn (fun k : Vec3 ↦ f ‖k‖) ((fun k : Vec3 ↦ ‖k‖) ⁻¹' S) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ 2 * f r) (S ∩ Set.Ioi 0) := by
  have hpre : MeasurableSet ((fun k : Vec3 ↦ ‖k‖) ⁻¹' S) :=
    hS.preimage continuous_norm.measurable
  rw [← integrable_indicator_iff hpre]
  have hind : ((fun k : Vec3 ↦ ‖k‖) ⁻¹' S).indicator (fun k : Vec3 ↦ f ‖k‖) =
      fun k : Vec3 ↦ (S.indicator f) ‖k‖ := by
    ext k
    by_cases hk : ‖k‖ ∈ S <;> simp [hk]
  rw [hind, integrable_radial_vec3_iff]
  have hmul : (fun r : ℝ ↦ r ^ 2 * S.indicator f r) =
      S.indicator (fun r : ℝ ↦ r ^ 2 * f r) := by
    ext r
    by_cases hr : r ∈ S <;> simp [hr]
  rw [hmul, integrableOn_indicator_iff hS.nullMeasurableSet, inter_comm]

private theorem integral_radial_preimage (f : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ k in (fun k : Vec3 ↦ ‖k‖) ⁻¹' S, f ‖k‖) =
      4 * Real.pi * ∫ r in S ∩ Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  have hpre : MeasurableSet ((fun k : Vec3 ↦ ‖k‖) ⁻¹' S) :=
    hS.preimage continuous_norm.measurable
  rw [← MeasureTheory.integral_indicator hpre]
  have hind : ((fun k : Vec3 ↦ ‖k‖) ⁻¹' S).indicator (fun k : Vec3 ↦ f ‖k‖) =
      fun k : Vec3 ↦ (S.indicator f) ‖k‖ := by
    ext k
    by_cases hk : ‖k‖ ∈ S <;> simp [hk]
  rw [hind, integral_radial_vec3]
  have hmul : (fun r : ℝ ↦ r ^ 2 * S.indicator f r) =
      S.indicator (fun r : ℝ ↦ r ^ 2 * f r) := by
    ext r
    by_cases hr : r ∈ S <;> simp [hr]
  rw [hmul, setIntegral_indicator hS, inter_comm]

private theorem ball3_eq_preimage (R : ℝ) :
    ball3 R = (fun k : Vec3 ↦ ‖k‖) ⁻¹' Iio R := by
  ext k
  simp

private theorem compl_ball3_eq_preimage (R : ℝ) :
    (ball3 R)ᶜ = (fun k : Vec3 ↦ ‖k‖) ⁻¹' Ici R := by
  ext k
  simp

private theorem shellIoo3_eq_preimage (a b : ℝ) :
    shellIoo3 a b = (fun k : Vec3 ↦ ‖k‖) ⁻¹' Ioo a b :=
  rfl

private theorem shellIcc3_eq_preimage (a b : ℝ) :
    shellIcc3 a b = (fun k : Vec3 ↦ ‖k‖) ⁻¹' Icc a b :=
  rfl

private theorem Ioo_inter_Ioi_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    Ioo a b ∩ Ioi (0 : ℝ) = Ioo a b := by
  ext r
  simp only [mem_inter_iff, mem_Ioo, mem_Ioi, and_iff_left_iff_imp]
  intro hr
  linarith

private theorem integrableOn_radial_compl_ball3_iff {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun k : Vec3 ↦ f ‖k‖) (ball3 R)ᶜ ↔
      IntegrableOn (fun r : ℝ ↦ r ^ 2 * f r) (Ioi R) := by
  rw [compl_ball3_eq_preimage, integrableOn_radial_preimage_iff measurableSet_Ici]
  have hae : (Ici R ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi R := by
    calc
      (Ici R ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi R ∩ Ioi (0 : ℝ) :=
        Ioi_ae_eq_Ici.symm.inter (by rfl)
      _ = Ioi R := inter_eq_left.mpr (Ioi_subset_Ioi hR)
  rw [IntegrableOn, Measure.restrict_congr_set hae, ← IntegrableOn]

private theorem integral_radial_compl_ball3 (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ k in (ball3 R)ᶜ, f ‖k‖) = 4 * Real.pi * ∫ r in Ioi R, r ^ 2 * f r := by
  rw [compl_ball3_eq_preimage, integral_radial_preimage f measurableSet_Ici]
  have hae : (Ici R ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi R := by
    calc
      (Ici R ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi R ∩ Ioi (0 : ℝ) :=
        Ioi_ae_eq_Ici.symm.inter (by rfl)
      _ = Ioi R := inter_eq_left.mpr (Ioi_subset_Ioi hR)
  rw [Measure.restrict_congr_set hae]

private theorem integrableOn_radial_shellIcc3_iff_shellIoo3 {f : ℝ → ℝ} (a b : ℝ) :
    IntegrableOn (fun k : Vec3 ↦ f ‖k‖) (shellIcc3 a b) ↔
      IntegrableOn (fun k : Vec3 ↦ f ‖k‖) (shellIoo3 a b) := by
  rw [shellIcc3_eq_preimage, shellIoo3_eq_preimage,
    integrableOn_radial_preimage_iff measurableSet_Icc,
    integrableOn_radial_preimage_iff measurableSet_Ioo]
  have hae : (Icc a b ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioo a b ∩ Ioi (0 : ℝ) :=
    Ioo_ae_eq_Icc.symm.inter (by rfl)
  rw [IntegrableOn, Measure.restrict_congr_set hae, ← IntegrableOn]

private theorem integral_radial_shellIcc3_eq_shellIoo3 (f : ℝ → ℝ) (a b : ℝ) :
    (∫ k in shellIcc3 a b, f ‖k‖) = ∫ k in shellIoo3 a b, f ‖k‖ := by
  rw [shellIcc3_eq_preimage, shellIoo3_eq_preimage,
    integral_radial_preimage f measurableSet_Icc,
    integral_radial_preimage f measurableSet_Ioo]
  have hae : (Icc a b ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioo a b ∩ Ioi (0 : ℝ) :=
    Ioo_ae_eq_Icc.symm.inter (by rfl)
  rw [Measure.restrict_congr_set hae]

/-! ### 3. Paper radial integrals and integrability lemmas -/

/-! #### Spherical shell integral of `‖k‖⁻³` -/

/-- The kernel `k ↦ (‖k‖ ^ 3)⁻¹` is integrable on `shellIoo3 a b` whenever `0 < a`. -/
theorem integrableOn_inv_norm_cube_shellIoo3 {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun k : Vec3 ↦ (‖k‖ ^ 3)⁻¹) (shellIoo3 a b) := by
  rw [shellIoo3_eq_preimage,
    integrableOn_radial_preimage_iff (f := fun r : ℝ ↦ (r ^ 3)⁻¹) measurableSet_Ioo,
    Ioo_inter_Ioi_of_nonneg ha.le]
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty hba.not_gt]
  · have hcont : ContinuousOn (fun r : ℝ ↦ r ^ 2 * (r ^ 3)⁻¹) (Icc a b) := by
      refine (continuousOn_pow 2).mul ((continuousOn_pow 3).inv₀ ?_)
      intro r hr
      exact pow_ne_zero 3 (ha.trans_le hr.1).ne'
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Exact value of the radial integral `∫_{a < ‖k‖ < b} ‖k‖⁻³ dk = 4π log(b / a)` for
`0 < a ≤ b`. -/
theorem integral_shellIoo3_inv_norm_cube {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ k in shellIoo3 a b, (‖k‖ ^ 3)⁻¹) = 4 * Real.pi * Real.log (b / a) := by
  rw [shellIoo3_eq_preimage,
    integral_radial_preimage (fun r : ℝ ↦ (r ^ 3)⁻¹) measurableSet_Ioo,
    Ioo_inter_Ioi_of_nonneg ha.le]
  have hcongr : EqOn (fun r : ℝ ↦ r ^ 2 * (r ^ 3)⁻¹) (fun r : ℝ ↦ r⁻¹) (Ioo a b) := by
    intro r hr
    have hr0 : r ≠ 0 := (ha.trans hr.1).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Exact radial integral of `‖k‖⁻³` over the exponential shell
`{k ∈ ℝ³ | exp(p / 2) < ‖k‖ < exp(p)}` for `0 ≤ p`. -/
theorem integral_exp_shell_inv_norm_cube (p : ℝ) (hp : 0 ≤ p) :
    (∫ k in shellIoo3 (Real.exp (p / 2)) (Real.exp p), (‖k‖ ^ 3)⁻¹) = 2 * Real.pi * p := by
  rw [integral_shellIoo3_inv_norm_cube (Real.exp_pos (p / 2))
    (Real.exp_le_exp.mpr (by linarith))]
  rw [← Real.exp_sub, Real.log_exp]
  ring

/-- Indicator form of `integral_exp_shell_inv_norm_cube`. -/
theorem integral_indicator_exp_shell_inv_norm_cube (p : ℝ) (hp : 0 ≤ p) :
    (∫ k : Vec3, (shellIoo3 (Real.exp (p / 2)) (Real.exp p)).indicator
      (fun k ↦ (‖k‖ ^ 3)⁻¹) k) = 2 * Real.pi * p := by
  rw [MeasureTheory.integral_indicator (measurableSet_shellIoo3 _ _),
    integral_exp_shell_inv_norm_cube p hp]

/-! #### Exterior ball and shell integrals of `‖k‖⁻⁵` -/

private theorem hasDerivAt_neg_inv_two_mul_sq {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ -(2 * t ^ 2)⁻¹) (r ^ 2 * (r ^ 5)⁻¹) r := by
  have h2 : 2 * r ^ 2 ≠ 0 := by positivity
  have hd := (((hasDerivAt_pow 2 r).const_mul 2).inv h2).neg
  convert hd using 1
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring

private theorem tendsto_neg_inv_two_mul_sq_atTop :
    Tendsto (fun t : ℝ ↦ -(2 * t ^ 2)⁻¹) atTop (𝓝 0) := by
  rw [← neg_zero]
  refine Tendsto.neg (tendsto_inv_atTop_zero.comp ?_)
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))

/-- The kernel `k ↦ (‖k‖ ^ 5)⁻¹` is integrable on the exterior `(ball3 R)ᶜ` for `0 < R`. -/
theorem integrableOn_inv_norm_fifth_compl_ball3 {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun k : Vec3 ↦ (‖k‖ ^ 5)⁻¹) (ball3 R)ᶜ := by
  rw [integrableOn_radial_compl_ball3_iff (f := fun r : ℝ ↦ (r ^ 5)⁻¹) hR.le]
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun r hr ↦ hasDerivAt_neg_inv_two_mul_sq (hR.trans_le hr))
    (fun r hr ↦ by have : 0 < r := hR.trans hr; positivity)
    tendsto_neg_inv_two_mul_sq_atTop

/-- Exact radial integral `∫_{‖k‖ ≥ R} ‖k‖⁻⁵ dk = 2π R⁻²` for `0 < R`. -/
theorem integral_compl_ball3_inv_norm_fifth {R : ℝ} (hR : 0 < R) :
    (∫ k in (ball3 R)ᶜ, (‖k‖ ^ 5)⁻¹) = 2 * Real.pi * (R ^ 2)⁻¹ := by
  rw [integral_radial_compl_ball3 (fun r : ℝ ↦ (r ^ 5)⁻¹) hR.le]
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r hr ↦ hasDerivAt_neg_inv_two_mul_sq (hR.trans_le hr))
    (fun r hr ↦ by have : 0 < r := hR.trans hr; positivity)
    tendsto_neg_inv_two_mul_sq_atTop
  rw [hint]
  ring

/-- Exact radial integral `∫_{B_{1,3}ᶜ} ‖k‖⁻⁵ dk = 2π`. -/
theorem integral_compl_ball3_one_inv_norm_fifth :
    (∫ k in (ball3 1)ᶜ, (‖k‖ ^ 5)⁻¹) = 2 * Real.pi := by
  simpa using integral_compl_ball3_inv_norm_fifth zero_lt_one

/-- Indicator form of `integral_compl_ball3_one_inv_norm_fifth`. -/
theorem integral_indicator_compl_ball3_one_inv_norm_fifth :
    (∫ k : Vec3, (ball3 1)ᶜ.indicator (fun k ↦ (‖k‖ ^ 5)⁻¹) k) = 2 * Real.pi := by
  rw [MeasureTheory.integral_indicator (measurableSet_ball3 1).compl,
    integral_compl_ball3_one_inv_norm_fifth]

/-- The kernel `k ↦ (‖k‖ ^ 5)⁻¹` is integrable on `shellIoo3 a b` whenever `1 ≤ a`. -/
theorem integrableOn_inv_norm_fifth_shellIoo3 {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun k : Vec3 ↦ (‖k‖ ^ 5)⁻¹) (shellIoo3 a b) := by
  refine (integrableOn_inv_norm_fifth_compl_ball3 (zero_lt_one.trans_le ha)).mono_set ?_
  intro k hk
  simp only [mem_compl_iff, mem_ball3_iff, not_lt]
  exact hk.1.le

/-- Upper bound `∫_{a < ‖k‖ < b} ‖k‖⁻⁵ dk ≤ 2π a⁻²` for `1 ≤ a`. -/
theorem integral_shellIoo3_inv_norm_fifth_le_inv_sq {a b : ℝ} (ha : 1 ≤ a) :
    (∫ k in shellIoo3 a b, (‖k‖ ^ 5)⁻¹) ≤ 2 * Real.pi * (a ^ 2)⁻¹ := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  rw [← integral_compl_ball3_inv_norm_fifth ha0]
  refine setIntegral_mono_set (integrableOn_inv_norm_fifth_compl_ball3 ha0)
    (ae_of_all _ fun k ↦ by positivity) (Eventually.of_forall ?_)
  intro k hk
  simp only [mem_compl_iff, mem_ball3_iff, not_lt]
  exact hk.1.le

/-- Upper bound `∫_{a < ‖k‖ < b} ‖k‖⁻⁵ dk ≤ 2π` for `1 ≤ a`. -/
theorem integral_shellIoo3_inv_norm_fifth_le {a b : ℝ} (ha : 1 ≤ a) :
    (∫ k in shellIoo3 a b, (‖k‖ ^ 5)⁻¹) ≤ 2 * Real.pi := by
  refine (integral_shellIoo3_inv_norm_fifth_le_inv_sq ha).trans ?_
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hinv : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha2
  nlinarith [Real.pi_pos]

/-! #### Weighted radial integrals of `((‖k‖² + 1)⁴ ‖k‖)⁻¹` -/

private theorem hasDerivAt_neg_inv_six_mul_sq_add_one_cube (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(6 * (t ^ 2 + 1) ^ 3)⁻¹) (r * ((r ^ 2 + 1) ^ 4)⁻¹) r := by
  have hpos : 0 < r ^ 2 + 1 := by positivity
  have h6 : 6 * (r ^ 2 + 1) ^ 3 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * r ^ (2 - 1)) r :=
    (hasDerivAt_pow 2 r).add_const 1
  have hd2 := ((hd1.pow 3).const_mul 6).inv h6 |>.neg
  convert hd2 using 1
  dsimp only [Pi.pow_apply]
  have hne : r ^ 2 + 1 ≠ 0 := hpos.ne'
  field_simp
  ring

private theorem tendsto_neg_inv_six_mul_sq_add_one_cube_atTop :
    Tendsto (fun t : ℝ ↦ -(6 * (t ^ 2 + 1) ^ 3)⁻¹) atTop (𝓝 0) := by
  rw [← neg_zero]
  refine Tendsto.neg (tendsto_inv_atTop_zero.comp ?_)
  refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) ?_
  refine (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp ?_
  exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_add tendsto_const_nhds

private theorem integrableOn_r_mul_inv_sq_add_one_fourth_Ioi (R : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 4)⁻¹) (Ioi R) := by
  have hderiv : ∀ r ∈ Ici R, HasDerivAt (fun t : ℝ ↦ -(6 * (t ^ 2 + 1) ^ 3)⁻¹)
      (r * ((r ^ 2 + 1) ^ 4)⁻¹) r :=
    fun r _ ↦ hasDerivAt_neg_inv_six_mul_sq_add_one_cube r
  rcases le_total 0 R with hR | hR
  · exact integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun r hr ↦ by have : 0 < r := hR.trans_lt hr; positivity)
      tendsto_neg_inv_six_mul_sq_add_one_cube_atTop
  · have hIoc : IntegrableOn (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 4)⁻¹) (Ioc R 0) := by
      have hcont : Continuous (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 4)⁻¹) := by
        refine continuous_id.mul (Continuous.inv₀ (by fun_prop) ?_)
        intro r
        positivity
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIoi0 : IntegrableOn (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 4)⁻¹) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg'
        (fun r _ ↦ hasDerivAt_neg_inv_six_mul_sq_add_one_cube r)
        (fun r hr ↦ by have : 0 < r := hr; positivity)
        tendsto_neg_inv_six_mul_sq_add_one_cube_atTop
    rw [← Ioc_union_Ioi_eq_Ioi hR]
    exact hIoc.union hIoi0

private theorem integral_Ioi_r_mul_inv_sq_add_one_fourth {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in Ioi R, r * ((r ^ 2 + 1) ^ 4)⁻¹) = (6 * (R ^ 2 + 1) ^ 3)⁻¹ := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ ↦ hasDerivAt_neg_inv_six_mul_sq_add_one_cube r)
    (fun r hr ↦ by have : 0 < r := hR.trans_lt hr; positivity)
    tendsto_neg_inv_six_mul_sq_add_one_cube_atTop
  rw [hint]
  ring

/-- Exact tail radial integral
`∫_{‖k‖ ≥ R} ((‖k‖² + 1)⁴ ‖k‖)⁻¹ dk = 2π / (3 (R² + 1)³)` for `0 ≤ R`. -/
theorem integral_compl_ball3_weight_inv_norm (R : ℝ) (hR : 0 ≤ R) :
    (∫ k in (ball3 R)ᶜ, ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖)⁻¹) =
      2 * Real.pi / (3 * (R ^ 2 + 1) ^ 3) := by
  rw [integral_radial_compl_ball3 (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4 * r)⁻¹) hR]
  have hcongr : EqOn (fun r : ℝ ↦ r ^ 2 * ((r ^ 2 + 1) ^ 4 * r)⁻¹)
      (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 4)⁻¹) (Ioi R) := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans_lt hr).ne'
    have hpos : (r ^ 2 + 1) ^ 4 ≠ 0 := by positivity
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_r_mul_inv_sq_add_one_fourth hR]
  have hne : (R ^ 2 + 1) ^ 3 ≠ 0 := by positivity
  field_simp
  ring

/-- The weighted kernel `k ↦ ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖)⁻¹` is integrable on `Vec3 = ℝ³`. -/
theorem integrable_weight_inv_norm :
    Integrable (fun k : Vec3 ↦ ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖)⁻¹) := by
  rw [integrable_radial_vec3_iff (f := fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4 * r)⁻¹)]
  have hcongr : EqOn (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 4)⁻¹)
      (fun r : ℝ ↦ r ^ 2 * ((r ^ 2 + 1) ^ 4 * r)⁻¹) (Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    have hpos : (r ^ 2 + 1) ^ 4 ≠ 0 := by positivity
    field_simp
  exact (integrableOn_r_mul_inv_sq_add_one_fourth_Ioi 0).congr_fun hcongr measurableSet_Ioi

/-- Exact radial integral `∫_{ℝ³} ((‖k‖² + 1)⁴ ‖k‖)⁻¹ dk = 2π / 3`. -/
theorem integral_weight_inv_norm :
    (∫ k : Vec3, ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖)⁻¹) = 2 * Real.pi / 3 := by
  rw [integral_radial_vec3 (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4 * r)⁻¹)]
  have hcongr : EqOn (fun r : ℝ ↦ r ^ 2 * ((r ^ 2 + 1) ^ 4 * r)⁻¹)
      (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 4)⁻¹) (Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    have hpos : (r ^ 2 + 1) ^ 4 ≠ 0 := by positivity
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_r_mul_inv_sq_add_one_fourth le_rfl]
  ring

/-- Upper bound `∫_{ℝ³} ((‖k‖² + 1)⁴ ‖k‖)⁻¹ dk < 2π`. -/
theorem integral_weight_inv_norm_lt :
    (∫ k : Vec3, ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖)⁻¹) < 2 * Real.pi := by
  rw [integral_weight_inv_norm]
  linarith [Real.pi_pos]

/-! #### Weighted radial integrals of `((‖k‖² + 1)⁴ ‖k‖²)⁻¹` -/

private theorem continuous_inv_sq_add_one_fourth :
    Continuous (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4)⁻¹) := by
  refine Continuous.inv₀ (by fun_prop) ?_
  intro r
  positivity

private theorem integrableOn_inv_sq_add_one_fourth_Ioc :
    IntegrableOn (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4)⁻¹) (Ioc 0 1) :=
  continuous_inv_sq_add_one_fourth.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem integrableOn_inv_sq_add_one_fourth_Ioi_one :
    IntegrableOn (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4)⁻¹) (Ioi 1) := by
  refine (integrableOn_r_mul_inv_sq_add_one_fourth_Ioi 1).mono'
    continuous_inv_sq_add_one_fourth.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr1 : 1 ≤ r := (mem_Ioi.mp hr).le
  have hpos : 0 ≤ ((r ^ 2 + 1) ^ 4)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hpos]
  nlinarith

/-- The weighted kernel `k ↦ ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖ ^ 2)⁻¹` is integrable on `Vec3 = ℝ³`. -/
theorem integrable_weight_inv_norm_sq :
    Integrable (fun k : Vec3 ↦ ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖ ^ 2)⁻¹) := by
  rw [integrable_radial_vec3_iff (f := fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4 * r ^ 2)⁻¹)]
  have hcongr : EqOn (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4)⁻¹)
      (fun r : ℝ ↦ r ^ 2 * ((r ^ 2 + 1) ^ 4 * r ^ 2)⁻¹) (Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    have hpos : (r ^ 2 + 1) ^ 4 ≠ 0 := by positivity
    field_simp
  have hunion : IntegrableOn (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4)⁻¹) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact integrableOn_inv_sq_add_one_fourth_Ioc.union integrableOn_inv_sq_add_one_fourth_Ioi_one
  exact hunion.congr_fun hcongr measurableSet_Ioi

/-- Upper bound `∫_{ℝ³} ((‖k‖² + 1)⁴ ‖k‖²)⁻¹ dk ≤ 4π + π / 12`. -/
theorem integral_weight_inv_norm_sq_le :
    (∫ k : Vec3, ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖ ^ 2)⁻¹) ≤ 4 * Real.pi + Real.pi / 12 := by
  rw [integral_radial_vec3 (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4 * r ^ 2)⁻¹)]
  have hcongr : EqOn (fun r : ℝ ↦ r ^ 2 * ((r ^ 2 + 1) ^ 4 * r ^ 2)⁻¹)
      (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 4)⁻¹) (Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    have hpos : (r ^ 2 + 1) ^ 4 ≠ 0 := by positivity
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      integrableOn_inv_sq_add_one_fourth_Ioc integrableOn_inv_sq_add_one_fourth_Ioi_one]
  have h1 : (∫ r in Ioc (0 : ℝ) 1, ((r ^ 2 + 1) ^ 4)⁻¹) ≤ 1 := by
    have hconst : (∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
      simp
    have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) :=
      continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (setIntegral_mono_on integrableOn_inv_sq_add_one_fourth_Ioc hint_const
      measurableSet_Ioc fun r _ ↦ ?_).trans_eq hconst
    have hge : (1 : ℝ) ≤ (r ^ 2 + 1) ^ 4 := one_le_pow₀ (by linarith [sq_nonneg r])
    exact inv_le_one_of_one_le₀ hge
  have h2 : (∫ r in Ioi (1 : ℝ), ((r ^ 2 + 1) ^ 4)⁻¹) ≤ (48 : ℝ)⁻¹ := by
    have htail : (∫ r in Ioi (1 : ℝ), r * ((r ^ 2 + 1) ^ 4)⁻¹) = (48 : ℝ)⁻¹ := by
      rw [integral_Ioi_r_mul_inv_sq_add_one_fourth zero_le_one]
      norm_num
    rw [← htail]
    refine setIntegral_mono_on integrableOn_inv_sq_add_one_fourth_Ioi_one
      (integrableOn_r_mul_inv_sq_add_one_fourth_Ioi 1) measurableSet_Ioi fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (mem_Ioi.mp hr).le
    have hpos : 0 ≤ ((r ^ 2 + 1) ^ 4)⁻¹ := by positivity
    nlinarith
  nlinarith [Real.pi_pos]

/-- Strict upper bound `∫_{ℝ³} ((‖k‖² + 1)⁴ ‖k‖²)⁻¹ dk < 5π`. -/
theorem integral_weight_inv_norm_sq_lt :
    (∫ k : Vec3, ((‖k‖ ^ 2 + 1) ^ 4 * ‖k‖ ^ 2)⁻¹) < 5 * Real.pi := by
  refine integral_weight_inv_norm_sq_le.trans_lt ?_
  linarith [Real.pi_pos]

/-! #### Radial integrals of `‖k‖⁻¹` over balls and shells -/

private theorem integrableOn_r_sq_mul_inv_inter_Ioi {S : Set ℝ} (hS : MeasurableSet S)
    {b : ℝ} (hsub : S ∩ Ioi 0 ⊆ Ioc 0 b) :
    IntegrableOn (fun r : ℝ ↦ r ^ 2 * r⁻¹) (S ∩ Ioi 0) := by
  have hIoc : IntegrableOn (fun r : ℝ ↦ r) (Ioc 0 b) :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hS_id : IntegrableOn (fun r : ℝ ↦ r) (S ∩ Ioi 0) := hIoc.mono_set hsub
  refine hS_id.congr_fun (fun r hr ↦ ?_) (hS.inter measurableSet_Ioi)
  have hr0 : r ≠ 0 := (mem_Ioi.mp hr.2).ne'
  field_simp

/-- The weakly singular kernel `k ↦ ‖k‖⁻¹` is integrable on every ball `ball3 R`. -/
theorem integrableOn_inv_norm_ball3 (R : ℝ) :
    IntegrableOn (fun k : Vec3 ↦ ‖k‖⁻¹) (ball3 R) := by
  rw [ball3_eq_preimage, integrableOn_radial_preimage_iff (f := fun r : ℝ ↦ r⁻¹) measurableSet_Iio]
  refine integrableOn_r_sq_mul_inv_inter_Ioi measurableSet_Iio (b := R) ?_
  intro r hr
  exact ⟨hr.2, hr.1.le⟩

/-- The weakly singular kernel `k ↦ ‖k‖⁻¹` is integrable on every open spherical shell
`shellIoo3 a b`. -/
theorem integrableOn_inv_norm_shellIoo3 (a b : ℝ) :
    IntegrableOn (fun k : Vec3 ↦ ‖k‖⁻¹) (shellIoo3 a b) := by
  rw [shellIoo3_eq_preimage,
    integrableOn_radial_preimage_iff (f := fun r : ℝ ↦ r⁻¹) measurableSet_Ioo]
  refine integrableOn_r_sq_mul_inv_inter_Ioi measurableSet_Ioo (b := b) ?_
  intro r hr
  exact ⟨hr.2, hr.1.2.le⟩

/-- The weakly singular kernel `k ↦ ‖k‖⁻¹` is integrable on every closed spherical shell
`shellIcc3 a b`. -/
theorem integrableOn_inv_norm_shellIcc3 (a b : ℝ) :
    IntegrableOn (fun k : Vec3 ↦ ‖k‖⁻¹) (shellIcc3 a b) := by
  rw [integrableOn_radial_shellIcc3_iff_shellIoo3 (f := fun r : ℝ ↦ r⁻¹)]
  exact integrableOn_inv_norm_shellIoo3 a b

/-- Exact radial integral `∫_{a < ‖k‖ < b} ‖k‖⁻¹ dk = 2π (b² - a²)` for `0 ≤ a ≤ b`. -/
theorem integral_shellIoo3_inv_norm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ k in shellIoo3 a b, ‖k‖⁻¹) = 2 * Real.pi * (b ^ 2 - a ^ 2) := by
  rw [shellIoo3_eq_preimage, integral_radial_preimage (fun r : ℝ ↦ r⁻¹) measurableSet_Ioo,
    Ioo_inter_Ioi_of_nonneg ha]
  have hcongr : EqOn (fun r : ℝ ↦ r ^ 2 * r⁻¹) (fun r : ℝ ↦ r) (Ioo a b) := by
    intro r hr
    have hr0 : r ≠ 0 := (ha.trans_lt hr.1).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, integral_id]
  ring

/-- Exact radial integral `∫_{a ≤ ‖k‖ ≤ b} ‖k‖⁻¹ dk = 2π (b² - a²)` for `0 ≤ a ≤ b`. -/
theorem integral_shellIcc3_inv_norm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ k in shellIcc3 a b, ‖k‖⁻¹) = 2 * Real.pi * (b ^ 2 - a ^ 2) := by
  rw [integral_radial_shellIcc3_eq_shellIoo3 (fun r : ℝ ↦ r⁻¹),
    integral_shellIoo3_inv_norm ha hab]

/-- Exact radial integral `∫_{‖k‖ < R} ‖k‖⁻¹ dk = 2π R²` for `0 ≤ R`. -/
theorem integral_ball3_inv_norm {R : ℝ} (hR : 0 ≤ R) :
    (∫ k in ball3 R, ‖k‖⁻¹) = 2 * Real.pi * R ^ 2 := by
  rw [ball3_eq_preimage, integral_radial_preimage (fun r : ℝ ↦ r⁻¹) measurableSet_Iio]
  have hset : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by
    ext r
    simp [and_comm]
  rw [hset]
  have h := integral_shellIoo3_inv_norm (a := 0) (b := R) le_rfl hR
  rw [shellIoo3_eq_preimage, integral_radial_preimage (fun r : ℝ ↦ r⁻¹) measurableSet_Ioo,
    Ioo_inter_Ioi_of_nonneg le_rfl] at h
  linarith

/-- Exact radial integral `∫_{i ≤ ‖k‖ ≤ i + 1} ‖k‖⁻¹ dk = 2π (2i + 1)` over the `i`-th unit
shell (`i : ℕ`). -/
theorem integral_unitShell_inv_norm (i : ℕ) :
    (∫ k in shellIcc3 (i : ℝ) ((i : ℝ) + 1), ‖k‖⁻¹) = 2 * Real.pi * (2 * (i : ℝ) + 1) := by
  rw [integral_shellIcc3_inv_norm (Nat.cast_nonneg i) (by linarith)]
  ring

/-- Lower bound `2π exp(p) ≤ ∫_{exp(p/2) < ‖k‖ < exp(p)} ‖k‖⁻¹ dk` for `log 2 ≤ p`. -/
theorem integral_exp_shell_inv_norm {p : ℝ} (hp : Real.log 2 ≤ p) :
    2 * Real.pi * Real.exp p ≤ ∫ k in shellIoo3 (Real.exp (p / 2)) (Real.exp p), ‖k‖⁻¹ := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hp0 : 0 ≤ p := hlog2.trans hp
  rw [integral_shellIoo3_inv_norm (Real.exp_pos (p / 2)).le
    (Real.exp_le_exp.mpr (by linarith))]
  have hexp_half : Real.exp (p / 2) ^ 2 = Real.exp p := by
    rw [sq, ← Real.exp_add, add_halves]
  have hexp_ge : 2 ≤ Real.exp p := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp p := Real.exp_le_exp.mpr hp
  rw [hexp_half]
  have hexp_pos : 0 < Real.exp p := Real.exp_pos p
  have hsub : Real.exp p ≤ Real.exp p ^ 2 - Real.exp p := by
    nlinarith
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

/-! ### 4. Finite-sum norm squared inequalities and super-exponential product series -/

/-- For any finite family of vectors `v` in a normed additive commutative group,
`‖∑ i ∈ s, v i‖² ≤ s.card * ∑ i ∈ s, ‖v i‖²`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have hsq : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

/-- Coarse finite-sum norm squared bound
`‖∑ i ∈ s, v i‖² ≤ (s.card)² * ∑ i ∈ s, ‖v i‖²`. -/
theorem norm_sum_sq_le_card_sq_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  refine (norm_sum_sq_le_card_mul_sum_norm_sq s v).trans ?_
  have hsum : 0 ≤ ∑ i ∈ s, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hcard : (s.card : ℝ) ≤ (s.card : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero s.card
  exact mul_le_mul_of_nonneg_right hcard hsum

/-- Super-exponential recursive decay product
`∏_{j=0}^{k-1} C (2(j+1)) exp(-2(m + 2(j+1))) = ∏_{j=2,4,...}^{2k} C j exp(-2(m+j))`. -/
def decayProd (C : ℝ) (m k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (C * (2 * (j + 1) : ℝ) * Real.exp (-2 * ((m : ℝ) + 2 * (j + 1 : ℝ))))

@[simp, grind =]
theorem decayProd_zero (C : ℝ) (m : ℕ) : decayProd C m 0 = 1 := by
  simp [decayProd]

theorem decayProd_succ (C : ℝ) (m k : ℕ) :
    decayProd C m (k + 1) =
      decayProd C m k * (C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((m : ℝ) + 2 * (k + 1 : ℝ)))) :=
  Finset.prod_range_succ _ k

theorem decayProd_nonneg {C : ℝ} (hC : 0 ≤ C) (m k : ℕ) : 0 ≤ decayProd C m k := by
  unfold decayProd
  refine Finset.prod_nonneg fun j _ ↦ ?_
  positivity

/-- For `0 ≤ C`, `decayProd C m k` is antitone in the base sector index `m`. -/
theorem decayProd_antitone_m {C : ℝ} (hC : 0 ≤ C) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (k : ℕ) :
    decayProd C m₂ k ≤ decayProd C m₁ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [decayProd_succ, decayProd_succ]
    have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
    have hexp : Real.exp (-2 * ((m₂ : ℝ) + 2 * (k + 1 : ℝ))) ≤
        Real.exp (-2 * ((m₁ : ℝ) + 2 * (k + 1 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hstep :
        C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((m₂ : ℝ) + 2 * (k + 1 : ℝ))) ≤
          C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((m₁ : ℝ) + 2 * (k + 1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    exact mul_le_mul ih hstep (by positivity) (decayProd_nonneg hC m₁ k)

private theorem two_mul_add_one_mul_exp_le (m j : ℕ) :
    (2 * (j + 1) : ℝ) * Real.exp (-2 * ((m : ℝ) + 2 * (j + 1 : ℝ))) ≤
      (2 * ((j : ℝ) + 1))⁻¹ := by
  have hjpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
  have h1 : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * ((j : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (2 * ((j : ℝ) + 1))]
  have h2 : (2 * ((j : ℝ) + 1)) ^ 2 ≤ Real.exp (2 * ((m : ℝ) + 2 * ((j : ℝ) + 1))) := by
    calc
      (2 * ((j : ℝ) + 1)) ^ 2 ≤ (Real.exp (2 * ((j : ℝ) + 1))) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_pos hjpos, abs_of_pos (Real.exp_pos _)])
      _ = Real.exp (4 * ((j : ℝ) + 1)) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      _ ≤ Real.exp (2 * ((m : ℝ) + 2 * ((j : ℝ) + 1))) := by
        refine Real.exp_le_exp.mpr ?_
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    2 * ((j : ℝ) + 1) = (2 * ((j : ℝ) + 1))⁻¹ * (2 * ((j : ℝ) + 1)) ^ 2 := by
      field_simp
    _ ≤ (2 * ((j : ℝ) + 1))⁻¹ * Real.exp (2 * ((m : ℝ) + 2 * ((j : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The super-exponential product sequence `k ↦ decayProd C m k` is summable for any `0 ≤ C` and
`m : ℕ`. -/
theorem summable_decayProd {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    Summable (fun k : ℕ ↦ decayProd C m k) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  rw [eventually_atTop]
  refine ⟨⌊C⌋₊, fun k hk ↦ ?_⟩
  rw [Real.norm_of_nonneg (decayProd_nonneg hC m (k + 1)),
    Real.norm_of_nonneg (decayProd_nonneg hC m k), decayProd_succ, mul_comm (decayProd C m k)]
  refine mul_le_mul_of_nonneg_right ?_ (decayProd_nonneg hC m k)
  have hfactor : C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((m : ℝ) + 2 * (k + 1 : ℝ))) ≤
      C * (2 * ((k : ℝ) + 1))⁻¹ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (two_mul_add_one_mul_exp_le m k) hC
  refine hfactor.trans ?_
  have hkC : C < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one C).trans_le (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hkpos : 0 < 2 * ((k : ℝ) + 1) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hkpos]
  linarith

private theorem weighted_decayProd_le_const_mul_decayProd {C : ℝ} (hC : 0 ≤ C) (m k : ℕ) :
    ((m + 2 * (k + 1) : ℝ) ^ 2) * decayProd C m (k + 1) ≤ (27 * C) * decayProd C m k := by
  let x : ℝ := (m : ℝ) + 2 * (k + 1 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx_bound : x ≤ 3 * Real.exp (x / 3) := by
    have := Real.add_one_le_exp (x / 3)
    linarith
  have hx3 : x ^ 3 ≤ 27 * Real.exp (2 * x) := by
    calc
      x ^ 3 ≤ (3 * Real.exp (x / 3)) ^ 3 := by gcongr
      _ = 27 * Real.exp x := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
        ring_nf
      _ ≤ 27 * Real.exp (2 * x) := by
        gcongr
        linarith
  have h2k_le_x : (2 * (k + 1) : ℝ) ≤ x := by
    dsimp [x]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hprod : x ^ 2 * (2 * (k + 1) : ℝ) * Real.exp (-2 * x) ≤ 27 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc
      x ^ 2 * (2 * (k + 1) : ℝ) ≤ x ^ 2 * x :=
        mul_le_mul_of_nonneg_left h2k_le_x (sq_nonneg x)
      _ = x ^ 3 := by ring
      _ ≤ 27 * Real.exp (2 * x) := hx3
  have hx_eq : (m + 2 * (k + 1) : ℝ) = x := rfl
  rw [decayProd_succ, hx_eq]
  calc
    x ^ 2 * (decayProd C m k * (C * (2 * (k + 1) : ℝ) * Real.exp (-2 * x)))
      = (C * decayProd C m k) * (x ^ 2 * (2 * (k + 1) : ℝ) * Real.exp (-2 * x)) := by ring
    _ ≤ (C * decayProd C m k) * 27 :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg hC (decayProd_nonneg hC m k))
    _ = (27 * C) * decayProd C m k := by ring

/-- The quadratically weighted super-exponential product sequence
`k ↦ (m + 2(k+1))² * decayProd C m (k + 1)` is summable for any `0 ≤ C` and `m : ℕ`. -/
theorem summable_weighted_decayProd {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    Summable (fun k : ℕ ↦ ((m + 2 * (k + 1) : ℝ) ^ 2) * decayProd C m (k + 1)) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (decayProd_nonneg hC m (k + 1)))
    (fun k ↦ weighted_decayProd_le_const_mul_decayProd hC m k)
    ((summable_decayProd hC m).mul_left (27 * C))

private theorem weighted_decayProd_le_zero {C : ℝ} (hC : 0 ≤ C) (m k : ℕ) :
    ((m + 2 * (k + 1) : ℝ) ^ 2) * decayProd C m (k + 1) ≤
      ((2 * (k + 1) : ℝ) ^ 2) * decayProd C 0 (k + 1) := by
  have hk1 : (1 : ℝ) ≤ (2 * (k + 1) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
  have hm_exp : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := Real.add_one_le_exp (m : ℝ)
  have hlin : (m + 2 * (k + 1) : ℝ) ≤ Real.exp (m : ℝ) * (2 * (k + 1) : ℝ) := by
    calc
      (m + 2 * (k + 1) : ℝ) = (m : ℝ) * 1 + (2 * (k + 1) : ℝ) := by ring
      _ ≤ (m : ℝ) * (2 * (k + 1) : ℝ) + (2 * (k + 1) : ℝ) := by
        gcongr
      _ = ((m : ℝ) + 1) * (2 * (k + 1) : ℝ) := by ring
      _ ≤ Real.exp (m : ℝ) * (2 * (k + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hm_exp (by positivity)
  have hsq : (m + 2 * (k + 1) : ℝ) ^ 2 ≤
      Real.exp (2 * (m : ℝ)) * (2 * (k + 1) : ℝ) ^ 2 := by
    calc
      (m + 2 * (k + 1) : ℝ) ^ 2 ≤ (Real.exp (m : ℝ) * (2 * (k + 1) : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact hlin)
      _ = Real.exp (2 * (m : ℝ)) * (2 * (k + 1) : ℝ) ^ 2 := by
        rw [mul_pow, sq (Real.exp (m : ℝ)), ← Real.exp_add, ← two_mul]
  have hdecay : decayProd C m (k + 1) ≤
      Real.exp (-2 * (m : ℝ)) * decayProd C 0 (k + 1) := by
    rw [decayProd_succ C m k, decayProd_succ C 0 k]
    have hexp_split :
        Real.exp (-2 * ((m : ℝ) + 2 * (k + 1 : ℝ))) =
          Real.exp (-2 * (m : ℝ)) * Real.exp (-2 * ((0 : ℕ) + 2 * (k + 1 : ℝ))) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [hexp_split]
    have hanti := decayProd_antitone_m hC (Nat.zero_le m) k
    have hfactor_nonneg :
        0 ≤ Real.exp (-2 * (m : ℝ)) *
          (C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((0 : ℕ) + 2 * (k + 1 : ℝ)))) := by
      positivity
    calc
      decayProd C m k *
          (C * (2 * (k + 1) : ℝ) *
            (Real.exp (-2 * (m : ℝ)) * Real.exp (-2 * ((0 : ℕ) + 2 * (k + 1 : ℝ)))))
        = decayProd C m k *
            (Real.exp (-2 * (m : ℝ)) *
              (C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((0 : ℕ) + 2 * (k + 1 : ℝ))))) := by
          ring
      _ ≤ decayProd C 0 k *
            (Real.exp (-2 * (m : ℝ)) *
              (C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((0 : ℕ) + 2 * (k + 1 : ℝ))))) :=
          mul_le_mul_of_nonneg_right hanti hfactor_nonneg
      _ = Real.exp (-2 * (m : ℝ)) *
            (decayProd C 0 k *
              (C * (2 * (k + 1) : ℝ) * Real.exp (-2 * ((0 : ℕ) + 2 * (k + 1 : ℝ))))) := by
          ring
  calc
    ((m + 2 * (k + 1) : ℝ) ^ 2) * decayProd C m (k + 1)
      ≤ (Real.exp (2 * (m : ℝ)) * (2 * (k + 1) : ℝ) ^ 2) *
          (Real.exp (-2 * (m : ℝ)) * decayProd C 0 (k + 1)) :=
        mul_le_mul hsq hdecay (decayProd_nonneg hC m (k + 1)) (by positivity)
    _ = (Real.exp (2 * (m : ℝ)) * Real.exp (-2 * (m : ℝ))) *
          (((2 * (k + 1) : ℝ) ^ 2) * decayProd C 0 (k + 1)) := by ring
    _ = ((2 * (k + 1) : ℝ) ^ 2) * decayProd C 0 (k + 1) := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

/-- The uniform positive constant `C₁` bounding
`∑_{k=0}^∞ 8π (m + 2(k+1))² ∏_{j=2,4,...}^{2(k+1)} (10π² j e^{-2(m+j)})` for all `m : ℕ`. -/
def constC1 : ℝ :=
  ∑' k : ℕ, 8 * Real.pi * ((2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) 0 (k + 1)

/-- The uniform positive constant `C₂` bounding
`∑_{k=0}^∞ ∏_{j=2,4,...}^{2k} ((2π)² j e^{-2(m+j)})` for all `m : ℕ`. -/
def constC2 : ℝ :=
  ∑' k : ℕ, decayProd ((2 * Real.pi) ^ 2) 0 k

theorem decayProd_def (C : ℝ) (m k : ℕ) :
    decayProd C m k =
      ∏ j ∈ Finset.range k,
        (C * (2 * (j + 1) : ℝ) * Real.exp (-2 * ((m : ℝ) + 2 * (j + 1 : ℝ)))) := by
  rfl

theorem constC1_def :
    constC1 =
      ∑' k : ℕ, 8 * Real.pi * ((2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) 0 (k + 1) := by
  rfl

theorem constC2_def :
    constC2 = ∑' k : ℕ, decayProd ((2 * Real.pi) ^ 2) 0 k := by
  rfl

theorem constC1_pos : 0 < constC1 := by
  have hC : 0 ≤ 10 * Real.pi ^ 2 := by positivity
  have hsum : Summable (fun k : ℕ ↦
      8 * Real.pi * ((2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) 0 (k + 1)) := by
    simpa [mul_assoc] using (summable_weighted_decayProd hC 0).mul_left (8 * Real.pi)
  have h0 : 0 < 8 * Real.pi * ((2 * ((0 : ℕ) + 1) : ℝ) ^ 2) *
      decayProd (10 * Real.pi ^ 2) 0 (0 + 1) := by
    rw [decayProd_succ, decayProd_zero]
    positivity
  exact h0.trans_le (hsum.le_tsum 0 fun k _ ↦ by
    have := decayProd_nonneg hC 0 (k + 1)
    positivity)

theorem constC2_pos : 0 < constC2 := by
  have hC : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
  have hsum := summable_decayProd hC 0
  have h0 : 0 < decayProd ((2 * Real.pi) ^ 2) 0 0 := by
    simp
  exact h0.trans_le (hsum.le_tsum 0 fun k _ ↦ decayProd_nonneg hC 0 k)

/-- Uniform upper bound `∑' k, 8π (m + 2(k+1))² decayProd (10π²) m (k+1) ≤ constC1` across all
base sectors `m : ℕ`. -/
theorem tsum_weighted_decayProd_le_constC1 (m : ℕ) :
    (∑' k : ℕ, 8 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) *
      decayProd (10 * Real.pi ^ 2) m (k + 1)) ≤ constC1 := by
  have hC : 0 ≤ 10 * Real.pi ^ 2 := by positivity
  have hsum_m : Summable (fun k : ℕ ↦
      8 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) m (k + 1)) := by
    simpa [mul_assoc] using (summable_weighted_decayProd hC m).mul_left (8 * Real.pi)
  have hsum_0 : Summable (fun k : ℕ ↦
      8 * Real.pi * ((2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) 0 (k + 1)) := by
    simpa [mul_assoc] using (summable_weighted_decayProd hC 0).mul_left (8 * Real.pi)
  refine hsum_m.tsum_le_tsum (fun k ↦ ?_) hsum_0
  have hle := weighted_decayProd_le_zero hC m k
  have hpi : 0 ≤ 8 * Real.pi := by positivity
  calc
    8 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) m (k + 1)
      = 8 * Real.pi * (((m + 2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) m (k + 1)) := by
        ring
    _ ≤ 8 * Real.pi * (((2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) 0 (k + 1)) :=
        mul_le_mul_of_nonneg_left hle hpi
    _ = 8 * Real.pi * ((2 * (k + 1) : ℝ) ^ 2) * decayProd (10 * Real.pi ^ 2) 0 (k + 1) := by
        ring

/-- Uniform upper bound `∑' k, decayProd ((2π)²) m k ≤ constC2` across all base sectors `m : ℕ`. -/
theorem tsum_decayProd_le_constC2 (m : ℕ) :
    (∑' k : ℕ, decayProd ((2 * Real.pi) ^ 2) m k) ≤ constC2 := by
  have hC : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
  exact (summable_decayProd hC m).tsum_le_tsum
    (fun k ↦ decayProd_antitone_m hC (Nat.zero_le m) k)
    (summable_decayProd hC 0)

end Papers.arxiv_2311_12870
end
end
