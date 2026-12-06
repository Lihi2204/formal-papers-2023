module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhe Zhang, Hua Wang, "Several
   inequalities concerning interpolation in classical Fourier analysis", arXiv:2303.01981,
   https://arxiv.org/abs/2303.01981. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

/-!
# Sharp John–Nirenberg and Calderón–Zygmund Moment Engines on Coordinate Space

This module develops under standard Lean axioms the coordinate-space (`Fin n → ℝ`) harmonic
analysis engines underlying the `L^p ∩ \mathrm{BMO}` and Morrey–`\mathrm{BMO}` interpolation
inequalities of Zhang and Wang:

1. **Layer-cake `q`-th power formulas** expressing `∫⁻ x, ‖g x‖ₑ ^ q ∂μ` and its set-restricted
   counterpart in terms of strict superlevel distribution functions.
2. **Gamma and elementary growth estimates**, including the shifted Euler integral bound
   `∫⁻_{t > 0} e^{-t} (t + a)^{q - 1} ≤ e^a Γ(q)`, the elementary upper bound
   `Γ(q + 1) ≤ 2 q^q` for `0 < q`, and `t^{-α} \log t ≤ (e α)⁻¹` for `0 < α` and `1 ≤ t`.
3. **Sharp Grafakos John–Nirenberg inequality on cubes** (`Metric.closedBall c r` in the sup norm
   of `Fin n → ℝ`) with constants `C₁ = e` and `C₂ = (2^n e)⁻¹`, proved by iterating the
   Calderón–Zygmund decomposition at height `e M`, together with specialization to
   `TauCeti.MemBMO` and `q`-th oscillation moment bounds.
4. **Calderón–Zygmund + John–Nirenberg `L^q` moment engines** with explicit constant
   `czBMOMomentConst p q n` both on the whole space `Fin n → ℝ` and localized to a closed cube
   `Metric.closedBall c r` whose `L^p` average is bounded by `‖g‖_{\mathrm{BMO}}^p`, as well as
   dyadic closed-cube average telescoping.

## Main declarations

* `Papers.«arxiv-2303.01981».lintegral_rpow_eq_lintegral_meas_lt`,
  `Papers.«arxiv-2303.01981».setLIntegral_rpow_eq_lintegral_meas_lt`: layer-cake representation
  of `q`-th power lower integrals.
* `Papers.«arxiv-2303.01981».lintegral_exp_neg_mul_add_rpow_le`,
  `Papers.«arxiv-2303.01981».gamma_add_one_le_two_mul_rpow`,
  `Papers.«arxiv-2303.01981».rpow_neg_mul_log_le`: Gamma and elementary growth estimates.
* `Papers.«arxiv-2303.01981».volume_gt_sub_setAverage_closedBall_le`,
  `Papers.«arxiv-2303.01981».volume_gt_sub_setAverage_closedBall_eq_zero_of_zero`,
  `Papers.«arxiv-2303.01981».volume_gt_sub_setAverage_closedBall_le_of_memBMO`,
  `Papers.«arxiv-2303.01981».setLIntegral_sub_setAverage_closedBall_rpow_le_of_memBMO`: sharp
  John–Nirenberg inequality on sup-norm cubes with constants `C₁ = e` and `C₂ = (2^n e)⁻¹`.
* `Papers.«arxiv-2303.01981».czBMOMomentConst`,
  `Papers.«arxiv-2303.01981».lintegral_rpow_le_czBMOMomentConst_of_memLp_memBMO`,
  `Papers.«arxiv-2303.01981».setLIntegral_closedBall_rpow_le_czBMOMomentConst_of_avg_le`,
  `Papers.«arxiv-2303.01981».abs_setAverage_closedBall_sub_le`: Calderón–Zygmund + John–Nirenberg
  `L^q` moment engines and dyadic closed-cube average telescoping.

## Source correspondence

* `main.tex`, Theorem 2.4 (lines 230–236):
  `volume_gt_sub_setAverage_closedBall_le` and `volume_gt_sub_setAverage_closedBall_le_of_memBMO`.
* `main.tex`, Theorem 2.5 (lines 240–365) and
  Remark 2.6(1) (lines 369–382): `czBMOMomentConst`,
  `lintegral_rpow_le_czBMOMomentConst_of_memLp_memBMO`, `lintegral_exp_neg_mul_add_rpow_le`, and
  `gamma_add_one_le_two_mul_rpow`.
* `main.tex`, Theorem 2.10 (lines 462–625):
  localized cube moment engine `setLIntegral_closedBall_rpow_le_czBMOMomentConst_of_avg_le`,
  oscillation moments `setLIntegral_sub_setAverage_closedBall_rpow_le_of_memBMO`, and dyadic
  average telescoping `abs_setAverage_closedBall_sub_le`.
-/

public section

namespace Papers.arxiv_2303_01981

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-! ### 1. Layer-cake `q`-th power integral wrappers -/

/-- Layer-cake representation of the `q`-th power lower integral `∫⁻ x, ‖g x‖ₑ ^ q ∂μ` in terms
of the strict superlevel distribution function `μ {x | lam < |g x|}` for `0 < q`. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : AEMeasurable g μ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, ‖g x‖ₑ ^ q ∂μ =
      ∫⁻ lam in Set.Ioi (0 : ℝ), μ {x | lam < |g x|} * ENNReal.ofReal (q * lam ^ (q - 1)) := by
  have hpoint (x : α) : ‖g x‖ₑ ^ q = ENNReal.ofReal (|g x| ^ q) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  simp_rw [hpoint]
  rw [MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun x => abs_nonneg (g x)) (continuous_abs.measurable.comp_aemeasurable hg) hq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun lam => ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal q), mul_assoc, ← ENNReal.ofReal_mul hq.le]

/-- Layer-cake representation of the restricted `q`-th power lower integral
`∫⁻ x in S, ‖g x‖ₑ ^ q ∂μ` over a measurable set `S` for `0 < q`. -/
theorem setLIntegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {g : α → ℝ} (hg : AEMeasurable g (μ.restrict S))
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ x in S, ‖g x‖ₑ ^ q ∂μ =
      ∫⁻ lam in Set.Ioi (0 : ℝ), μ {x ∈ S | lam < |g x|} * ENNReal.ofReal (q * lam ^ (q - 1)) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt hg hq]
  refine lintegral_congr fun lam => ?_
  congr 1
  rw [Measure.restrict_apply' hS]
  congr 1
  ext x
  exact and_comm

/-! ### 2. Gamma and elementary growth estimates -/

/-- Affine change of variables `u = A * t + L` (`0 < A`) for lower integrals on `(L, ∞)`. -/
private theorem setLIntegral_Ioi_comp_mul_add {A L : ℝ} (hA : 0 < A) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ioi L, g u = ENNReal.ofReal A * ∫⁻ t in Set.Ioi (0 : ℝ), g (A * t + L) := by
  let e : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.smulOfNeZero A hA.ne').trans (Homeomorph.addRight L)).toMeasurableEquiv
  have he_apply (t : ℝ) : e t = A * t + L := rfl
  have hmap : (volume : Measure ℝ).map e = ENNReal.ofReal A⁻¹ • volume := by
    have hcomp : ⇑e = (· + L) ∘ (A • ·) := funext he_apply
    rw [hcomp, ← Measure.map_map (measurable_add_const L) (measurable_const_smul A),
      Measure.map_addHaar_smul _ hA.ne', Measure.map_smul, map_add_right_eq_self,
      Module.finrank_self, pow_one, abs_of_pos (inv_pos.2 hA)]
    exact (measurable_add_const L).aemeasurable
  have hpre : e ⁻¹' Set.Ioi L = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [mem_preimage, mem_Ioi, he_apply, lt_add_iff_pos_left, mul_pos_iff_of_pos_left hA]
  have hint := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap g (Set.Ioi L)
  rw [hpre] at hint
  simp_rw [he_apply] at hint
  rw [hint, ← mul_assoc, ← ENNReal.ofReal_mul hA.le, mul_inv_cancel₀ hA.ne', ENNReal.ofReal_one,
    one_mul]

/-- Shifted Euler Gamma integral estimate: for `0 < q` and `0 ≤ a`,
`∫⁻ t in Ioi 0, ofReal (exp (-t) * (t + a) ^ (q - 1)) ≤ ofReal (exp a * Gamma q)`. -/
theorem lintegral_exp_neg_mul_add_rpow_le {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * (t + a) ^ (q - 1)) ≤
      ENNReal.ofReal (Real.exp a * Real.Gamma q) := by
  let f : ℝ → ℝ := fun u => Real.exp (-u) * u ^ (q - 1)
  have hrew : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * (t + a) ^ (q - 1)) =
      ENNReal.ofReal (Real.exp a) * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f (t + a)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos a).le]
    congr 1
    simp only [f, ← mul_assoc, ← Real.exp_add]
    ring_nf
  have hshift : ∫⁻ u in Set.Ioi a, ENNReal.ofReal (f u) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f (t + a)) := by
    simpa [one_mul] using
      setLIntegral_Ioi_comp_mul_add (A := 1) (L := a) one_pos (fun u => ENNReal.ofReal (f u))
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := Real.GammaIntegral_convergent hq
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
  rw [hrew, ← hshift, ENNReal.ofReal_mul (Real.exp_pos a).le]
  gcongr
  calc ∫⁻ u in Set.Ioi a, ENNReal.ofReal (f u)
      ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (f u) := lintegral_mono_set (Set.Ioi_subset_Ioi ha)
    _ = ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), f u) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal (Real.Gamma q) := by rw [Real.Gamma_eq_integral hq]

/-- Elementary upper bound `Γ(q + 1) ≤ 2 * q ^ q` valid for every `0 < q`. -/
theorem gamma_add_one_le_two_mul_rpow {q : ℝ} (hq : 0 < q) :
    Real.Gamma (q + 1) ≤ 2 * q ^ q := by
  have hq1 : 0 < q + 1 := by linarith
  rw [Real.Gamma_eq_integral hq1, add_sub_cancel_right]
  have hexp_int_eq : ∫ t : ℝ in Set.Ioi 0, Real.exp (-(1 / 2 * t)) = 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := 1 / 2) one_pos one_half_pos
    simpa [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one] using h
  have hexp_intble : IntegrableOn (fun t : ℝ => q ^ q * Real.exp (-(1 / 2 * t))) (Set.Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => q ^ q * Real.exp (-(1 / 2) * x)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (b := 1 / 2) one_half_pos).const_mul (q ^ q)
    exact IntegrableOn.congr_fun h (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
  have hgamma_intble : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ q) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent hq1
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_log two_pos h2e).trans_eq (Real.log_exp 1)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ q ≤ q ^ q * Real.exp (-(1 / 2 * t)) := by
    intro t ht
    rw [mem_Ioi] at ht
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht (mul_pos two_pos hq))
    rw [Real.log_div ht.ne' (mul_pos two_pos hq).ne', Real.log_mul two_pos.ne' hq.ne'] at hlog
    have hmul : q * (Real.log t - (Real.log 2 + Real.log q)) ≤ q * (t / (2 * q) - 1) :=
      mul_le_mul_of_nonneg_left hlog hq.le
    have hqt : q * (t / (2 * q) - 1) = 1 / 2 * t - q := by
      field_simp [hq.ne']
    have hexp_le : Real.exp (Real.log t * q - 1 / 2 * t) ≤ Real.exp (Real.log q * q) := by
      refine Real.exp_le_exp.2 ?_
      have hqlog2 : q * Real.log 2 ≤ q * 1 := mul_le_mul_of_nonneg_left hlog2 hq.le
      linarith
    rw [sub_eq_add_neg, Real.exp_add, ← Real.rpow_def_of_pos ht, ← Real.rpow_def_of_pos hq]
      at hexp_le
    calc Real.exp (-t) * t ^ q
        = (t ^ q * Real.exp (-(1 / 2 * t))) * Real.exp (-(1 / 2 * t)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ q ^ q * Real.exp (-(1 / 2 * t)) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
  calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ q
      ≤ ∫ t in Set.Ioi (0 : ℝ), q ^ q * Real.exp (-(1 / 2 * t)) :=
        setIntegral_mono_on hgamma_intble hexp_intble measurableSet_Ioi hpt
    _ = q ^ q * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 * t)) := integral_const_mul _ _
    _ = 2 * q ^ q := by rw [hexp_int_eq, mul_comm]

/-- Elementary logarithmic decay estimate: for `0 < α` and `1 ≤ t`,
`t ^ (-α) * log t ≤ (exp 1 * α)⁻¹`. -/
theorem rpow_neg_mul_log_le {α t : ℝ} (hα : 0 < α) (ht : 1 ≤ t) :
    t ^ (-α) * Real.log t ≤ (Real.exp 1 * α)⁻¹ := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hexp := Real.add_one_le_exp (α * Real.log t - 1)
  rw [sub_add_cancel, sub_eq_add_neg, Real.exp_add, mul_comm α (Real.log t),
    ← Real.rpow_def_of_pos ht0, mul_comm (Real.log t) α, Real.exp_neg] at hexp
  have hmul : t ^ (-α) * α⁻¹ * (α * Real.log t) ≤ t ^ (-α) * α⁻¹ * (t ^ α * (Real.exp 1)⁻¹) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have hcancel1 : t ^ (-α) * α⁻¹ * (α * Real.log t) = t ^ (-α) * Real.log t := by
    rw [mul_assoc, inv_mul_cancel_left₀ hα.ne']
  have hcancel2 : t ^ (-α) * α⁻¹ * (t ^ α * (Real.exp 1)⁻¹) = (Real.exp 1 * α)⁻¹ := by
    have ht_inv : t ^ (-α) * t ^ α = 1 := by
      rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
    calc t ^ (-α) * α⁻¹ * (t ^ α * (Real.exp 1)⁻¹)
        = (t ^ (-α) * t ^ α) * (α⁻¹ * (Real.exp 1)⁻¹) := by ring
      _ = (Real.exp 1 * α)⁻¹ := by rw [ht_inv, one_mul, mul_inv_rev]
  rwa [hcancel1, hcancel2] at hmul

/-! ### 3. Sharp Grafakos John–Nirenberg inequality on `Fin n → ℝ` -/

/-- Open and closed sup-norm balls of nonzero radius in `Fin n → ℝ` agree almost everywhere with
respect to Lebesgue measure. -/
private theorem ball_ae_eq_closedBall {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) :
    Metric.ball c r =ᵐ[volume] Metric.closedBall c r := by
  rw [← measure_symmDiff_eq_zero_iff, symmDiff_of_le Metric.ball_subset_closedBall,
    Metric.closedBall_sdiff_ball]
  exact Measure.addHaar_sphere_of_ne_zero volume c hr

/-- Affine measurable equivalence `y ↦ (2 * r) • y + (c - fun _ => r)` carrying the unit dyadic
cube onto `Metric.closedBall c r` up to its null boundary. -/
private noncomputable def cubeEquiv {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  ((Homeomorph.smulOfNeZero (2 * r) (by positivity)).trans
    (Homeomorph.addRight (c - fun _ => r))).toMeasurableEquiv

private theorem cubeEquiv_apply {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (y : Fin n → ℝ) :
    cubeEquiv c hr y = (2 * r) • y + (c - fun _ => r) :=
  rfl

private theorem map_cubeEquiv {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Fin n → ℝ)).map (cubeEquiv c hr) =
      ENNReal.ofReal ((2 * r) ^ n)⁻¹ • volume := by
  have h : ⇑(cubeEquiv c hr) = (· + (c - fun _ => r)) ∘ ((2 * r) • ·) :=
    funext (cubeEquiv_apply c hr)
  rw [h, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    Measure.map_addHaar_smul _ (by positivity), Measure.map_smul, map_add_right_eq_self,
    Module.finrank_fin_fun, abs_of_pos (by positivity)]
  exact (measurable_add_const _).aemeasurable

private theorem preimage_cubeEquiv_closedBall {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (z : Fin n → ℝ) (ρ : ℝ) :
    cubeEquiv c hr ⁻¹' Metric.closedBall (cubeEquiv c hr z) (2 * r * ρ) =
      Metric.closedBall z ρ := by
  ext y
  simp only [mem_preimage, mem_closedBall, dist_eq_norm, cubeEquiv_apply,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
  exact mul_le_mul_iff_right₀ (by positivity)

private theorem preimage_cubeEquiv_closedBall_self {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    cubeEquiv c hr ⁻¹' Metric.closedBall c r =
      closure (TauCeti.dyadicCube 0 (0 : Fin n → ℤ)) := by
  have hz : cubeEquiv c hr (fun i => (((0 : Fin n → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) = c := by
    ext i
    simp only [cubeEquiv_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      Int.cast_zero, zero_add, zpow_zero, mul_one, smul_eq_mul]
    ring
  have hρ : 2 * r * ((2 : ℝ) ^ (0 : ℤ) / 2) = r := by
    rw [zpow_zero]
    ring
  have h := preimage_cubeEquiv_closedBall c hr
    (fun i => (((0 : Fin n → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) (2 ^ (0 : ℤ) / 2)
  rw [hz, hρ] at h
  rw [h, TauCeti.closure_dyadicCube]

/-- One Calderón–Zygmund step at height `e * M` on a dyadic cube in `Fin n → ℝ`. -/
private theorem exists_volume_lt_enorm_sub_setAverage_le_tsum_exp {n : ℕ} [Nonempty (Fin n)]
    {g : (Fin n → ℝ) → ℝ} {q₀ : ℤ × (Fin n → ℤ)} {M : ℝ≥0} (hM0 : M ≠ 0)
    (hg : IntegrableOn g (TauCeti.dyadicCube q₀.1 q₀.2) volume)
    (hMQ : ⨍⁻ x in TauCeti.dyadicCube q₀.1 q₀.2,
      ‖g x - ⨍ y in TauCeti.dyadicCube q₀.1 q₀.2, g y ∂volume‖ₑ ∂volume ≤ M)
    (N : ℕ) :
    ∃ C : Set (ℤ × (Fin n → ℤ)),
      (∀ q ∈ C, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2) ∧
      ∑' q : C, volume (TauCeti.dyadicCube q.1.1 q.1.2) ≤
        ENNReal.ofReal (Real.exp (-1)) * volume (TauCeti.dyadicCube q₀.1 q₀.2) ∧
      volume {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
          (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (Real.exp 1) * ↑(N + 1) * (M : ℝ≥0∞) <
            ‖g x - ⨍ y in TauCeti.dyadicCube q₀.1 q₀.2, g y ∂volume‖ₑ} ≤
        ∑' q : C, volume {x ∈ TauCeti.dyadicCube q.1.1 q.1.2 |
          (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (Real.exp 1) * N * (M : ℝ≥0∞) <
            ‖g x - ⨍ y in TauCeti.dyadicCube q.1.1 q.1.2, g y ∂volume‖ₑ} := by
  set Q := TauCeti.dyadicCube q₀.1 q₀.2
  set avg := ⨍ y in Q, g y ∂volume
  have hQ : MeasurableSet Q := TauCeti.measurableSet_dyadicCube q₀.1 q₀.2
  set u : (Fin n → ℝ) → ℝ≥0∞ := Q.indicator fun x => ‖g x - avg‖ₑ
  set e1 : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1)
  have he1_ge_one : (1 : ℝ≥0∞) ≤ e1 := ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one)
  have he1_ne_zero : e1 ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos 1)).ne'
  have he1_ne_top : e1 ≠ ∞ := ENNReal.ofReal_ne_top
  set t : ℝ≥0∞ := e1 * M
  set C := TauCeti.calderonZygmundCubes u t
  have ht0 : t ≠ 0 := mul_ne_zero he1_ne_zero (ENNReal.coe_ne_zero.2 hM0)
  have hum : AEMeasurable u :=
    (aemeasurable_indicator_iff hQ).2 (hg.1.sub aestronglyMeasurable_const).eNorm
  have hu_int : ∫⁻ x, u x ≤ M * volume Q := by
    rw [lintegral_indicator hQ,
      ← measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top _ _), mul_comm]
    gcongr
  have hu_top : ∫⁻ x, u x ≠ ∞ :=
    (hu_int.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (TauCeti.volume_dyadicCube_ne_top _ _).lt_top)).ne
  have hsub : ∀ q ∈ C, TauCeti.dyadicCube q.1 q.2 ⊆ Q := fun q hq =>
    TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator
      (hMQ.trans (le_mul_of_one_le_left' he1_ge_one)) hq
  have hvol : volume (⋃ q ∈ C, TauCeti.dyadicCube q.1 q.2) ≤
      ENNReal.ofReal (Real.exp (-1)) * volume Q := by
    set V := volume (⋃ q ∈ C, TauCeti.dyadicCube q.1 q.2)
    have h := (TauCeti.mul_volume_biUnion_calderonZygmundCubes_le (g := u) (t := t)).trans
      ((setLIntegral_le_lintegral _ _).trans hu_int)
    rw [show t * V = M * (e1 * V) by ring] at h
    have h2 := (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hM0) ENNReal.coe_ne_top).1 h
    have he_inv : e1⁻¹ = ENNReal.ofReal (Real.exp (-1)) := by
      simp only [e1, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos 1), Real.exp_neg]
    rw [← he_inv, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl he1_ne_zero) (.inl he1_ne_top), mul_comm]
    exact h2
  have havg : ∀ q ∈ C,
      ‖(⨍ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume) - avg‖ₑ ≤ 2 ^ n * e1 * M := by
    intro q hq
    have hgq : IntegrableOn g (TauCeti.dyadicCube q.1 q.2) := hg.mono_set (hsub q hq)
    rw [← setAverage_const (TauCeti.volume_dyadicCube_pos q.1 q.2).ne'
        (TauCeti.volume_dyadicCube_ne_top _ _) avg,
      ← setAverage_sub hgq (integrableOn_const (TauCeti.volume_dyadicCube_ne_top _ _))]
    refine (TauCeti.enorm_setAverage_le_setLAverage _ _ _).trans ?_
    refine le_of_eq_of_le (setLAverage_congr_fun (TauCeti.measurableSet_dyadicCube _ _) ?_)
      ((TauCeti.setLAverage_le_of_mem_calderonZygmundCubes hq).trans_eq ?_)
    · exact fun x hx => by simp only [u, indicator_of_mem (hsub q hq hx), Pi.sub_apply]
    · simp only [Fintype.card_fin, t, mul_assoc]
  have hae := TauCeti.ae_le_of_forall_notMem_calderonZygmundCubes hum (le_rfl : (1 : ℝ) ≤ 1)
    (by simpa only [ENNReal.rpow_one] using hu_top) ht0
  refine ⟨C, hsub, ?_, ?_⟩
  · rw [← measure_biUnion C.to_countable TauCeti.pairwiseDisjoint_calderonZygmundCubes
      fun q _ => TauCeti.measurableSet_dyadicCube _ _]
    exact hvol
  calc volume {x ∈ Q | (2 : ℝ≥0∞) ^ n * e1 * ↑(N + 1) * (M : ℝ≥0∞) < ‖g x - avg‖ₑ}
      ≤ volume (⋃ q ∈ C, {x ∈ TauCeti.dyadicCube q.1 q.2 |
          (2 : ℝ≥0∞) ^ n * e1 * N * (M : ℝ≥0∞) <
            ‖g x - ⨍ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume‖ₑ}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with x hx hxS
        simp only [mem_iUnion, mem_ofPred_eq]
        by_cases hmem : ∃ q ∈ C, x ∈ TauCeti.dyadicCube q.1 q.2
        · obtain ⟨q, hq, hxq⟩ := hmem
          refine ⟨q, hq, hxq, lt_of_not_ge fun hle => hxS.2.not_ge ?_⟩
          calc ‖g x - avg‖ₑ
              ≤ ‖g x - ⨍ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume‖ₑ +
                  ‖(⨍ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume) - avg‖ₑ := by
                simpa only [eDist_eq_eNorm_sub] using edist_triangle (g x) _ avg
            _ ≤ 2 ^ n * e1 * N * M + 2 ^ n * e1 * M := add_le_add hle (havg q hq)
            _ = 2 ^ n * e1 * ↑(N + 1) * M := by push_cast; ring
        · push Not at hmem
          have hle := hx hmem
          rw [show u x = ‖g x - avg‖ₑ from indicator_of_mem hxS.1 _] at hle
          refine absurd hxS.2 (not_lt.2 (hle.trans ?_))
          calc t = 1 * e1 * 1 * M := by ring
            _ ≤ 2 ^ n * e1 * ↑(N + 1) * M := by
              gcongr
              · exact one_le_pow₀ one_le_two
              · exact_mod_cast Nat.succ_pos N
    _ ≤ ∑' q : C, volume {x ∈ TauCeti.dyadicCube q.1.1 q.1.2 |
          (2 : ℝ≥0∞) ^ n * e1 * N * (M : ℝ≥0∞) <
            ‖g x - ⨍ y in TauCeti.dyadicCube q.1.1 q.1.2, g y ∂volume‖ₑ} :=
        measure_biUnion_le _ C.to_countable _

/-- Dyadic John–Nirenberg inequality at discrete steps `N * 2^n * e * M` with base `e⁻¹`. -/
private theorem volume_lt_enorm_sub_setAverage_le_exp_neg_pow {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {q₀ : ℤ × (Fin n → ℤ)} {M : ℝ≥0}
    (hg : IntegrableOn g (TauCeti.dyadicCube q₀.1 q₀.2) volume)
    (hM : ∀ q : ℤ × (Fin n → ℤ), TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in TauCeti.dyadicCube q.1 q.2,
        ‖g x - ⨍ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume‖ₑ ∂volume ≤ M)
    (N : ℕ) :
    volume {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
        (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (Real.exp 1) * N * (M : ℝ≥0∞) <
          ‖g x - ⨍ y in TauCeti.dyadicCube q₀.1 q₀.2, g y ∂volume‖ₑ} ≤
      ENNReal.ofReal (Real.exp (-1)) ^ N * volume (TauCeti.dyadicCube q₀.1 q₀.2) := by
  rcases isEmpty_or_nonempty (Fin n) with hfin | hfin
  · have hgconst : g = fun _ => g 0 := funext fun x => congrArg g (Subsingleton.elim x 0)
    rw [hgconst]
    simp only [setAverage_const (TauCeti.volume_dyadicCube_pos _ _).ne'
      (TauCeti.volume_dyadicCube_ne_top _ _), sub_self, eNorm_zero, not_lt_zero, and_false,
      ofPred_false, measure_empty, zero_le]
  rcases eq_or_ne M 0 with rfl | hM0
  · have hzero := TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
      hg.aestronglyMeasurable (TauCeti.volume_dyadicCube_ne_top _ _)
      (le_antisymm (by simpa using hM q₀ subset_rfl) zero_le)
    rw [ae_restrict_iff' (TauCeti.measurableSet_dyadicCube q₀.1 q₀.2)] at hzero
    refine le_trans (le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)) zero_le
    exact hzero.mono fun x hx hxS => hxS.2.ne' (by simp [hx hxS.1])
  induction N generalizing q₀ with
  | zero =>
    rw [pow_zero, one_mul]
    exact measure_mono (sep_subset _ _)
  | succ N ih =>
    obtain ⟨C, hsub, hC, hcover⟩ :=
      exists_volume_lt_enorm_sub_setAverage_le_tsum_exp hM0 hg (hM q₀ subset_rfl) N
    calc _ ≤ _ := hcover
      _ ≤ ∑' q : C, ENNReal.ofReal (Real.exp (-1)) ^ N *
            volume (TauCeti.dyadicCube q.1.1 q.1.2) :=
          _root_.tsum_le_tsum fun q =>
            ih (hg.mono_set (hsub q q.2)) fun q' hq' => hM q' (hq'.trans (hsub q q.2))
      _ = ENNReal.ofReal (Real.exp (-1)) ^ N *
            ∑' q : C, volume (TauCeti.dyadicCube q.1.1 q.1.2) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp (-1)) ^ N *
            (ENNReal.ofReal (Real.exp (-1)) * volume (TauCeti.dyadicCube q₀.1 q₀.2)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-1)) ^ (N + 1) *
            volume (TauCeti.dyadicCube q₀.1 q₀.2) := by rw [pow_succ, mul_assoc]

/-- Sharp John–Nirenberg inequality on a dyadic cube with Grafakos constants `C₁ = e` and
`C₂ = (2^n e)⁻¹`. -/
private theorem volume_gt_sub_setAverage_dyadicCube_le {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {q₀ : ℤ × (Fin n → ℤ)} {M : ℝ≥0}
    (hg : IntegrableOn g (TauCeti.dyadicCube q₀.1 q₀.2) volume)
    (hM : ∀ q : ℤ × (Fin n → ℤ), TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in TauCeti.dyadicCube q.1 q.2,
        ‖g x - ⨍ y in TauCeti.dyadicCube q.1 q.2, g y ∂volume‖ₑ ∂volume ≤ M)
    (lam : ℝ) :
    volume {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
        lam < |g x - ⨍ y in TauCeti.dyadicCube q₀.1 q₀.2, g y ∂volume|} ≤
      ENNReal.ofReal
        (Real.exp 1 * Real.exp (-(lam / ((2 : ℝ) ^ n * Real.exp 1 * (M : ℝ))))) *
        volume (TauCeti.dyadicCube q₀.1 q₀.2) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [NNReal.coe_zero, mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    exact (measure_mono (sep_subset _ _)).trans
      (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one)))
  set a : ℝ := (2 : ℝ) ^ n * Real.exp 1 * (M : ℝ)
  have ha : 0 < a := mul_pos (by positivity) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hM0))
  set N := ⌊lam / a⌋₊
  have hcast : (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (Real.exp 1) * N * (M : ℝ≥0∞) =
      ENNReal.ofReal (N * a) := by
    simp only [a]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    ring
  have hN : volume {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
        lam < |g x - ⨍ y in TauCeti.dyadicCube q₀.1 q₀.2, g y ∂volume|} ≤
      ENNReal.ofReal (Real.exp (-1)) ^ N * volume (TauCeti.dyadicCube q₀.1 q₀.2) := by
    rcases lt_or_ge lam 0 with hlam | hlam
    · have hN0 : N = 0 := Nat.floor_eq_zero.2 ((div_neg_of_neg_of_pos hlam ha).trans one_pos)
      rw [hN0, pow_zero, one_mul]
      exact measure_mono (sep_subset _ _)
    refine le_trans (measure_mono ?_) (volume_lt_enorm_sub_setAverage_le_exp_neg_pow hg hM N)
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hNa : N * a ≤ lam := (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg hlam ha.le))
    rw [hcast, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff ((hNa.trans_lt hx.2).trans_le' (by positivity))]
    exact hNa.trans_lt hx.2
  refine hN.trans (mul_le_mul_left ?_ _)
  have hlt : lam / a < N + 1 := Nat.lt_floor_add_one _
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (-1) ^ N = Real.exp (-(N : ℝ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ Real.exp (1 + -(lam / a)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * Real.exp (-(lam / a)) := Real.exp_add 1 _

/-- Sharp John–Nirenberg inequality on a closed sup-norm cube `Metric.closedBall c r ⊆ Fin n → ℝ`
with constants `C₁ = e` and `C₂ = (2^n e)⁻¹`. -/
theorem volume_gt_sub_setAverage_closedBall_le {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {c : Fin n → ℝ} {r : ℝ} {M : ℝ≥0}
    (hg : IntegrableOn g (Metric.closedBall c r) volume)
    (hM : ∀ y ρ, Metric.closedBall y ρ ⊆ Metric.closedBall c r →
      ⨍⁻ x in Metric.closedBall y ρ,
        ‖g x - ⨍ z in Metric.closedBall y ρ, g z ∂volume‖ₑ ∂volume ≤ M)
    (lam : ℝ) :
    volume {x ∈ Metric.closedBall c r |
        lam < |g x - ⨍ y in Metric.closedBall c r, g y ∂volume|} ≤
      ENNReal.ofReal
        (Real.exp 1 * Real.exp (-(lam / ((2 : ℝ) ^ n * Real.exp 1 * (M : ℝ))))) *
        volume (Metric.closedBall c r) := by
  rcases isEmpty_or_nonempty (Fin n) with hfin | hfin
  · rcases lt_or_ge r 0 with hr | hr
    · simp [Metric.closedBall_eq_empty.2 hr]
    have hQ (q : ℤ × (Fin n → ℤ)) : TauCeti.dyadicCube q.1 q.2 = Metric.closedBall c r := by
      ext x
      simp [mem_closedBall, Subsingleton.elim x c, hr]
    simpa only [hQ (0, 0)] using
      volume_gt_sub_setAverage_dyadicCube_le (q₀ := (0, 0)) (g := g)
        (by simpa only [hQ (0, 0)] using hg)
        (fun q _ => by simpa only [hQ q] using hM c r subset_rfl) lam
  rcases le_or_gt r 0 with hr | hr
  · rw [(Metric.subsingleton_closedBall c hr).measure_zero volume, mul_zero]
    exact (measure_mono_null (sep_subset _ _)
      ((Metric.subsingleton_closedBall c hr).measure_zero _)).le
  set e := cubeEquiv c hr
  set B := Metric.closedBall c r
  have hmap := map_cubeEquiv c hr
  have ha : ENNReal.ofReal ((2 * r) ^ n)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvol (S : Set (Fin n → ℝ)) :
      volume (e ⁻¹' S) = ENNReal.ofReal ((2 * r) ^ n)⁻¹ * volume S := by
    rw [← e.map_apply, hmap, _root_.smul_apply, smul_eq_mul]
  have hB : e ⁻¹' B =ᵐ[volume] TauCeti.dyadicCube 0 (0 : Fin n → ℤ) := by
    rw [preimage_cubeEquiv_closedBall_self c hr, TauCeti.closure_dyadicCube]
    exact (TauCeti.dyadicCube_ae_eq_closedBall 0 0).symm
  have hg_comp : IntegrableOn (g ∘ e) (TauCeti.dyadicCube 0 0) volume := by
    have h : IntegrableOn g B ((volume : Measure (Fin n → ℝ)).map e) := by
      rw [hmap, IntegrableOn, Measure.restrict_smul]
      exact hg.smul_measure ENNReal.ofReal_ne_top
    rw [integrableOn_map_equiv, preimage_cubeEquiv_closedBall_self c hr] at h
    exact h.mono_set subset_closure
  have hM_comp (q : ℤ × (Fin n → ℤ)) (hq : TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube 0 0) :
      ⨍⁻ x in TauCeti.dyadicCube q.1 q.2,
        ‖(g ∘ e) x - ⨍ y in TauCeti.dyadicCube q.1 q.2, (g ∘ e) y ∂volume‖ₑ ∂volume ≤ M := by
    set z : Fin n → ℝ := fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1
    set Bq := Metric.closedBall (e z) (2 * r * (2 ^ q.1 / 2))
    have hpre : e ⁻¹' Bq = closure (TauCeti.dyadicCube q.1 q.2) := by
      rw [preimage_cubeEquiv_closedBall, TauCeti.closure_dyadicCube]
    have hae : TauCeti.dyadicCube q.1 q.2 =ᵐ[volume] e ⁻¹' Bq := by
      rw [hpre, TauCeti.closure_dyadicCube]
      exact TauCeti.dyadicCube_ae_eq_closedBall q.1 q.2
    simp only [Function.comp_apply]
    rw [setAverage_congr hae, setLAverage_congr hae,
      TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul hmap ha
        ENNReal.ofReal_ne_top g Bq]
    refine hM _ _ ?_
    rw [← e.surjective.preimage_subset_preimage_iff, hpre, preimage_cubeEquiv_closedBall_self c hr]
    exact closure_mono hq
  have havg : ⨍ y in TauCeti.dyadicCube 0 0, (g ∘ e) y ∂volume = ⨍ y in B, g y ∂volume := by
    rw [← setAverage_congr hB]
    exact TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap ha ENNReal.ofReal_ne_top g B
  have hJN := volume_gt_sub_setAverage_dyadicCube_le (q₀ := (0, 0)) hg_comp hM_comp lam
  rw [havg] at hJN
  rw [← ENNReal.mul_le_mul_iff_right ha ENNReal.ofReal_ne_top, ← hvol, mul_left_comm, ← hvol]
  calc volume (e ⁻¹' {x ∈ B | lam < |g x - ⨍ y in B, g y ∂volume|})
      = volume {x ∈ TauCeti.dyadicCube 0 0 | lam < |(g ∘ e) x - ⨍ y in B, g y ∂volume|} :=
        measure_congr (hB.inter
          (Filter.EventuallyEqSet.rfl (s := {x | lam < |(g ∘ e) x - ⨍ y in B, g y ∂volume|})))
    _ ≤ _ := hJN
    _ = _ := by rw [measure_congr hB]

/-- When the mean oscillation bound `M` on `Metric.closedBall c r` vanishes, every positive level
`0 < lam` has superlevel measure `0`. -/
theorem volume_gt_sub_setAverage_closedBall_eq_zero_of_zero {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {c : Fin n → ℝ} {r : ℝ}
    (hg : IntegrableOn g (Metric.closedBall c r) volume)
    (hM : ∀ y ρ, Metric.closedBall y ρ ⊆ Metric.closedBall c r →
      ⨍⁻ x in Metric.closedBall y ρ,
        ‖g x - ⨍ z in Metric.closedBall y ρ, g z ∂volume‖ₑ ∂volume ≤ (0 : ℝ≥0))
    {lam : ℝ} (hlam : 0 < lam) :
    volume {x ∈ Metric.closedBall c r |
      lam < |g x - ⨍ y in Metric.closedBall c r, g y ∂volume|} = 0 := by
  have hzero := TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
    hg.aestronglyMeasurable measure_closedBall_lt_top.ne
    (le_antisymm (by simpa using hM c r subset_rfl) zero_le)
  rw [ae_restrict_iff' measurableSet_closedBall] at hzero
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hzero] with x hx hxS
  have heq := hx hxS.1
  exact (hlam.trans hxS.2).ne' (by simp [heq])

/-- Mean oscillation of a `TauCeti.MemBMO` function on any closed sup-norm ball in `Fin n → ℝ` is
bounded by its `bmoSeminorm`. -/
private theorem setLAverage_closedBall_le_bmoSeminorm {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : TauCeti.MemBMO g volume) (y : Fin n → ℝ) (ρ : ℝ) :
    ⨍⁻ x in Metric.closedBall y ρ,
      ‖g x - ⨍ z in Metric.closedBall y ρ, g z ∂volume‖ₑ ∂volume ≤
        (TauCeti.bmoSeminorm g volume).toNNReal := by
  rw [ENNReal.coe_toNNReal hg.bmoSeminorm_ne_top]
  rcases isEmpty_or_nonempty (Fin n) with hfin | hfin
  · rcases eq_or_ne (volume (Metric.closedBall y ρ)) 0 with h0 | h0
    · simp [Measure.restrict_eq_zero.2 h0]
    · have hsub : ∀ x, ‖g x - ⨍ z in Metric.closedBall y ρ, g z ∂volume‖ₑ = 0 := fun x =>
        TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton x h0 measure_closedBall_lt_top.ne
      simp [hsub]
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [Measure.restrict_eq_zero.2 ((Metric.subsingleton_closedBall y hρ).measure_zero volume)]
    simp
  · have hae := (ball_ae_eq_closedBall y hρ.ne').symm
    rw [setAverage_congr hae, setLAverage_congr hae]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm g volume y ρ

/-- Sharp John–Nirenberg inequality on `Metric.closedBall c r ⊆ Fin n → ℝ` for functions in
`TauCeti.MemBMO g volume`, with Grafakos constants `C₁ = e` and `C₂ = (2^n e)⁻¹`. -/
theorem volume_gt_sub_setAverage_closedBall_le_of_memBMO {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : TauCeti.MemBMO g volume) (c : Fin n → ℝ) (r lam : ℝ) :
    volume {x ∈ Metric.closedBall c r |
        lam < |g x - ⨍ y in Metric.closedBall c r, g y ∂volume|} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp
        (-(lam / ((2 : ℝ) ^ n * Real.exp 1 * (TauCeti.bmoSeminorm g volume).toReal)))) *
        volume (Metric.closedBall c r) := by
  have h := volume_gt_sub_setAverage_closedBall_le
    (hg.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall c r))
    (fun y ρ _ => setLAverage_closedBall_le_bmoSeminorm hg y ρ) lam
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using h

/-- `q`-th oscillation moment bound on `Metric.closedBall c r ⊆ Fin n → ℝ` deduced from the sharp
John–Nirenberg inequality for `0 < q`. -/
theorem setLIntegral_sub_setAverage_closedBall_rpow_le_of_memBMO {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} (hg : TauCeti.MemBMO g volume) (c : Fin n → ℝ) (r : ℝ)
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ x in Metric.closedBall c r,
        ‖g x - ⨍ y in Metric.closedBall c r, g y ∂volume‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal (Real.exp 1 *
        ((2 : ℝ) ^ n * Real.exp 1 * (TauCeti.bmoSeminorm g volume).toReal) ^ q *
        Real.Gamma (q + 1)) * volume (Metric.closedBall c r) := by
  set B := Metric.closedBall c r
  set avg := ⨍ y in B, g y ∂volume
  set M := (TauCeti.bmoSeminorm g volume).toReal
  have hgB : IntegrableOn g B volume :=
    hg.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall c r)
  have hmeas : AEMeasurable (fun x => g x - avg) (volume.restrict B) :=
    hgB.aestronglyMeasurable.aemeasurable.sub_const avg
  rw [setLIntegral_rpow_eq_lintegral_meas_lt measurableSet_closedBall hmeas hq]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ M) with hM0 | hMpos
  · have hzero : TauCeti.bmoSeminorm g volume = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hM0.symm |>.resolve_right hg.bmoSeminorm_ne_top
    have hmeas0 : ∀ lam ∈ Set.Ioi (0 : ℝ),
        volume {x ∈ B | lam < |g x - avg|} * ENNReal.ofReal (q * lam ^ (q - 1)) = 0 := by
      intro lam hlam
      have hv0 := volume_gt_sub_setAverage_closedBall_eq_zero_of_zero hgB
        (fun y ρ _ => by
          simpa [hzero] using setLAverage_closedBall_le_bmoSeminorm hg y ρ) hlam
      rw [hv0, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hmeas0, lintegral_zero]
    exact zero_le
  set A : ℝ := (2 : ℝ) ^ n * Real.exp 1 * M
  have hA : 0 < A := by positivity
  calc ∫⁻ lam in Set.Ioi (0 : ℝ),
        volume {x ∈ B | lam < |g x - avg|} * ENNReal.ofReal (q * lam ^ (q - 1))
      ≤ ∫⁻ lam in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp 1 * q * (lam ^ (q - 1) * Real.exp (-(A⁻¹ * lam)))) *
            volume B := by
        refine setLIntegral_mono (by fun_prop) fun lam _ => ?_
        have hJN := volume_gt_sub_setAverage_closedBall_le_of_memBMO hg c r lam
        refine (mul_le_mul_left hJN _).trans_eq ?_
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [div_eq_inv_mul]
        ring
    _ = ENNReal.ofReal (Real.exp 1 * q) *
          (∫⁻ lam in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(A⁻¹ * lam)))) * volume B := by
        rw [lintegral_mul_const' _ _ measure_closedBall_lt_top.ne]
        congr 1
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp 1 * q)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp 1 * A ^ q * Real.Gamma (q + 1)) * volume B := by
        have hint_val := Real.integral_rpow_mul_exp_neg_mul_Ioi hq (inv_pos.2 hA)
        rw [one_div, inv_inv] at hint_val
        have hpos_val : 0 < A ^ q * Real.Gamma q := by positivity
        have hintble : IntegrableOn (fun lam : ℝ => lam ^ (q - 1) * Real.exp (-(A⁻¹ * lam)))
            (Set.Ioi 0) volume := by
          by_contra hnot
          rw [integral_undef hnot] at hint_val
          exact hpos_val.ne hint_val
        have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
            fun lam : ℝ => lam ^ (q - 1) * Real.exp (-(A⁻¹ * lam)) := by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with lam hlam
          exact mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_pos _).le
        rw [← ofReal_integral_eq_lintegral_ofReal hintble hnn, hint_val,
          ← ENNReal.ofReal_mul (by positivity), Real.Gamma_add_one hq.ne']
        congr 2
        ring

/-! ### 4. Calderón–Zygmund + John–Nirenberg `L^q` moment engines -/

/-- Explicit `q`-th moment constant arising from Calderón–Zygmund decomposition combined with the
sharp Grafakos John–Nirenberg inequality. -/
@[nolint defsWithUnderscore]
noncomputable def czBMOMomentConst (p q : ℝ) (n : ℕ) : ℝ :=
  q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
    (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
      Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ + q + 1)

/-- Definitional unfolding of `czBMOMomentConst`. -/
theorem czBMOMomentConst_def (p q : ℝ) (n : ℕ) :
    czBMOMomentConst p q n =
      q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
        (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
          Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ + q + 1) := by
  rfl

/-- `czBMOMomentConst p q n` is strictly positive whenever `0 < p` and `p < q`. -/
theorem czBMOMomentConst_pos {p q : ℝ} (hp : 0 < p) (hpq : p < q) (n : ℕ) :
    0 < czBMOMomentConst p q n := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hq : 0 < q := hp.trans hpq
  rw [czBMOMomentConst_def]
  positivity

/-- Lower integral of `lam ^ (r - 1)` on `(0, B]` for `0 < B` and `0 < r`. -/
private theorem setLIntegral_Ioc_rpow {B r : ℝ} (hB : 0 < B) (hr : 0 < r) :
    ∫⁻ lam in Set.Ioc 0 B, ENNReal.ofReal (lam ^ (r - 1)) = ENNReal.ofReal (B ^ r / r) := by
  have hr1 : -1 < r - 1 := by linarith
  have hint : IntegrableOn (fun lam : ℝ => lam ^ (r - 1)) (Set.Ioc 0 B) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).1
      (intervalIntegral.intervalIntegrable_rpow' hr1)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 B)] fun lam : ℝ => lam ^ (r - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with lam hlam
    exact Real.rpow_nonneg hlam.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hB.le,
    integral_rpow (Or.inl hr1), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]

/-- Unified Calderón–Zygmund + John–Nirenberg `q`-th moment engine on a measurable domain `S`
containing all Calderón–Zygmund cubes of `S.indicator (fun x => ‖f x‖ₑ ^ p)` at height `M ^ p`. -/
private theorem setLIntegral_rpow_le_czBMOMomentConst_aux {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    {f : (Fin n → ℝ) → ℝ} (hf_bmo : TauCeti.MemBMO f volume)
    {Ep : ℝ} (hEp : 0 ≤ Ep)
    (hf_int : ∫⁻ x in S, ‖f x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal Ep)
    (hM_pos : 0 < (TauCeti.bmoSeminorm f volume).toReal)
    (hsub : ∀ k ∈ TauCeti.calderonZygmundCubes (S.indicator fun x => ‖f x‖ₑ ^ p)
        (ENNReal.ofReal (((TauCeti.bmoSeminorm f volume).toReal) ^ p)),
      TauCeti.dyadicCube k.1 k.2 ⊆ S) :
    ∫⁻ x in S, ‖f x‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal (czBMOMomentConst p q n * Ep *
        ((TauCeti.bmoSeminorm f volume).toReal) ^ (q - p)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  set M := (TauCeti.bmoSeminorm f volume).toReal
  set σ : ℝ := M ^ p
  have hσ : 0 < σ := by positivity
  set t : ℝ≥0∞ := ENNReal.ofReal σ
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.2 hσ).ne'
  set u : (Fin n → ℝ) → ℝ≥0∞ := S.indicator fun x => ‖f x‖ₑ ^ p
  set C := TauCeti.calderonZygmundCubes u t
  set Ω := ⋃ k ∈ C, TauCeti.dyadicCube k.1 k.2
  have hΩ : MeasurableSet Ω := TauCeti.measurableSet_biUnion_calderonZygmundCubes u t
  have hΩS : Ω ⊆ S := iUnion₂_subset hsub
  have hf_meas : AEMeasurable f volume := hf_bmo.locallyIntegrable.aestronglyMeasurable.aemeasurable
  have hu_meas : AEMeasurable u volume :=
    (aemeasurable_indicator_iff hS).2 (hf_meas.eNorm.pow_const p).restrict
  have hu_int : ∫⁻ x, u x ∂volume ≤ ENNReal.ofReal Ep := by
    rwa [lintegral_indicator hS]
  have hu_top : ∫⁻ x, u x ∂volume ≠ ∞ := (hu_int.trans_lt ENNReal.ofReal_lt_top).ne
  -- Split `S = (S \ Ω) ∪ Ω`.
  have hsplit_S : ∫⁻ x in S, ‖f x‖ₑ ^ q ∂volume =
      (∫⁻ x in S \ Ω, ‖f x‖ₑ ^ q ∂volume) + ∫⁻ x in Ω, ‖f x‖ₑ ^ q ∂volume := by
    rw [← lintegral_union hΩ disjoint_sdiff_left, Set.sdiff_union_of_subset hΩS]
  -- Term I: good set `S \ Ω`.
  have hTermI : ∫⁻ x in S \ Ω, ‖f x‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal (q / (q - p) * Ep * M ^ (q - p)) := by
    rw [setLIntegral_rpow_eq_lintegral_meas_lt (hS.diff hΩ) hf_meas.restrict hq0]
    have hae_good : ∀ᵐ x ∂volume, x ∈ S \ Ω → |f x| ≤ M := by
      filter_upwards [TauCeti.ae_le_of_forall_notMem_calderonZygmundCubes hu_meas
          (le_rfl : (1 : ℝ) ≤ 1) (by simpa only [ENNReal.rpow_one] using hu_top) ht0]
        with x hx hxS
      have hnot : ∀ k ∈ C, x ∉ TauCeti.dyadicCube k.1 k.2 := fun k hk hxk =>
        hxS.2 (mem_biUnion hk hxk)
      have hle := hx hnot
      rw [show u x = ‖f x‖ₑ ^ p from indicator_of_mem hxS.1 _, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le] at hle
      have hle_real : |f x| ^ p ≤ M ^ p := (ENNReal.ofReal_le_ofReal_iff hσ.le).1 hle
      exact (Real.rpow_le_rpow_iff (abs_nonneg _) hM_pos.le hp0).1 hle_real
    have hsplit_Ioi : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M :=
      (Set.Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
    rw [hsplit_Ioi, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hzero_above : ∫⁻ lam in Set.Ioi M,
        volume {x ∈ S \ Ω | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_).trans lintegral_zero
      rw [mem_Ioi] at hlam
      have hv0 : volume {x ∈ S \ Ω | lam < |f x|} = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hae_good] with x hx hx_mem
        exact (hx hx_mem.1).not_gt (hlam.trans hx_mem.2)
      rw [hv0, zero_mul]
    rw [hzero_above, add_zero]
    have hcheb : ∀ lam ∈ Set.Ioc 0 M,
        volume {x ∈ S \ Ω | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) ≤
          ENNReal.ofReal (Ep * q) * ENNReal.ofReal (lam ^ (q - p - 1)) := by
      intro lam hlam
      have hlam0 : 0 < lam := hlam.1
      have hsub_meas : volume {x ∈ S \ Ω | lam < |f x|} ≤
          (volume.restrict S) {x | ENNReal.ofReal (lam ^ p) ≤ ‖f x‖ₑ ^ p} := by
        rw [Measure.restrict_apply' hS]
        refine measure_mono fun x hx => ⟨?_, hx.1.1⟩
        change ENNReal.ofReal (lam ^ p) ≤ ‖f x‖ₑ ^ p
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlam0.le hx.2.le hp0.le)
      have hmarkov := mul_meas_ge_le_lintegral₀ ((hf_meas.restrict (s := S)).eNorm.pow_const p)
        (ENNReal.ofReal (lam ^ p))
      have hv_le : volume {x ∈ S \ Ω | lam < |f x|} ≤ ENNReal.ofReal (Ep * lam ^ (-p)) := by
        have h1 : ENNReal.ofReal (lam ^ p) * volume {x ∈ S \ Ω | lam < |f x|} ≤
            ENNReal.ofReal Ep := (mul_le_mul_right hsub_meas _).trans (hmarkov.trans hf_int)
        have hpos_lp : 0 < lam ^ p := Real.rpow_pos_of_pos hlam0 p
        rw [Real.rpow_neg hlam0.le, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hpos_lp,
          ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hpos_lp).ne')
            (.inl ENNReal.ofReal_ne_top), mul_comm]
        exact h1
      refine (mul_le_mul_left hv_le _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_eq : lam ^ (-p) * lam ^ (q - 1) = lam ^ (q - p - 1) := by
        rw [← Real.rpow_add hlam0]
        congr 1
        ring
      calc Ep * lam ^ (-p) * (q * lam ^ (q - 1))
          = Ep * q * (lam ^ (-p) * lam ^ (q - 1)) := by ring
        _ = Ep * q * lam ^ (q - p - 1) := by rw [hpow_eq]
    calc ∫⁻ lam in Set.Ioc 0 M,
          volume {x ∈ S \ Ω | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1))
        ≤ ∫⁻ lam in Set.Ioc 0 M,
            ENNReal.ofReal (Ep * q) * ENNReal.ofReal (lam ^ (q - p - 1)) :=
          setLIntegral_mono (by fun_prop) hcheb
      _ = ENNReal.ofReal (Ep * q) * ∫⁻ lam in Set.Ioc 0 M, ENNReal.ofReal (lam ^ (q - p - 1)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (q / (q - p) * Ep * M ^ (q - p)) := by
          rw [setLIntegral_Ioc_rpow hM_pos hqp, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  -- Single-cube bound on each `Q_k` (`k ∈ C`).
  set a : ℝ := ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹
  have ha_pos : 0 < a := by positivity
  set C_cube : ℝ := (2 : ℝ) ^ ((n : ℝ) * q / p) +
    (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) * Real.exp (a + q + 1)
  have hC_cube_pos : 0 < C_cube := by positivity
  have hcube_bound : ∀ k : C,
      ∫⁻ x in TauCeti.dyadicCube k.1.1 k.1.2, ‖f x‖ₑ ^ q ∂volume ≤
        ENNReal.ofReal (C_cube * M ^ q) * volume (TauCeti.dyadicCube k.1.1 k.1.2) := by
    intro k
    set Qk := TauCeti.dyadicCube k.1.1 k.1.2
    set ck : Fin n → ℝ := fun i => ((k.1.2 i : ℝ) + 2⁻¹) * 2 ^ k.1.1
    set rk : ℝ := (2 : ℝ) ^ k.1.1 / 2
    set Bk := Metric.closedBall ck rk
    have hae_k : Qk =ᵐ[volume] Bk := TauCeti.dyadicCube_ae_eq_closedBall k.1.1 k.1.2
    set L : ℝ := (2 : ℝ) ^ ((n : ℝ) / p) * M
    have hL_pos : 0 < L := by positivity
    -- Bound `|f_{Bk}| ≤ L` via Hölder + CZ parent bound.
    have havg_le : |⨍ y in Bk, f y ∂volume| ≤ L := by
      rw [← setAverage_congr hae_k]
      have hholder := TauCeti.enorm_setAverage_rpow_le (mu := volume) (f := f) (s := Qk) hp
      have hcz := TauCeti.setLAverage_le_of_mem_calderonZygmundCubes k.2
      have hu_eq : ⨍⁻ y in Qk, ‖f y‖ₑ ^ p ∂volume = ⨍⁻ y in Qk, u y ∂volume :=
        setLAverage_congr_fun (TauCeti.measurableSet_dyadicCube _ _) fun x hx => by
          simp only [u, indicator_of_mem (hsub k.1 k.2 hx)]
      rw [← ENNReal.div_eq_inv_mul, ← setLAverage_eq, hu_eq] at hholder
      have hbound_enorm : ‖⨍ y in Qk, f y ∂volume‖ₑ ^ p ≤ ENNReal.ofReal (L ^ p) := by
        refine hholder.trans (hcz.trans_eq ?_)
        simp only [Fintype.card_fin, t, σ, L]
        rw [Real.mul_rpow (by positivity) hM_pos.le, ← Real.rpow_mul zero_le_two,
          div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        at hbound_enorm
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound_enorm
      exact (Real.rpow_le_rpow_iff (abs_nonneg _) hL_pos.le hp0).1 hreal
    -- Layer-cake on `Bk`, split at `L`.
    rw [setLIntegral_congr hae_k,
      setLIntegral_rpow_eq_lintegral_meas_lt measurableSet_closedBall hf_meas.restrict hq0]
    have hsplit_L : Set.Ioi (0 : ℝ) = Set.Ioc 0 L ∪ Set.Ioi L :=
      (Set.Ioc_union_Ioi_eq_Ioi hL_pos.le).symm
    rw [hsplit_L, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    -- Part (a): `0 < lam ≤ L`.
    have hpart_low : ∫⁻ lam in Set.Ioc 0 L,
        volume {x ∈ Bk | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q / p) * M ^ q) * volume Qk := by
      have hv_eq : volume Bk = volume Qk := (measure_congr hae_k).symm
      calc ∫⁻ lam in Set.Ioc 0 L,
            volume {x ∈ Bk | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1))
          ≤ ∫⁻ lam in Set.Ioc 0 L,
              ENNReal.ofReal q * ENNReal.ofReal (lam ^ (q - 1)) * volume Qk := by
            refine setLIntegral_mono (by fun_prop) fun lam _ => ?_
            refine (mul_le_mul_left (measure_mono (sep_subset _ _)) _).trans_eq ?_
            rw [hv_eq, ENNReal.ofReal_mul hq0.le, mul_comm (volume Qk)]
        _ = ENNReal.ofReal q * (∫⁻ lam in Set.Ioc 0 L, ENNReal.ofReal (lam ^ (q - 1))) *
              volume Qk := by
            rw [lintegral_mul_const' _ _ (TauCeti.volume_dyadicCube_ne_top _ _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q / p) * M ^ q) * volume Qk := by
            rw [setLIntegral_Ioc_rpow hL_pos hq0, ← ENNReal.ofReal_mul hq0.le,
              mul_div_cancel₀ _ hq0.ne']
            congr 2
            simp only [L]
            rw [Real.mul_rpow (by positivity) hM_pos.le, ← Real.rpow_mul zero_le_two,
              div_mul_eq_mul_div]
    -- Part (b): `L < lam`.
    have hpart_high : ∫⁻ lam in Set.Ioi L,
        volume {x ∈ Bk | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
            Real.exp (a + q + 1) * M ^ q) * volume Qk := by
      set A : ℝ := (2 : ℝ) ^ n * Real.exp 1 * M
      have hA_pos : 0 < A := by positivity
      have hLA : L = A * a := by
        simp only [L, A, a]
        have hexp_eq : (n : ℝ) / p + (n : ℝ) * (1 - 1 / p) = (n : ℝ) := by ring
        have h2pow : (2 : ℝ) ^ n =
            (2 : ℝ) ^ ((n : ℝ) / p) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) := by
          rw [← Real.rpow_add two_pos, hexp_eq, Real.rpow_natCast]
        rw [h2pow]
        field_simp [(Real.exp_pos 1).ne']
      have hv_eq : volume Bk = volume Qk := (measure_congr hae_k).symm
      have hJN_step : ∀ lam ∈ Set.Ioi L,
          volume {x ∈ Bk | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) ≤
            ENNReal.ofReal (Real.exp 1 * q *
              (Real.exp (-((lam - L) / A)) * lam ^ (q - 1))) * volume Qk := by
        intro lam _
        have hsub_set : {x ∈ Bk | lam < |f x|} ⊆
            {x ∈ Bk | lam - L < |f x - ⨍ y in Bk, f y ∂volume|} := by
          intro x hx
          have hxlam : lam < |f x| := hx.2
          refine ⟨hx.1, ?_⟩
          have htri : |f x| ≤ |f x - ⨍ y in Bk, f y ∂volume| + |⨍ y in Bk, f y ∂volume| := by
            simpa using abs_add_le (f x - ⨍ y in Bk, f y ∂volume) (⨍ y in Bk, f y ∂volume)
          linarith
        have hJN := (measure_mono hsub_set).trans
          (volume_gt_sub_setAverage_closedBall_le_of_memBMO hf_bmo ck rk (lam - L))
        rw [hv_eq] at hJN
        refine (mul_le_mul_left hJN _).trans_eq ?_
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
      calc ∫⁻ lam in Set.Ioi L,
            volume {x ∈ Bk | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1))
          ≤ ∫⁻ lam in Set.Ioi L,
              ENNReal.ofReal (Real.exp 1 * q *
                (Real.exp (-((lam - L) / A)) * lam ^ (q - 1))) * volume Qk :=
            setLIntegral_mono (by fun_prop) hJN_step
        _ = ENNReal.ofReal (Real.exp 1 * q) *
              (∫⁻ lam in Set.Ioi L,
                ENNReal.ofReal (Real.exp (-((lam - L) / A)) * lam ^ (q - 1))) * volume Qk := by
            rw [lintegral_mul_const' _ _ (TauCeti.volume_dyadicCube_ne_top _ _)]
            congr 1
            simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp 1 * q)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (Real.exp 1 * q * A ^ q) *
              (∫⁻ mu in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (-mu) * (mu + a) ^ (q - 1))) * volume Qk := by
            rw [setLIntegral_Ioi_comp_mul_add hA_pos]
            have hcongr : ∫⁻ mu in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (-((A * mu + L - L) / A)) * (A * mu + L) ^ (q - 1)) =
              ENNReal.ofReal (A ^ (q - 1)) * ∫⁻ mu in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (-mu) * (mu + a) ^ (q - 1)) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_congr_fun measurableSet_Ioi fun mu hmu => ?_
              rw [mem_Ioi] at hmu
              rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hA_pos.ne', hLA, ← mul_add,
                Real.mul_rpow hA_pos.le (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
            rw [hcongr, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 3
            have hAq : A * A ^ (q - 1) = A ^ q := by
              nth_rw 1 [← Real.rpow_one A]
              rw [← Real.rpow_add hA_pos]
              congr 1
              ring
            rw [mul_assoc _ A, hAq]
        _ ≤ ENNReal.ofReal (Real.exp 1 * q * A ^ q) *
              ENNReal.ofReal (Real.exp a * Real.Gamma q) * volume Qk := by
            gcongr
            exact lintegral_exp_neg_mul_add_rpow_le hq0 ha_pos.le
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
              Real.exp (a + q + 1) * M ^ q) * volume Qk := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 2
            simp only [A]
            rw [Real.mul_rpow (by positivity) hM_pos.le,
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 n,
              ← Real.rpow_mul zero_le_two, ← Real.exp_mul, one_mul,
              Real.Gamma_add_one hq0.ne', Real.exp_add, Real.exp_add]
            ring
    calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q / p) * M ^ q) * volume Qk +
            ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
              Real.exp (a + q + 1) * M ^ q) * volume Qk := add_le_add hpart_low hpart_high
      _ = ENNReal.ofReal (C_cube * M ^ q) * volume Qk := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          simp only [C_cube]
          ring
  -- Sum over `k : C` to bound Term II.
  have hvol_Ω : volume Ω ≤ ENNReal.ofReal (Ep / M ^ p) := by
    have h := (TauCeti.mul_volume_biUnion_calderonZygmundCubes_le (g := u) (t := t)).trans
      ((setLIntegral_le_lintegral _ _).trans hu_int)
    rw [ENNReal.ofReal_div_of_pos hσ,
      ENNReal.le_div_iff_mul_le (.inl ht0) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  have hTermII : ∫⁻ x in Ω, ‖f x‖ₑ ^ q ∂volume ≤ ENNReal.ofReal (C_cube * Ep * M ^ (q - p)) := by
    rw [lintegral_biUnion C.to_countable (fun k _ => TauCeti.measurableSet_dyadicCube k.1 k.2)
      TauCeti.pairwiseDisjoint_calderonZygmundCubes]
    calc ∑' k : C, ∫⁻ x in TauCeti.dyadicCube k.1.1 k.1.2, ‖f x‖ₑ ^ q ∂volume
        ≤ ∑' k : C, ENNReal.ofReal (C_cube * M ^ q) *
            volume (TauCeti.dyadicCube k.1.1 k.1.2) := _root_.tsum_le_tsum hcube_bound
      _ = ENNReal.ofReal (C_cube * M ^ q) * volume Ω := by
          rw [ENNReal.tsum_mul_left,
            measure_biUnion C.to_countable TauCeti.pairwiseDisjoint_calderonZygmundCubes
              fun k _ => TauCeti.measurableSet_dyadicCube k.1 k.2]
      _ ≤ ENNReal.ofReal (C_cube * M ^ q) * ENNReal.ofReal (Ep / M ^ p) := by gcongr
      _ = ENNReal.ofReal (C_cube * Ep * M ^ (q - p)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.rpow_sub hM_pos]
          field_simp [hσ.ne']
  -- Combine Term I and Term II.
  rw [hsplit_S]
  calc (∫⁻ x in S \ Ω, ‖f x‖ₑ ^ q ∂volume) + ∫⁻ x in Ω, ‖f x‖ₑ ^ q ∂volume
      ≤ ENNReal.ofReal (q / (q - p) * Ep * M ^ (q - p)) +
          ENNReal.ofReal (C_cube * Ep * M ^ (q - p)) := add_le_add hTermI hTermII
    _ = ENNReal.ofReal (czBMOMomentConst p q n * Ep * M ^ (q - p)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [czBMOMomentConst_def, C_cube, a]
        ring

/-- Whole-space Calderón–Zygmund + John–Nirenberg `q`-th moment inequality on `Fin n → ℝ` (`1 ≤ n`,
`1 ≤ p < q`): for `g ∈ L^p ∩ \mathrm{BMO}`,
`∫⁻ x, ‖g x‖ₑ ^ q ≤ czBMOMomentConst p q n * ‖g‖_{L^p}^p * ‖g‖_{\mathrm{BMO}}^{q - p}`. -/
theorem lintegral_rpow_le_czBMOMomentConst_of_memLp_memBMO {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) {g : (Fin n → ℝ) → ℝ}
    (hg_lp : MeasureTheory.MemLp g (ENNReal.ofReal p) volume)
    (hg_bmo : TauCeti.MemBMO g volume) :
    ∫⁻ x, ‖g x‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal (czBMOMomentConst p q n *
        (MeasureTheory.lpNorm g (ENNReal.ofReal p) volume) ^ p *
        ((TauCeti.bmoSeminorm g volume).toReal) ^ (q - p)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  set M := (TauCeti.bmoSeminorm g volume).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ M) with hM0 | hM_pos
  · -- If `bmoSeminorm g volume = 0`, `g` is a.e. constant; on `ℝ^n` (`1 ≤ n`) `MemLp` forces `0`.
    have hbmo0 : TauCeti.bmoSeminorm g volume = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hM0.symm |>.resolve_right hg_bmo.bmoSeminorm_ne_top
    obtain ⟨b, hb⟩ := (TauCeti.bmoSeminorm_eq_zero_iff hg_bmo.locallyIntegrable).1 hbmo0
    have hconst_lp : MemLp (fun _ : Fin n → ℝ => b) (ENNReal.ofReal p) volume :=
      hg_lp.ae_eq hb
    have huniv_top : (volume : Measure (Fin n → ℝ)) Set.univ = ∞ := by
      refine top_unique <| le_of_tendsto
        (TauCeti.tendsto_volume_dyadicCube_atTop fun _ (_ : Fin n) => (0 : ℤ))
        (Filter.Eventually.of_forall fun k => measure_mono (Set.subset_univ _))
    have hb0 : b = 0 := by
      by_contra hb_ne
      have hvol_ne : (volume : Measure (Fin n → ℝ)) ≠ 0 := fun h => by simp [h] at huniv_top
      have htop : eLpNorm (fun _ : Fin n → ℝ => b) (ENNReal.ofReal p) volume = ∞ := by
        rw [eLpNorm_const b (ENNReal.ofReal_pos.2 hp0).ne' hvol_ne, huniv_top,
          ENNReal.toReal_ofReal hp0.le, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0),
          ENNReal.mul_top (eNorm_ne_zero.2 hb_ne)]
      exact hconst_lp.eLpNorm_ne_top htop
    subst hb0
    have hzero : ∫⁻ x, ‖g x‖ₑ ^ q ∂volume = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hb] with x hx
      simp [hx, ENNReal.zero_rpow_of_pos hq0]
    rw [hzero]
    exact zero_le
  · set Ep : ℝ := (MeasureTheory.lpNorm g (ENNReal.ofReal p) volume) ^ p
    have hEp_nn : 0 ≤ Ep := Real.rpow_nonneg lpNorm_nonneg p
    have hf_int : ∫⁻ x in Set.univ, ‖g x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal Ep := by
      rw [Measure.restrict_univ]
      have heq := TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal p)
        (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
        hg_lp.aestronglyMeasurable.aemeasurable.eNorm
      rw [eLpNorm_eNorm g hg_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at heq
      rw [← heq]
      refine le_of_eq ?_
      dsimp only [Ep]
      rw [← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg hp0.le, MeasureTheory.ofReal_lpNorm hg_lp]
    simpa only [Measure.restrict_univ] using
      setLIntegral_rpow_le_czBMOMomentConst_aux hn hp hpq MeasurableSet.univ hg_bmo hEp_nn hf_int
        hM_pos (fun _ _ => Set.subset_univ _)

/-- Localized Calderón–Zygmund + John–Nirenberg `q`-th moment inequality on a closed sup-norm cube
`Metric.closedBall c r ⊆ Fin n → ℝ` (`1 ≤ n`, `1 ≤ p < q`, `0 < r`) whenever the `L^p` average of
`g` on `Metric.closedBall c r` is at most `‖g‖_{\mathrm{BMO}}^p`. -/
theorem setLIntegral_closedBall_rpow_le_czBMOMomentConst_of_avg_le {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) {c : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {g : (Fin n → ℝ) → ℝ} (hg_bmo : TauCeti.MemBMO g volume)
    (hg_p : IntegrableOn (fun x ↦ |g x| ^ p) (Metric.closedBall c r) volume)
    (havg : (volume.real (Metric.closedBall c r))⁻¹ *
        ∫ x in Metric.closedBall c r, |g x| ^ p ∂volume ≤
      ((TauCeti.bmoSeminorm g volume).toReal) ^ p) :
    ∫⁻ x in Metric.closedBall c r, ‖g x‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal (czBMOMomentConst p q n *
        (∫ x in Metric.closedBall c r, |g x| ^ p ∂volume) *
        ((TauCeti.bmoSeminorm g volume).toReal) ^ (q - p)) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  set B := Metric.closedBall c r
  set Ip : ℝ := ∫ x in B, |g x| ^ p ∂volume
  have hIp_nn : 0 ≤ Ip := setIntegral_nonneg measurableSet_closedBall fun _ _ => by positivity
  have hvolB : volume B = ENNReal.ofReal ((2 * r) ^ n) := by
    simpa using Real.volume_pi_closedBall c hr.le
  have hvolB_real : volume.real B = (2 * r) ^ n := by
    rw [measureReal_def, hvolB, ENNReal.toReal_ofReal (by positivity)]
  have hvolB_pos : 0 < volume.real B := by rw [hvolB_real]; positivity
  set M := (TauCeti.bmoSeminorm g volume).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ M) with hM0 | hM_pos
  · -- If `M = 0`, `havg` forces `∫_B |g|^p = 0`, so `g = 0` a.e. on `B`.
    have hIp_le : Ip ≤ 0 := by
      have hM_eq : M = 0 := hM0.symm
      have h0 : (volume.real B)⁻¹ * Ip ≤ 0 := by
        simpa [hM_eq, Real.zero_rpow hp0.ne'] using havg
      exact nonpos_of_mul_nonpos_right h0 (inv_pos.2 hvolB_pos)
    have hIp_eq : Ip = 0 := le_antisymm hIp_le hIp_nn
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg (g x)) p) hg_p).1 hIp_eq
    have hzero : ∫⁻ x in B, ‖g x‖ₑ ^ q ∂volume = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae0] with x hx
      have hg0 : |g x| = 0 := (Real.rpow_eq_zero (abs_nonneg _) hp0.ne').1 hx
      rw [Real.eNorm_eq_ofReal_abs, hg0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq0]
    rw [hzero]
    exact zero_le
  · -- Pull `g` back along `e = cubeEquiv c hr` to `U = dyadicCube 0 0`.
    let h_homeo : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
      (Homeomorph.smulOfNeZero (2 * r) (by positivity)).trans
        (Homeomorph.addRight (c - fun _ => r))
    set e := cubeEquiv c hr
    set U := TauCeti.dyadicCube 0 (0 : Fin n → ℤ)
    have hU : MeasurableSet U := TauCeti.measurableSet_dyadicCube 0 0
    have hvolU : volume U = 1 := by
      simp [U, TauCeti.volume_dyadicCube]
    have hmap : (volume : Measure (Fin n → ℝ)).map e = ENNReal.ofReal ((2 * r) ^ n)⁻¹ • volume :=
      map_cubeEquiv c hr
    have ha : ENNReal.ofReal ((2 * r) ^ n)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hB_ae : e ⁻¹' B =ᵐ[volume] U := by
      rw [preimage_cubeEquiv_closedBall_self c hr, TauCeti.closure_dyadicCube]
      exact (TauCeti.dyadicCube_ae_eq_closedBall 0 0).symm
    have hbmo_eq : TauCeti.bmoSeminorm (g ∘ e) volume = TauCeti.bmoSeminorm g volume := by
      have hfun : g ∘ e = fun y => (fun z => g (z + (c - fun _ => r))) ((2 * r) • y) :=
        funext fun y => rfl
      rw [hfun,
        TauCeti.bmoSeminorm_comp_smul (fun z => g (z + (c - fun _ => r)))
          (by positivity : (2 * r) ≠ 0),
        TauCeti.bmoSeminorm_comp_add_right]
    have hloc_int : LocallyIntegrable (g ∘ e) volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      have hK_im : IntegrableOn g (h_homeo '' K) volume :=
        hg_bmo.locallyIntegrable.integrableOn_isCompact (hK.image h_homeo.continuous)
      have hK_map : IntegrableOn g (h_homeo '' K) ((volume : Measure (Fin n → ℝ)).map e) := by
        rw [hmap, IntegrableOn, Measure.restrict_smul]
        exact hK_im.smul_measure ENNReal.ofReal_ne_top
      rw [integrableOn_map_equiv] at hK_map
      have hpre_K : e ⁻¹' (h_homeo '' K) = K := h_homeo.bijective.injective.preimage_image K
      rwa [hpre_K] at hK_map
    have hge_bmo : TauCeti.MemBMO (g ∘ e) volume :=
      TauCeti.memBMO_iff.2 ⟨hloc_int, hbmo_eq ▸ hg_bmo.bmoSeminorm_lt_top⟩
    set Ep : ℝ := (volume.real B)⁻¹ * Ip
    have hEp_nn : 0 ≤ Ep := by positivity
    have hge_intU : ∫⁻ y in U, ‖(g ∘ e) y‖ₑ ^ p ∂volume = ENNReal.ofReal Ep := by
      have hB_int : ∫⁻ x in B, ‖g x‖ₑ ^ p ∂volume = ENNReal.ofReal Ip := by
        have hpt (x : Fin n → ℝ) : ‖g x‖ₑ ^ p = ENNReal.ofReal (|g x| ^ p) := by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        simp_rw [hpt]
        exact (ofReal_integral_eq_lintegral_ofReal hg_p
          (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)).symm
      rw [← setLIntegral_congr hB_ae]
      simp only [Function.comp_apply]
      rw [TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap (fun x => ‖g x‖ₑ ^ p) B,
        hB_int, ← hvolB_real, ← ENNReal.ofReal_mul (by positivity)]
    have havg_U : ⨍⁻ y in U, ‖(g ∘ e) y‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (((TauCeti.bmoSeminorm (g ∘ e) volume).toReal) ^ p) := by
      rw [setLAverage_eq, hge_intU, hvolU, div_one, hbmo_eq]
      exact ENNReal.ofReal_le_ofReal havg
    have hsub_U : ∀ k ∈ TauCeti.calderonZygmundCubes (U.indicator fun x => ‖(g ∘ e) x‖ₑ ^ p)
        (ENNReal.ofReal (((TauCeti.bmoSeminorm (g ∘ e) volume).toReal) ^ p)),
        TauCeti.dyadicCube k.1 k.2 ⊆ U := fun k hk =>
      TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator
        (q₀ := (0, (0 : Fin n → ℤ))) havg_U hk
    have hU_bound := setLIntegral_rpow_le_czBMOMomentConst_aux hn hp hpq hU hge_bmo hEp_nn
      hge_intU.le (by rw [hbmo_eq]; exact hM_pos) hsub_U
    rw [hbmo_eq] at hU_bound
    have hB_q : ENNReal.ofReal ((2 * r) ^ n)⁻¹ * ∫⁻ x in B, ‖g x‖ₑ ^ q ∂volume =
        ∫⁻ y in U, ‖(g ∘ e) y‖ₑ ^ q ∂volume := by
      rw [← setLIntegral_congr hB_ae]
      simp only [Function.comp_apply]
      rw [TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap (fun x => ‖g x‖ₑ ^ q) B]
    rw [← ENNReal.mul_le_mul_iff_right ha ENNReal.ofReal_ne_top, mul_comm _ (ENNReal.ofReal _),
      hB_q, mul_comm _ (ENNReal.ofReal _)]
    refine hU_bound.trans_eq ?_
    rw [← hvolB_real, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Ep, M]
    field_simp [hvolB_pos.ne']

/-- Dyadic closed-cube average telescoping on `Fin n → ℝ`: doubling the radius of
`Metric.closedBall c r` (`0 < r`) `m` times shifts the average of `g ∈ \mathrm{BMO}` by at most
`m * 2^n * ‖g‖_{\mathrm{BMO}}`. -/
theorem abs_setAverage_closedBall_sub_le {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : TauCeti.MemBMO g volume) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    |(⨍ y in Metric.closedBall c r, g y ∂volume) -
        ⨍ y in Metric.closedBall c ((2 : ℝ) ^ m * r), g y ∂volume| ≤
      (m : ℝ) * (2 : ℝ) ^ n * (TauCeti.bmoSeminorm g volume).toReal := by
  have hstep : ∀ ρ : ℝ, 0 < ρ →
      |(⨍ y in Metric.closedBall c ρ, g y ∂volume) -
          ⨍ y in Metric.closedBall c (2 * ρ), g y ∂volume| ≤
        (2 : ℝ) ^ n * (TauCeti.bmoSeminorm g volume).toReal := by
    intro ρ hρ
    have hae1 := ball_ae_eq_closedBall c hρ.ne'
    have hae2 := ball_ae_eq_closedBall c (mul_pos two_pos hρ).ne'
    rw [← setAverage_congr hae1, ← setAverage_congr hae2]
    have h0 : volume (Metric.ball c ρ) ≠ 0 := (measure_ball_pos volume c hρ).ne'
    have htop : volume (Metric.ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
    have henorm : ‖(⨍ y in Metric.ball c ρ, g y ∂volume) -
        ⨍ y in Metric.ball c (2 * ρ), g y ∂volume‖ₑ ≤
        (2 : ℝ≥0∞) ^ n * TauCeti.bmoSeminorm g volume := by
      refine (TauCeti.enorm_setAverage_sub_le_of_subset
        (Metric.ball_subset_ball (by linarith : ρ ≤ 2 * ρ)) h0 measure_ball_lt_top.ne
        hg.locallyIntegrable.aestronglyMeasurable.restrict _).trans ?_
      rw [volume.addHaar_ball_mul_of_pos c two_pos, volume.addHaar_ball_center c,
        Module.finrank_fin_fun, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
        ← volume.addHaar_ball_center c, ENNReal.mul_div_cancel_right h0 htop]
      gcongr
      exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm g volume c (2 * ρ)
    have hfin : (2 : ℝ≥0∞) ^ n * TauCeti.bmoSeminorm g volume ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) hg.bmoSeminorm_ne_top
    have hreal := ENNReal.toReal_mono hfin henorm
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul]
      using hreal
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have htri := abs_sub_le (⨍ y in Metric.closedBall c r, g y ∂volume)
      (⨍ y in Metric.closedBall c ((2 : ℝ) ^ m * r), g y ∂volume)
      (⨍ y in Metric.closedBall c ((2 : ℝ) ^ (m + 1) * r), g y ∂volume)
    have h2 : |(⨍ y in Metric.closedBall c ((2 : ℝ) ^ m * r), g y ∂volume) -
        ⨍ y in Metric.closedBall c ((2 : ℝ) ^ (m + 1) * r), g y ∂volume| ≤
        (2 : ℝ) ^ n * (TauCeti.bmoSeminorm g volume).toReal := by
      rw [pow_succ', mul_assoc]
      exact hstep ((2 : ℝ) ^ m * r) (by positivity)
    push_cast
    linarith

end Papers.arxiv_2303_01981
