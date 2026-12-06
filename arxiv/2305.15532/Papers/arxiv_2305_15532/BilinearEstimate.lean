module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_15532.IntervalEstimates

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Gagliardo--Nirenberg Bounds and the KdV--KdV Bilinear Estimate

This module proves the one-dimensional multiplicative Gagliardo--Nirenberg supremum bounds on
$H^1(0, L)$ and $H^1_0(0, L)$, defines the spatial KdV--KdV quadratic nonlinearity
$((\eta \omega)_x, \omega \omega_x)$, establishes the uncontrolled boundary-value energy identity
motivating feedback control, and proves the $L^1(0, T; X_0)$ integrability, continuity, and
$T^{1/4}$ bilinear difference estimate on the Bourgain-type space $\mathcal{B}$ from
Capistrano-Filho, Chentouf, Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v1`), under standard
Lean axioms.

## Main declarations

* `abs_intervalRepresentativeL_le_of_mem_h01`, `norm_intervalRepresentativeL_le_of_mem_h01`,
  `abs_intervalRepresentativeL_le`, `norm_intervalRepresentativeL_le_gagliardo`: multiplicative
  one-dimensional Gagliardo--Nirenberg bounds on $H^1_0(0, L)$ and $H^1(0, L)$.
* `h1MulDerivCLM`, `kdvNonlinSpatial`, `continuous_kdvNonlinSpatial`,
  `inner_kdvUncontrolled_eq`: the continuous bilinear product-derivative map $u v_x$, the spatial
  KdV--KdV nonlinearity $((\eta \omega)_x, \omega \omega_x)$ on $[H^1(0, L)]^2$, and the
  uncontrolled $X_0$ energy identity.
* `integrable_kdvNonlinSpatial`, `kdvNonlinBochnerL1`, `kdvBilinearConst`,
  `integral_norm_kdvNonlinSpatial_sub_le`, `norm_kdvNonlinBochnerL1_sub_le`,
  `continuous_kdvNonlinBochnerL1`, `integral_norm_kdvNonlinSpatial_sub_le_of_mem_h01`:
  $L^1(0, T; X_0)$ regularity, continuity, and explicit $T^{1/4}$ bilinear difference bounds on
  $\mathcal{B}$.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Uncontrolled energy identity (Section 1.2): `inner_kdvUncontrolled_eq`.
  * Nonlinearity regularity, continuity, and $T^{1/4}$ bilinear estimate
    (Proposition 2.6): `integrable_kdvNonlinSpatial`, `kdvNonlinBochnerL1`,
    `kdvBilinearConst`, `integral_norm_kdvNonlinSpatial_sub_le`, `norm_kdvNonlinBochnerL1_sub_le`,
    `continuous_kdvNonlinBochnerL1`, `integral_norm_kdvNonlinSpatial_sub_le_of_mem_h01`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2305_15532

/-! ### Section 1: One-Dimensional Gagliardo--Nirenberg Inequalities on `H¹(0, L)` -/

private lemma spatialL2_inner_eq {L : ℝ} (f g : SpatialL2 L) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo (0 : ℝ) L, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

private lemma integral_abs_mul_le_norm_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fa : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ga : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hfa : ‖fa‖ ≤ ‖f‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with x hx
    rw [hx, Real.norm_of_nonneg (norm_nonneg _)]
  have hga : ‖ga‖ ≤ ‖g‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(Lp.memLp g).norm.coeFn_toLp] with x hx
    rw [hx, Real.norm_of_nonneg (norm_nonneg _)]
  have hinner : ∫ x, |f x| * |g x| ∂μ = ⟪fa, ga⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp]
      with x hxf hxg
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [fa, ga]
    rw [hxf, hxg, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  rw [hinner]
  exact (real_inner_le_norm fa ga).trans
    (mul_le_mul hfa hga (norm_nonneg _) (norm_nonneg _))

private lemma integrable_abs_mul_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ |f x| * |g x|) μ := by
  let fa : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ga : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  refine (L2.integrable_inner (𝕜 := ℝ) fa ga).congr ?_
  filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp]
    with x hxf hxg
  simp only [RCLike.inner_apply, conj_trivial]
  dsimp only [fa, ga]
  rw [hxf, hxg, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]

private lemma intervalRepresentativeL_sq_sub_le {L : ℝ} (hL : 0 < L) (u : SpatialH1 L)
    (x y : Icc (0 : ℝ) L) :
    (TauCeti.W1p.intervalRepresentativeL hL u x) ^ 2 -
        (TauCeti.W1p.intervalRepresentativeL hL u y) ^ 2 ≤
      2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
  let w : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL u (projIcc 0 L hL.le t)
  have hw_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL u
  have hw_der := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL u
  have hsub_uIcc : uIcc y.val x.val ⊆ uIcc (0 : ℝ) L := by
    rw [uIcc_of_le hL.le]
    exact uIcc_subset_Icc y.property x.property
  have hsub_uIoc : uIoc y.val x.val ⊆ uIoc (0 : ℝ) L := by
    rw [uIoc_of_le hL.le]
    exact fun τ hτ ↦ ⟨lt_of_le_of_lt (le_min y.property.1 x.property.1) hτ.1,
      hτ.2.trans (max_le y.property.2 x.property.2)⟩
  have hw_der_yx : ∀ᵐ τ, τ ∈ uIoc y.val x.val → HasDerivAt w (TauCeti.W1p.gradient u τ) τ :=
    hw_der.mono fun τ hτ hmem ↦ hτ (hsub_uIoc hmem)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hw_ac.mono hsub_uIcc) (hw_ac.mono hsub_uIcc) hw_der_yx hw_der_yx
  rw [intervalIntegral.integral_congr
    (fun τ _ ↦ mul_comm (TauCeti.W1p.gradient u τ) (w τ))] at hibp
  have hdiff : (TauCeti.W1p.intervalRepresentativeL hL u x) ^ 2 -
        (TauCeti.W1p.intervalRepresentativeL hL u y) ^ 2 =
      2 * ∫ τ in y.val..x.val, w τ * TauCeti.W1p.gradient u τ := by
    have hx : w x.val = TauCeti.W1p.intervalRepresentativeL hL u x := by
      simp [w, projIcc_of_mem hL.le x.property]
    have hy : w y.val = TauCeti.W1p.intervalRepresentativeL hL u y := by
      simp [w, projIcc_of_mem hL.le y.property]
    rw [← hx, ← hy]
    linarith [sq (w x.val), sq (w y.val), hibp]
  have hint_Ioo : Integrable (fun τ ↦ |w τ * TauCeti.W1p.gradient u τ|)
      (volume.restrict (Ioo (0 : ℝ) L)) := by
    refine (integrable_abs_mul_of_l2 (TauCeti.W1p.value u) (TauCeti.W1p.gradient u)).congr ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u] with τ hτ
    rw [← abs_mul, hτ]
  have hint_Ioc : IntegrableOn (fun τ ↦ |w τ * TauCeti.W1p.gradient u τ|) (Ioc (0 : ℝ) L)
      volume := by
    rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
  have hcs_Ioc : ∫ τ in Ioc (0 : ℝ) L, |w τ * TauCeti.W1p.gradient u τ| ≤
      ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
    rw [integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ τ in Ioo (0 : ℝ) L, |w τ * TauCeti.W1p.gradient u τ| =
        ∫ τ in Ioo (0 : ℝ) L, |TauCeti.W1p.value u τ| * |TauCeti.W1p.gradient u τ| := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u] with τ hτ
      rw [abs_mul, hτ]
    rw [hcongr]
    exact integral_abs_mul_le_norm_mul (TauCeti.W1p.value u) (TauCeti.W1p.gradient u)
  have habs_int : |∫ τ in y.val..x.val, w τ * TauCeti.W1p.gradient u τ| ≤
      ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
    rcases le_total y.val x.val with hyx | hxy
    · rw [intervalIntegral.integral_of_le hyx, ← Real.norm_eq_abs]
      have hsub : Ioc y.val x.val ⊆ Ioc (0 : ℝ) L := fun τ hτ ↦
        ⟨lt_of_le_of_lt y.property.1 hτ.1, hτ.2.trans x.property.2⟩
      calc
        ‖∫ τ in Ioc y.val x.val, w τ * TauCeti.W1p.gradient u τ‖
            ≤ ∫ τ in Ioc y.val x.val, |w τ * TauCeti.W1p.gradient u τ| := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (f := fun τ ↦ w τ * TauCeti.W1p.gradient u τ))
        _ ≤ ∫ τ in Ioc (0 : ℝ) L, |w τ * TauCeti.W1p.gradient u τ| :=
          setIntegral_mono_set hint_Ioc
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hsub)
        _ ≤ ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := hcs_Ioc
    · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hxy,
        ← Real.norm_eq_abs]
      have hsub : Ioc x.val y.val ⊆ Ioc (0 : ℝ) L := fun τ hτ ↦
        ⟨lt_of_le_of_lt x.property.1 hτ.1, hτ.2.trans y.property.2⟩
      calc
        ‖∫ τ in Ioc x.val y.val, w τ * TauCeti.W1p.gradient u τ‖
            ≤ ∫ τ in Ioc x.val y.val, |w τ * TauCeti.W1p.gradient u τ| := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (f := fun τ ↦ w τ * TauCeti.W1p.gradient u τ))
        _ ≤ ∫ τ in Ioc (0 : ℝ) L, |w τ * TauCeti.W1p.gradient u τ| :=
          setIntegral_mono_set hint_Ioc
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hsub)
        _ ≤ ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := hcs_Ioc
  rw [hdiff]
  linarith [le_abs_self (∫ τ in y.val..x.val, w τ * TauCeti.W1p.gradient u τ)]

/-- Pointwise multiplicative Gagliardo--Nirenberg bound on `H₀¹(0, L)`:
for `u ∈ H₀¹(0, L)` and `x ∈ [0, L]`,
`|u(x)| ≤ √2 * √(‖u‖_{L²(0, L)} * ‖u_x‖_{L²(0, L)})`. -/
theorem abs_intervalRepresentativeL_le_of_mem_h01 {L : ℝ} (hL : 0 < L) {u : SpatialH1 L}
    (hu : u ∈ SpatialH01Submodule L) (x : Icc (0 : ℝ) L) :
    |TauCeti.W1p.intervalRepresentativeL hL u x| ≤
      Real.sqrt 2 * Real.sqrt (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) := by
  have htr :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) (by norm_num) hL u).mp hu
  rw [TauCeti.W1p.intervalTraceL_apply, Prod.ext_iff] at htr
  have h0 : TauCeti.W1p.intervalRepresentativeL hL u ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 := htr.1
  have hosc := intervalRepresentativeL_sq_sub_le hL u x ⟨0, left_mem_Icc.mpr hL.le⟩
  rw [h0, zero_pow two_ne_zero, sub_zero] at hosc
  have hrhs_sq :
      (Real.sqrt 2 * Real.sqrt (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖)) ^ 2 =
        2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
    rw [mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_assoc]
  exact abs_le_of_sq_le_sq (hrhs_sq ▸ hosc) (by positivity)

/-- Supremum-norm multiplicative Gagliardo--Nirenberg bound on `H₀¹(0, L)`. -/
theorem norm_intervalRepresentativeL_le_of_mem_h01 {L : ℝ} (hL : 0 < L) {u : SpatialH1 L}
    (hu : u ∈ SpatialH01Submodule L) :
    ‖TauCeti.W1p.intervalRepresentativeL hL u‖ ≤
      Real.sqrt 2 * Real.sqrt (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦
    (Real.norm_eq_abs _).trans_le (abs_intervalRepresentativeL_le_of_mem_h01 hL hu x)

/-- Pointwise multiplicative Gagliardo--Nirenberg bound on `H¹(0, L)`:
for `u ∈ H¹(0, L)` and `x ∈ [0, L]`,
`|u(x)| ≤ L^{-1/2} * ‖u‖_{L²(0, L)} + √2 * √(‖u‖_{L²(0, L)} * ‖u_x‖_{L²(0, L)})`. -/
theorem abs_intervalRepresentativeL_le {L : ℝ} (hL : 0 < L) (u : SpatialH1 L)
    (x : Icc (0 : ℝ) L) :
    |TauCeti.W1p.intervalRepresentativeL hL u x| ≤
      L ^ (-(1 / 2 : ℝ)) * ‖TauCeti.W1p.value u‖ +
        Real.sqrt 2 * Real.sqrt (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) := by
  set r := TauCeti.W1p.intervalRepresentativeL hL u
  set C : ℝ := 2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖
  have hfin : volume (Ioo (0 : ℝ) L) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hconst_lhs : Integrable (fun _ : ℝ ↦ (r x) ^ 2) (volume.restrict (Ioo (0 : ℝ) L)) :=
    integrableOn_const hfin
  have hconst_C : Integrable (fun _ : ℝ ↦ C) (volume.restrict (Ioo (0 : ℝ) L)) :=
    integrableOn_const hfin
  have hint_val : Integrable (fun y ↦ (TauCeti.W1p.value u y) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) L)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (TauCeti.W1p.value u))).mp
        (Lp.memLp (TauCeti.W1p.value u))
  have hint_r : Integrable (fun y ↦ (r (projIcc 0 L hL.le y)) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) L)) := by
    refine hint_val.congr ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u] with y hy
    rw [hy]
  have hpt : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) L),
      (r x) ^ 2 ≤ (r (projIcc 0 L hL.le y)) ^ 2 + C := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hosc := intervalRepresentativeL_sq_sub_le hL u x (projIcc 0 L hL.le y)
    dsimp [r, C] at hosc ⊢
    linarith
  have hint_le := integral_mono_ae hconst_lhs (Integrable.add hint_r hconst_C) hpt
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hL.le] at hint_le
  change L * (r x) ^ 2 ≤ ∫ y in Ioo (0 : ℝ) L, ((r (projIcc 0 L hL.le y)) ^ 2 + C) at hint_le
  rw [integral_add hint_r hconst_C, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le] at hint_le
  have hr_eq : ∫ y in Ioo (0 : ℝ) L, (r (projIcc 0 L hL.le y)) ^ 2 =
      ‖TauCeti.W1p.value u‖ ^ 2 := by
    have h1 : ∫ y in Ioo (0 : ℝ) L, (r (projIcc 0 L hL.le y)) ^ 2 =
        ∫ y in Ioo (0 : ℝ) L, (TauCeti.W1p.value u y) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u] with y hy
      rw [hy]
    rw [h1]
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value u))
  rw [hr_eq] at hint_le
  have hsq_le : (r x) ^ 2 ≤ L⁻¹ * ‖TauCeti.W1p.value u‖ ^ 2 + C := by
    have hL_inv : L * (L⁻¹ * ‖TauCeti.W1p.value u‖ ^ 2) = ‖TauCeti.W1p.value u‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    have hmul : L * (r x) ^ 2 ≤ L * (L⁻¹ * ‖TauCeti.W1p.value u‖ ^ 2 + C) := by
      calc
        L * (r x) ^ 2 ≤ ‖TauCeti.W1p.value u‖ ^ 2 + L * C := hint_le
        _ = L * (L⁻¹ * ‖TauCeti.W1p.value u‖ ^ 2 + C) := by
          rw [mul_add, hL_inv]
    exact le_of_mul_le_mul_left hmul hL
  set A : ℝ := L ^ (-(1 / 2 : ℝ)) * ‖TauCeti.W1p.value u‖
  set B : ℝ := Real.sqrt 2 * Real.sqrt (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hL_rpow_sq : (L ^ (-(1 / 2 : ℝ))) ^ 2 = L⁻¹ := by
    rw [sq, ← Real.rpow_add hL]
    norm_num
    exact Real.rpow_neg_one L
  have hA_sq : A ^ 2 = L⁻¹ * ‖TauCeti.W1p.value u‖ ^ 2 := by
    dsimp [A]
    rw [mul_pow, hL_rpow_sq]
  have hB_sq : B ^ 2 = C := by
    dsimp [B, C]
    rw [mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_assoc]
  have hfinal_sq : (r x) ^ 2 ≤ (A + B) ^ 2 := by
    nlinarith [hsq_le, hA_sq, hB_sq, mul_nonneg hA_nn hB_nn]
  exact abs_le_of_sq_le_sq hfinal_sq (add_nonneg hA_nn hB_nn)

/-- Supremum-norm multiplicative Gagliardo--Nirenberg bound on `H¹(0, L)`. -/
theorem norm_intervalRepresentativeL_le_gagliardo {L : ℝ} (hL : 0 < L) (u : SpatialH1 L) :
    ‖TauCeti.W1p.intervalRepresentativeL hL u‖ ≤
      L ^ (-(1 / 2 : ℝ)) * ‖TauCeti.W1p.value u‖ +
        Real.sqrt 2 * Real.sqrt (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦
    (Real.norm_eq_abs _).trans_le (abs_intervalRepresentativeL_le hL u x)

/-! ### Section 2: Spatial KdV--KdV Nonlinearity and Uncontrolled Energy Identity -/

private lemma memLp_intervalRepresentativeL_mul_gradient {L : ℝ} (hL : 0 < L)
    (u v : SpatialH1 L) :
    MemLp (fun x ↦ TauCeti.W1p.intervalRepresentativeL hL u (projIcc 0 L hL.le x) *
      TauCeti.W1p.gradient v x) 2 (volume.restrict (Ioo (0 : ℝ) L)) := by
  let r := TauCeti.W1p.intervalRepresentativeL hL u
  have hcont : Continuous (fun x ↦ r (projIcc 0 L hL.le x)) :=
    r.continuous.comp continuous_projIcc
  refine MemLp.mono' ((Lp.memLp (TauCeti.W1p.gradient v)).norm.const_smul ‖r‖)
    (hcont.measurable.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v))) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm r _)) (abs_nonneg _)

private lemma norm_toLp_intervalRepresentativeL_mul_gradient_le {L : ℝ} (hL : 0 < L)
    (u v : SpatialH1 L) :
    ‖(memLp_intervalRepresentativeL_mul_gradient hL u v).toLp _‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL u‖ * ‖TauCeti.W1p.gradient v‖ := by
  let r := TauCeti.W1p.intervalRepresentativeL hL u
  calc
    ‖(memLp_intervalRepresentativeL_mul_gradient hL u v).toLp _‖
        ≤ ‖‖r‖ • TauCeti.W1p.gradient v‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_intervalRepresentativeL_mul_gradient hL u v).coeFn_toLp,
        Lp.coeFn_smul ‖r‖ (TauCeti.W1p.gradient v)] with x hx1 hx2
      rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (norm_nonneg r)]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm r _)) (abs_nonneg _)
    _ = ‖r‖ * ‖TauCeti.W1p.gradient v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg r)]

private def h1MulDerivRight {L : ℝ} (hL : 0 < L) (u : SpatialH1 L) :
    SpatialH1 L →ₗ[ℝ] SpatialL2 L where
  toFun v := (memLp_intervalRepresentativeL_mul_gradient hL u v).toLp _
  map_add' v₁ v₂ := by
    apply Lp.ext
    filter_upwards [(memLp_intervalRepresentativeL_mul_gradient hL u (v₁ + v₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_intervalRepresentativeL_mul_gradient hL u v₁).toLp _)
        ((memLp_intervalRepresentativeL_mul_gradient hL u v₂).toLp _),
      (memLp_intervalRepresentativeL_mul_gradient hL u v₁).coeFn_toLp,
      (memLp_intervalRepresentativeL_mul_gradient hL u v₂).coeFn_toLp,
      Lp.coeFn_add (TauCeti.W1p.gradient v₁) (TauCeti.W1p.gradient v₂)]
      with x h12 hadd h1 h2 hg
    rw [h12, hadd, Pi.add_apply, h1, h2, TauCeti.W1p.gradient_add, hg, Pi.add_apply, mul_add]
  map_smul' c v := by
    apply Lp.ext
    have hgv : TauCeti.W1p.gradient (c • v) = c • TauCeti.W1p.gradient v := by
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    filter_upwards [(memLp_intervalRepresentativeL_mul_gradient hL u (c • v)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_intervalRepresentativeL_mul_gradient hL u v).toLp _),
      (memLp_intervalRepresentativeL_mul_gradient hL u v).coeFn_toLp,
      Lp.coeFn_smul c (TauCeti.W1p.gradient v)] with x hcv hsm hv hg
    rw [RingHom.id_apply, hcv, hgv, hsm, Pi.smul_apply, hv, hg, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

private lemma h1MulDerivRight_apply {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    h1MulDerivRight hL u v = (memLp_intervalRepresentativeL_mul_gradient hL u v).toLp _ :=
  rfl

private def h1MulDerivLinear {L : ℝ} (hL : 0 < L) :
    SpatialH1 L →ₗ[ℝ] SpatialH1 L →ₗ[ℝ] SpatialL2 L where
  toFun := h1MulDerivRight hL
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    change h1MulDerivRight hL (u₁ + u₂) v = h1MulDerivRight hL u₁ v + h1MulDerivRight hL u₂ v
    apply Lp.ext
    filter_upwards [(memLp_intervalRepresentativeL_mul_gradient hL (u₁ + u₂) v).coeFn_toLp,
      Lp.coeFn_add ((memLp_intervalRepresentativeL_mul_gradient hL u₁ v).toLp _)
        ((memLp_intervalRepresentativeL_mul_gradient hL u₂ v).toLp _),
      (memLp_intervalRepresentativeL_mul_gradient hL u₁ v).coeFn_toLp,
      (memLp_intervalRepresentativeL_mul_gradient hL u₂ v).coeFn_toLp]
      with x h12 hadd h1 h2
    rw [h1MulDerivRight_apply, h1MulDerivRight_apply, h1MulDerivRight_apply, h12, map_add,
      ContinuousMap.add_apply, hadd, Pi.add_apply, h1, h2, add_mul]
  map_smul' c u := LinearMap.ext fun v ↦ by
    change h1MulDerivRight hL (c • u) v = c • h1MulDerivRight hL u v
    apply Lp.ext
    filter_upwards [(memLp_intervalRepresentativeL_mul_gradient hL (c • u) v).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_intervalRepresentativeL_mul_gradient hL u v).toLp _),
      (memLp_intervalRepresentativeL_mul_gradient hL u v).coeFn_toLp]
      with x hcu hsm hu
    rw [h1MulDerivRight_apply, h1MulDerivRight_apply, hcu, map_smul, ContinuousMap.smul_apply,
      hsm, Pi.smul_apply, hu, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Continuous bilinear product-derivative operator `(u, v) ↦ u * v_x` from
`H¹(0, L) × H¹(0, L)` into `L²(0, L)`. -/
def h1MulDerivCLM {L : ℝ} (hL : 0 < L) :
    SpatialH1 L →L[ℝ] SpatialH1 L →L[ℝ] SpatialL2 L :=
  let repL : SpatialH1 L →L[ℝ] C(Icc (0 : ℝ) L, ℝ) := TauCeti.W1p.intervalRepresentativeL hL
  LinearMap.mkContinuous₂ (h1MulDerivLinear hL) ‖repL‖ fun u v ↦ by
    calc
      ‖h1MulDerivLinear hL u v‖
          ≤ ‖repL u‖ * ‖TauCeti.W1p.gradient v‖ :=
        norm_toLp_intervalRepresentativeL_mul_gradient_le hL u v
      _ ≤ (‖repL‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul (ContinuousLinearMap.le_opNorm repL u) (TauCeti.W1p.norm_gradient_le v)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖repL‖ * ‖u‖ * ‖v‖ := rfl

/-- Almost-everywhere evaluation formula for `h1MulDerivCLM`. -/
theorem h1MulDerivCLM_ae {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    (h1MulDerivCLM hL u v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ TauCeti.W1p.intervalRepresentativeL hL u (projIcc 0 L hL.le x) *
        TauCeti.W1p.gradient v x := by
  dsimp [h1MulDerivCLM, h1MulDerivLinear, h1MulDerivRight]
  exact (memLp_intervalRepresentativeL_mul_gradient hL u v).coeFn_toLp

/-- Sharp `L^\infty`--`L^2` product bound on `h1MulDerivCLM`. -/
theorem norm_h1MulDerivCLM_le {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    ‖h1MulDerivCLM hL u v‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL u‖ * ‖TauCeti.W1p.gradient v‖ := by
  dsimp [h1MulDerivCLM, h1MulDerivLinear, h1MulDerivRight]
  exact norm_toLp_intervalRepresentativeL_mul_gradient_le hL u v

/-- The spatial KdV--KdV quadratic nonlinearity `(η, ω) ↦ ((η ω)_x, ω ω_x)` from `[H¹(0, L)]²`
into `X₀ = [L²(0, L)]²`. -/
def kdvNonlinSpatial {L : ℝ} (hL : 0 < L) (w : PairH1 L) : PairL2 L :=
  WithLp.toLp 2
    (h1MulDerivCLM hL w.snd w.fst + h1MulDerivCLM hL w.fst w.snd,
      h1MulDerivCLM hL w.snd w.snd)

/-- Definitional formula for `kdvNonlinSpatial`. -/
theorem kdvNonlinSpatial_def {L : ℝ} (hL : 0 < L) (w : PairH1 L) :
    kdvNonlinSpatial hL w =
      WithLp.toLp 2
        (h1MulDerivCLM hL w.snd w.fst + h1MulDerivCLM hL w.fst w.snd,
          h1MulDerivCLM hL w.snd w.snd) := by
  rfl

/-- Almost-everywhere formula for the first component `(η ω)_x` of `kdvNonlinSpatial`. -/
theorem kdvNonlinSpatial_fst_ae {L : ℝ} (hL : 0 < L) (w : PairH1 L) :
    ((kdvNonlinSpatial hL w).fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦
        TauCeti.W1p.intervalRepresentativeL hL w.snd (projIcc 0 L hL.le x) *
            TauCeti.W1p.gradient w.fst x +
          TauCeti.W1p.intervalRepresentativeL hL w.fst (projIcc 0 L hL.le x) *
            TauCeti.W1p.gradient w.snd x := by
  change ((h1MulDerivCLM hL w.snd w.fst + h1MulDerivCLM hL w.fst w.snd : SpatialL2 L) :
      ℝ → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (h1MulDerivCLM hL w.snd w.fst) (h1MulDerivCLM hL w.fst w.snd),
    h1MulDerivCLM_ae hL w.snd w.fst, h1MulDerivCLM_ae hL w.fst w.snd] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]

/-- Almost-everywhere formula for the second component `ω ω_x` of `kdvNonlinSpatial`. -/
theorem kdvNonlinSpatial_snd_ae {L : ℝ} (hL : 0 < L) (w : PairH1 L) :
    ((kdvNonlinSpatial hL w).snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦
        TauCeti.W1p.intervalRepresentativeL hL w.snd (projIcc 0 L hL.le x) *
          TauCeti.W1p.gradient w.snd x :=
  h1MulDerivCLM_ae hL w.snd w.snd

/-- Continuity of the spatial KdV--KdV quadratic map `[H¹(0, L)]² → X₀`. -/
theorem continuous_kdvNonlinSpatial {L : ℝ} (hL : 0 < L) :
    Continuous (kdvNonlinSpatial hL) := by
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialH1 L) (SpatialH1 L)).toContinuousLinearMap
  let e2 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).symm.toContinuousLinearMap
  have hfst : Continuous (fun w : PairH1 L ↦ w.fst) := continuous_fst.comp e1.continuous
  have hsnd : Continuous (fun w : PairH1 L ↦ w.snd) := continuous_snd.comp e1.continuous
  have hB := (h1MulDerivCLM hL).isBoundedBilinearMap.continuous
  have h1 : Continuous (fun w : PairH1 L ↦ h1MulDerivCLM hL w.snd w.fst) :=
    hB.comp (hsnd.prodMk hfst)
  have h2 : Continuous (fun w : PairH1 L ↦ h1MulDerivCLM hL w.fst w.snd) :=
    hB.comp (hfst.prodMk hsnd)
  have h3 : Continuous (fun w : PairH1 L ↦ h1MulDerivCLM hL w.snd w.snd) :=
    hB.comp (hsnd.prodMk hsnd)
  exact e2.continuous.comp ((h1.add h2).prodMk h3)

/-- Uncontrolled spatial KdV--KdV energy identity under homogeneous boundary conditions
`η(0) = η(L) = ω(0) = ω(L) = 0`, `η_x(0) = 0`, and `ω_x(L) = 0`: the `X₀` inner product of
`(-ω_x - ω_{xxx} - (η ω)_x, -η_x - η_{xxx} - ω ω_x)` against `(η, ω)` equals
`-∫_0^L (η_x ω + η ω_x) η dx`, showing the absence of a definite sign without feedback control. -/
theorem inner_kdvUncontrolled_eq {L : ℝ} (hL : 0 < L) {η ω : SpatialH3 L}
    (hη : h3ToH1L η ∈ SpatialH01Submodule L) (hω : h3ToH1L ω ∈ SpatialH01Submodule L)
    (hηx0 : h3DerivTrace0 hL η = 0) (hωxL : h3DerivTraceL hL ω = 0) :
    ⟪WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η) -
        kdvNonlinSpatial hL (WithLp.toLp 2 (h3ToH1L η, h3ToH1L ω)),
      WithLp.toLp 2 (h3ValueL η, h3ValueL ω)⟫_ℝ =
      -∫ x in Ioo (0 : ℝ) L,
        (h3Rep1L hL η (projIcc 0 L hL.le x) * h3Rep0L hL ω (projIcc 0 L hL.le x) +
          h3Rep0L hL η (projIcc 0 L hL.le x) * h3Rep1L hL ω (projIcc 0 L hL.le x)) *
        h3Rep0L hL η (projIcc 0 L hL.le x) := by
  let w : PairH1 L := WithLp.toLp 2 (h3ToH1L η, h3ToH1L ω)
  rw [inner_sub_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change (⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, h3ValueL η⟫_ℝ +
        ⟪-h3Deriv1L2L η - h3Deriv3L2L η, h3ValueL ω⟫_ℝ) -
      (⟪(kdvNonlinSpatial hL w).fst, h3ValueL η⟫_ℝ +
        ⟪(kdvNonlinSpatial hL w).snd, h3ValueL ω⟫_ℝ) = _
  have hlin := inner_kdvLinear_symm_eq hL hη hω hηx0
  rw [hωxL, mul_zero] at hlin
  have hsnd_zero : ⟪(kdvNonlinSpatial hL w).snd, h3ValueL ω⟫_ℝ = 0 := by
    rw [spatialL2_inner_eq]
    have hcongr : ∫ x in Ioo (0 : ℝ) L, (kdvNonlinSpatial hL w).snd x * h3ValueL ω x =
        ∫ x in Ioo (0 : ℝ) L, (h3ValueL ω x) ^ 2 * h3Deriv1L2L ω x := by
      refine integral_congr_ae ?_
      filter_upwards [kdvNonlinSpatial_snd_ae hL w,
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3ToH1L ω)] with x hx1 hx2
      rw [value_h3ToH1L] at hx2
      rw [hx1]
      change (TauCeti.W1p.intervalRepresentativeL hL (h3ToH1L ω) (projIcc 0 L hL.le x) *
          TauCeti.W1p.gradient (h3ToH1L ω) x) * h3ValueL ω x = _
      rw [← hx2, gradient_h3ToH1L]
      ring
    rw [hcongr]
    exact integral_h3_sq_mul_deriv_eq_zero hL hω
  have hfst_eq :
      ⟪(kdvNonlinSpatial hL w).fst, h3ValueL η⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) L,
          (h3Rep1L hL η (projIcc 0 L hL.le x) * h3Rep0L hL ω (projIcc 0 L hL.le x) +
            h3Rep0L hL η (projIcc 0 L hL.le x) * h3Rep1L hL ω (projIcc 0 L hL.le x)) *
          h3Rep0L hL η (projIcc 0 L hL.le x) := by
    rw [spatialL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [kdvNonlinSpatial_fst_ae hL w,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3ToH1L η),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3Deriv1H1L η),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3Deriv1H1L ω)]
      with x hfst hη0 hη1 hω1
    rw [value_h3ToH1L] at hη0
    rw [value_h3Deriv1H1L] at hη1 hω1
    rw [hfst]
    change (TauCeti.W1p.intervalRepresentativeL hL (h3ToH1L ω) (projIcc 0 L hL.le x) *
          TauCeti.W1p.gradient (h3ToH1L η) x +
        TauCeti.W1p.intervalRepresentativeL hL (h3ToH1L η) (projIcc 0 L hL.le x) *
          TauCeti.W1p.gradient (h3ToH1L ω) x) * h3ValueL η x = _
    rw [hη0, gradient_h3ToH1L, gradient_h3ToH1L, hη1, hω1, ← h3Rep0L_apply, ← h3Rep0L_apply,
      ← h3Rep1L_apply, ← h3Rep1L_apply]
    ring
  linarith

/-! ### Section 3: Bochner `L¹(0, T; X₀)` Integrability and `T^{1/4}` Bilinear Estimate -/

private lemma norm_pairL2_le_add {L : ℝ} (a b : SpatialL2 L) :
    ‖(WithLp.toLp 2 (a, b) : PairL2 L)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg a) (norm_nonneg b))
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma bilinear_pointwise_algebra {rδ1 rδ2 r21 r22 g11 g12 gδ1 gδ2 Rδ R2 D1 Dδ : ℝ}
    (hrδ1 : 0 ≤ rδ1) (hr21 : 0 ≤ r21)
    (hg11 : 0 ≤ g11) (hg12 : 0 ≤ g12) (hgδ1 : 0 ≤ gδ1) (hgδ2 : 0 ≤ gδ2)
    (hRδ1 : rδ1 ≤ Rδ) (hRδ2 : rδ2 ≤ Rδ) (hR21 : r21 ≤ R2) (hR22 : r22 ≤ R2)
    (hD11 : g11 ≤ D1) (hD12 : g12 ≤ D1) (hDδ1 : gδ1 ≤ Dδ) (hDδ2 : gδ2 ≤ Dδ) :
    (rδ2 * (g11 + g12) + rδ1 * g12) + (r22 * (gδ1 + gδ2) + r21 * gδ2) ≤
      3 * (Rδ * D1) + 3 * (R2 * Dδ) := by
  have hRδ_nn : 0 ≤ Rδ := hrδ1.trans hRδ1
  have hR2_nn : 0 ≤ R2 := hr21.trans hR21
  have h1 : rδ2 * (g11 + g12) ≤ 2 * (Rδ * D1) := by
    have := mul_le_mul hRδ2 (add_le_add hD11 hD12) (add_nonneg hg11 hg12) hRδ_nn
    linarith
  have h2 : rδ1 * g12 ≤ Rδ * D1 := mul_le_mul hRδ1 hD12 hg12 hRδ_nn
  have h3 : r22 * (gδ1 + gδ2) ≤ 2 * (R2 * Dδ) := by
    have := mul_le_mul hR22 (add_le_add hDδ1 hDδ2) (add_nonneg hgδ1 hgδ2) hR2_nn
    linarith
  have h4 : r21 * gδ2 ≤ R2 * Dδ := mul_le_mul hR21 hDδ2 hgδ2 hR2_nn
  linarith

private lemma norm_kdvNonlinSpatial_sub_le_pointwise {L : ℝ} (hL : 0 < L)
    (w₁ w₂ : PairH1 L) :
    ‖kdvNonlinSpatial hL w₁ - kdvNonlinSpatial hL w₂‖ ≤
      (‖TauCeti.W1p.intervalRepresentativeL hL (w₁ - w₂).snd‖ *
          (‖TauCeti.W1p.gradient w₁.fst‖ + ‖TauCeti.W1p.gradient w₁.snd‖) +
        ‖TauCeti.W1p.intervalRepresentativeL hL (w₁ - w₂).fst‖ *
          ‖TauCeti.W1p.gradient w₁.snd‖) +
      (‖TauCeti.W1p.intervalRepresentativeL hL w₂.snd‖ *
          (‖TauCeti.W1p.gradient (w₁ - w₂).fst‖ + ‖TauCeti.W1p.gradient (w₁ - w₂).snd‖) +
        ‖TauCeti.W1p.intervalRepresentativeL hL w₂.fst‖ *
          ‖TauCeti.W1p.gradient (w₁ - w₂).snd‖) := by
  set B := h1MulDerivCLM hL
  have hsub_eq : kdvNonlinSpatial hL w₁ - kdvNonlinSpatial hL w₂ =
      WithLp.toLp 2
        ((B (w₁ - w₂).snd w₁.fst + B (w₁ - w₂).fst w₁.snd) +
            (B w₂.snd (w₁ - w₂).fst + B w₂.fst (w₁ - w₂).snd),
          B (w₁ - w₂).snd w₁.snd + B w₂.snd (w₁ - w₂).snd) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change (B w₁.snd w₁.fst + B w₁.fst w₁.snd) - (B w₂.snd w₂.fst + B w₂.fst w₂.snd) =
        (B (w₁.snd - w₂.snd) w₁.fst + B (w₁.fst - w₂.fst) w₁.snd) +
          (B w₂.snd (w₁.fst - w₂.fst) + B w₂.fst (w₁.snd - w₂.snd))
      simp only [map_sub, sub_apply]
      abel
    · change B w₁.snd w₁.snd - B w₂.snd w₂.snd =
        B (w₁.snd - w₂.snd) w₁.snd + B w₂.snd (w₁.snd - w₂.snd)
      simp only [map_sub, sub_apply]
      abel
  rw [hsub_eq]
  have hpair := norm_pairL2_le_add
    ((B (w₁ - w₂).snd w₁.fst + B (w₁ - w₂).fst w₁.snd) +
      (B w₂.snd (w₁ - w₂).fst + B w₂.fst (w₁ - w₂).snd))
    (B (w₁ - w₂).snd w₁.snd + B w₂.snd (w₁ - w₂).snd)
  have h1 := norm_add_le (B (w₁ - w₂).snd w₁.fst + B (w₁ - w₂).fst w₁.snd)
    (B w₂.snd (w₁ - w₂).fst + B w₂.fst (w₁ - w₂).snd)
  have h1a := norm_add_le (B (w₁ - w₂).snd w₁.fst) (B (w₁ - w₂).fst w₁.snd)
  have h1b := norm_add_le (B w₂.snd (w₁ - w₂).fst) (B w₂.fst (w₁ - w₂).snd)
  have h2 := norm_add_le (B (w₁ - w₂).snd w₁.snd) (B w₂.snd (w₁ - w₂).snd)
  have b1 : ‖B (w₁ - w₂).snd w₁.fst‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL (w₁ - w₂).snd‖ * ‖TauCeti.W1p.gradient w₁.fst‖ :=
    norm_h1MulDerivCLM_le hL (w₁ - w₂).snd w₁.fst
  have b2 : ‖B (w₁ - w₂).fst w₁.snd‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL (w₁ - w₂).fst‖ * ‖TauCeti.W1p.gradient w₁.snd‖ :=
    norm_h1MulDerivCLM_le hL (w₁ - w₂).fst w₁.snd
  have b3 : ‖B w₂.snd (w₁ - w₂).fst‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL w₂.snd‖ * ‖TauCeti.W1p.gradient (w₁ - w₂).fst‖ :=
    norm_h1MulDerivCLM_le hL w₂.snd (w₁ - w₂).fst
  have b4 : ‖B w₂.fst (w₁ - w₂).snd‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL w₂.fst‖ * ‖TauCeti.W1p.gradient (w₁ - w₂).snd‖ :=
    norm_h1MulDerivCLM_le hL w₂.fst (w₁ - w₂).snd
  have b5 : ‖B (w₁ - w₂).snd w₁.snd‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL (w₁ - w₂).snd‖ * ‖TauCeti.W1p.gradient w₁.snd‖ :=
    norm_h1MulDerivCLM_le hL (w₁ - w₂).snd w₁.snd
  have b6 : ‖B w₂.snd (w₁ - w₂).snd‖ ≤
      ‖TauCeti.W1p.intervalRepresentativeL hL w₂.snd‖ * ‖TauCeti.W1p.gradient (w₁ - w₂).snd‖ :=
    norm_h1MulDerivCLM_le hL w₂.snd (w₁ - w₂).snd
  linarith

/-- For any `u ∈ L²(0, T; [H¹(0, L)]²)`, the spatial KdV--KdV nonlinearity
`t ↦ kdvNonlinSpatial hL (u t)` is Bochner integrable in `L¹(0, T; X₀)`. -/
theorem integrable_kdvNonlinSpatial {L T : ℝ} (hL : 0 < L)
    (u : Lp (PairH1 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    Integrable (fun t ↦ kdvNonlinSpatial hL (u t)) (volume.restrict (Ioo (0 : ℝ) T)) := by
  let repL : SpatialH1 L →L[ℝ] C(Icc (0 : ℝ) L, ℝ) := TauCeti.W1p.intervalRepresentativeL hL
  let C : ℝ := 3 * ‖repL‖
  have hdom : Integrable (fun t ↦ C * ‖u t‖ ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul C
  refine hdom.mono'
    ((continuous_kdvNonlinSpatial hL).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hz : kdvNonlinSpatial hL 0 = 0 := by
    rw [kdvNonlinSpatial_def]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change h1MulDerivCLM hL 0 0 + h1MulDerivCLM hL 0 0 = 0
      simp
    · change h1MulDerivCLM hL 0 0 = 0
      simp
  have hpt := norm_kdvNonlinSpatial_sub_le_pointwise hL (u t) 0
  rw [sub_zero, hz, sub_zero] at hpt
  have hf_le : ‖(u t).fst‖ ≤ ‖u t‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖(u t).snd‖]
  have hs_le : ‖(u t).snd‖ ≤ ‖u t‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖(u t).fst‖]
  have hr_fst : ‖repL (u t).fst‖ ≤ ‖repL‖ * ‖u t‖ :=
    (ContinuousLinearMap.le_opNorm repL _).trans
      (mul_le_mul_of_nonneg_left hf_le (norm_nonneg _))
  have hr_snd : ‖repL (u t).snd‖ ≤ ‖repL‖ * ‖u t‖ :=
    (ContinuousLinearMap.le_opNorm repL _).trans
      (mul_le_mul_of_nonneg_left hs_le (norm_nonneg _))
  have hg_fst : ‖TauCeti.W1p.gradient (u t).fst‖ ≤ ‖u t‖ :=
    (TauCeti.W1p.norm_gradient_le _).trans hf_le
  have hg_snd : ‖TauCeti.W1p.gradient (u t).snd‖ ≤ ‖u t‖ :=
    (TauCeti.W1p.norm_gradient_le _).trans hs_le
  have hr0 : ‖repL (0 : SpatialH1 L)‖ = 0 := by
    rw [map_zero, norm_zero]
  have halg := bilinear_pointwise_algebra
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hr_fst hr_snd
    (le_of_eq hr0) (le_of_eq hr0) hg_fst hg_snd hg_fst hg_snd
  change ‖kdvNonlinSpatial hL (u t)‖ ≤ C * ‖u t‖ ^ 2
  have h0_fst : (0 : PairH1 L).fst = 0 := rfl
  have h0_snd : (0 : PairH1 L).snd = 0 := rfl
  rw [h0_fst, h0_snd] at hpt
  dsimp [C, repL] at hpt halg ⊢
  linarith [hpt.trans halg,
    show 3 * ((‖repL‖ * ‖u t‖) * ‖u t‖) + 3 * (0 * ‖u t‖) = 3 * ‖repL‖ * ‖u t‖ ^ 2 by ring]

/-- The induced nonlinear Nemytskii operator `B → L¹(0, T; X₀)` sending `u ∈ B` to the equivalence
class of `t ↦ kdvNonlinSpatial hL (u.h1Part t)`. -/
def kdvNonlinBochnerL1 {L T : ℝ} (hL : 0 < L) (u : BourgainSpace L T) :
    Lp (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (memLp_one_iff_integrable.mpr (integrable_kdvNonlinSpatial hL u.h1Part)).toLp
    (fun t ↦ kdvNonlinSpatial hL (u.h1Part t))

/-- Almost-everywhere evaluation formula for `kdvNonlinBochnerL1`. -/
theorem kdvNonlinBochnerL1_ae {L T : ℝ} (hL : 0 < L) (u : BourgainSpace L T) :
    (kdvNonlinBochnerL1 hL u : ℝ → PairL2 L) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ kdvNonlinSpatial hL (u.h1Part t) :=
  (memLp_one_iff_integrable.mpr (integrable_kdvNonlinSpatial hL u.h1Part)).coeFn_toLp

/-- Explicit positive constant `K(L, T) = 4 (√2 + L^{-1/2} T^{1/4})` in the KdV--KdV Bourgain-space
bilinear estimate. -/
def kdvBilinearConst (L T : ℝ) : ℝ :=
  4 * (Real.sqrt 2 + L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ))

/-- Definitional formula for `kdvBilinearConst`. -/
theorem kdvBilinearConst_def (L T : ℝ) :
    kdvBilinearConst L T = 4 * (Real.sqrt 2 + L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ)) := by
  rfl

/-- Strict positivity of `kdvBilinearConst L T` for `0 < L` and `0 < T`. -/
theorem kdvBilinearConst_pos {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    0 < kdvBilinearConst L T := by
  rw [kdvBilinearConst_def]
  have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : 0 ≤ L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hT.le _)
  linarith

private lemma integral_norm_le_sqrt_mul_norm {L T : ℝ} (hT : 0 ≤ T)
    (f : Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∫ t in Ioo (0 : ℝ) T, ‖f t‖ ≤ Real.sqrt T * ‖f‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hfin : volume (Ioo (0 : ℝ) T) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hone_asm : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) μ := aestronglyMeasurable_const
  have hone_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hone_asm]
    exact integrableOn_const hfin
  let oneL2 : Lp ℝ 2 μ := hone_mem.toLp (fun _ ↦ (1 : ℝ))
  let nf : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun t ↦ ‖f t‖)
  have hone_norm : ‖oneL2‖ = Real.sqrt T := by
    symm
    refine (Real.sqrt_eq_iff_eq_sq hT (norm_nonneg oneL2)).mpr ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ t in Ioo (0 : ℝ) T, ‖oneL2 t‖ ^ 2 = ∫ _ in Ioo (0 : ℝ) T, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hone_mem.coeFn_toLp] with t ht
      rw [ht, Real.norm_of_nonneg zero_le_one, one_pow]
    rw [hcongr, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT, mul_one]
  have hnf_norm : ‖nf‖ ≤ ‖f‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg f)
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with t ht
    rw [ht, Real.norm_of_nonneg (norm_nonneg _)]
  have hcongr : ∫ t in Ioo (0 : ℝ) T, ‖f t‖ = ∫ t, |oneL2 t| * |nf t| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hone_mem.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with t h1 h2
    rw [h1, h2, abs_one, one_mul, abs_of_nonneg (norm_nonneg _)]
  rw [hcongr]
  calc
    ∫ t, |oneL2 t| * |nf t| ∂μ ≤ ‖oneL2‖ * ‖nf‖ := integral_abs_mul_le_norm_mul oneL2 nf
    _ ≤ Real.sqrt T * ‖f‖ := by
      rw [hone_norm]
      exact mul_le_mul_of_nonneg_left hnf_norm (Real.sqrt_nonneg T)

private lemma integrable_norm_of_l2 {L T : ℝ}
    (f : Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    Integrable (fun t ↦ ‖f t‖) (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hfin : volume (Ioo (0 : ℝ) T) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hone_asm : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) μ := aestronglyMeasurable_const
  have hone_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hone_asm]
    exact integrableOn_const hfin
  let oneL2 : Lp ℝ 2 μ := hone_mem.toLp (fun _ ↦ (1 : ℝ))
  let nf : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun t ↦ ‖f t‖)
  refine (integrable_abs_mul_of_l2 oneL2 nf).congr ?_
  filter_upwards [hone_mem.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with t h1 h2
  rw [h1, h2, abs_one, one_mul, abs_of_nonneg (norm_nonneg _)]

private lemma memLp_sqrt_norm {L T : ℝ}
    (f : Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp (fun t ↦ Real.sqrt ‖f t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  refine (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm)).mpr ?_
  refine (integrable_norm_of_l2 f).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]

private lemma integral_sqrt_norm_mul_norm_le {L T : ℝ} (hT : 0 ≤ T)
    (f g : Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖f t‖ * ‖g t‖ ≤
      T ^ (1 / 4 : ℝ) * Real.sqrt ‖f‖ * ‖g‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hsf_mem := memLp_sqrt_norm f
  let sf : Lp ℝ 2 μ := hsf_mem.toLp (fun t ↦ Real.sqrt ‖f t‖)
  let ng : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun t ↦ ‖g t‖)
  have hsf_sq : ‖sf‖ ^ 2 ≤ Real.sqrt T * ‖f‖ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ t in Ioo (0 : ℝ) T, ‖sf t‖ ^ 2 = ∫ t in Ioo (0 : ℝ) T, ‖f t‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hsf_mem.coeFn_toLp] with t ht
      rw [ht, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    rw [hcongr]
    exact integral_norm_le_sqrt_mul_norm hT f
  have hT_quarter : Real.sqrt (Real.sqrt T) = T ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT]
    norm_num
  have hsf_norm : ‖sf‖ ≤ T ^ (1 / 4 : ℝ) * Real.sqrt ‖f‖ := by
    have h1 := Real.sqrt_le_sqrt hsf_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg T), hT_quarter] at h1
    exact h1
  have hng_norm : ‖ng‖ ≤ ‖g‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg g)
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [(Lp.memLp g).norm.coeFn_toLp] with t ht
    rw [ht, Real.norm_of_nonneg (norm_nonneg _)]
  have hcongr : ∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖f t‖ * ‖g t‖ = ∫ t, |sf t| * |ng t| ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsf_mem.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with t h1 h2
    rw [h1, h2, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]
  rw [hcongr]
  calc
    ∫ t, |sf t| * |ng t| ∂μ ≤ ‖sf‖ * ‖ng‖ := integral_abs_mul_le_norm_mul sf ng
    _ ≤ (T ^ (1 / 4 : ℝ) * Real.sqrt ‖f‖) * ‖g‖ :=
      mul_le_mul hsf_norm hng_norm (norm_nonneg _) (by positivity)

private lemma integrable_sqrt_norm_mul_norm {L T : ℝ}
    (f g : Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    Integrable (fun t ↦ Real.sqrt ‖f t‖ * ‖g t‖) (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hsf_mem := memLp_sqrt_norm f
  let sf : Lp ℝ 2 μ := hsf_mem.toLp (fun t ↦ Real.sqrt ‖f t‖)
  let ng : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun t ↦ ‖g t‖)
  refine (integrable_abs_mul_of_l2 sf ng).congr ?_
  filter_upwards [hsf_mem.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with t h1 h2
  rw [h1, h2, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]

private lemma pairH1_component_bounds {L : ℝ} (w : PairH1 L) :
    ‖TauCeti.W1p.value w.fst‖ ≤ ‖pairH1ValueL L w‖ ∧
      ‖TauCeti.W1p.value w.snd‖ ≤ ‖pairH1ValueL L w‖ ∧
      ‖TauCeti.W1p.gradient w.fst‖ ≤ ‖pairH1DerivL L w‖ ∧
      ‖TauCeti.W1p.gradient w.snd‖ ≤ ‖pairH1DerivL L w‖ := by
  have hv_sq : ‖pairH1ValueL L w‖ ^ 2 =
      ‖TauCeti.W1p.value w.fst‖ ^ 2 + ‖TauCeti.W1p.value w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, pairH1ValueL_fst, pairH1ValueL_snd]
  have hd_sq : ‖pairH1DerivL L w‖ ^ 2 =
      ‖TauCeti.W1p.gradient w.fst‖ ^ 2 + ‖TauCeti.W1p.gradient w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, pairH1DerivL_fst, pairH1DerivL_snd]
  refine ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg ‖TauCeti.W1p.value w.snd‖]) (norm_nonneg _),
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖TauCeti.W1p.value w.fst‖]) (norm_nonneg _),
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖TauCeti.W1p.gradient w.snd‖]) (norm_nonneg _),
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖TauCeti.W1p.gradient w.fst‖]) (norm_nonneg _)⟩

private lemma sqrt_contPart_mul_sqrt_derivPart_le {L T : ℝ} (u : BourgainSpace L T) :
    Real.sqrt ‖u.contPart‖ * Real.sqrt ‖u.derivPart‖ ≤ ‖u‖ := by
  rw [BourgainSpace.norm_eq]
  have h1 : (Real.sqrt ‖u.contPart‖ - Real.sqrt ‖u.derivPart‖) ^ 2 ≥ 0 := sq_nonneg _
  have hc : (Real.sqrt ‖u.contPart‖) ^ 2 = ‖u.contPart‖ := Real.sq_sqrt (norm_nonneg _)
  have hd : (Real.sqrt ‖u.derivPart‖) ^ 2 = ‖u.derivPart‖ := Real.sq_sqrt (norm_nonneg _)
  nlinarith [norm_nonneg u.contPart, norm_nonneg u.derivPart]

private lemma bourgain_sqrt_integral_le {L T : ℝ} (hT : 0 ≤ T)
    (v w : BourgainSpace L T) :
    Real.sqrt 2 * Real.sqrt ‖v.contPart‖ *
        (∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖v.derivPart t‖ * ‖w.derivPart t‖) ≤
      Real.sqrt 2 * T ^ (1 / 4 : ℝ) * ‖v‖ * ‖w‖ := by
  have hI := integral_sqrt_norm_mul_norm_le hT v.derivPart w.derivPart
  have hdw : ‖w.derivPart‖ ≤ ‖w‖ := by
    rw [BourgainSpace.norm_eq]; linarith [norm_nonneg w.contPart]
  have hprod := sqrt_contPart_mul_sqrt_derivPart_le v
  calc
    Real.sqrt 2 * Real.sqrt ‖v.contPart‖ *
        (∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖v.derivPart t‖ * ‖w.derivPart t‖)
        ≤ Real.sqrt 2 * Real.sqrt ‖v.contPart‖ *
            (T ^ (1 / 4 : ℝ) * Real.sqrt ‖v.derivPart‖ * ‖w.derivPart‖) :=
      mul_le_mul_of_nonneg_left hI (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))
    _ = (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) *
          ((Real.sqrt ‖v.contPart‖ * Real.sqrt ‖v.derivPart‖) * ‖w.derivPart‖) := by ring
    _ ≤ (Real.sqrt 2 * T ^ (1 / 4 : ℝ)) * (‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hprod hdw (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = Real.sqrt 2 * T ^ (1 / 4 : ℝ) * ‖v‖ * ‖w‖ := by ring

private lemma bourgain_l1_integral_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (v w : BourgainSpace L T) :
    L ^ (-(1 / 2 : ℝ)) * ‖v.contPart‖ * (∫ t in Ioo (0 : ℝ) T, ‖w.derivPart t‖) ≤
      L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) * ‖v‖ * ‖w‖ := by
  have hT_sqrt : Real.sqrt T = T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]
    norm_num
  have hI := integral_norm_le_sqrt_mul_norm hT.le w.derivPart
  rw [hT_sqrt] at hI
  have hcv : ‖v.contPart‖ ≤ ‖v‖ := by
    rw [BourgainSpace.norm_eq]; linarith [norm_nonneg v.derivPart]
  have hdw : ‖w.derivPart‖ ≤ ‖w‖ := by
    rw [BourgainSpace.norm_eq]; linarith [norm_nonneg w.contPart]
  have hL_nn : 0 ≤ L ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
  have hT_nn : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT.le _
  calc
    L ^ (-(1 / 2 : ℝ)) * ‖v.contPart‖ * (∫ t in Ioo (0 : ℝ) T, ‖w.derivPart t‖)
        ≤ L ^ (-(1 / 2 : ℝ)) * ‖v.contPart‖ *
            (T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) * ‖w.derivPart‖) :=
      mul_le_mul_of_nonneg_left hI (mul_nonneg hL_nn (norm_nonneg _))
    _ = (L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) *
          (‖v.contPart‖ * ‖w.derivPart‖) := by ring
    _ ≤ (L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) * (‖v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcv hdw (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) * ‖v‖ * ‖w‖ := by ring

private lemma gagliardo_component_bound {L : ℝ} (hL : 0 < L) {u : SpatialH1 L} {V D : ℝ}
    (hV : ‖TauCeti.W1p.value u‖ ≤ V) (hD : ‖TauCeti.W1p.gradient u‖ ≤ D) :
    ‖TauCeti.W1p.intervalRepresentativeL hL u‖ ≤
      L ^ (-(1 / 2 : ℝ)) * V + Real.sqrt 2 * Real.sqrt V * Real.sqrt D := by
  refine (norm_intervalRepresentativeL_le_gagliardo hL u).trans ?_
  rw [Real.sqrt_mul (norm_nonneg _), mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg hL.le _))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hV) (Real.sqrt_le_sqrt hD)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg 2))

private lemma gagliardo_h01_component_bound {L : ℝ} (hL : 0 < L) {u : SpatialH1 L}
    (hu : u ∈ SpatialH01Submodule L) {V D : ℝ}
    (hV : ‖TauCeti.W1p.value u‖ ≤ V) (hD : ‖TauCeti.W1p.gradient u‖ ≤ D) :
    ‖TauCeti.W1p.intervalRepresentativeL hL u‖ ≤
      Real.sqrt 2 * Real.sqrt V * Real.sqrt D := by
  refine (norm_intervalRepresentativeL_le_of_mem_h01 hL hu).trans ?_
  rw [Real.sqrt_mul (norm_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.sqrt_le_sqrt hV) (Real.sqrt_le_sqrt hD)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg 2)

/-- The `T^{1/4}` Bourgain-space bilinear difference estimate for the spatial KdV--KdV
nonlinearity (`0 < L`, `0 < T`). -/
theorem integral_norm_kdvNonlinSpatial_sub_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u₁ u₂ : BourgainSpace L T) :
    ∫ t in Ioo (0 : ℝ) T,
        ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖ ≤
      kdvBilinearConst L T * T ^ (1 / 4 : ℝ) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
  set δ : BourgainSpace L T := u₁ - u₂
  let Rδ : ℝ → ℝ := fun t ↦
    L ^ (-(1 / 2 : ℝ)) * ‖δ.contPart‖ +
      Real.sqrt 2 * Real.sqrt ‖δ.contPart‖ * Real.sqrt ‖δ.derivPart t‖
  let R₂ : ℝ → ℝ := fun t ↦
    L ^ (-(1 / 2 : ℝ)) * ‖u₂.contPart‖ +
      Real.sqrt 2 * Real.sqrt ‖u₂.contPart‖ * Real.sqrt ‖u₂.derivPart t‖
  let dom : ℝ → ℝ := fun t ↦ 3 * (Rδ t * ‖u₁.derivPart t‖) + 3 * (R₂ t * ‖δ.derivPart t‖)
  have hint_lhs : Integrable
      (fun t ↦ ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((integrable_kdvNonlinSpatial hL u₁.h1Part).sub (integrable_kdvNonlinSpatial hL u₂.h1Part)).norm
  have hint_1a : Integrable (fun t ↦ L ^ (-(1 / 2 : ℝ)) * ‖δ.contPart‖ * ‖u₁.derivPart t‖)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (integrable_norm_of_l2 u₁.derivPart).const_mul _
  have hint_1b : Integrable
      (fun t ↦ Real.sqrt 2 * Real.sqrt ‖δ.contPart‖ *
        (Real.sqrt ‖δ.derivPart t‖ * ‖u₁.derivPart t‖))
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (integrable_sqrt_norm_mul_norm δ.derivPart u₁.derivPart).const_mul _
  have hint_2a : Integrable (fun t ↦ L ^ (-(1 / 2 : ℝ)) * ‖u₂.contPart‖ * ‖δ.derivPart t‖)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (integrable_norm_of_l2 δ.derivPart).const_mul _
  have hint_2b : Integrable
      (fun t ↦ Real.sqrt 2 * Real.sqrt ‖u₂.contPart‖ *
        (Real.sqrt ‖u₂.derivPart t‖ * ‖δ.derivPart t‖))
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    (integrable_sqrt_norm_mul_norm u₂.derivPart δ.derivPart).const_mul _
  have hdom1_eq : (fun t ↦ Rδ t * ‖u₁.derivPart t‖) =
      fun t ↦ L ^ (-(1 / 2 : ℝ)) * ‖δ.contPart‖ * ‖u₁.derivPart t‖ +
        Real.sqrt 2 * Real.sqrt ‖δ.contPart‖ * (Real.sqrt ‖δ.derivPart t‖ * ‖u₁.derivPart t‖) := by
    ext t; dsimp [Rδ]; ring
  have hdom2_eq : (fun t ↦ R₂ t * ‖δ.derivPart t‖) =
      fun t ↦ L ^ (-(1 / 2 : ℝ)) * ‖u₂.contPart‖ * ‖δ.derivPart t‖ +
        Real.sqrt 2 * Real.sqrt ‖u₂.contPart‖ * (Real.sqrt ‖u₂.derivPart t‖ * ‖δ.derivPart t‖) := by
    ext t; dsimp [R₂]; ring
  have hint_dom1 : Integrable (fun t ↦ Rδ t * ‖u₁.derivPart t‖)
      (volume.restrict (Ioo (0 : ℝ) T)) := hdom1_eq ▸ hint_1a.add hint_1b
  have hint_dom2 : Integrable (fun t ↦ R₂ t * ‖δ.derivPart t‖)
      (volume.restrict (Ioo (0 : ℝ) T)) := hdom2_eq ▸ hint_2a.add hint_2b
  have hint_dom : Integrable dom (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hint_dom1.const_mul 3).add (hint_dom2.const_mul 3)
  have hae_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖ ≤ dom t := by
    filter_upwards [δ.compat, u₂.compat, Lp.coeFn_sub u₁.h1Part u₂.h1Part,
      ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L) u₁.h1Part,
      ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L) u₂.h1Part,
      ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L) δ.h1Part]
      with t ⟨htδ, hcompat_δ⟩ ⟨ht₂, hcompat_2⟩ hsub_h1 hd₁ hd₂ hdδ
    have hδ_eq : u₁.h1Part t - u₂.h1Part t = δ.h1Part t := by
      rw [BourgainSpace.h1Part_sub]
      exact (hsub_h1.trans rfl).symm
    have hpt := norm_kdvNonlinSpatial_sub_le_pointwise hL (u₁.h1Part t) (u₂.h1Part t)
    rw [hδ_eq] at hpt
    have hVδ : ‖pairH1ValueL L (δ.h1Part t)‖ ≤ ‖δ.contPart‖ :=
      hcompat_δ ▸ ContinuousMap.norm_coe_le_norm δ.contPart ⟨t, htδ⟩
    have hV₂ : ‖pairH1ValueL L (u₂.h1Part t)‖ ≤ ‖u₂.contPart‖ :=
      hcompat_2 ▸ ContinuousMap.norm_coe_le_norm u₂.contPart ⟨t, ht₂⟩
    have hD₁ : ‖pairH1DerivL L (u₁.h1Part t)‖ = ‖u₁.derivPart t‖ := by
      rw [BourgainSpace.derivPart_def, hd₁]
    have hD₂ : ‖pairH1DerivL L (u₂.h1Part t)‖ = ‖u₂.derivPart t‖ := by
      rw [BourgainSpace.derivPart_def, hd₂]
    have hDδ : ‖pairH1DerivL L (δ.h1Part t)‖ = ‖δ.derivPart t‖ := by
      rw [BourgainSpace.derivPart_def, hdδ]
    obtain ⟨hδ_vf, hδ_vs, hδ_gf, hδ_gs⟩ := pairH1_component_bounds (δ.h1Part t)
    obtain ⟨h2_vf, h2_vs, h2_gf, h2_gs⟩ := pairH1_component_bounds (u₂.h1Part t)
    obtain ⟨_, _, h1_gf, h1_gs⟩ := pairH1_component_bounds (u₁.h1Part t)
    rw [hDδ] at hδ_gf hδ_gs
    rw [hD₂] at h2_gf h2_gs
    rw [hD₁] at h1_gf h1_gs
    exact hpt.trans (bilinear_pointwise_algebra
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _)
      (gagliardo_component_bound hL (hδ_vf.trans hVδ) hδ_gf)
      (gagliardo_component_bound hL (hδ_vs.trans hVδ) hδ_gs)
      (gagliardo_component_bound hL (h2_vf.trans hV₂) h2_gf)
      (gagliardo_component_bound hL (h2_vs.trans hV₂) h2_gs)
      h1_gf h1_gs hδ_gf hδ_gs)
  have hint_mono := integral_mono_ae hint_lhs hint_dom hae_le
  have hdom_int : ∫ t in Ioo (0 : ℝ) T, dom t =
      3 * ((L ^ (-(1 / 2 : ℝ)) * ‖δ.contPart‖) * (∫ t in Ioo (0 : ℝ) T, ‖u₁.derivPart t‖) +
          (Real.sqrt 2 * Real.sqrt ‖δ.contPart‖) *
            ∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖δ.derivPart t‖ * ‖u₁.derivPart t‖) +
        3 * ((L ^ (-(1 / 2 : ℝ)) * ‖u₂.contPart‖) * (∫ t in Ioo (0 : ℝ) T, ‖δ.derivPart t‖) +
          (Real.sqrt 2 * Real.sqrt ‖u₂.contPart‖) *
            ∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖u₂.derivPart t‖ * ‖δ.derivPart t‖) := by
    dsimp [dom]
    rw [integral_add (hint_dom1.const_mul 3) (hint_dom2.const_mul 3),
      integral_const_mul, integral_const_mul, hdom1_eq, hdom2_eq,
      integral_add hint_1a hint_1b, integral_add hint_2a hint_2b,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hb1a := bourgain_l1_integral_le hL hT δ u₁
  have hb1b := bourgain_sqrt_integral_le hT.le δ u₁
  have hb2a := bourgain_l1_integral_le hL hT u₂ δ
  have hb2b := bourgain_sqrt_integral_le hT.le u₂ δ
  rw [kdvBilinearConst_def]
  change _ ≤ 4 * (Real.sqrt 2 + L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ)) * T ^ (1 / 4 : ℝ) *
      (‖u₁‖ + ‖u₂‖) * ‖δ‖
  have hL_nn : 0 ≤ L ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
  have hT_nn : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT.le _
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hnn : 0 ≤ (Real.sqrt 2 + L ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ)) * T ^ (1 / 4 : ℝ) *
      (‖u₁‖ + ‖u₂‖) * ‖δ‖ := by positivity
  linarith [hint_mono, hdom_int, hb1a, hb1b, hb2a, hb2b, hnn]

/-- Norm version of the `T^{1/4}` Bourgain-space bilinear difference estimate in
`L¹(0, T; X₀)`. -/
theorem norm_kdvNonlinBochnerL1_sub_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u₁ u₂ : BourgainSpace L T) :
    ‖kdvNonlinBochnerL1 hL u₁ - kdvNonlinBochnerL1 hL u₂‖ ≤
      kdvBilinearConst L T * T ^ (1 / 4 : ℝ) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have hcongr : ∫ t in Ioo (0 : ℝ) T, ‖(kdvNonlinBochnerL1 hL u₁ - kdvNonlinBochnerL1 hL u₂) t‖ =
      ∫ t in Ioo (0 : ℝ) T,
        ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (kdvNonlinBochnerL1 hL u₁) (kdvNonlinBochnerL1 hL u₂),
      kdvNonlinBochnerL1_ae hL u₁, kdvNonlinBochnerL1_ae hL u₂] with t hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rw [hcongr]
  exact integral_norm_kdvNonlinSpatial_sub_le hL hT u₁ u₂

/-- Continuity of the nonlinear Nemytskii operator `kdvNonlinBochnerL1 : B → L¹(0, T; X₀)`. -/
theorem continuous_kdvNonlinBochnerL1 {L T : ℝ} (hL : 0 < L) :
    Continuous (kdvNonlinBochnerL1 (T := T) hL) := by
  rcases le_or_gt T 0 with hT | hT
  · have hμ : volume.restrict (Ioo (0 : ℝ) T) = 0 := by
      rw [Ioo_eq_empty hT.not_gt, Measure.restrict_empty]
    have hint0 : ∀ f : ℝ → ℝ, ∫ t in Ioo (0 : ℝ) T, f t = 0 := fun f ↦ by
      rw [hμ, integral_zero_measure]
    have hzero : ∀ u : BourgainSpace L T, kdvNonlinBochnerL1 hL u = 0 := fun u ↦ by
      rw [← norm_eq_zero, MeasureTheory.L1.norm_eq_integral_norm]
      exact hint0 _
    rw [funext hzero]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro u₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := kdvBilinearConst L T * T ^ (1 / 4 : ℝ) * (2 * ‖u₀‖ + 1) + 1
    have hM_pos : 0 < M := by
      dsimp [M]
      have hK : 0 < kdvBilinearConst L T := kdvBilinearConst_pos hL hT
      have hT4 : 0 < T ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
      have hu : 0 ≤ 2 * ‖u₀‖ + 1 := by positivity
      positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun u hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hu1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
    have huε : ‖u - u₀‖ < ε / M := lt_of_lt_of_le hu (min_le_right _ _)
    have hnorm_u : ‖u‖ + ‖u₀‖ ≤ 2 * ‖u₀‖ + 1 := by
      have htri := norm_le_insert' u u₀
      linarith
    have hK_nn : 0 ≤ kdvBilinearConst L T * T ^ (1 / 4 : ℝ) :=
      mul_nonneg (kdvBilinearConst_pos hL hT).le (Real.rpow_nonneg hT.le _)
    calc
      ‖kdvNonlinBochnerL1 hL u - kdvNonlinBochnerL1 hL u₀‖
          ≤ kdvBilinearConst L T * T ^ (1 / 4 : ℝ) * (‖u‖ + ‖u₀‖) * ‖u - u₀‖ :=
        norm_kdvNonlinBochnerL1_sub_le hL hT u u₀
      _ ≤ (kdvBilinearConst L T * T ^ (1 / 4 : ℝ) * (2 * ‖u₀‖ + 1)) * ‖u - u₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm_u hK_nn) (norm_nonneg _)
      _ ≤ M * ‖u - u₀‖ := by
        dsimp [M]
        nlinarith [norm_nonneg (u - u₀)]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left huε hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Scale-invariant `(L, T)`-uniform bilinear difference estimate on the homogeneous Dirichlet
subspace where `u₁(t), u₂(t) ∈ [H₀¹(0, L)]²` almost everywhere on `(0, T)`, with universal
constant `4 √2`. -/
theorem integral_norm_kdvNonlinSpatial_sub_le_of_mem_h01 {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u₁ u₂ : BourgainSpace L T}
    (hu₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (u₁.h1Part t).fst ∈ SpatialH01Submodule L ∧ (u₁.h1Part t).snd ∈ SpatialH01Submodule L)
    (hu₂ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (u₂.h1Part t).fst ∈ SpatialH01Submodule L ∧ (u₂.h1Part t).snd ∈ SpatialH01Submodule L) :
    ∫ t in Ioo (0 : ℝ) T,
        ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖ ≤
      (4 * Real.sqrt 2) * T ^ (1 / 4 : ℝ) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
  set δ : BourgainSpace L T := u₁ - u₂
  let Rδ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.sqrt ‖δ.contPart‖ * Real.sqrt ‖δ.derivPart t‖
  let R₂ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.sqrt ‖u₂.contPart‖ * Real.sqrt ‖u₂.derivPart t‖
  let dom : ℝ → ℝ := fun t ↦ 3 * (Rδ t * ‖u₁.derivPart t‖) + 3 * (R₂ t * ‖δ.derivPart t‖)
  have hint_lhs : Integrable
      (fun t ↦ ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    ((integrable_kdvNonlinSpatial hL u₁.h1Part).sub (integrable_kdvNonlinSpatial hL u₂.h1Part)).norm
  have hdom1_eq : (fun t ↦ Rδ t * ‖u₁.derivPart t‖) =
      fun t ↦ Real.sqrt 2 * Real.sqrt ‖δ.contPart‖ *
        (Real.sqrt ‖δ.derivPart t‖ * ‖u₁.derivPart t‖) := by
    ext t; dsimp [Rδ]; ring
  have hdom2_eq : (fun t ↦ R₂ t * ‖δ.derivPart t‖) =
      fun t ↦ Real.sqrt 2 * Real.sqrt ‖u₂.contPart‖ *
        (Real.sqrt ‖u₂.derivPart t‖ * ‖δ.derivPart t‖) := by
    ext t; dsimp [R₂]; ring
  have hint_dom1 : Integrable (fun t ↦ Rδ t * ‖u₁.derivPart t‖)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    hdom1_eq ▸ (integrable_sqrt_norm_mul_norm δ.derivPart u₁.derivPart).const_mul _
  have hint_dom2 : Integrable (fun t ↦ R₂ t * ‖δ.derivPart t‖)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    hdom2_eq ▸ (integrable_sqrt_norm_mul_norm u₂.derivPart δ.derivPart).const_mul _
  have hint_dom : Integrable dom (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hint_dom1.const_mul 3).add (hint_dom2.const_mul 3)
  have hae_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖ ≤ dom t := by
    filter_upwards [hu₁, hu₂, δ.compat, u₂.compat, Lp.coeFn_sub u₁.h1Part u₂.h1Part,
      ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L) u₁.h1Part,
      ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L) u₂.h1Part,
      ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L) δ.h1Part]
      with t h01_1 h01_2 ⟨htδ, hcompat_δ⟩ ⟨ht₂, hcompat_2⟩ hsub_h1 hd₁ hd₂ hdδ
    have hδ_eq : u₁.h1Part t - u₂.h1Part t = δ.h1Part t := by
      rw [BourgainSpace.h1Part_sub]
      exact (hsub_h1.trans rfl).symm
    have h01_δf : (δ.h1Part t).fst ∈ SpatialH01Submodule L := by
      rw [← hδ_eq]; exact Submodule.sub_mem _ h01_1.1 h01_2.1
    have h01_δs : (δ.h1Part t).snd ∈ SpatialH01Submodule L := by
      rw [← hδ_eq]; exact Submodule.sub_mem _ h01_1.2 h01_2.2
    have hpt := norm_kdvNonlinSpatial_sub_le_pointwise hL (u₁.h1Part t) (u₂.h1Part t)
    rw [hδ_eq] at hpt
    have hVδ : ‖pairH1ValueL L (δ.h1Part t)‖ ≤ ‖δ.contPart‖ :=
      hcompat_δ ▸ ContinuousMap.norm_coe_le_norm δ.contPart ⟨t, htδ⟩
    have hV₂ : ‖pairH1ValueL L (u₂.h1Part t)‖ ≤ ‖u₂.contPart‖ :=
      hcompat_2 ▸ ContinuousMap.norm_coe_le_norm u₂.contPart ⟨t, ht₂⟩
    have hD₁ : ‖pairH1DerivL L (u₁.h1Part t)‖ = ‖u₁.derivPart t‖ := by
      rw [BourgainSpace.derivPart_def, hd₁]
    have hD₂ : ‖pairH1DerivL L (u₂.h1Part t)‖ = ‖u₂.derivPart t‖ := by
      rw [BourgainSpace.derivPart_def, hd₂]
    have hDδ : ‖pairH1DerivL L (δ.h1Part t)‖ = ‖δ.derivPart t‖ := by
      rw [BourgainSpace.derivPart_def, hdδ]
    obtain ⟨hδ_vf, hδ_vs, hδ_gf, hδ_gs⟩ := pairH1_component_bounds (δ.h1Part t)
    obtain ⟨h2_vf, h2_vs, h2_gf, h2_gs⟩ := pairH1_component_bounds (u₂.h1Part t)
    obtain ⟨_, _, h1_gf, h1_gs⟩ := pairH1_component_bounds (u₁.h1Part t)
    rw [hDδ] at hδ_gf hδ_gs
    rw [hD₂] at h2_gf h2_gs
    rw [hD₁] at h1_gf h1_gs
    exact hpt.trans (bilinear_pointwise_algebra
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _)
      (gagliardo_h01_component_bound hL h01_δf (hδ_vf.trans hVδ) hδ_gf)
      (gagliardo_h01_component_bound hL h01_δs (hδ_vs.trans hVδ) hδ_gs)
      (gagliardo_h01_component_bound hL h01_2.1 (h2_vf.trans hV₂) h2_gf)
      (gagliardo_h01_component_bound hL h01_2.2 (h2_vs.trans hV₂) h2_gs)
      h1_gf h1_gs hδ_gf hδ_gs)
  have hint_mono := integral_mono_ae hint_lhs hint_dom hae_le
  have hdom_int : ∫ t in Ioo (0 : ℝ) T, dom t =
      3 * ((Real.sqrt 2 * Real.sqrt ‖δ.contPart‖) *
            ∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖δ.derivPart t‖ * ‖u₁.derivPart t‖) +
        3 * ((Real.sqrt 2 * Real.sqrt ‖u₂.contPart‖) *
            ∫ t in Ioo (0 : ℝ) T, Real.sqrt ‖u₂.derivPart t‖ * ‖δ.derivPart t‖) := by
    dsimp [dom]
    rw [integral_add (hint_dom1.const_mul 3) (hint_dom2.const_mul 3),
      integral_const_mul, integral_const_mul, hdom1_eq, hdom2_eq,
      integral_const_mul, integral_const_mul]
  have hb1 := bourgain_sqrt_integral_le hT.le δ u₁
  have hb2 := bourgain_sqrt_integral_le hT.le u₂ δ
  change _ ≤ (4 * Real.sqrt 2) * T ^ (1 / 4 : ℝ) * (‖u₁‖ + ‖u₂‖) * ‖δ‖
  have hT_nn : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT.le _
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hnn : 0 ≤ Real.sqrt 2 * T ^ (1 / 4 : ℝ) * (‖u₁‖ + ‖u₂‖) * ‖δ‖ := by positivity
  linarith [hint_mono, hdom_int, hb1, hb2, hnn]

/-- Norm version of the scale-invariant `(L, T)`-uniform bilinear difference estimate on the
homogeneous Dirichlet subspace in `L¹(0, T; X₀)`. -/
theorem norm_kdvNonlinBochnerL1_sub_le_of_mem_h01 {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u₁ u₂ : BourgainSpace L T}
    (hu₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (u₁.h1Part t).fst ∈ SpatialH01Submodule L ∧ (u₁.h1Part t).snd ∈ SpatialH01Submodule L)
    (hu₂ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (u₂.h1Part t).fst ∈ SpatialH01Submodule L ∧ (u₂.h1Part t).snd ∈ SpatialH01Submodule L) :
    ‖kdvNonlinBochnerL1 hL u₁ - kdvNonlinBochnerL1 hL u₂‖ ≤
      (4 * Real.sqrt 2) * T ^ (1 / 4 : ℝ) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have hcongr : ∫ t in Ioo (0 : ℝ) T, ‖(kdvNonlinBochnerL1 hL u₁ - kdvNonlinBochnerL1 hL u₂) t‖ =
      ∫ t in Ioo (0 : ℝ) T,
        ‖kdvNonlinSpatial hL (u₁.h1Part t) - kdvNonlinSpatial hL (u₂.h1Part t)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (kdvNonlinBochnerL1 hL u₁) (kdvNonlinBochnerL1 hL u₂),
      kdvNonlinBochnerL1_ae hL u₁, kdvNonlinBochnerL1_ae hL u₂] with t hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rw [hcongr]
  exact integral_norm_kdvNonlinSpatial_sub_le_of_mem_h01 hL hT hu₁ hu₂

end Papers.arxiv_2305_15532

end
