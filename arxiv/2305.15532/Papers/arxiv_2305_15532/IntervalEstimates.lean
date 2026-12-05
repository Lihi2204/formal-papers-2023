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
   Papers/arxiv-2305.15532/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_15532.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Sobolev Integration by Parts, Multipliers, and Sharp Wirtinger Inequality

This module establishes the one-dimensional spatial $H^3(0, L)$ and delay $H^1(0, 1)$
integration-by-parts identities, the cubic vanishing identity $\int_0^L \omega^2 \omega_x\,dx = 0$,
the Morawetz multiplier identity against $x \omega$, the delay Lyapunov transport identity against
$(1 - \rho) z(\rho)$, and the sharp Dirichlet Poincaré--Wirtinger inequality on $H^1_0(0, L)$ from
Capistrano-Filho, Chentouf, Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v1`), proved under
standard Lean axioms.

## Main declarations

* `inner_h3Deriv1L2L_symm_eq_zero`, `inner_h3Deriv3L2L_symm_eq`, `inner_kdvLinear_symm_eq`,
  `integral_h3_sq_mul_deriv_eq_zero`: symmetric integration-by-parts and cubic vanishing identities
  on $H^3(0, L)$ under homogeneous Dirichlet boundary conditions.
* `coordMulL2L`, `inner_kdvLinear_coordMul_eq`: bounded spatial coordinate multiplier
  $u \mapsto x u$ on $L^2(0, L)$ and the Morawetz multiplier identity for $-\omega_x - \omega_{xxx}$
  against $x \omega$.
* `oneSubRhoMulL`, `inner_delayTransportMulL_self`, `inner_delayTransportMulL_oneSubRho`:
  delay transport multiplier $(1 - \rho) z(\rho)$ on $L^2(0, 1)$ and transport integration-by-parts
  identities on $H^1(0, 1)$.
* `norm_sq_value_le_wirtinger`, `exists_mem_spatialH01_wirtinger_eq`: sharp Dirichlet
  Poincaré--Wirtinger inequality $\|u\|_{L^2(0, L)}^2 \le (L^2 / \pi^2) \|u_x\|_{L^2(0, L)}^2$ on
  $H^1_0(0, L)$ and attainment of equality by $\sin(\pi x / L)$.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Cubic Burgers boundary vanishing in uncontrolled energy (Section 1.2):
    `integral_h3_sq_mul_deriv_eq_zero`.
  * Delay transport and dissipative energy identities (Section 2.1, Section 2.2):
    `inner_kdvLinear_symm_eq`, `inner_delayTransportMulL_self`.
  * Morawetz multiplier identity (`\label{I_1}`, `\label{I_2}`, Section 2.2 & Section 3):
    `coordMulL2L`, `inner_kdvLinear_coordMul_eq`.
  * Delay Lyapunov derivative identity (`\label{V_2'}`, Section 3): `oneSubRhoMulL`,
    `inner_delayTransportMulL_oneSubRho`.
  * Sharp Poincaré--Wirtinger inequality on $H^1_0(0, L)$ (Section 3):
    `norm_sq_value_le_wirtinger`, `exists_mem_spatialH01_wirtinger_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2305_15532

/-! ### Section 1: One-Dimensional Integration by Parts and Multiplier Identities -/

private lemma l2_inner_eq_setIntegral {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

private lemma inner_w1p_gradient_value_symm {a b : ℝ} (hab : a < b)
    (u v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪TauCeti.W1p.gradient v, TauCeti.W1p.value u⟫_ℝ +
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.value v⟫_ℝ =
      TauCeti.W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.mpr hab.le⟩ *
          TauCeti.W1p.intervalRepresentativeL hab v ⟨b, right_mem_Icc.mpr hab.le⟩ -
        TauCeti.W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.mpr hab.le⟩ *
          TauCeti.W1p.intervalRepresentativeL hab v ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab u v
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp
  have h1 : ⟪TauCeti.W1p.gradient v, TauCeti.W1p.value u⟫_ℝ =
      ∫ t in a..b,
        TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
          TauCeti.W1p.gradient v t := by
    rw [l2_inner_eq_setIntegral, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht
    rw [ht, mul_comm]
  have h2 : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.value v⟫_ℝ =
      ∫ t in a..b,
        TauCeti.W1p.gradient u t *
          TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) := by
    rw [l2_inner_eq_setIntegral, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab v] with t ht
    rw [ht]
  linarith

private lemma integral_weight_mul_w1p_gradient {a b : ℝ} (hab : a < b)
    (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {ψ ψ' : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ' : ∀ t, HasDerivAt ψ (ψ' t) t) :
    ∫ t in Ioo a b, (ψ' t * (TauCeti.W1p.value u t) ^ 2 +
        2 * ψ t * TauCeti.W1p.value u t * TauCeti.W1p.gradient u t) =
      ψ b * (TauCeti.W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.mpr hab.le⟩) ^ 2 -
        ψ a * (TauCeti.W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.mpr hab.le⟩) ^ 2 := by
  set r : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)
  have hr_ac : AbsolutelyContinuousOnInterval r a b :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hid_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) a b :=
    (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (fun t : ℝ ↦ t) (uIcc a b))
      |>.absolutelyContinuousOnInterval
  have hφ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1 * p.2 ^ 2) :=
    (hψ.comp contDiff_fst).mul (contDiff_snd.pow 2)
  have hF_ac : AbsolutelyContinuousOnInterval (fun t ↦ ψ t * (r t) ^ 2) a b :=
    (AbsolutelyContinuousOnInterval.prodMk hid_ac hr_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × ℝ ↦ ψ p.1 * p.2 ^ 2) fun _ _ ↦ hφ.contDiffAt
  have hF_der : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun s ↦ ψ s * (r s) ^ 2)
        (ψ' t * (r t) ^ 2 + 2 * ψ t * r t * TauCeti.W1p.gradient u t) t := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u] with t ht hmem
    have hrt : HasDerivAt r (TauCeti.W1p.gradient u t) t := ht hmem
    have hsq : HasDerivAt (fun s ↦ (r s) ^ 2) (2 * r t * TauCeti.W1p.gradient u t) t := by
      simpa only [sq] using (hrt.fun_mul hrt).congr_deriv (by ring)
    exact ((hψ' t).fun_mul hsq).congr_deriv (by ring)
  have hftc := hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_der
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hftc
  have hcongr : ∫ t in Ioo a b, (ψ' t * (TauCeti.W1p.value u t) ^ 2 +
        2 * ψ t * TauCeti.W1p.value u t * TauCeti.W1p.gradient u t) =
      ∫ t in Ioo a b, (ψ' t * (r t) ^ 2 + 2 * ψ t * r t * TauCeti.W1p.gradient u t) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht
    rw [ht]
  rw [hcongr, hftc]
  simp only [r, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le),
    projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)]

/-- Symmetric integration by parts for first spatial derivatives on `H³(0, L)` with zero
Dirichlet traces. -/
theorem inner_h3Deriv1L2L_symm_eq_zero {L : ℝ} (hL : 0 < L) {η ω : SpatialH3 L}
    (hη : h3ToH1L η ∈ SpatialH01Submodule L) (hω : h3ToH1L ω ∈ SpatialH01Submodule L) :
    ⟪h3Deriv1L2L ω, h3ValueL η⟫_ℝ + ⟪h3Deriv1L2L η, h3ValueL ω⟫_ℝ = 0 := by
  have hη0 := (h3ToH1L_mem_h01_iff hL η).mp hη
  have hω0 := (h3ToH1L_mem_h01_iff hL ω).mp hω
  rw [← value_h3ToH1L η, ← value_h3ToH1L ω, ← gradient_h3ToH1L η, ← gradient_h3ToH1L ω,
    inner_w1p_gradient_value_symm hL (h3ToH1L η) (h3ToH1L ω)]
  rw [h3Trace0_apply, h3TraceL_apply, h3Rep0L_apply] at hη0 hω0
  rw [hη0.2, hω0.2, hη0.1, hω0.1]
  ring

/-- Symmetric integration by parts for third spatial derivatives on `H³(0, L)` with zero
Dirichlet traces, yielding the boundary bilinear form `η_x(0) ω_x(0) - η_x(L) ω_x(L)`. -/
theorem inner_h3Deriv3L2L_symm_eq {L : ℝ} (hL : 0 < L) {η ω : SpatialH3 L}
    (hη : h3ToH1L η ∈ SpatialH01Submodule L) (hω : h3ToH1L ω ∈ SpatialH01Submodule L) :
    ⟪h3Deriv3L2L ω, h3ValueL η⟫_ℝ + ⟪h3Deriv3L2L η, h3ValueL ω⟫_ℝ =
      h3DerivTrace0 hL η * h3DerivTrace0 hL ω - h3DerivTraceL hL η * h3DerivTraceL hL ω := by
  have hη0 := (h3ToH1L_mem_h01_iff hL η).mp hη
  have hω0 := (h3ToH1L_mem_h01_iff hL ω).mp hω
  rw [h3Trace0_apply, h3TraceL_apply, h3Rep0L_apply] at hη0 hω0
  have hibp1 := inner_w1p_gradient_value_symm hL (h3ToH1L η) (h3Deriv2H1L ω)
  rw [gradient_h3Deriv2H1L, value_h3ToH1L, gradient_h3ToH1L, value_h3Deriv2H1L, hη0.1, hη0.2,
    zero_mul, zero_mul, sub_zero] at hibp1
  have hibp2 := inner_w1p_gradient_value_symm hL (h3ToH1L ω) (h3Deriv2H1L η)
  rw [gradient_h3Deriv2H1L, value_h3ToH1L, gradient_h3ToH1L, value_h3Deriv2H1L, hω0.1, hω0.2,
    zero_mul, zero_mul, sub_zero] at hibp2
  have hibp3 := inner_w1p_gradient_value_symm hL (h3Deriv1H1L η) (h3Deriv1H1L ω)
  rw [gradient_h3Deriv1H1L, gradient_h3Deriv1H1L, value_h3Deriv1H1L, value_h3Deriv1H1L,
    ← h3Rep1L_apply hL η, ← h3Rep1L_apply hL ω, ← h3DerivTraceL_apply, ← h3DerivTraceL_apply,
    ← h3DerivTrace0_apply, ← h3DerivTrace0_apply] at hibp3
  rw [real_inner_comm (h3Deriv2L2L ω) (h3Deriv1L2L η)] at hibp1
  rw [real_inner_comm (h3Deriv2L2L η) (h3Deriv1L2L ω)] at hibp2
  linarith

/-- Symmetric integration by parts for the linear KdV--KdV spatial operator
`(-ω_x - ω_{xxx}, -η_x - η_{xxx})` under `η(0) = η(L) = ω(0) = ω(L) = 0` and `η_x(0) = 0`. -/
theorem inner_kdvLinear_symm_eq {L : ℝ} (hL : 0 < L) {η ω : SpatialH3 L}
    (hη : h3ToH1L η ∈ SpatialH01Submodule L) (hω : h3ToH1L ω ∈ SpatialH01Submodule L)
    (hηx0 : h3DerivTrace0 hL η = 0) :
    ⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, h3ValueL η⟫_ℝ +
        ⟪-h3Deriv1L2L η - h3Deriv3L2L η, h3ValueL ω⟫_ℝ =
      h3DerivTraceL hL η * h3DerivTraceL hL ω := by
  have h1 := inner_h3Deriv1L2L_symm_eq_zero hL hη hω
  have h3 := inner_h3Deriv3L2L_symm_eq hL hη hω
  rw [hηx0, zero_mul, zero_sub] at h3
  simp only [inner_sub_left, inner_neg_left]
  linarith

/-- Vanishing of the cubic Burgers integral `∫_0^L ω(x)² ω_x(x) dx = 0` for `ω ∈ H³(0, L)` with
homogeneous Dirichlet traces `ω(0) = ω(L) = 0`. -/
theorem integral_h3_sq_mul_deriv_eq_zero {L : ℝ} (hL : 0 < L) {ω : SpatialH3 L}
    (hω : h3ToH1L ω ∈ SpatialH01Submodule L) :
    ∫ x in Ioo (0 : ℝ) L, (h3ValueL ω x) ^ 2 * h3Deriv1L2L ω x = 0 := by
  have hω0 := (h3ToH1L_mem_h01_iff hL ω).mp hω
  rw [h3Trace0_apply, h3TraceL_apply, h3Rep0L_apply] at hω0
  set r : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL hL (h3ToH1L ω) (projIcc 0 L hL.le x)
  have hr_ac : AbsolutelyContinuousOnInterval r 0 L :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL (h3ToH1L ω)
  have hφ : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 3 / 3) := (contDiff_id.pow 3).div_const 3
  have hcube_ac : AbsolutelyContinuousOnInterval (fun x ↦ (r x) ^ 3 / 3) 0 L :=
    hr_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ 3 / 3) fun _ _ ↦ hφ.contDiffAt
  have hcube_der : ∀ᵐ x, x ∈ uIoc 0 L →
      HasDerivAt (fun s ↦ (r s) ^ 3 / 3) ((r x) ^ 2 * h3Deriv1L2L ω x) x := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL (h3ToH1L ω)]
      with x hx hmem
    have hrx : HasDerivAt r (h3Deriv1L2L ω x) x := gradient_h3ToH1L ω ▸ hx hmem
    have hsq : HasDerivAt (fun s ↦ r s * r s) (2 * r x * h3Deriv1L2L ω x) x :=
      (hrx.fun_mul hrx).congr_deriv (by ring)
    have hcb : HasDerivAt (fun s ↦ (r s) ^ 3 / 3)
        (((2 * r x * h3Deriv1L2L ω x) * r x + (r x * r x) * h3Deriv1L2L ω x) / 3) x := by
      simpa only [pow_three, mul_assoc] using (hsq.fun_mul hrx).div_const 3
    exact hcb.congr_deriv (by ring)
  have hftc := hcube_ac.integral_eq_sub_of_ae_hasDerivAt hcube_der
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at hftc
  have hcongr : ∫ x in Ioo (0 : ℝ) L, (h3ValueL ω x) ^ 2 * h3Deriv1L2L ω x =
      ∫ x in Ioo (0 : ℝ) L, (r x) ^ 2 * h3Deriv1L2L ω x := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3ToH1L ω)] with x hx
    rw [value_h3ToH1L] at hx
    rw [hx]
  rw [hcongr, hftc]
  simp only [r, projIcc_of_mem hL.le (left_mem_Icc.mpr hL.le),
    projIcc_of_mem hL.le (right_mem_Icc.mpr hL.le), hω0.1, hω0.2]
  ring

private def boundedMulIooL {a b : ℝ} (m : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hm : Measurable m)
    (hbound : ∀ x ∈ Ioo a b, |m x| ≤ B) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  have hmem : ∀ u : Lp ℝ 2 (volume.restrict (Ioo a b)),
      MemLp (fun x ↦ m x * u x) 2 (volume.restrict (Ioo a b)) := fun u ↦ by
    refine MemLp.mono' ((Lp.memLp u).norm.const_smul B)
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp (fun x ↦ m x * u x)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, Lp.coeFn_add u v]
          with x huv hadd hu hv huv'
        rw [huv, hadd, Pi.add_apply, hu, hv, huv', Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem u).toLp _),
          (hmem u).coeFn_toLp, Lp.coeFn_smul c u] with x hcu hsmul hu hcu'
        rw [RingHom.id_apply, hcu, hsmul, Pi.smul_apply, hu, hcu', Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    B fun u ↦ by
      change ‖(hmem u).toLp (fun x ↦ m x * u x)‖ ≤ B * ‖u‖
      calc
        ‖(hmem u).toLp (fun x ↦ m x * u x)‖ ≤ ‖B • u‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          filter_upwards [(hmem u).coeFn_toLp, Lp.coeFn_smul B u,
            ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg hB]
          exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
        _ = B * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hB]

/-- Bounded linear spatial coordinate multiplication operator `(coordMulL2L L u) x = x * u x` on
`L²(0, L)`. -/
def coordMulL2L (L : ℝ) : SpatialL2 L →L[ℝ] SpatialL2 L :=
  boundedMulIooL (fun x ↦ x) |L| (abs_nonneg L) measurable_id fun x hx ↦ by
    have hL : 0 < L := hx.1.trans hx.2
    rw [abs_of_pos hx.1, abs_of_pos hL]
    exact hx.2.le

/-- Almost-everywhere evaluation formula for `coordMulL2L`. -/
theorem coordMulL2L_ae (L : ℝ) (u : SpatialL2 L) :
    (coordMulL2L L u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] fun x ↦ x * u x := by
  dsimp [coordMulL2L, boundedMulIooL]
  exact MemLp.coeFn_toLp _

/-- Norm bound `‖coordMulL2L L u‖ ≤ |L| * ‖u‖` on `L²(0, L)`. -/
theorem norm_coordMulL2L_le (L : ℝ) (u : SpatialL2 L) :
    ‖coordMulL2L L u‖ ≤ |L| * ‖u‖ := by
  have hop : ‖coordMulL2L L‖ ≤ |L| := by
    dsimp [coordMulL2L, boundedMulIooL]
    exact LinearMap.mkContinuous_norm_le _ (abs_nonneg L) _
  exact (ContinuousLinearMap.le_opNorm (coordMulL2L L) u).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

/-- Integral representation of the `L²(0, L)` inner product against `coordMulL2L L v`. -/
theorem inner_coordMulL2L_eq_integral (L : ℝ) (u v : SpatialL2 L) :
    ⟪u, coordMulL2L L v⟫_ℝ = ∫ x in Ioo (0 : ℝ) L, x * u x * v x := by
  rw [l2_inner_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [coordMulL2L_ae L v] with x hx
  rw [hx]
  ring

private lemma inner_h3Deriv1L2L_coordMul_eq {L : ℝ} (hL : 0 < L) {ω : SpatialH3 L}
    (hω : h3ToH1L ω ∈ SpatialH01Submodule L) :
    -⟪h3Deriv1L2L ω, coordMulL2L L (h3ValueL ω)⟫_ℝ = (1 / 2 : ℝ) * ‖h3ValueL ω‖ ^ 2 := by
  have hω0 := (h3ToH1L_mem_h01_iff hL ω).mp hω
  rw [h3Trace0_apply, h3TraceL_apply, h3Rep0L_apply] at hω0
  have hw := integral_weight_mul_w1p_gradient hL (h3ToH1L ω)
    (ψ := fun x ↦ -(1 / 2 : ℝ) * x) (ψ' := fun _ ↦ -(1 / 2 : ℝ))
    (contDiff_const.mul contDiff_id)
    (fun x ↦ by simpa using (hasDerivAt_id' x).const_mul (-(1 / 2 : ℝ)))
  rw [value_h3ToH1L, gradient_h3ToH1L, hω0.2, hω0.1] at hw
  have hsq : ∫ x in Ioo (0 : ℝ) L, (h3ValueL ω x) ^ 2 = ‖h3ValueL ω‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq (h3ValueL ω))
  have hint_val : Integrable (fun x ↦ -(1 / 2 : ℝ) * (h3ValueL ω x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) L)) := by
    refine Integrable.const_mul ?_ _
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (h3ValueL ω))).mp
        (Lp.memLp (h3ValueL ω))
  have hint_prod : Integrable (fun x ↦ x * h3Deriv1L2L ω x * h3ValueL ω x)
      (volume.restrict (Ioo (0 : ℝ) L)) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h3Deriv1L2L ω) (coordMulL2L L (h3ValueL ω))
    refine h1.congr ?_
    filter_upwards [coordMulL2L_ae L (h3ValueL ω)] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  have hsplit : ∫ x in Ioo (0 : ℝ) L, (-(1 / 2 : ℝ) * (h3ValueL ω x) ^ 2 +
        2 * (-(1 / 2 : ℝ) * x) * h3ValueL ω x * h3Deriv1L2L ω x) =
      -(1 / 2 : ℝ) * ‖h3ValueL ω‖ ^ 2 -
        ⟪h3Deriv1L2L ω, coordMulL2L L (h3ValueL ω)⟫_ℝ := by
    have heq : (fun x ↦ -(1 / 2 : ℝ) * (h3ValueL ω x) ^ 2 +
          2 * (-(1 / 2 : ℝ) * x) * h3ValueL ω x * h3Deriv1L2L ω x) =
        fun x ↦ -(1 / 2 : ℝ) * (h3ValueL ω x) ^ 2 - (x * h3Deriv1L2L ω x * h3ValueL ω x) := by
      ext x; ring
    rw [heq, integral_sub hint_val hint_prod, integral_const_mul, hsq,
      ← inner_coordMulL2L_eq_integral]
  linarith

private lemma integral_coord_mul_h3Deriv1_h3Deriv2_eq {L : ℝ} (hL : 0 < L) (ω : SpatialH3 L) :
    ∫ x in Ioo (0 : ℝ) L, x * h3Deriv1L2L ω x * h3Deriv2L2L ω x =
      (L / 2) * (h3DerivTraceL hL ω) ^ 2 - (1 / 2 : ℝ) * ‖h3Deriv1L2L ω‖ ^ 2 := by
  have hw := integral_weight_mul_w1p_gradient hL (h3Deriv1H1L ω)
    (ψ := fun x ↦ (1 / 2 : ℝ) * x) (ψ' := fun _ ↦ (1 / 2 : ℝ))
    (contDiff_const.mul contDiff_id)
    (fun x ↦ by simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ))
  rw [value_h3Deriv1H1L, gradient_h3Deriv1H1L, ← h3Rep1L_apply hL ω,
    ← h3DerivTraceL_apply hL ω] at hw
  have hsq1 : ∫ x in Ioo (0 : ℝ) L, (h3Deriv1L2L ω x) ^ 2 = ‖h3Deriv1L2L ω‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq (h3Deriv1L2L ω))
  have hint_sq1 : Integrable (fun x ↦ (1 / 2 : ℝ) * (h3Deriv1L2L ω x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) L)) := by
    refine Integrable.const_mul ?_ _
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (h3Deriv1L2L ω))).mp
        (Lp.memLp (h3Deriv1L2L ω))
  have hint_x12 : Integrable (fun x ↦ x * h3Deriv1L2L ω x * h3Deriv2L2L ω x)
      (volume.restrict (Ioo (0 : ℝ) L)) := by
    have h := L2.integrable_inner (𝕜 := ℝ) (h3Deriv2L2L ω) (coordMulL2L L (h3Deriv1L2L ω))
    refine h.congr ?_
    filter_upwards [coordMulL2L_ae L (h3Deriv1L2L ω)] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_assoc]
  have hsplit2 : ∫ x in Ioo (0 : ℝ) L, ((1 / 2 : ℝ) * (h3Deriv1L2L ω x) ^ 2 +
        2 * ((1 / 2 : ℝ) * x) * h3Deriv1L2L ω x * h3Deriv2L2L ω x) =
      (1 / 2 : ℝ) * ‖h3Deriv1L2L ω‖ ^ 2 +
        ∫ x in Ioo (0 : ℝ) L, x * h3Deriv1L2L ω x * h3Deriv2L2L ω x := by
    have heq : (fun x ↦ (1 / 2 : ℝ) * (h3Deriv1L2L ω x) ^ 2 +
          2 * ((1 / 2 : ℝ) * x) * h3Deriv1L2L ω x * h3Deriv2L2L ω x) =
        fun x ↦ (1 / 2 : ℝ) * (h3Deriv1L2L ω x) ^ 2 +
          x * h3Deriv1L2L ω x * h3Deriv2L2L ω x := by
      ext x; ring
    rw [heq, integral_add hint_sq1 hint_x12, integral_const_mul, hsq1]
  linarith

private lemma inner_h3Deriv3L2L_coordMul_eq {L : ℝ} (hL : 0 < L) {ω : SpatialH3 L}
    (hω : h3ToH1L ω ∈ SpatialH01Submodule L) :
    -⟪h3Deriv3L2L ω, coordMulL2L L (h3ValueL ω)⟫_ℝ =
      -(3 / 2 : ℝ) * ‖h3Deriv1L2L ω‖ ^ 2 + (L / 2) * (h3DerivTraceL hL ω) ^ 2 := by
  have hω0 := (h3ToH1L_mem_h01_iff hL ω).mp hω
  rw [h3Trace0_apply, h3TraceL_apply, h3Rep0L_apply] at hω0
  set r0 : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL hL (h3ToH1L ω) (projIcc 0 L hL.le x)
  set r2 : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL hL (h3Deriv2H1L ω) (projIcc 0 L hL.le x)
  have hr0_ac : AbsolutelyContinuousOnInterval r0 0 L :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL (h3ToH1L ω)
  have hr2_ac : AbsolutelyContinuousOnInterval r2 0 L :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL (h3Deriv2H1L ω)
  have hid_ac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x) 0 L :=
    (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (fun x : ℝ ↦ x) (uIcc 0 L))
      |>.absolutelyContinuousOnInterval
  have hmul_ac : AbsolutelyContinuousOnInterval (fun x ↦ x * r0 x) 0 L :=
    (AbsolutelyContinuousOnInterval.prodMk hid_ac hr0_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) fun _ _ ↦ contDiff_mul.contDiffAt
  have hmul_der : ∀ᵐ x, x ∈ uIoc 0 L →
      HasDerivAt (fun s ↦ s * r0 s) (r0 x + x * h3Deriv1L2L ω x) x := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL (h3ToH1L ω)]
      with x hx hmem
    have hx0 : HasDerivAt r0 (h3Deriv1L2L ω x) x := gradient_h3ToH1L ω ▸ hx hmem
    exact ((hasDerivAt_id' x).fun_mul hx0).congr_deriv (by ring)
  have hr2_der : ∀ᵐ x, x ∈ uIoc 0 L → HasDerivAt r2 (h3Deriv3L2L ω x) x := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL (h3Deriv2H1L ω)]
      with x hx hmem
    exact gradient_h3Deriv2H1L ω ▸ hx hmem
  have hibp_x := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hmul_ac hr2_ac hmul_der hr2_der
  have hr0_L : r0 L = 0 := by
    simp only [r0, projIcc_of_mem hL.le (right_mem_Icc.mpr hL.le), hω0.2]
  rw [hr0_L, mul_zero, zero_mul, zero_mul, zero_mul, sub_self, zero_sub,
    intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp_x
  have hLHS : ∫ x in Ioo (0 : ℝ) L, x * r0 x * h3Deriv3L2L ω x =
      ⟪h3Deriv3L2L ω, coordMulL2L L (h3ValueL ω)⟫_ℝ := by
    rw [inner_coordMulL2L_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3ToH1L ω)] with x hx
    rw [value_h3ToH1L] at hx
    rw [hx]
    ring
  have hRHS : ∫ x in Ioo (0 : ℝ) L, (r0 x + x * h3Deriv1L2L ω x) * r2 x =
      ⟪h3Deriv2L2L ω, h3ValueL ω⟫_ℝ +
        ∫ x in Ioo (0 : ℝ) L, x * h3Deriv1L2L ω x * h3Deriv2L2L ω x := by
    have hint1 : Integrable (fun x ↦ h3Deriv2L2L ω x * h3ValueL ω x)
        (volume.restrict (Ioo (0 : ℝ) L)) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (h3ValueL ω) (h3Deriv2L2L ω)
      refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]
    have hint2 : Integrable (fun x ↦ x * h3Deriv1L2L ω x * h3Deriv2L2L ω x)
        (volume.restrict (Ioo (0 : ℝ) L)) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (h3Deriv2L2L ω) (coordMulL2L L (h3Deriv1L2L ω))
      refine h.congr ?_
      filter_upwards [coordMulL2L_ae L (h3Deriv1L2L ω)] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_assoc]
    rw [l2_inner_eq_setIntegral, ← integral_add hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3ToH1L ω),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3Deriv2H1L ω)] with x hx0 hx2
    rw [value_h3ToH1L] at hx0
    rw [value_h3Deriv2H1L] at hx2
    rw [hx0, hx2]
    ring
  have hpart1 : ⟪h3Deriv2L2L ω, h3ValueL ω⟫_ℝ = -‖h3Deriv1L2L ω‖ ^ 2 := by
    have h := inner_w1p_gradient_value_symm hL (h3ToH1L ω) (h3Deriv1H1L ω)
    rw [gradient_h3Deriv1H1L, value_h3ToH1L, gradient_h3ToH1L, value_h3Deriv1H1L,
      real_inner_self_eq_norm_sq, hω0.1, hω0.2, zero_mul, zero_mul, sub_zero] at h
    linarith
  have hpart2 := integral_coord_mul_h3Deriv1_h3Deriv2_eq hL ω
  linarith [hibp_x, hLHS, hRHS, hpart1, hpart2]

/-- Morawetz multiplier identity for `-ω_x - ω_{xxx}` against `x * ω` on `(0, L)` under homogeneous
Dirichlet boundary conditions `ω(0) = ω(L) = 0`. -/
theorem inner_kdvLinear_coordMul_eq {L : ℝ} (hL : 0 < L) {ω : SpatialH3 L}
    (hω : h3ToH1L ω ∈ SpatialH01Submodule L) :
    ⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, coordMulL2L L (h3ValueL ω)⟫_ℝ =
      (1 / 2 : ℝ) * ‖h3ValueL ω‖ ^ 2 - (3 / 2 : ℝ) * ‖h3Deriv1L2L ω‖ ^ 2 +
        (L / 2) * (h3DerivTraceL hL ω) ^ 2 := by
  have h1 := inner_h3Deriv1L2L_coordMul_eq hL hω
  have h3 := inner_h3Deriv3L2L_coordMul_eq hL hω
  rw [sub_eq_add_neg, inner_add_left, inner_neg_left, inner_neg_left]
  linarith

/-- Integration-by-parts identity on `H¹(0, 1)` for the time-dependent delay transport operator
`delayTransportMulL τ_t dτ_t` against `z` itself (`τ_t ≠ 0`). -/
theorem inner_delayTransportMulL_self {τ_t dτ_t : ℝ} (hτ : τ_t ≠ 0) (z : DelayH1) :
    2 * τ_t * ⟪delayTransportMulL τ_t dτ_t (delayDerivL z), delayValueL z⟫_ℝ =
      (dτ_t - 1) * (delayTrace1 z) ^ 2 + (delayTrace0 z) ^ 2 - dτ_t * ‖delayValueL z‖ ^ 2 := by
  have hw := integral_weight_mul_w1p_gradient zero_lt_one z
    (ψ := fun ρ ↦ dτ_t * ρ - 1) (ψ' := fun _ ↦ dτ_t)
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
    (fun ρ ↦ by simpa using ((hasDerivAt_id' ρ).const_mul dτ_t).sub_const 1)
  rw [← delayRepL_apply, ← delayTrace1_apply, ← delayTrace0_apply, ← delayValueL_apply,
    ← delayDerivL_apply] at hw
  have hsq : ∫ ρ in Ioo (0 : ℝ) 1, (delayValueL z ρ) ^ 2 = ‖delayValueL z‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq (delayValueL z))
  have hint1 : Integrable (fun ρ ↦ dτ_t * (delayValueL z ρ) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.const_mul ?_ _
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (delayValueL z))).mp
        (Lp.memLp (delayValueL z))
  have hint2 : Integrable (fun ρ ↦ 2 * (dτ_t * ρ - 1) * delayValueL z ρ * delayDerivL z ρ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h := (L2.integrable_inner (𝕜 := ℝ) (delayTransportMulL τ_t dτ_t (delayDerivL z))
      (delayValueL z)).const_mul (2 * τ_t)
    refine h.congr ?_
    filter_upwards [delayTransportMulL_ae τ_t dτ_t (delayDerivL z)] with ρ hρ
    simp only [RCLike.inner_apply, conj_trivial, hρ]
    field_simp [hτ]
  have hinner : ∫ ρ in Ioo (0 : ℝ) 1, 2 * (dτ_t * ρ - 1) * delayValueL z ρ * delayDerivL z ρ =
      2 * τ_t * ⟪delayTransportMulL τ_t dτ_t (delayDerivL z), delayValueL z⟫_ℝ := by
    rw [l2_inner_eq_setIntegral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [delayTransportMulL_ae τ_t dτ_t (delayDerivL z)] with ρ hρ
    rw [hρ]
    field_simp [hτ]
  rw [integral_add hint1 hint2, integral_const_mul, hsq, hinner] at hw
  linarith

/-- Bounded linear multiplication operator `(oneSubRhoMulL u) ρ = (1 - ρ) * u ρ` on `L²(0, 1)`. -/
def oneSubRhoMulL : DelayL2 →L[ℝ] DelayL2 :=
  boundedMulIooL (fun ρ ↦ 1 - ρ) 1 zero_le_one (measurable_const.sub measurable_id) fun ρ hρ ↦ by
    rw [abs_of_pos (sub_pos.mpr hρ.2)]
    linarith [hρ.1]

/-- Almost-everywhere evaluation formula for `oneSubRhoMulL`. -/
theorem oneSubRhoMulL_ae (u : DelayL2) :
    (oneSubRhoMulL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun ρ ↦ (1 - ρ) * u ρ := by
  dsimp [oneSubRhoMulL, boundedMulIooL]
  exact MemLp.coeFn_toLp _

/-- Integral representation of `⟪u, oneSubRhoMulL u⟫_ℝ` on `L²(0, 1)`. -/
theorem inner_oneSubRhoMulL_self_eq_integral (u : DelayL2) :
    ⟪u, oneSubRhoMulL u⟫_ℝ = ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * (u ρ) ^ 2 := by
  rw [l2_inner_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [oneSubRhoMulL_ae u] with ρ hρ
  rw [hρ]
  ring

/-- Nonnegativity and upper bound `0 ≤ ⟪u, oneSubRhoMulL u⟫_ℝ ≤ ‖u‖ ^ 2` on `L²(0, 1)`. -/
theorem inner_oneSubRhoMulL_bounds (u : DelayL2) :
    0 ≤ ⟪u, oneSubRhoMulL u⟫_ℝ ∧ ⟪u, oneSubRhoMulL u⟫_ℝ ≤ ‖u‖ ^ 2 := by
  rw [inner_oneSubRhoMulL_self_eq_integral]
  have hsq : ∫ ρ in Ioo (0 : ℝ) 1, (u ρ) ^ 2 = ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq u)
  have hint_sq : Integrable (fun ρ ↦ (u ρ) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hint_w : Integrable (fun ρ ↦ (1 - ρ) * (u ρ) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h := L2.integrable_inner (𝕜 := ℝ) u (oneSubRhoMulL u)
    refine h.congr ?_
    filter_upwards [oneSubRhoMulL_ae u] with ρ hρ
    simp only [RCLike.inner_apply, conj_trivial, hρ]
    ring
  refine ⟨?_, ?_⟩
  · refine setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr hρ.2.le) (sq_nonneg _)
  · rw [← hsq]
    refine integral_mono_ae hint_w hint_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    nlinarith [hρ.1, sq_nonneg (u ρ)]

/-- Delay Lyapunov transport identity on `H¹(0, 1)` against `(1 - ρ) z(ρ)` (`τ_t ≠ 0`). -/
theorem inner_delayTransportMulL_oneSubRho {τ_t dτ_t : ℝ} (hτ : τ_t ≠ 0) (z : DelayH1) :
    τ_t * ⟪delayTransportMulL τ_t dτ_t (delayDerivL z), oneSubRhoMulL (delayValueL z)⟫_ℝ +
        (dτ_t / 2) * ⟪delayValueL z, oneSubRhoMulL (delayValueL z)⟫_ℝ =
      (1 / 2 : ℝ) * (delayTrace0 z) ^ 2 -
        (1 / 2 : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1, (1 - dτ_t * ρ) * (delayValueL z ρ) ^ 2 := by
  let ψ : ℝ → ℝ := fun ρ ↦ (1 / 2 : ℝ) * (1 - ρ) * (dτ_t * ρ - 1)
  let ψ' : ℝ → ℝ := fun ρ ↦ (dτ_t / 2) * (1 - ρ) + (1 / 2 : ℝ) * (1 - dτ_t * ρ)
  have hψ : ContDiff ℝ 1 ψ :=
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hψ' : ∀ ρ, HasDerivAt ψ (ψ' ρ) ρ := fun ρ ↦ by
    have h1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (1 - s)) (-(1 / 2 : ℝ)) ρ := by
      simpa using ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s ↦ dτ_t * s - 1) dτ_t ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul dτ_t).sub_const 1
    convert h1.mul h2 using 1
    dsimp [ψ']
    ring
  have hw := integral_weight_mul_w1p_gradient zero_lt_one z hψ hψ'
  rw [← delayRepL_apply, ← delayTrace1_apply, ← delayTrace0_apply, ← delayValueL_apply,
    ← delayDerivL_apply] at hw
  have hψ1 : ψ 1 = 0 := by dsimp [ψ]; ring
  have hψ0 : ψ 0 = -(1 / 2 : ℝ) := by dsimp [ψ]; ring
  rw [hψ1, zero_mul, hψ0, zero_sub, neg_mul, neg_neg] at hw
  have hint_sq : Integrable (fun ρ ↦ (delayValueL z ρ) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (delayValueL z))).mp
        (Lp.memLp (delayValueL z))
  have hint_w1 : Integrable (fun ρ ↦ (dτ_t / 2) * ((1 - ρ) * (delayValueL z ρ) ^ 2))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.const_mul ?_ _
    have h := L2.integrable_inner (𝕜 := ℝ) (delayValueL z) (oneSubRhoMulL (delayValueL z))
    refine h.congr ?_
    filter_upwards [oneSubRhoMulL_ae (delayValueL z)] with ρ hρ
    simp only [RCLike.inner_apply, conj_trivial, hρ]
    ring
  have hint_w2 : Integrable (fun ρ ↦ (1 / 2 : ℝ) * ((1 - dτ_t * ρ) * (delayValueL z ρ) ^ 2))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.const_mul ?_ _
    refine MemLp.integrable_mul
      (MemLp.mono' (memLp_top_const (1 + |dτ_t|))
        ((measurable_const.sub (measurable_const.mul measurable_id)).aestronglyMeasurable) ?_)
      (memLp_one_iff_integrable.mpr hint_sq)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    rw [Real.norm_eq_abs]
    calc
      |1 - dτ_t * ρ| ≤ |1| + |dτ_t * ρ| := abs_sub _ _
      _ = 1 + |dτ_t| * |ρ| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |dτ_t| * 1 := by
        gcongr
        rw [abs_of_pos hρ.1]
        exact hρ.2.le
      _ = 1 + |dτ_t| := by ring
  have hint_tr : Integrable (fun ρ ↦ 2 * ψ ρ * delayValueL z ρ * delayDerivL z ρ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h := (L2.integrable_inner (𝕜 := ℝ) (delayTransportMulL τ_t dτ_t (delayDerivL z))
      (oneSubRhoMulL (delayValueL z))).const_mul τ_t
    refine h.congr ?_
    filter_upwards [delayTransportMulL_ae τ_t dτ_t (delayDerivL z),
      oneSubRhoMulL_ae (delayValueL z)] with ρ hρ1 hρ2
    simp only [RCLike.inner_apply, conj_trivial, hρ1, hρ2, ψ]
    field_simp [hτ]
  have htr_eq : ∫ ρ in Ioo (0 : ℝ) 1, 2 * ψ ρ * delayValueL z ρ * delayDerivL z ρ =
      τ_t * ⟪delayTransportMulL τ_t dτ_t (delayDerivL z), oneSubRhoMulL (delayValueL z)⟫_ℝ := by
    rw [l2_inner_eq_setIntegral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [delayTransportMulL_ae τ_t dτ_t (delayDerivL z),
      oneSubRhoMulL_ae (delayValueL z)] with ρ hρ1 hρ2
    rw [hρ1, hρ2]
    dsimp [ψ]
    field_simp [hτ]
  have hψ'_eq : (fun ρ ↦ ψ' ρ * (delayValueL z ρ) ^ 2) =
      fun ρ ↦ (dτ_t / 2) * ((1 - ρ) * (delayValueL z ρ) ^ 2) +
        (1 / 2 : ℝ) * ((1 - dτ_t * ρ) * (delayValueL z ρ) ^ 2) := by
    ext ρ; dsimp [ψ']; ring
  rw [integral_add (by rw [hψ'_eq]; exact hint_w1.add hint_w2) hint_tr, hψ'_eq,
    integral_add hint_w1 hint_w2, integral_const_mul, integral_const_mul,
    ← inner_oneSubRhoMulL_self_eq_integral, htr_eq] at hw
  linarith

/-! ### Section 2: Sharp 1D Dirichlet Poincaré--Wirtinger Inequality on `H₀¹(0, L)` -/

private lemma wirtinger_of_testFunction {L : ℝ} (hL : 0 < L)
    (φ : 𝓓(⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩, ℝ)) :
    ‖TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 φ)‖ ≤
      (L / Real.pi) *
        ‖TauCeti.W1p.gradientL
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 φ)‖ := by
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
  set u : SpatialH1 L := TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ
  rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  by_cases hsupp : (tsupport (φ : ℝ → ℝ)) = ∅
  · have hφ0 : (φ : ℝ → ℝ) = 0 := tsupport_eq_empty_iff.mp hsupp
    have hval0 : TauCeti.W1p.value u = 0 := by
      apply Lp.ext
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))] with x hx hz
      rw [hx, hz, hφ0, Pi.zero_apply]
    rw [hval0, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hne : (tsupport (φ : ℝ → ℝ)).Nonempty := nonempty_iff_ne_empty.mpr hsupp
    have hK : IsCompact (tsupport (φ : ℝ → ℝ)) := φ.hasCompactSupport
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isLeast hne
    obtain ⟨x₁, hx₁K, hx₁_max⟩ := hK.exists_isGreatest hne
    have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) L := φ.tsupport_subset hx₀K
    have hx₁_Ioo : x₁ ∈ Ioo (0 : ℝ) L := φ.tsupport_subset hx₁K
    set a : ℝ := x₀ / 2
    set b : ℝ := (x₁ + L) / 2
    have ha_pos : 0 < a := half_pos hx₀_Ioo.1
    have hax₀ : a < x₀ := half_lt_self hx₀_Ioo.1
    have hx₀x₁ : x₀ ≤ x₁ := hx₀_min hx₁K
    have hx₁b : x₁ < b := by dsimp [b]; linarith [hx₁_Ioo.2]
    have hbL : b < L := by dsimp [b]; linarith [hx₁_Ioo.2]
    have hab : a < b := (hax₀.trans_le hx₀x₁).trans hx₁b
    have hsub : tsupport (φ : ℝ → ℝ) ⊆ Ioo a b := fun x hx ↦
      ⟨lt_of_lt_of_le hax₀ (hx₀_min hx), lt_of_le_of_lt (hx₁_max hx) hx₁b⟩
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun haK ↦ (hsub haK).1.ne rfl
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hbK ↦ (hsub hbK).2.ne rfl
    have hval_sq : ‖TauCeti.W1p.value u‖ ^ 2 = ∫ x in a..b, (φ x) ^ 2 := by
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      simp only [Opens.coe_mk]
      have hae : (fun x ↦ (TauCeti.W1p.value u x) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
          fun x ↦ (φ x) ^ 2 := by
        filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω)
          (p := 2) φ] with x hx
        rw [hx]
      rw [integral_congr_ae hae,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hxK : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
          simp [image_eq_zero_of_notMem_tsupport hxK],
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hxK : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (hsub h)
          simp [image_eq_zero_of_notMem_tsupport hxK] ]
    have hgrad_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 = ∫ x in a..b, (deriv (φ : ℝ → ℝ) x) ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      simp only [Opens.coe_mk]
      have hae : (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
          fun x ↦ (deriv (φ : ℝ → ℝ) x) ^ 2 := by
        filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω)
          2 φ] with x hx
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, gradient_eq_deriv', Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hxK : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
          have hd0 : deriv (φ : ℝ → ℝ) x = 0 := by
            rw [← gradient_eq_deriv']
            exact TauCeti.gradient_of_notMem_tsupport hxK
          simp [hd0],
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hxK : x ∉ tsupport (φ : ℝ → ℝ) := fun h ↦ hx (hsub h)
          have hd0 : deriv (φ : ℝ → ℝ) x = 0 := by
            rw [← gradient_eq_deriv']
            exact TauCeti.gradient_of_notMem_tsupport hxK
          simp [hd0] ]
    -- Jacobi identity on `[a, b]` with weight `sin(π x / L) > 0`.
    set k : ℝ := Real.pi / L
    have hk_pos : 0 < k := div_pos hpi hL
    have hsin_pos : ∀ x ∈ Icc a b, 0 < Real.sin (k * x) := fun x hx ↦ by
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos hk_pos (lt_of_lt_of_le ha_pos hx.1)
      · calc
          k * x ≤ k * b := mul_le_mul_of_nonneg_left hx.2 hk_pos.le
          _ < (Real.pi / L) * L := mul_lt_mul_of_pos_left hbL hk_pos
          _ = Real.pi := div_mul_cancel₀ Real.pi hL.ne'
    let Ψ : ℝ → ℝ := fun x ↦ k * (Real.cos (k * x) / Real.sin (k * x)) * (φ x) ^ 2
    let Ψ' : ℝ → ℝ := fun x ↦
      -k ^ 2 * (1 + (Real.cos (k * x) / Real.sin (k * x)) ^ 2) * (φ x) ^ 2 +
        2 * k * (Real.cos (k * x) / Real.sin (k * x)) * φ x * deriv (φ : ℝ → ℝ) x
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : ℝ → ℝ) := φ.contDiff
    have hφ_diff : Differentiable ℝ (φ : ℝ → ℝ) := hφ_cd.differentiable (by simp)
    have hdφ_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ_cd.continuous_deriv (by simp)
    have hΨ_der : ∀ x ∈ uIcc a b, HasDerivAt Ψ (Ψ' x) x := fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx
      have hs_ne : Real.sin (k * x) ≠ 0 := (hsin_pos x hx).ne'
      have hlin : HasDerivAt (fun y ↦ k * y) k x := by
        simpa using (hasDerivAt_id x).const_mul k
      have hcos : HasDerivAt (fun y ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
        (Real.hasDerivAt_cos (k * x)).comp x hlin
      have hsin : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
        (Real.hasDerivAt_sin (k * x)).comp x hlin
      have hcot : HasDerivAt (fun y ↦ Real.cos (k * y) / Real.sin (k * y))
          ((-Real.sin (k * x) * k * Real.sin (k * x) -
            Real.cos (k * x) * (Real.cos (k * x) * k)) / (Real.sin (k * x)) ^ 2) x :=
        hcos.div hsin hs_ne
      have hφx : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x := (hφ_diff x).hasDerivAt
      have hφsq : HasDerivAt (fun y ↦ (φ y) ^ 2) (2 * φ x * deriv (φ : ℝ → ℝ) x) x := by
        simpa only [sq] using (hφx.fun_mul hφx).congr_deriv (by ring)
      have hmul := (hcot.const_mul k).fun_mul hφsq
      refine hmul.congr_deriv ?_
      have htrig : (Real.sin (k * x)) ^ 2 + (Real.cos (k * x)) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (k * x)
      dsimp [Ψ']
      field_simp [hs_ne]
      nlinarith [htrig]
    have hcot_cont : ContinuousOn (fun x ↦ Real.cos (k * x) / Real.sin (k * x)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        fun x hx ↦ (hsin_pos x hx).ne'
    have hΨ'_cont : ContinuousOn Ψ' (uIcc a b) := by
      dsimp [Ψ']
      refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_const.mul (continuousOn_const.add (hcot_cont.pow 2))).mul
          ((hφ_cd.continuous.pow 2).continuousOn)
      · exact (((continuousOn_const.mul hcot_cont).mul hφ_cd.continuous.continuousOn).mul
          hdφ_cont.continuousOn)
    have hΨ_int : ∫ x in a..b, Ψ' x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_der hΨ'_cont.intervalIntegrable]
      simp [Ψ, hφa, hφb]
    let sqTerm : ℝ → ℝ := fun x ↦
      (deriv (φ : ℝ → ℝ) x - k * (Real.cos (k * x) / Real.sin (k * x)) * φ x) ^ 2
    have hsq_cont : ContinuousOn sqTerm (uIcc a b) := by
      dsimp [sqTerm]
      exact (hdφ_cont.continuousOn.sub
        ((continuousOn_const.mul hcot_cont).mul hφ_cd.continuous.continuousOn)).pow 2
    have hsq_nn : 0 ≤ ∫ x in a..b, sqTerm x :=
      intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _
    have hjacobi : ∀ x, sqTerm x + Ψ' x = (deriv (φ : ℝ → ℝ) x) ^ 2 - k ^ 2 * (φ x) ^ 2 :=
      fun x ↦ by dsimp [sqTerm, Ψ']; ring
    have hdφ2_cont : Continuous (fun x ↦ (deriv (φ : ℝ → ℝ) x) ^ 2) := hdφ_cont.fun_pow 2
    have hφ2_cont : Continuous (fun x ↦ k ^ 2 * (φ x) ^ 2) :=
      continuous_const.mul (hφ_cd.continuous.fun_pow 2)
    have hint_diff : ∫ x in a..b, ((deriv (φ : ℝ → ℝ) x) ^ 2 - k ^ 2 * (φ x) ^ 2) =
        (∫ x in a..b, (deriv (φ : ℝ → ℝ) x) ^ 2) - k ^ 2 * ∫ x in a..b, (φ x) ^ 2 := by
      rw [intervalIntegral.integral_sub (hdφ2_cont.intervalIntegrable a b)
        (hφ2_cont.intervalIntegrable a b), intervalIntegral.integral_const_mul]
    have hsum_int : (∫ x in a..b, sqTerm x) + ∫ x in a..b, Ψ' x =
        (∫ x in a..b, (deriv (φ : ℝ → ℝ) x) ^ 2) - k ^ 2 * ∫ x in a..b, (φ x) ^ 2 := by
      rw [← intervalIntegral.integral_add hsq_cont.intervalIntegrable hΨ'_cont.intervalIntegrable]
      simpa only [hjacobi] using hint_diff
    rw [hΨ_int, add_zero, ← hgrad_sq, ← hval_sq] at hsum_int
    have hineq : k ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u‖ ^ 2 := by
      linarith
    have hk_inv : (L / Real.pi) ^ 2 * k ^ 2 = 1 := by
      dsimp [k]
      field_simp [hL.ne', hpi.ne']
    calc
      ‖TauCeti.W1p.value u‖ ^ 2 = ((L / Real.pi) ^ 2 * k ^ 2) * ‖TauCeti.W1p.value u‖ ^ 2 := by
        rw [hk_inv, one_mul]
      _ = (L / Real.pi) ^ 2 * (k ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2) := by ring
      _ ≤ (L / Real.pi) ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hineq (sq_nonneg _)
      _ = ((L / Real.pi) * ‖TauCeti.W1p.gradient u‖) ^ 2 := by ring

/-- Sharp one-dimensional Dirichlet Poincaré--Wirtinger inequality on `H₀¹(0, L)`:
`‖u‖_{L²(0, L)}² ≤ (L² / π²) * ‖u_x‖_{L²(0, L)}²`. -/
theorem norm_sq_value_le_wirtinger {L : ℝ} (hL : 0 < L) {u : SpatialH1 L}
    (hu : u ∈ SpatialH01Submodule L) :
    ‖TauCeti.W1p.value u‖ ^ 2 ≤ (L ^ 2 / Real.pi ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  let s : Set (SpatialH1 L) :=
    {v : SpatialH1 L | ‖TauCeti.W1p.valueL v‖ ≤ (L / Real.pi) * ‖TauCeti.W1p.gradientL v‖}
  have hs_closed : IsClosed s :=
    isClosed_le TauCeti.W1p.valueL.continuous.norm
      (continuous_const.mul TauCeti.W1p.gradientL.continuous.norm)
  have hus : u ∈ s :=
    TauCeti.w1p0Submodule_subset_of_isClosed hs_closed (wirtinger_of_testFunction hL) hu
  change ‖TauCeti.W1p.valueL u‖ ≤ (L / Real.pi) * ‖TauCeti.W1p.gradientL u‖ at hus
  rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] at hus
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hus 2
  calc
    ‖TauCeti.W1p.value u‖ ^ 2 ≤ ((L / Real.pi) * ‖TauCeti.W1p.gradient u‖) ^ 2 := hsq
    _ = (L ^ 2 / Real.pi ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by ring

/-- Sharpness of the one-dimensional Dirichlet Poincaré--Wirtinger inequality on `H₀¹(0, L)`:
the fundamental mode `x ↦ sin(π x / L)` defines a nonzero element `u ∈ H₀¹(0, L)` attaining
exact equality `‖u‖_{L²(0, L)}² = (L² / π²) * ‖u_x‖_{L²(0, L)}²`. -/
theorem exists_mem_spatialH01_wirtinger_eq {L : ℝ} (hL : 0 < L) :
    ∃ u : SpatialH1 L, u ∈ SpatialH01Submodule L ∧ u ≠ 0 ∧
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
        (fun x ↦ Real.sin (Real.pi * x / L)) ∧
      ‖TauCeti.W1p.value u‖ ^ 2 = (L ^ 2 / Real.pi ^ 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  set k : ℝ := Real.pi / L
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_pos : 0 < k := div_pos hpi hL
  let f : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x / L)
  have hf_eq : f = fun x ↦ Real.sin (k * x) := by
    ext x; dsimp [f, k]; ring_nf
  have hf_cd : ContDiff ℝ 3 f := by
    rw [hf_eq]
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  obtain ⟨w, hw0, hw1, _, _⟩ := exists_spatialH3_of_contDiffOn hL hf_cd.contDiffOn
  let u : SpatialH1 L := h3ToH1L w
  have hu_mem : u ∈ SpatialH01Submodule L := by
    rw [h3ToH1L_mem_h01_iff hL w, h3Trace0_apply, h3TraceL_apply, hw0, hw0]
    refine ⟨?_, ?_⟩
    · simp [f]
    · dsimp [f]
      rw [mul_div_cancel_right₀ Real.pi hL.ne', Real.sin_pi]
  have hu_val_ae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] f := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, ← h3Rep0L_apply hL w, hw0]
    simp [projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI)]
  have hu_grad_ae : (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ k * Real.cos (k * x) := by
    rw [gradient_h3ToH1L, ← value_h3Deriv1H1L]
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3Deriv1H1L w),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, ← h3Rep1L_apply hL w, hw1]
    have hnhds : Icc (0 : ℝ) L ∈ nhds x :=
      Filter.mem_of_superset (Ioo_mem_nhds hxI.1 hxI.2) Ioo_subset_Icc_self
    have hproj : (projIcc (0 : ℝ) L hL.le x : ℝ) = x :=
      congrArg Subtype.val (projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI))
    rw [hproj, derivWithin_of_mem_nhds hnhds, hf_eq]
    have hd : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
      (Real.hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)
    rw [hd.deriv, mul_comm]
  -- Compute `∫_0^L sin²(k x) dx = L / 2`.
  have hval_sq : ‖TauCeti.W1p.value u‖ ^ 2 = L / 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    simp only [Opens.coe_mk]
    have hae : (fun x ↦ (TauCeti.W1p.value u x) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
        fun x ↦ (Real.sin (k * x)) ^ 2 := by
      filter_upwards [hu_val_ae] with x hx
      rw [hx, hf_eq]
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hL.le]
    let P : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * k * x) / (4 * k)
    have hP_der : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt P ((Real.sin (k * x)) ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
        simpa using (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * k * y) / (4 * k))
          (Real.cos (2 * k * x) * (2 * k) / (4 * k)) x :=
        ((Real.hasDerivAt_sin (2 * k * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul (2 * k))).div_const (4 * k)
      refine (h1.sub h2).congr_deriv ?_
      have hc2 : Real.cos (2 * k * x) = 1 - 2 * (Real.sin (k * x)) ^ 2 := by
        rw [show 2 * k * x = 2 * (k * x) by ring, Real.cos_two_mul,
          ← Real.sin_sq_add_cos_sq (k * x)]
        ring
      rw [hc2]
      field_simp [hk_pos.ne']
      ring
    have hcont : Continuous (fun x ↦ (Real.sin (k * x)) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_der (hcont.intervalIntegrable 0 L)]
    dsimp [P]
    have h2pi : 2 * k * L = 2 * Real.pi := by dsimp [k]; field_simp [hL.ne']
    rw [h2pi, Real.sin_two_pi]
    simp
  -- Compute `‖gradient u‖² = k² * (L / 2)`.
  have hgrad_sq : ‖TauCeti.W1p.gradient u‖ ^ 2 = k ^ 2 * (L / 2) := by
    have hcont_sin : Continuous (fun x ↦ (Real.sin (k * x)) ^ 2) := by fun_prop
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    simp only [Opens.coe_mk]
    have hae : (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
        fun x ↦ k ^ 2 * (1 - (Real.sin (k * x)) ^ 2) := by
      filter_upwards [hu_grad_ae] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs, mul_pow, Real.cos_sq']
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (hcont_sin.intervalIntegrable 0 L),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hsin_int : ∫ x in (0 : ℝ)..L, (Real.sin (k * x)) ^ 2 = L / 2 := by
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← hval_sq,
        ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      simp only [Opens.coe_mk]
      refine integral_congr_ae ?_
      filter_upwards [hu_val_ae] with x hx
      rw [hx, hf_eq]
    rw [hsin_int]
    ring
  have hu_ne : u ≠ 0 := by
    intro h0
    have hv0 : ‖TauCeti.W1p.value u‖ ^ 2 = 0 := by
      rw [h0, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero, zero_pow two_ne_zero]
    linarith [hval_sq, hL]
  refine ⟨u, hu_mem, hu_ne, hu_val_ae, ?_⟩
  rw [hval_sq, hgrad_sq]
  dsimp [k]
  field_simp [hL.ne', hpi.ne']

end Papers.arxiv_2305_15532

end
