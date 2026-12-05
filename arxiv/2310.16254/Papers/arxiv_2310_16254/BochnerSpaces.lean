module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Li Cheng, Lishan Liu, Linsen Xie,
   "Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
   Hilbertian Bochner Spaces", arXiv:2310.16254v1, https://arxiv.org/abs/2310.16254v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2310_16254.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Metric Projections in Hilbertian Bochner Spaces

Formalization of Section 7 (Subsections 7.1–7.4) of
Jinlu Li, Li Cheng, Lishan Liu, and Linsen Xie,
*Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
Hilbertian Bochner Spaces* (`arXiv:2310.16254`):

* **Subsection 7.1**: Normalized indicator simple functions `indicatorUnitLp` and their
  isometric embedding `indicatorUnitLpₗᵢ : H →ₗᵢ[ℝ] Lp H 2 μ`.
* **Subsection 7.2 (`Proposition 7.1`)**: Gateaux directional differentiability and analytic
  formulas for `P_B` on the closed unit ball `B = Metric.closedBall (0 : Lp H 2 μ) 1`.
* **Subsection 7.3 (`Proposition 7.2`, `Corollary 7.1`, `Remark 7.1`, `Proposition 7.3`)**:
  Pointwise positive cone `bochnerPosCone`, quasi-interior `bochnerPosConeInt`, boundary
  `bochnerPosConeBoundary`, dual cone `bochnerDualCone` with respect to an orthonormal basis
  `{b_n}`, coordinatewise projection formula, fiber characterizations, and directional
  derivatives of `P_K`.
* **Subsection 7.4 (`Proposition 7.4`, `Theorem 7.1`, `Theorem 7.2`)**: Constant orthonormal
  system `constBasisLp`, non-completeness in `Lp H 2 μ`, closed linear span
  `constBasisSubspace`, expectation projection formula `P_D(f) = 1_S ⊗ E(f)`, and directional
  differentiability `P'_D(f)(h) = 1_S ⊗ E(h)`.
-/

public section

namespace Papers.arxiv_2310_16254

open Filter MeasureTheory Set Topology Metric
open scoped InnerProductSpace ENNReal Pointwise

section BochnerHelpers

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lp2_norm_sq_eq_integral (f : Lp H 2 μ) :
    ‖f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact real_inner_self_eq_norm_sq (f s)

private lemma lp2_real_inner_eq_integral (f g : Lp H 2 μ) :
    ⟪f, g⟫_ℝ = ∫ s, ⟪f s, g s⟫_ℝ ∂μ :=
  L2.inner_def f g

private lemma indicatorConstLp_smul_real {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤)
    (c : ℝ) (x : H) :
    indicatorConstLp 2 hA hμA (c • x) = c • indicatorConstLp 2 hA hμA x := by
  rw [Lp.ext_iff]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := hμA) (c := c • x),
    Lp.coeFn_smul c (indicatorConstLp 2 hA hμA x),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := hμA) (c := x)] with s hs1 hs2 hs3
  rw [hs1, hs2, Pi.smul_apply, hs3]
  by_cases hsA : s ∈ A <;> simp [hsA]

end BochnerHelpers

/-! ### Subsection 7.1: Simple-Function Isometric Embedding -/

section SimpleFunctionEmbedding

variable {S : Type*} [MeasurableSpace S] (μ : Measure S)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalized indicator simple function `μ(A)^(-1/2) • (1_A ⊗ x)` in `Lp H 2 μ`
(`Subsection 7.1`, `(7.1)`). -/
@[expose] noncomputable def indicatorUnitLp {A : Set S} (hA : MeasurableSet A) (hμA_top : μ A ≠ ⊤)
    (x : H) : Lp H 2 μ :=
  (μ.real A) ^ (-(1 / 2 : ℝ)) • indicatorConstLp 2 hA hμA_top x

lemma indicatorUnitLp_def {A : Set S} (hA : MeasurableSet A) (hμA_top : μ A ≠ ⊤) (x : H) :
    indicatorUnitLp μ hA hμA_top x =
      (μ.real A) ^ (-(1 / 2 : ℝ)) • indicatorConstLp 2 hA hμA_top x :=
  rfl

@[simp]
theorem indicatorUnitLp_zero {A : Set S} (hA : MeasurableSet A) (hμA_top : μ A ≠ ⊤) :
    indicatorUnitLp μ hA hμA_top (0 : H) = 0 := by
  rw [indicatorUnitLp_def]
  have h0 : indicatorConstLp (E := H) (μ := μ) 2 hA hμA_top 0 = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := hμA_top)
      (c := (0 : H)), Lp.coeFn_zero (E := H) (p := 2) (μ := μ)] with s hs1 hs2
    rw [hs1, hs2, Pi.zero_apply]
    simp
  rw [h0, smul_zero]

/-- **Subsection 7.1(i)**: `μ(A)^(-1/2) • (1_A ⊗ x)` belongs to `Lp H 2 μ` and represents
`s ↦ μ(A)^(-1/2) • A.indicator (fun _ => x) s` almost everywhere. -/
theorem indicatorUnitLp_coeFn {A : Set S} (hA : MeasurableSet A) (hμA_top : μ A ≠ ⊤) (x : H) :
    (indicatorUnitLp μ hA hμA_top x : S → H) =ᵐ[μ]
      fun s => (μ.real A) ^ (-(1 / 2 : ℝ)) • A.indicator (fun _ => x) s := by
  rw [indicatorUnitLp_def]
  filter_upwards [Lp.coeFn_smul ((μ.real A) ^ (-(1 / 2 : ℝ)))
      (indicatorConstLp 2 hA hμA_top x),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := hμA_top) (c := x)] with s hs1 hs2
  rw [hs1, Pi.smul_apply, hs2]

/-- **Subsection 7.1(ii)**: `‖μ(A)^(-1/2) • (1_A ⊗ x)‖_{L_2(S; H)} = ‖x‖`. -/
theorem norm_indicatorUnitLp {A : Set S} (hA : MeasurableSet A) (hμA_pos : 0 < μ A)
    (hμA_top : μ A ≠ ⊤) (x : H) :
    ‖indicatorUnitLp μ hA hμA_top x‖ = ‖x‖ := by
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos (ne_of_gt hμA_pos) hμA_top
  rw [indicatorUnitLp_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hreal_pos.le _),
    norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  calc
    μ.real A ^ (-(1 / 2 : ℝ)) * (‖x‖ * μ.real A ^ (1 / (2 : ℝ))) =
        ‖x‖ * (μ.real A ^ (-(1 / 2 : ℝ)) * μ.real A ^ (1 / (2 : ℝ))) := by ring
    _ = ‖x‖ * μ.real A ^ (-(1 / 2 : ℝ) + 1 / (2 : ℝ)) := by
        rw [← Real.rpow_add hreal_pos]
    _ = ‖x‖ := by norm_num

/-- **Subsection 7.1(iii)** (sum):
`‖μ(A)^(-1/2) • (1_A ⊗ x) + μ(A)^(-1/2) • (1_A ⊗ y)‖ = ‖x + y‖`. -/
theorem norm_indicatorUnitLp_add {A : Set S} (hA : MeasurableSet A) (hμA_pos : 0 < μ A)
    (hμA_top : μ A ≠ ⊤) (x y : H) :
    ‖indicatorUnitLp μ hA hμA_top x + indicatorUnitLp μ hA hμA_top y‖ = ‖x + y‖ := by
  have hsum :
      indicatorUnitLp μ hA hμA_top x + indicatorUnitLp μ hA hμA_top y =
        indicatorUnitLp μ hA hμA_top (x + y) := by
    simp only [indicatorUnitLp_def, ← smul_add, indicatorConstLp_add]
  rw [hsum, norm_indicatorUnitLp μ hA hμA_pos hμA_top]

/-- **Subsection 7.1(iii)** (difference):
`‖μ(A)^(-1/2) • (1_A ⊗ x) - μ(A)^(-1/2) • (1_A ⊗ y)‖ = ‖x - y‖`. -/
theorem norm_indicatorUnitLp_sub {A : Set S} (hA : MeasurableSet A) (hμA_pos : 0 < μ A)
    (hμA_top : μ A ≠ ⊤) (x y : H) :
    ‖indicatorUnitLp μ hA hμA_top x - indicatorUnitLp μ hA hμA_top y‖ = ‖x - y‖ := by
  have hdiff :
      indicatorUnitLp μ hA hμA_top x - indicatorUnitLp μ hA hμA_top y =
        indicatorUnitLp μ hA hμA_top (x - y) := by
    simp only [indicatorUnitLp_def, ← smul_sub, indicatorConstLp_sub]
  rw [hdiff, norm_indicatorUnitLp μ hA hμA_pos hμA_top]

/-- **Subsection 7.1(iv)**: The normalized simple-function map `x ↦ μ(A)^(-1/2) • (1_A ⊗ x)`
is a linear isometric embedding `H →ₗᵢ[ℝ] Lp H 2 μ`. -/
@[expose] noncomputable def indicatorUnitLpₗᵢ {A : Set S} (hA : MeasurableSet A) (hμA_pos : 0 < μ A)
    (hμA_top : μ A ≠ ⊤) : H →ₗᵢ[ℝ] Lp H 2 μ where
  toFun := indicatorUnitLp μ hA hμA_top
  map_add' x y := by
    simp only [indicatorUnitLp_def, ← smul_add, indicatorConstLp_add]
  map_smul' c x := by
    rw [indicatorUnitLp_def, indicatorUnitLp_def, indicatorConstLp_smul_real,
      RingHom.id_apply, smul_comm]
  norm_map' x := norm_indicatorUnitLp μ hA hμA_pos hμA_top x

@[simp]
theorem indicatorUnitLpₗᵢ_apply {A : Set S} (hA : MeasurableSet A) (hμA_pos : 0 < μ A)
    (hμA_top : μ A ≠ ⊤) (x : H) :
    indicatorUnitLpₗᵢ μ hA hμA_pos hμA_top x = indicatorUnitLp μ hA hμA_top x :=
  rfl

end SimpleFunctionEmbedding

/-! ### Subsection 7.2: Metric Projection onto the Closed Unit Ball -/

section UnitBallBochner

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma metricProj_unitBall_of_norm_le_one {f : Lp H 2 μ} (hf : ‖f‖ ≤ 1) :
    metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
      (Metric.nonempty_closedBall.mpr zero_le_one)
      Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) f = f := by
  apply metricProj_of_mem
  simpa [Metric.mem_closedBall] using hf

private lemma metricProj_unitBall_of_one_le_norm {f : Lp H 2 μ} (hf : 1 ≤ ‖f‖) :
    metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
      (Metric.nonempty_closedBall.mpr zero_le_one)
      Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) f = ‖f‖⁻¹ • f := by
  have hf_pos : 0 < ‖f‖ := lt_of_lt_of_le zero_lt_one hf
  have hmem : ‖f‖⁻¹ • f ∈ Metric.closedBall (0 : Lp H 2 μ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hf_pos.le), inv_mul_cancel₀ (ne_of_gt hf_pos)]
  symm
  rw [eq_metricProj_iff_inner_ge_zero (Metric.nonempty_closedBall.mpr zero_le_one)
    Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) hmem]
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [show f - ‖f‖⁻¹ • f = (1 - ‖f‖⁻¹) • f by rw [sub_smul, one_smul], real_inner_smul_left]
  refine mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hf)) ?_
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hf_pos), one_mul]
  linarith [le_trans (real_inner_le_norm f z) (mul_le_of_le_one_right (norm_nonneg f) hz)]

private lemma hasDerivAt_unit_radial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f h : E) (hf : f ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖f + t • h‖⁻¹ • (f + t • h))
      ((‖f‖ ^ 3)⁻¹ • (‖f‖ ^ 2 • h - ⟪h, f⟫_ℝ • f)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => f + t • h) h 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add f
  have hnorm_sq : HasDerivAt (fun t : ℝ => ‖f + t • h‖ ^ 2) (2 * ⟪f, h⟫_ℝ) 0 := by
    simpa only [zero_smul, add_zero] using hline.norm_sq
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.2 hf
  have hfnorm_ne : ‖f‖ ≠ 0 := ne_of_gt hfnorm_pos
  have hfnorm_sq_ne : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 hfnorm_ne
  have hnorm : HasDerivAt (fun t : ℝ => ‖f + t • h‖) (⟪h, f⟫_ℝ / ‖f‖) 0 := by
    have hsqrt := HasDerivAt.sqrt hnorm_sq (by simpa only [zero_smul, add_zero] using hfnorm_sq_ne)
    have hcongr : (fun t : ℝ => Real.sqrt (‖f + t • h‖ ^ 2)) = (fun t : ℝ => ‖f + t • h‖) := by
      ext t
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hcongr] at hsqrt
    have hval : (2 * ⟪f, h⟫_ℝ) / (2 * Real.sqrt (‖f + (0 : ℝ) • h‖ ^ 2)) = ⟪h, f⟫_ℝ / ‖f‖ := by
      simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg f), real_inner_comm f h]
      rw [mul_div_mul_left _ _ two_ne_zero]
    rwa [hval] at hsqrt
  have hinv : HasDerivAt (fun t : ℝ => ‖f + t • h‖⁻¹) (-⟪h, f⟫_ℝ / ‖f‖ ^ 3) 0 := by
    have hinv0 := HasDerivAt.fun_inv hnorm (by simpa only [zero_smul, add_zero] using hfnorm_ne)
    have hval : -(⟪h, f⟫_ℝ / ‖f‖) / ‖f + (0 : ℝ) • h‖ ^ 2 = -⟪h, f⟫_ℝ / ‖f‖ ^ 3 := by
      simp only [zero_smul, add_zero]
      rw [neg_div, div_div, show ‖f‖ * ‖f‖ ^ 2 = ‖f‖ ^ 3 by ring, ← neg_div]
    rwa [hval] at hinv0
  have hprod := HasDerivAt.fun_smul hinv hline
  simp only [zero_smul, add_zero] at hprod
  have hderiv_eq :
      ‖f‖⁻¹ • h + (-⟪h, f⟫_ℝ / ‖f‖ ^ 3) • f =
        (‖f‖ ^ 3)⁻¹ • (‖f‖ ^ 2 • h - ⟪h, f⟫_ℝ • f) := by
    rw [smul_sub, smul_smul, smul_smul]
    have hc1 : (‖f‖ ^ 3)⁻¹ * ‖f‖ ^ 2 = ‖f‖⁻¹ := by
      rw [show ‖f‖ ^ 3 = ‖f‖ * ‖f‖ ^ 2 by ring, mul_inv, mul_assoc,
        inv_mul_cancel₀ hfnorm_sq_ne, mul_one]
    have hc2 : (‖f‖ ^ 3)⁻¹ * ⟪h, f⟫_ℝ = ⟪h, f⟫_ℝ / ‖f‖ ^ 3 := by
      rw [div_eq_inv_mul]
    rw [hc1, hc2, neg_div, neg_smul, sub_eq_add_neg]
  rwa [hderiv_eq] at hprod

/-- **Proposition 7.1(i)(a)**: For `f ∈ Lp H 2 μ` with `∫ s, ‖f s‖ ^ 2 ∂μ < 1` and `h ≠ 0`,
`P_B'(f)(h) = h`. -/
theorem proposition_7_1_i_a {f h : Lp H 2 μ} (hf : ∫ s, ‖f s‖ ^ 2 ∂μ < 1) (_hh : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f h h := by
  have hfnorm_sq : ‖f‖ ^ 2 < 1 := by rwa [lp2_norm_sq_eq_integral]
  have hfnorm : ‖f‖ < 1 := by nlinarith [norm_nonneg f]
  have hcont : Continuous fun t : ℝ => ‖f + t • h‖ :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) (f + t • h) =
        f + t • h := by
    have hnhds : ∀ᶠ t : ℝ in nhds 0, ‖f + t • h‖ < 1 :=
      hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hfnorm))
    filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
    exact metricProj_unitBall_of_norm_le_one ht.le
  exact hasGateauxDirDerivAt_of_eventually_id (metricProj_unitBall_of_norm_le_one hfnorm.le) hev

/-- **Proposition 7.1(i)(b)**: For `f ∈ Lp H 2 μ` with `∫ s, ‖f s‖ ^ 2 ∂μ < 1` and `f ≠ 0`,
`P_B'(f)(f) = f`. -/
theorem proposition_7_1_i_b {f : Lp H 2 μ} (hf : ∫ s, ‖f s‖ ^ 2 ∂μ < 1) (hf0 : f ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f f f :=
  proposition_7_1_i_a hf hf0

/-- **Proposition 7.1(ii)(a)**: For `f ∈ Lp H 2 μ` with `1 < ∫ s, ‖f s‖ ^ 2 ∂μ` and `h ≠ 0`,
`P_B'(f)(h) = ‖f‖⁻³ • (‖f‖² • h - (∫ s, ⟪h s, f s⟫_ℝ ∂μ) • f)`. -/
theorem proposition_7_1_ii_a {f h : Lp H 2 μ} (hf : 1 < ∫ s, ‖f s‖ ^ 2 ∂μ) (_hh : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f h
      ((‖f‖ ^ 3)⁻¹ • (‖f‖ ^ 2 • h - (∫ s, ⟪h s, f s⟫_ℝ ∂μ) • f)) := by
  have hfnorm_sq : 1 < ‖f‖ ^ 2 := by rwa [lp2_norm_sq_eq_integral]
  have hfnorm : 1 < ‖f‖ := by nlinarith [norm_nonneg f]
  have hf0 : f ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hfnorm)
  have hcont : Continuous fun t : ℝ => ‖f + t • h‖ :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hd := (hasDerivAt_unit_radial f h hf0).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      t⁻¹ • (‖f + (0 + t) • h‖⁻¹ • (f + (0 + t) • h) -
        ‖f + (0 : ℝ) • h‖⁻¹ • (f + (0 : ℝ) • h)) =
      t⁻¹ • (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
          (Metric.nonempty_closedBall.mpr zero_le_one)
          Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) (f + t • h) -
        metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
          (Metric.nonempty_closedBall.mpr zero_le_one)
          Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) f) := by
    have hnhds : ∀ᶠ t : ℝ in nhds 0, 1 < ‖f + t • h‖ :=
      hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hfnorm))
    filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
    rw [zero_add, zero_smul, add_zero,
      metricProj_unitBall_of_one_le_norm ht.le, metricProj_unitBall_of_one_le_norm hfnorm.le]
  rw [← lp2_real_inner_eq_integral]
  exact hd.congr' hev

/-- **Proposition 7.1(ii)(b)**: For `f ∈ Lp H 2 μ` with `1 < ∫ s, ‖f s‖ ^ 2 ∂μ` and `h ≠ 0`
satisfying `∫ s, ⟪h s, f s⟫_ℝ ∂μ = 0`, `P_B'(f)(h) = ‖f‖⁻¹ • h`. -/
theorem proposition_7_1_ii_b {f h : Lp H 2 μ} (hf : 1 < ∫ s, ‖f s‖ ^ 2 ∂μ) (hh : h ≠ 0)
    (horth : ∫ s, ⟪h s, f s⟫_ℝ ∂μ = 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f h (‖f‖⁻¹ • h) := by
  have h1 := proposition_7_1_ii_a hf hh
  rw [horth, zero_smul, sub_zero, smul_smul] at h1
  have hfnorm_sq : 1 < ‖f‖ ^ 2 := by rwa [lp2_norm_sq_eq_integral]
  have hfnorm : 1 < ‖f‖ := by nlinarith [norm_nonneg f]
  have hne : ‖f‖ ≠ 0 := ne_of_gt (zero_lt_one.trans hfnorm)
  have hc : (‖f‖ ^ 3)⁻¹ * ‖f‖ ^ 2 = ‖f‖⁻¹ := by field_simp [hne]
  rwa [hc] at h1

/-- **Proposition 7.1(ii)(c)**: For `f ∈ Lp H 2 μ` with `1 < ∫ s, ‖f s‖ ^ 2 ∂μ`,
`P_B'(f)(f) = 0`. -/
theorem proposition_7_1_ii_c {f : Lp H 2 μ} (hf : 1 < ∫ s, ‖f s‖ ^ 2 ∂μ) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f f 0 := by
  have hfnorm_sq : 1 < ‖f‖ ^ 2 := by rwa [lp2_norm_sq_eq_integral]
  have hfnorm : 1 < ‖f‖ := by nlinarith [norm_nonneg f]
  have hf0 : f ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hfnorm)
  have h1 := proposition_7_1_ii_a hf hf0
  rw [← lp2_real_inner_eq_integral, real_inner_self_eq_norm_sq, sub_self, smul_zero] at h1
  exact h1

/-- **Proposition 7.1(iii)(a)**: For `f ∈ Lp H 2 μ` with `∫ s, ‖f s‖ ^ 2 ∂μ = 1` and outward
direction `h ∈ outwardDirs 0 1 f`, `P_B'(f)(h) = h - (∫ s, ⟪h s, f s⟫_ℝ ∂μ) • f`. -/
theorem proposition_7_1_iii_a {f h : Lp H 2 μ} (hf : ∫ s, ‖f s‖ ^ 2 ∂μ = 1)
    (hh : h ∈ outwardDirs 0 1 f) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f h
      (h - (∫ s, ⟪h s, f s⟫_ℝ ∂μ) • f) := by
  have hfnorm_sq : ‖f‖ ^ 2 = 1 := by rwa [lp2_norm_sq_eq_integral]
  have hfnorm : ‖f‖ = 1 := by nlinarith [norm_nonneg f]
  have hf0 : f ≠ 0 := by
    intro hzero
    simp [hzero] at hfnorm
  rcases hh with ⟨_, δ, hδ, hout⟩
  have hd := (hasDerivAt_unit_radial f h hf0).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      t⁻¹ • (‖f + (0 + t) • h‖⁻¹ • (f + (0 + t) • h) -
        ‖f + (0 : ℝ) • h‖⁻¹ • (f + (0 : ℝ) • h)) =
      t⁻¹ • (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
          (Metric.nonempty_closedBall.mpr zero_le_one)
          Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) (f + t • h) -
        metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
          (Metric.nonempty_closedBall.mpr zero_le_one)
          Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) f) := by
    have hioo : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) := Ioo_mem_nhdsGT hδ
    filter_upwards [hioo] with t ht
    have hge : 1 ≤ ‖f + t • h‖ := by simpa using hout t ht
    rw [zero_add, zero_smul, add_zero,
      metricProj_unitBall_of_one_le_norm hge, metricProj_unitBall_of_one_le_norm hfnorm.ge]
  have hd' := hd.congr' hev
  rw [hfnorm, one_pow, inv_one, one_smul, one_pow, one_smul] at hd'
  rwa [(lp2_real_inner_eq_integral h f).symm]

/-- **Proposition 7.1(iii)(b)** (with the source's `h ∈ h^\uparrow` typo corrected to
`h ∈ f^\uparrow`): For `f ∈ Lp H 2 μ` with `∫ s, ‖f s‖ ^ 2 ∂μ = 1`, `h ∈ outwardDirs 0 1 f`,
and `∫ s, ⟪h s, f s⟫_ℝ ∂μ = 0`, `P_B'(f)(h) = h`. -/
theorem proposition_7_1_iii_b {f h : Lp H 2 μ} (hf : ∫ s, ‖f s‖ ^ 2 ∂μ = 1)
    (hh : h ∈ outwardDirs 0 1 f) (horth : ∫ s, ⟪h s, f s⟫_ℝ ∂μ = 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f h h := by
  have h1 := proposition_7_1_iii_a hf hh
  rwa [horth, zero_smul, sub_zero] at h1

/-- **Proposition 7.1(iii)(c)**: For `f ∈ Lp H 2 μ` with `∫ s, ‖f s‖ ^ 2 ∂μ = 1` and inward
direction `h ∈ inwardDirs 0 1 f`, `P_B'(f)(h) = h`. -/
theorem proposition_7_1_iii_c {f h : Lp H 2 μ} (hf : ∫ s, ‖f s‖ ^ 2 ∂μ = 1)
    (hh : h ∈ inwardDirs 0 1 f) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) f h h := by
  have hfnorm_sq : ‖f‖ ^ 2 = 1 := by rwa [lp2_norm_sq_eq_integral]
  have hfnorm : ‖f‖ = 1 := by nlinarith [norm_nonneg f]
  rcases hh with ⟨_, δ, hδ, hin⟩
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1) (f + t • h) =
        f + t • h := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hlt : ‖f + t • h‖ < 1 := by simpa using hin t ht
    exact metricProj_unitBall_of_norm_le_one hlt.le
  exact hasGateauxDirDerivAt_of_eventually_id (metricProj_unitBall_of_norm_le_one hfnorm.le) hev

/-- **Proposition 7.1**: `P_B` is Gateaux directionally differentiable everywhere on
`Lp H 2 μ`. -/
theorem proposition_7_1_diffOn :
    IsGateauxDirDifferentiableOn
      (metricProj (Metric.closedBall (0 : Lp H 2 μ) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall (convex_closedBall (0 : Lp H 2 μ) 1)) Set.univ := by
  intro f _ h hh
  rcases lt_trichotomy (∫ s, ‖f s‖ ^ 2 ∂μ) 1 with hlt | heq | hgt
  · exact ⟨h, proposition_7_1_i_a hlt hh⟩
  · have hfnorm_sq : ‖f‖ ^ 2 = 1 := by rwa [lp2_norm_sq_eq_integral]
    have hh_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hh)
    by_cases h_inn : 0 ≤ ⟪f, h⟫_ℝ
    · refine ⟨h - (∫ s, ⟪h s, f s⟫_ℝ ∂μ) • f,
        proposition_7_1_iii_a heq ⟨hh, 1, zero_lt_one, ?_⟩⟩
      intro t ht
      simp only [sub_zero]
      have hsq : 1 ≤ ‖f + t • h‖ ^ 2 := by
        rw [norm_add_sq_real, hfnorm_sq, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht.1.le]
        nlinarith [ht.1]
      nlinarith [norm_nonneg (f + t • h)]
    · push Not at h_inn
      set δ := -2 * ⟪f, h⟫_ℝ / ‖h‖ ^ 2
      have hδ : 0 < δ := div_pos (by linarith) hh_pos
      refine ⟨h, proposition_7_1_iii_c heq ⟨hh, δ, hδ, ?_⟩⟩
      intro t ht
      simp only [sub_zero]
      have hsq : ‖f + t • h‖ ^ 2 < 1 := by
        rw [norm_add_sq_real, hfnorm_sq, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht.1.le]
        have ht_mul : t * ‖h‖ ^ 2 < -2 * ⟪f, h⟫_ℝ := (lt_div_iff₀ hh_pos).1 ht.2
        nlinarith [ht.1]
      nlinarith [norm_nonneg (f + t • h)]
  · exact ⟨_, proposition_7_1_ii_a hgt hh⟩

end UnitBallBochner

/-! ### Subsection 7.3: Pointwise Positive Cone with Respect to an Orthonormal Basis -/

section PointwisePositiveCone

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma integrable_inner_basis_sq (b : HilbertBasis ℕ ℝ H) (f : Lp H 2 μ) (n : ℕ) :
    Integrable (fun s => ⟪f s, b n⟫_ℝ ^ 2) μ := by
  have h1 : Integrable (fun s => ‖f s‖ ^ 2) μ := by
    have h0 : Integrable (fun s => ⟪f s, f s⟫_ℝ) μ := L2.integrable_inner f f
    exact h0.congr (Filter.Eventually.of_forall fun s => real_inner_self_eq_norm_sq (f s))
  refine h1.mono' (((Lp.aestronglyMeasurable f).inner aestronglyMeasurable_const).pow 2)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : |⟪f s, b n⟫_ℝ| ≤ ‖f s‖ := by
    calc |⟪f s, b n⟫_ℝ| ≤ ‖f s‖ * ‖b n‖ := abs_real_inner_le_norm (f s) (b n)
      _ = ‖f s‖ := by rw [b.orthonormal.1 n, mul_one]
  nlinarith [abs_nonneg ⟪f s, b n⟫_ℝ, sq_abs ⟪f s, b n⟫_ℝ]

/-- **Subsection 7.3 (`(7.2)`)**: For `f ∈ Lp H 2 μ` and an orthonormal basis `{b_n}` of `H`,
`f(s) = ∑_{n=0}^∞ ⟪f(s), b_n⟫_ℝ • b_n` for `μ`-almost all `s ∈ S`. -/
theorem hasSum_bochner_basis_ae (b : HilbertBasis ℕ ℝ H) (f : Lp H 2 μ) :
    ∀ᵐ s ∂μ, HasSum (fun n : ℕ => ⟪f s, b n⟫_ℝ • b n) (f s) := by
  refine Filter.Eventually.of_forall fun s => ?_
  convert b.hasSum_repr (f s) using 2 with n
  rw [b.repr_apply_apply, real_inner_comm]

/-- **Subsection 7.3 (`(7.3)`)**: Parseval-Bochner identity
`‖f‖_{L_2(S; H)}^2 = ∑_{n=0}^∞ ∫_S ⟪f(s), b_n⟫_ℝ^2 dμ(s)`. -/
theorem norm_sq_bochner_eq_tsum (b : HilbertBasis ℕ ℝ H) (f : Lp H 2 μ) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ∫ s, ⟪f s, b n⟫_ℝ ^ 2 ∂μ := by
  rw [lp2_norm_sq_eq_integral]
  have hpt : ∀ s : S, ‖f s‖ ^ 2 = ∑' n : ℕ, ⟪f s, b n⟫_ℝ ^ 2 := by
    intro s
    rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner (f s) (f s)]
    exact tsum_congr fun n => by rw [real_inner_comm (b n) (f s), sq]
  simp_rw [hpt]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun s => ⟪f s, b n⟫_ℝ ^ 2) μ := fun n =>
    ((Lp.aestronglyMeasurable f).inner aestronglyMeasurable_const).pow 2
  have hsum_int : Summable fun n : ℕ => ∫ s, ‖⟪f s, b n⟫_ℝ ^ 2‖ ∂μ := by
    have h1 : Integrable (fun s => ‖f s‖ ^ 2) μ := by
      have h0_in : Integrable (fun s => ⟪f s, f s⟫_ℝ) μ := L2.integrable_inner f f
      exact h0_in.congr (Filter.Eventually.of_forall fun s => real_inner_self_eq_norm_sq (f s))
    have h0 : HasSum (fun n : ℕ => ∫ s, ⟪f s, b n⟫_ℝ ^ 2 ∂μ)
        (∫ s, ∑' n : ℕ, ⟪f s, b n⟫_ℝ ^ 2 ∂μ) := by
      refine hasSum_integral_of_dominated_convergence (fun n s => ⟪f s, b n⟫_ℝ ^ 2) hmeas
        (fun n => Filter.Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (sq_nonneg _)])
        (Filter.Eventually.of_forall fun s =>
          (b.summable_inner_mul_inner (f s) (f s)).congr fun n => by
            rw [real_inner_comm (b n) (f s), sq])
        (by simpa [hpt] using h1)
        (Filter.Eventually.of_forall fun s =>
          ((b.summable_inner_mul_inner (f s) (f s)).congr fun n => by
            rw [real_inner_comm (b n) (f s), sq]).hasSum)
    refine h0.summable.congr fun n => integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    exact (Real.norm_of_nonneg (sq_nonneg _)).symm
  exact (integral_tsum_of_summable_integral_norm (integrable_inner_basis_sq b f) hsum_int).symm

private lemma summable_integral_inner_basis_sq (b : HilbertBasis ℕ ℝ H) (f : Lp H 2 μ) :
    Summable fun n : ℕ => ∫ s, ⟪f s, b n⟫_ℝ ^ 2 ∂μ := by
  have heq := norm_sq_bochner_eq_tsum b f
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at heq
  have hf0 : f = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 heq)
  apply hns
  refine summable_of_ne_finset_zero (s := ∅) fun n _ => integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (E := H) (p := 2) (μ := μ)] with s hs
  rw [hf0, hs, Pi.zero_apply, inner_zero_left]
  norm_num

/-- **Subsection 7.3 (`(7.4)`)**: Inner-product series identity in `Lp H 2 μ`:
`⟪f, g⟫_{L_2} = ∑_{n=0}^∞ ∫_S ⟪f(s), b_n⟫_ℝ ⟪g(s), b_n⟫_ℝ dμ(s)`. -/
theorem inner_bochner_eq_tsum (b : HilbertBasis ℕ ℝ H) (f g : Lp H 2 μ) :
    ⟪f, g⟫_ℝ = ∑' n : ℕ, ∫ s, ⟪f s, b n⟫_ℝ * ⟪g s, b n⟫_ℝ ∂μ := by
  rw [lp2_real_inner_eq_integral]
  have hpt : ∀ s : S, ⟪f s, g s⟫_ℝ = ∑' n : ℕ, ⟪f s, b n⟫_ℝ * ⟪g s, b n⟫_ℝ := by
    intro s
    rw [← b.tsum_inner_mul_inner (f s) (g s)]
    exact tsum_congr fun n => by rw [real_inner_comm (b n) (g s)]
  simp_rw [hpt]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun s => ⟪f s, b n⟫_ℝ * ⟪g s, b n⟫_ℝ) μ := fun n =>
    ((Lp.aestronglyMeasurable f).inner aestronglyMeasurable_const).mul
      ((Lp.aestronglyMeasurable g).inner aestronglyMeasurable_const)
  have hbound : ∀ n : ℕ, ∀ s : S,
      ‖⟪f s, b n⟫_ℝ * ⟪g s, b n⟫_ℝ‖ ≤ (⟪f s, b n⟫_ℝ ^ 2 + ⟪g s, b n⟫_ℝ ^ 2) / 2 := by
    intro n s
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|⟪f s, b n⟫_ℝ| - |⟪g s, b n⟫_ℝ|), sq_abs ⟪f s, b n⟫_ℝ,
      sq_abs ⟪g s, b n⟫_ℝ]
  have hint : ∀ n : ℕ, Integrable (fun s => ⟪f s, b n⟫_ℝ * ⟪g s, b n⟫_ℝ) μ := fun n =>
    (((integrable_inner_basis_sq b f n).add (integrable_inner_basis_sq b g n)).div_const 2).mono'
      (hmeas n) (Filter.Eventually.of_forall (hbound n))
  have hdom_sum : Summable fun n : ℕ => ∫ s, (⟪f s, b n⟫_ℝ ^ 2 + ⟪g s, b n⟫_ℝ ^ 2) / 2 ∂μ := by
    refine ((summable_integral_inner_basis_sq b f).add
      (summable_integral_inner_basis_sq b g)).div_const 2 |>.congr fun n => ?_
    rw [integral_div, integral_add (integrable_inner_basis_sq b f n)
      (integrable_inner_basis_sq b g n)]
  have hsum_int : Summable fun n : ℕ => ∫ s, ‖⟪f s, b n⟫_ℝ * ⟪g s, b n⟫_ℝ‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => integral_mono (hint n).norm
        (((integrable_inner_basis_sq b f n).add (integrable_inner_basis_sq b g n)).div_const 2)
        (hbound n)) hdom_sum
  exact (integral_tsum_of_summable_integral_norm hint hsum_int).symm

/-- **Subsection 7.3 (`(7.5)`)**: The pointwise positive cone `K` of `Lp H 2 μ` with respect to
an orthonormal basis `{b_n}` of `H`:
`K = {g ∈ Lp H 2 μ : ∀ n, ∀ᵐ s ∂μ, 0 ≤ ⟪g s, b_n⟫_ℝ}`. -/
def bochnerPosCone (b : HilbertBasis ℕ ℝ H) : Set (Lp H 2 μ) :=
  {g | ∀ n : ℕ, ∀ᵐ s ∂μ, 0 ≤ ⟪g s, b n⟫_ℝ}

/-- **Subsection 7.3**: The quasi-interior `K^+` of `bochnerPosCone b`, consisting of `g ∈ K`
with `0 < ⟪g s, b_n⟫_ℝ` almost everywhere for every `n`. -/
def bochnerPosConeInt (b : HilbertBasis ℕ ℝ H) : Set (Lp H 2 μ) :=
  {g ∈ bochnerPosCone b | ∀ n : ℕ, ∀ᵐ s ∂μ, 0 < ⟪g s, b n⟫_ℝ}

/-- **Subsection 7.3**: The boundary `∂K` of `bochnerPosCone b`, consisting of `g ∈ K` for which
`{s : S | ⟪g s, b_n⟫_ℝ = 0}` has positive measure for some `n`. -/
def bochnerPosConeBoundary (b : HilbertBasis ℕ ℝ H) : Set (Lp H 2 μ) :=
  {g ∈ bochnerPosCone b | ∃ n : ℕ, 0 < μ {s : S | ⟪g s, b n⟫_ℝ = 0}}

/-- **Subsection 7.3**: The dual cone `K^{\bowtie} = -K` of `bochnerPosCone b`:
`{g ∈ Lp H 2 μ : ∀ n, ∀ᵐ s ∂μ, ⟪g s, b_n⟫_ℝ ≤ 0}`. -/
def bochnerDualCone (b : HilbertBasis ℕ ℝ H) : Set (Lp H 2 μ) :=
  {g | ∀ n : ℕ, ∀ᵐ s ∂μ, ⟪g s, b n⟫_ℝ ≤ 0}

@[simp]
theorem mem_bochnerPosCone_iff {b : HilbertBasis ℕ ℝ H} {g : Lp H 2 μ} :
    g ∈ bochnerPosCone (μ := μ) b ↔ ∀ n : ℕ, ∀ᵐ s ∂μ, 0 ≤ ⟪g s, b n⟫_ℝ :=
  Iff.rfl

@[simp]
theorem mem_bochnerPosConeBoundary_iff {b : HilbertBasis ℕ ℝ H} {g : Lp H 2 μ} :
    g ∈ bochnerPosConeBoundary (μ := μ) b ↔
      g ∈ bochnerPosCone (μ := μ) b ∧ ∃ n : ℕ, 0 < μ {s : S | ⟪g s, b n⟫_ℝ = 0} :=
  Iff.rfl

theorem zero_mem_bochnerPosCone (b : HilbertBasis ℕ ℝ H) :
    (0 : Lp H 2 μ) ∈ bochnerPosCone b := by
  intro n
  filter_upwards [Lp.coeFn_zero (E := H) (p := 2) (μ := μ)] with s hs
  rw [hs, Pi.zero_apply, inner_zero_left]

theorem bochnerPosCone_nonempty (b : HilbertBasis ℕ ℝ H) :
    (bochnerPosCone (μ := μ) b).Nonempty :=
  ⟨0, zero_mem_bochnerPosCone b⟩

theorem isClosed_bochnerPosCone [IsProbabilityMeasure μ] (b : HilbertBasis ℕ ℝ H) :
    IsClosed (bochnerPosCone (μ := μ) b) := by
  have heq : bochnerPosCone (μ := μ) b =
      ⋂ (n : ℕ) (A : Set S) (hA : MeasurableSet A),
        {g : Lp H 2 μ | 0 ≤ ⟪g, indicatorConstLp 2 hA (measure_ne_top μ A) (b n)⟫_ℝ} := by
    ext g
    simp only [bochnerPosCone, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hg n A hA
      rw [real_inner_comm, L2.inner_indicatorConstLp_eq_setIntegral_inner]
      refine setIntegral_nonneg_ae hA ?_
      filter_upwards [hg n] with s hs _
      rwa [real_inner_comm]
    · intro hge n
      have hint : Integrable (fun s => ⟪g s, b n⟫_ℝ) μ :=
        ((Lp.memLp g).integrable one_le_two).inner_const (b n)
      refine ae_nonneg_of_forall_setIntegral_nonneg hint fun A hA _ => ?_
      have h0 := hge n A hA
      rw [real_inner_comm, L2.inner_indicatorConstLp_eq_setIntegral_inner] at h0
      refine le_trans h0 (le_of_eq ?_)
      refine setIntegral_congr_fun hA fun s _ => (real_inner_comm (b n) (g s)).symm
  rw [heq]
  refine isClosed_iInter fun n => isClosed_iInter fun A => isClosed_iInter fun hA => ?_
  exact isClosed_le continuous_const (continuous_id.inner continuous_const)

private lemma smul_mem_bochnerPosCone {b : HilbertBasis ℕ ℝ H} {z : Lp H 2 μ}
    (hz : z ∈ bochnerPosCone (μ := μ) b) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ bochnerPosCone (μ := μ) b := by
  intro n
  filter_upwards [hz n, Lp.coeFn_smul t z] with s hzs hsmul
  rw [hsmul, Pi.smul_apply, real_inner_smul_left]
  exact mul_nonneg ht hzs

private lemma add_mem_bochnerPosCone {b : HilbertBasis ℕ ℝ H} {g₁ g₂ : Lp H 2 μ}
    (hg₁ : g₁ ∈ bochnerPosCone (μ := μ) b) (hg₂ : g₂ ∈ bochnerPosCone (μ := μ) b) :
    g₁ + g₂ ∈ bochnerPosCone (μ := μ) b := by
  intro n
  filter_upwards [hg₁ n, hg₂ n, Lp.coeFn_add g₁ g₂] with s h1 h2 hadd
  rw [hadd, Pi.add_apply, inner_add_left]
  exact add_nonneg h1 h2

theorem convex_bochnerPosCone (b : HilbertBasis ℕ ℝ H) :
    Convex ℝ (bochnerPosCone (μ := μ) b) :=
  fun _ hg₁ _ hg₂ _ _ ha hb _ =>
    add_mem_bochnerPosCone (smul_mem_bochnerPosCone hg₁ ha) (smul_mem_bochnerPosCone hg₂ hb)

theorem isConeAt_bochnerPosCone (b : HilbertBasis ℕ ℝ H) :
    IsConeAt (0 : Lp H 2 μ) (bochnerPosCone (μ := μ) b) := by
  refine ⟨zero_mem_bochnerPosCone b, fun z hz t ht => ?_⟩
  simpa using smul_mem_bochnerPosCone hz ht

theorem bochnerDualCone_eq_neg (b : HilbertBasis ℕ ℝ H) :
    bochnerDualCone (μ := μ) b = -bochnerPosCone (μ := μ) b := by
  ext g
  simp only [bochnerDualCone, bochnerPosCone, Set.mem_neg, mem_ofPred_eq]
  refine forall_congr' fun n => ?_
  constructor
  · intro h
    filter_upwards [h, Lp.coeFn_neg g] with s hs hneg
    rw [hneg, Pi.neg_apply, inner_neg_left, Left.nonneg_neg_iff]
    exact hs
  · intro h
    filter_upwards [h, Lp.coeFn_neg g] with s hs hneg
    rw [hneg, Pi.neg_apply, inner_neg_left, Left.nonneg_neg_iff] at hs
    exact hs

theorem bochnerDualCone_eq_dualConeAt [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ H) :
    bochnerDualCone (μ := μ) b = dualConeAt 0 (bochnerPosCone (μ := μ) b) := by
  ext g
  rw [dualConeAt_def, Set.mem_ofPred_eq, bochnerDualCone, Set.mem_ofPred_eq]
  constructor
  · intro hg z hz
    rw [sub_zero, zero_sub, inner_neg_right, Left.nonneg_neg_iff, lp2_real_inner_eq_integral]
    refine integral_nonpos_of_ae ?_
    have hg' : ∀ᵐ s ∂μ, ∀ n : ℕ, ⟪g s, b n⟫_ℝ ≤ 0 := ae_all_iff.2 hg
    have hz' : ∀ᵐ s ∂μ, ∀ n : ℕ, 0 ≤ ⟪z s, b n⟫_ℝ := ae_all_iff.2 hz
    filter_upwards [hg', hz'] with s hgs hzs
    rw [← b.tsum_inner_mul_inner (g s) (z s)]
    refine tsum_nonpos fun n => ?_
    rw [real_inner_comm (z s) (b n)]
    exact mul_nonpos_of_nonpos_of_nonneg (hgs n) (hzs n)
  · intro hdual n
    have hint : Integrable (fun s => -⟪g s, b n⟫_ℝ) μ :=
      (((Lp.memLp g).integrable one_le_two).inner_const (b n)).neg
    have hnonneg : ∀ᵐ s ∂μ, 0 ≤ -⟪g s, b n⟫_ℝ := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hint fun A hA _ => ?_
      have hmem : indicatorConstLp 2 hA (measure_ne_top μ A) (b n) ∈ bochnerPosCone (μ := μ) b := by
        intro m
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA)
          (hμs := measure_ne_top μ A) (c := b n)] with s hs
        rw [hs]
        by_cases hsA : s ∈ A
        · simp only [hsA, indicator_of_mem]
          by_cases hmn : m = n
          · subst hmn
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1 m]
            norm_num
          · rw [b.orthonormal.2 (Ne.symm hmn)]
        · simp [hsA]
      have hle := hdual _ hmem
      rw [sub_zero, zero_sub, inner_neg_right, Left.nonneg_neg_iff,
        real_inner_comm, L2.inner_indicatorConstLp_eq_setIntegral_inner] at hle
      have hint_eq : ∫ s in A, -⟪g s, b n⟫_ℝ ∂μ = -∫ s in A, ⟪b n, g s⟫_ℝ ∂μ := by
        rw [← integral_neg]
        refine setIntegral_congr_fun hA fun s _ => ?_
        rw [real_inner_comm]
      rw [hint_eq]
      linarith
    filter_upwards [hnonneg] with s hs
    linarith

/-- **Proposition 7.2 (`(7.6)`)**: For `f ∈ Lp H 2 μ` and `g ∈ bochnerPosCone b`,
`g = P_K(f)` if and only if for every `n : ℕ`,
`⟪g s, b_n⟫_ℝ = if ⟪f s, b_n⟫_ℝ < 0 then 0 else ⟪f s, b_n⟫_ℝ` for `μ`-almost all `s ∈ S`. -/
theorem proposition_7_2 [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {f g : Lp H 2 μ} (hg : g ∈ bochnerPosCone (μ := μ) b) :
    g = metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) f ↔
    ∀ n : ℕ, ∀ᵐ s ∂μ, ⟪g s, b n⟫_ℝ = if ⟪f s, b n⟫_ℝ < 0 then 0 else ⟪f s, b n⟫_ℝ := by
  rw [eq_metricProj_iff_inner_ge_zero (bochnerPosCone_nonempty b)
    (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) hg]
  constructor
  · intro hvar n
    have hint_diff : Integrable (fun s => ⟪f s - g s, b n⟫_ℝ) μ :=
      (((Lp.memLp (f - g)).integrable one_le_two).inner_const (b n)).congr
        (by filter_upwards [Lp.coeFn_sub f g] with s hs; rw [hs, Pi.sub_apply])
    have hle_all : ∀ᵐ s ∂μ, ⟪f s, b n⟫_ℝ ≤ ⟪g s, b n⟫_ℝ := by
      have hnonneg : ∀ᵐ s ∂μ, 0 ≤ -⟪f s - g s, b n⟫_ℝ := by
        refine ae_nonneg_of_forall_setIntegral_nonneg hint_diff.neg fun A hA _ => ?_
        set z := g + indicatorConstLp 2 hA (measure_ne_top μ A) (b n)
        have hz : z ∈ bochnerPosCone (μ := μ) b := by
          intro m
          filter_upwards [hg m, Lp.coeFn_add g (indicatorConstLp 2 hA (measure_ne_top μ A) (b n)),
            indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA)
              (hμs := measure_ne_top μ A) (c := b n)] with s hgm hadd hind
          rw [hadd, Pi.add_apply, hind, inner_add_left]
          by_cases hsA : s ∈ A
          · simp only [hsA, indicator_of_mem]
            by_cases hmn : m = n
            · subst hmn
              rw [real_inner_self_eq_norm_sq, b.orthonormal.1 m]
              linarith
            · rw [b.orthonormal.2 (Ne.symm hmn), add_zero]
              exact hgm
          · simp [hsA, hgm]
        have h0 := hvar z hz
        have hgz : g - z = -indicatorConstLp 2 hA (measure_ne_top μ A) (b n) := by
          simp [z]
        rw [hgz, inner_neg_right, real_inner_comm _ (f - g),
          L2.inner_indicatorConstLp_eq_setIntegral_inner] at h0
        have hint_eq : ∫ s in A, -⟪f s - g s, b n⟫_ℝ ∂μ =
            -∫ s in A, ⟪b n, (f - g) s⟫_ℝ ∂μ := by
          rw [← integral_neg]
          refine setIntegral_congr_ae hA ?_
          filter_upwards [Lp.coeFn_sub f g] with s hs _
          rw [hs, Pi.sub_apply, real_inner_comm (b n)]
        rw [hint_eq]
        linarith
      filter_upwards [hnonneg] with s hs
      rw [inner_sub_left] at hs
      linarith
    have hge_pos : ∀ k : ℕ, ∀ᵐ s ∂μ,
        (1 / (k + 1 : ℝ)) ≤ ⟪g s, b n⟫_ℝ → ⟪g s, b n⟫_ℝ ≤ ⟪f s, b n⟫_ℝ := by
      intro k
      set ε : ℝ := 1 / (k + 1 : ℝ)
      have hε : 0 < ε := by positivity
      have hmeas_g : AEStronglyMeasurable (fun s => ⟪g s, b n⟫_ℝ) μ :=
        (Lp.aestronglyMeasurable g).inner aestronglyMeasurable_const
      set Ak : Set S := hmeas_g.mk (fun s => ⟪g s, b n⟫_ℝ) ⁻¹' Ici ε
      have hAk_meas : MeasurableSet Ak :=
        measurableSet_Ici.preimage hmeas_g.stronglyMeasurable_mk.measurable
      have hAk_ae : ∀ᵐ s ∂μ, s ∈ Ak ↔ ε ≤ ⟪g s, b n⟫_ℝ := by
        filter_upwards [hmeas_g.ae_eq_mk] with s hs
        simp [Ak, hs]
      have hnonneg_Ak : ∀ᵐ s ∂μ, 0 ≤ Ak.indicator (fun s => ⟪f s - g s, b n⟫_ℝ) s := by
        refine ae_nonneg_of_forall_setIntegral_nonneg
          (hint_diff.indicator hAk_meas) fun B hB _ => ?_
        set A := B ∩ Ak
        have hA : MeasurableSet A := hB.inter hAk_meas
        set z := g - ε • indicatorConstLp 2 hA (measure_ne_top μ A) (b n)
        have hz : z ∈ bochnerPosCone (μ := μ) b := by
          intro m
          filter_upwards [hg m, hAk_ae,
            Lp.coeFn_sub g (ε • indicatorConstLp 2 hA (measure_ne_top μ A) (b n)),
            Lp.coeFn_smul ε (indicatorConstLp 2 hA (measure_ne_top μ A) (b n)),
            indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA)
              (hμs := measure_ne_top μ A) (c := b n)] with s hgm hAk_s hsub hsmul hind
          rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hind, inner_sub_left, real_inner_smul_left]
          by_cases hsA : s ∈ A
          · simp only [hsA, indicator_of_mem]
            by_cases hmn : m = n
            · subst hmn
              rw [real_inner_self_eq_norm_sq, b.orthonormal.1 m]
              norm_num
              linarith [(hAk_s.1 hsA.2)]
            · rw [b.orthonormal.2 (Ne.symm hmn), mul_zero, sub_zero]
              exact hgm
          · simp [hsA, hgm]
        have h0 := hvar z hz
        have hgz : g - z = ε • indicatorConstLp 2 hA (measure_ne_top μ A) (b n) := by
          simp [z]
        rw [hgz, inner_smul_right, real_inner_comm _ (f - g),
          L2.inner_indicatorConstLp_eq_setIntegral_inner] at h0
        have hint_B : ∫ s in B, Ak.indicator (fun s => ⟪f s - g s, b n⟫_ℝ) s ∂μ =
            ∫ s in A, ⟪b n, (f - g) s⟫_ℝ ∂μ := by
          rw [setIntegral_indicator hAk_meas]
          refine setIntegral_congr_ae hA ?_
          filter_upwards [Lp.coeFn_sub f g] with s hs _
          rw [hs, Pi.sub_apply, real_inner_comm]
        rw [hint_B]
        exact nonneg_of_mul_nonneg_right h0 hε
      filter_upwards [hAk_ae, hnonneg_Ak] with s hAk_s hnn hge
      have hsAk : s ∈ Ak := hAk_s.2 hge
      have hpos : 0 ≤ ⟪f s - g s, b n⟫_ℝ := by simpa [hsAk] using hnn
      rw [inner_sub_left] at hpos
      linarith
    rw [← ae_all_iff] at hge_pos
    filter_upwards [hg n, hle_all, hge_pos] with s hgn hle hge
    rcases eq_or_lt_of_le hgn with heq0 | hpos0
    · rw [← heq0] at hle ⊢
      split_ifs with hlt
      · rfl
      · exact le_antisymm (not_lt.1 hlt) hle
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos0
      have hge_f : ⟪g s, b n⟫_ℝ ≤ ⟪f s, b n⟫_ℝ := hge k (by linarith)
      have heq_fg : ⟪g s, b n⟫_ℝ = ⟪f s, b n⟫_ℝ := le_antisymm hge_f hle
      have hnot_lt : ¬ ⟪f s, b n⟫_ℝ < 0 := not_lt.2 (heq_fg ▸ hgn)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_lt), heq_fg]
  · intro heq z hz
    rw [lp2_real_inner_eq_integral]
    refine integral_nonneg_of_ae ?_
    have heq' : ∀ᵐ s ∂μ, ∀ n : ℕ, ⟪g s, b n⟫_ℝ = if ⟪f s, b n⟫_ℝ < 0 then 0 else ⟪f s, b n⟫_ℝ :=
      ae_all_iff.2 heq
    have hz' : ∀ᵐ s ∂μ, ∀ n : ℕ, 0 ≤ ⟪z s, b n⟫_ℝ := ae_all_iff.2 hz
    filter_upwards [heq', hz', Lp.coeFn_sub f g, Lp.coeFn_sub g z] with s heqs hzs hfg hgz
    rw [hfg, hgz, Pi.sub_apply, Pi.sub_apply, ← b.tsum_inner_mul_inner (f s - g s) (g s - z s)]
    refine tsum_nonneg fun n => ?_
    rw [inner_sub_left, inner_sub_right, real_inner_comm (g s) (b n),
      real_inner_comm (z s) (b n)]
    have hgn := heqs n
    have hzn := hzs n
    split_ifs at hgn with hlt
    · rw [hgn]
      nlinarith
    · rw [hgn]
      simp

/-- **Corollary 7.1(i)**: For any `g ∈ bochnerPosCone b`, `P_K(g) = g`. -/
theorem corollary_7_1_i [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {g : Lp H 2 μ} (hg : g ∈ bochnerPosCone (μ := μ) b) :
    metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) g = g :=
  metricProj_of_mem (bochnerPosCone_nonempty b)
    (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) hg

/-- **Corollary 7.1(ii)**: `P_K⁻¹(0) = K^{\bowtie} = -K`. -/
theorem corollary_7_1_ii [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) :
    metricProj (bochnerPosCone (μ := μ) b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) ⁻¹' {0} =
      bochnerDualCone (μ := μ) b := by
  ext f
  simp only [mem_preimage, mem_singleton_iff, bochnerDualCone, mem_ofPred_eq]
  rw [eq_comm, proposition_7_2 b (zero_mem_bochnerPosCone b)]
  refine forall_congr' fun n => ?_
  constructor
  · intro h
    filter_upwards [h, Lp.coeFn_zero (E := H) (p := 2) (μ := μ)] with s hs h0
    rw [h0, Pi.zero_apply, inner_zero_left] at hs
    split_ifs at hs with hlt
    · exact hlt.le
    · linarith
  · intro h
    filter_upwards [h, Lp.coeFn_zero (E := H) (p := 2) (μ := μ)] with s hs h0
    rw [h0, Pi.zero_apply, inner_zero_left]
    split_ifs with hlt
    · rfl
    · linarith [not_lt.1 hlt]

/-- **Corollary 7.1(iii)** (repaired characterization): For `g ∈ bochnerPosConeBoundary b \ {0}`
and `f ∈ Lp H 2 μ`, `f ∈ P_K⁻¹(g) ∧ f ≠ g` if and only if `f ≠ g` and for every `n : ℕ`,
`(⟪g s, b_n⟫_ℝ = 0 → ⟪f s, b_n⟫_ℝ ≤ 0) ∧ (0 < ⟪g s, b_n⟫_ℝ → ⟪f s, b_n⟫_ℝ = ⟪g s, b_n⟫_ℝ)`
for `μ`-almost all `s ∈ S`. -/
theorem corollary_7_1_iii [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {g : Lp H 2 μ} (hg : g ∈ bochnerPosConeBoundary (μ := μ) b \ {0}) (f : Lp H 2 μ) :
    (f ∈ metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
        (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) ⁻¹' {g} ∧ f ≠ g) ↔
      f ≠ g ∧ ∀ n : ℕ, ∀ᵐ s ∂μ,
        (⟪g s, b n⟫_ℝ = 0 → ⟪f s, b n⟫_ℝ ≤ 0) ∧
          (0 < ⟪g s, b n⟫_ℝ → ⟪f s, b n⟫_ℝ = ⟪g s, b n⟫_ℝ) := by
  have hgK : g ∈ bochnerPosCone (μ := μ) b := hg.1.1
  simp only [mem_preimage, mem_singleton_iff]
  rw [eq_comm, proposition_7_2 b hgK, and_comm]
  refine and_congr_right fun _ => forall_congr' fun n => ?_
  constructor
  · intro h
    filter_upwards [h, hgK n] with s heq _
    split_ifs at heq with hlt
    · exact ⟨fun _ => hlt.le, fun hpos => by linarith⟩
    · exact ⟨fun h0 => by linarith, fun _ => heq.symm⟩
  · intro h
    filter_upwards [h, hgK n] with s ⟨h0, hpos⟩ hgn
    rcases eq_or_lt_of_le hgn with heq0 | hlt0
    · have hfle : ⟪f s, b n⟫_ℝ ≤ 0 := h0 heq0.symm
      split_ifs with hlt
      · exact heq0.symm
      · linarith
    · have hfeq : ⟪f s, b n⟫_ℝ = ⟪g s, b n⟫_ℝ := hpos hlt0
      rw [ite_eq_right_iff.mpr (fun h => by linarith), hfeq]

/-- **Corollary 7.1(iv)**: For any `g ∈ bochnerPosConeInt b`, `P_K⁻¹(g) = {g}`. -/
theorem corollary_7_1_iv [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {g : Lp H 2 μ} (hg : g ∈ bochnerPosConeInt (μ := μ) b) :
    metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) ⁻¹' {g} = {g} := by
  ext f
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hproj
    have h72 := (proposition_7_2 b hg.1).1 hproj.symm
    have hcoord : ∀ n : ℕ, ∀ᵐ s ∂μ, ⟪f s, b n⟫_ℝ = ⟪g s, b n⟫_ℝ := by
      intro n
      filter_upwards [h72 n, hg.2 n] with s heq hpos
      split_ifs at heq with hlt
      · linarith
      · exact heq.symm
    rw [← ae_all_iff] at hcoord
    rw [Lp.ext_iff]
    filter_upwards [hcoord] with s hs
    rw [← sub_eq_zero]
    have hnorm0 : ‖f s - g s‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner (f s - g s) (f s - g s)]
      have hzero : (fun n : ℕ => ⟪f s - g s, b n⟫_ℝ * ⟪b n, f s - g s⟫_ℝ) = fun _ => 0 := by
        ext n
        rw [real_inner_comm (f s - g s) (b n), inner_sub_left, hs n, sub_self, mul_zero]
      simp [hzero]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
  · rintro rfl
    exact corollary_7_1_i b hg.1

/-- **Remark 7.1**: For `g ∈ bochnerPosConeBoundary b \ {0}` and `f ∈ P_K⁻¹(g)` with `f ≠ g`,
if `μ {s : S | ⟪g s, b_n⟫_ℝ = 0} = 0`, then `⟪f s, b_n⟫_ℝ = ⟪g s, b_n⟫_ℝ` for `μ`-almost all
`s ∈ S`. -/
theorem remark_7_1 [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {g : Lp H 2 μ} (hg : g ∈ bochnerPosConeBoundary (μ := μ) b \ {0})
    {f : Lp H 2 μ} (hf : f ∈ metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) ⁻¹' {g})
    (hne : f ≠ g) (n : ℕ) (hnull : μ {s : S | ⟪g s, b n⟫_ℝ = 0} = 0) :
    ∀ᵐ s ∂μ, ⟪f s, b n⟫_ℝ = ⟪g s, b n⟫_ℝ := by
  have hiii := ((corollary_7_1_iii b hg f).1 ⟨hf, hne⟩).2 n
  have hne0 : ∀ᵐ s ∂μ, ⟪g s, b n⟫_ℝ ≠ 0 := by
    rw [ae_iff]
    simpa [not_not] using hnull
  filter_upwards [hg.1.1 n, hne0, hiii] with s hgn hne_s hcond
  exact hcond.2 (lt_of_le_of_ne hgn (Ne.symm hne_s))

/-- **Proposition 7.3(i)**: For `f ∈ bochnerPosCone b` and `h ∈ bochnerPosCone b` with `h ≠ 0`,
`P_K'(f; h) = h`. -/
theorem proposition_7_3_i [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {f h : Lp H 2 μ} (hf : f ∈ bochnerPosCone (μ := μ) b)
    (hh : h ∈ bochnerPosCone (μ := μ) b) (_hh0 : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
        (isClosed_bochnerPosCone b) (convex_bochnerPosCone b)) f h h := by
  refine hasGateauxDirDerivAt_of_eventually_id (corollary_7_1_i b hf) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact corollary_7_1_i b (add_mem_bochnerPosCone hf (smul_mem_bochnerPosCone hh (le_of_lt ht)))

/-- **Proposition 7.3(ii)**: For `f ∈ bochnerDualCone b` and `h ∈ bochnerDualCone b` with
`h ≠ 0`, `P_K'(f; h) = 0`. -/
theorem proposition_7_3_ii [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {f h : Lp H 2 μ} (hf : f ∈ bochnerDualCone (μ := μ) b)
    (hh : h ∈ bochnerDualCone (μ := μ) b) (_hh0 : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
        (isClosed_bochnerPosCone b) (convex_bochnerPosCone b)) f h 0 := by
  have hf0 : metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) f = 0 := by
    have hmem : f ∈ metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
        (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) ⁻¹' {0} := by
      rw [corollary_7_1_ii b]
      exact hf
    simpa using hmem
  refine hasGateauxDirDerivAt_of_eventually_const ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hf0]
  have hmem : f + t • h ∈ bochnerDualCone (μ := μ) b := by
    rw [bochnerDualCone_eq_neg] at hf hh ⊢
    have hsum : -(f + t • h) ∈ bochnerPosCone (μ := μ) b := by
      rw [neg_add, ← smul_neg]
      exact add_mem_bochnerPosCone hf (smul_mem_bochnerPosCone hh (le_of_lt ht))
    exact hsum
  have hmem0 : f + t • h ∈ metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) ⁻¹' {0} := by
    rw [corollary_7_1_ii b]
    exact hmem
  simpa using hmem0

/-- **Proposition 7.3(iii)**: `P_K` is Gateaux directionally differentiable on `K^+`, and for
every `f ∈ bochnerPosConeInt b` and `h ≠ 0`, `P_K'(f)(h) = h`. -/
theorem proposition_7_3_iii_at [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    {f : Lp H 2 μ} (hf : f ∈ bochnerPosConeInt (μ := μ) b) {h : Lp H 2 μ} (_hh : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
        (isClosed_bochnerPosCone b) (convex_bochnerPosCone b)) f h h := by
  set P : Lp H 2 μ → Lp H 2 μ :=
    metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b)
  have hPf : P f = f := corollary_7_1_i b hf.1
  rw [HasGateauxDirDerivAt_def, hPf, ← tendsto_sub_nhds_zero_iff,
    tendsto_zero_iff_norm_tendsto_zero]
  refine Filter.tendsto_of_seq_tendsto fun u₀ hu₀ => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hu₀ self_mem_nhdsWithin)
  let u : ℕ → ℝ := fun k => u₀ (k + K)
  have hu : Tendsto u atTop (nhdsWithin 0 (Ioi 0)) :=
    hu₀.comp (tendsto_add_atTop_nat K)
  suffices hsuff : Tendsto (fun k : ℕ => ‖(u k)⁻¹ • (P (f + u k • h) - f) - h‖) atTop (nhds 0) by
    rw [← tendsto_add_atTop_iff_nat K]
    exact hsuff
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k => hK (k + K) (Nat.le_add_left K k)
  have hu_zero : Tendsto u atTop (nhds 0) :=
    tendsto_nhds_of_tendsto_nhdsWithin hu
  have hcoord : ∀ k : ℕ, ∀ᵐ s ∂μ, ∀ n : ℕ,
      ⟪P (f + u k • h) s, b n⟫_ℝ =
        if ⟪f s, b n⟫_ℝ + u k * ⟪h s, b n⟫_ℝ < 0 then 0 else ⟪f s, b n⟫_ℝ + u k * ⟪h s, b n⟫_ℝ := by
    intro k
    rw [ae_all_iff]
    intro n
    have h72 := (proposition_7_2 b (metricProj_mem (bochnerPosCone_nonempty b)
      (isClosed_bochnerPosCone b) (convex_bochnerPosCone b) (f + u k • h))).1 rfl n
    filter_upwards [h72, Lp.coeFn_add f (u k • h), Lp.coeFn_smul (u k) h] with s hs hadd hsmul
    rw [hs, hadd, Pi.add_apply, hsmul, Pi.smul_apply, inner_add_left, real_inner_smul_left]
  have hcoord_all : ∀ᵐ s ∂μ, ∀ k n : ℕ,
      ⟪P (f + u k • h) s, b n⟫_ℝ =
        if ⟪f s, b n⟫_ℝ + u k * ⟪h s, b n⟫_ℝ < 0 then 0 else ⟪f s, b n⟫_ℝ + u k * ⟪h s, b n⟫_ℝ :=
    ae_all_iff.2 hcoord
  have hf_pos_all : ∀ᵐ s ∂μ, ∀ n : ℕ, 0 < ⟪f s, b n⟫_ℝ := ae_all_iff.2 hf.2
  have hq_ae : ∀ k : ℕ, ∀ᵐ s ∂μ,
      ((u k)⁻¹ • (P (f + u k • h) - f) - h) s =
        (u k)⁻¹ • (P (f + u k • h) s - f s) - h s := by
    intro k
    filter_upwards [Lp.coeFn_sub ((u k)⁻¹ • (P (f + u k • h) - f)) h,
      Lp.coeFn_smul (u k)⁻¹ (P (f + u k • h) - f),
      Lp.coeFn_sub (P (f + u k • h)) f] with s h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply]
  rw [← ae_all_iff] at hq_ae
  have hslope_le : ∀ {uk x v : ℝ}, 0 < uk → 0 < x →
      (uk⁻¹ * ((if x + uk * v < 0 then 0 else x + uk * v) - x) - v) ^ 2 ≤ 4 * v ^ 2 := by
    intro uk x v huk hx
    split_ifs with hlt
    · have hv_neg : v < 0 := by nlinarith
      have hbound : |v| * uk ≥ x := by
        rw [abs_of_neg hv_neg]
        nlinarith
      have h1 : |uk⁻¹ * (0 - x)| ≤ |v| := by
        rw [abs_mul, abs_of_pos (inv_pos.2 huk), zero_sub, abs_neg, abs_of_pos hx]
        exact (inv_mul_le_iff₀ huk).2 (by linarith)
      have h2 : |uk⁻¹ * (0 - x) - v| ≤ 2 * |v| :=
        (abs_sub _ _).trans (by linarith)
      calc (uk⁻¹ * (0 - x) - v) ^ 2 = |uk⁻¹ * (0 - x) - v| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |v|) ^ 2 := by gcongr
        _ = 4 * v ^ 2 := by rw [mul_pow, sq_abs]; ring
    · have hcancel : uk⁻¹ * (x + uk * v - x) - v = 0 := by
        field_simp [ne_of_gt huk]
        ring
      rw [hcancel, sq, zero_mul]
      positivity
  have hdom : ∀ k : ℕ, ∀ᵐ s ∂μ,
      ‖‖((u k)⁻¹ • (P (f + u k • h) - f) - h) s‖ ^ 2‖ ≤ 4 * ‖h s‖ ^ 2 := by
    intro k
    filter_upwards [hcoord_all, hf_pos_all, hq_ae] with s hc hfp hq
    rw [Real.norm_of_nonneg (sq_nonneg _), hq k, ← real_inner_self_eq_norm_sq,
      ← b.tsum_inner_mul_inner]
    have hsum_h : Summable fun n : ℕ => 4 * ⟪h s, b n⟫_ℝ ^ 2 := by
      have h0 : Summable fun n : ℕ => ⟪h s, b n⟫_ℝ * ⟪h s, b n⟫_ℝ := by
        simpa [real_inner_comm] using b.summable_inner_mul_inner (h s) (h s)
      simpa [sq] using h0.mul_left 4
    have htsum_h : ∑' n : ℕ, 4 * ⟪h s, b n⟫_ℝ ^ 2 = 4 * ‖h s‖ ^ 2 := by
      rw [tsum_mul_left, ← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner (h s) (h s)]
      congr 1
      exact tsum_congr fun n => by rw [sq, ← real_inner_comm (h s) (b n)]
    rw [← htsum_h]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ hsum_h
    · rw [real_inner_comm _ (b n), inner_sub_left, real_inner_smul_left, inner_sub_left, hc k n,
        ← sq]
      exact hslope_le (hu_pos k) (hfp n)
    · refine (b.summable_inner_mul_inner ((u k)⁻¹ • (P (f + u k • h) s - f s) - h s)
        ((u k)⁻¹ • (P (f + u k • h) s - f s) - h s)).congr fun n => ?_
      rw [real_inner_comm (b n)]
  have hlim_ae : ∀ᵐ s ∂μ,
      Tendsto (fun k : ℕ => ‖((u k)⁻¹ • (P (f + u k • h) - f) - h) s‖ ^ 2) atTop (nhds 0) := by
    filter_upwards [hcoord_all, hf_pos_all, hq_ae] with s hc hfp hq
    have hsum_h : Summable fun n : ℕ => 4 * ⟪h s, b n⟫_ℝ ^ 2 := by
      have h0 : Summable fun n : ℕ => ⟪h s, b n⟫_ℝ * ⟪h s, b n⟫_ℝ := by
        simpa [real_inner_comm] using b.summable_inner_mul_inner (h s) (h s)
      simpa [sq] using h0.mul_left 4
    have heq_tsum : ∀ k : ℕ,
        ‖((u k)⁻¹ • (P (f + u k • h) - f) - h) s‖ ^ 2 =
          ∑' n : ℕ,
            ((u k)⁻¹ * (⟪P (f + u k • h) s, b n⟫_ℝ - ⟪f s, b n⟫_ℝ) - ⟪h s, b n⟫_ℝ) ^ 2 := by
      intro k
      rw [hq k, ← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner]
      refine tsum_congr fun n => ?_
      rw [real_inner_comm _ (b n), inner_sub_left, real_inner_smul_left, inner_sub_left, sq]
    simp_rw [heq_tsum]
    have hzero_tsum : (∑' _ : ℕ, (0 : ℝ)) = 0 := tsum_zero
    rw [← hzero_tsum]
    refine tendsto_tsum_of_dominated_convergence hsum_h (fun n => ?_) ?_
    · have hlim_lin : Tendsto (fun k : ℕ => ⟪f s, b n⟫_ℝ + u k * ⟪h s, b n⟫_ℝ)
          atTop (nhds ⟪f s, b n⟫_ℝ) := by
        simpa using tendsto_const_nhds.add (hu_zero.mul tendsto_const_nhds)
      have hev_pos : ∀ᶠ k : ℕ in atTop, 0 < ⟪f s, b n⟫_ℝ + u k * ⟪h s, b n⟫_ℝ :=
        hlim_lin.eventually (lt_mem_nhds (hfp n))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_pos] with k hk
      rw [hc k n, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.2 hk.le))]
      have hcancel :
          (u k)⁻¹ * (⟪f s, b n⟫_ℝ + u k * ⟪h s, b n⟫_ℝ - ⟪f s, b n⟫_ℝ) - ⟪h s, b n⟫_ℝ = 0 := by
        field_simp [ne_of_gt (hu_pos k)]
        ring
      rw [hcancel, sq, zero_mul]
    · filter_upwards with k n
      rw [Real.norm_of_nonneg (sq_nonneg _), hc k n]
      exact hslope_le (hu_pos k) (hfp n)
  have hint_bound : Integrable (fun s => 4 * ‖h s‖ ^ 2) μ := by
    have h0 : Integrable (fun s => ⟪h s, h s⟫_ℝ) μ := L2.integrable_inner h h
    simpa [real_inner_self_eq_norm_sq] using h0.const_mul 4
  have hmeas_seq : ∀ k : ℕ,
      AEStronglyMeasurable (fun s => ‖((u k)⁻¹ • (P (f + u k • h) - f) - h) s‖ ^ 2) μ := by
    intro k
    exact ((Lp.aestronglyMeasurable _).norm).pow 2
  have hint_tendsto := tendsto_integral_of_dominated_convergence
    (fun s => 4 * ‖h s‖ ^ 2) hmeas_seq hint_bound hdom hlim_ae
  simp only [integral_zero] at hint_tendsto
  have hsq_tendsto :
      Tendsto (fun k : ℕ => ‖(u k)⁻¹ • (P (f + u k • h) - f) - h‖ ^ 2) atTop (nhds 0) := by
    simpa [lp2_norm_sq_eq_integral] using hint_tendsto
  have hsqrt := hsq_tendsto.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k => ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Proposition 7.3(iii)** (differentiability on `K^+`):
`P_K` is Gateaux directionally differentiable on `bochnerPosConeInt b`. -/
theorem proposition_7_3_iii [IsProbabilityMeasure μ] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) :
    IsGateauxDirDifferentiableOn
      (metricProj (bochnerPosCone b) (bochnerPosCone_nonempty b)
        (isClosed_bochnerPosCone b) (convex_bochnerPosCone b))
      (bochnerPosConeInt (μ := μ) b) :=
  fun _ hf _ hh => ⟨_, proposition_7_3_iii_at b hf hh⟩

end PointwisePositiveCone

/-! ### Subsection 7.4: Constant Orthonormal System and Expectation Projection -/

section ConstantOrthonormalSystem

variable {S : Type*} [MeasurableSpace S] (μ : Measure S)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Subsection 7.4**: The constant simple function `1_S ⊗ b_n` in `Lp H 2 μ`. -/
@[expose] noncomputable def constBasisLp [IsFiniteMeasure μ] (b : HilbertBasis ℕ ℝ H)
    (n : ℕ) : Lp H 2 μ :=
  Lp.const 2 μ (b n)

lemma constBasisLp_def [IsFiniteMeasure μ] (b : HilbertBasis ℕ ℝ H) (n : ℕ) :
    constBasisLp μ b n = Lp.const 2 μ (b n) :=
  rfl

@[simp]
theorem constBasisLp_apply [IsFiniteMeasure μ] (b : HilbertBasis ℕ ℝ H) (n : ℕ) :
    constBasisLp μ b n = Lp.const 2 μ (b n) :=
  rfl

/-- **Proposition 7.4(i)**: `{1_S ⊗ b_n}` is an orthonormal system in `Lp H 2 μ` when `μ` is a
probability measure. -/
theorem orthonormal_constBasisLp [IsProbabilityMeasure μ] (b : HilbertBasis ℕ ℝ H) :
    Orthonormal ℝ (constBasisLp μ b) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [lp2_real_inner_eq_integral]
  have hcongr : (fun s => ⟪constBasisLp μ b n s, constBasisLp μ b m s⟫_ℝ) =ᵐ[μ]
      fun _ => ⟪b n, b m⟫_ℝ := by
    filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (b n),
      Lp.coeFn_const (p := 2) (μ := μ) (b m)] with s hsn hsm
    rw [constBasisLp_apply, constBasisLp_apply, hsn, hsm]
    rfl
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  exact orthonormal_iff_ite.1 b.orthonormal n m

/-- **Proposition 7.4(ii)**: When `(S, μ)` admits a measurable event `A` with `0 < μ A < 1`
(generalizing `μ A = 1/2`), the closed linear span of `{1_S ⊗ b_n}` is a proper subspace of
`Lp H 2 μ`. -/
theorem topologicalClosure_span_constBasisLp_ne_top [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ H) (hnontriv : ∃ A : Set S, MeasurableSet A ∧ 0 < μ A ∧ μ A < 1) :
    (Submodule.span ℝ (Set.range (constBasisLp μ b))).topologicalClosure ≠ ⊤ := by
  classical
  rcases hnontriv with ⟨A, hA, hμA_pos, hμA_lt⟩
  have hμA_real_pos : 0 < μ.real A := ENNReal.toReal_pos hμA_pos.ne' (measure_ne_top μ A)
  have hμAc_real : μ.real Aᶜ = 1 - μ.real A := by
    rw [Measure.real, prob_compl_eq_one_sub hA,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    rfl
  have hμA_real_lt : μ.real A < 1 := by
    rw [Measure.real, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ A) ENNReal.one_ne_top).2 hμA_lt
  have hμAc_real_pos : 0 < μ.real Aᶜ := by linarith
  set f : Lp H 2 μ :=
    μ.real Aᶜ • indicatorConstLp 2 hA (measure_ne_top μ A) (b 0) -
      μ.real A • indicatorConstLp 2 hA.compl (measure_ne_top μ Aᶜ) (b 0)
  have hf_ae : (f : S → H) =ᵐ[μ] fun s => if s ∈ A then μ.real Aᶜ • b 0 else (-μ.real A) • b 0 := by
    filter_upwards [Lp.coeFn_sub (μ.real Aᶜ • indicatorConstLp 2 hA (measure_ne_top μ A) (b 0))
        (μ.real A • indicatorConstLp 2 hA.compl (measure_ne_top μ Aᶜ) (b 0)),
      Lp.coeFn_smul (μ.real Aᶜ) (indicatorConstLp 2 hA (measure_ne_top μ A) (b 0)),
      Lp.coeFn_smul (μ.real A) (indicatorConstLp 2 hA.compl (measure_ne_top μ Aᶜ) (b 0)),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := measure_ne_top μ A) (c := b 0),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA.compl)
        (hμs := measure_ne_top μ Aᶜ) (c := b 0)] with s hsub hs1 hs2 h1 h2
    rw [hsub, Pi.sub_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply, h1, h2]
    by_cases hsA : s ∈ A
    · rw [ite_eq_left_iff.mpr (fun h => absurd hsA h), indicator_of_mem hsA,
        indicator_of_notMem (Set.notMem_compl_iff.2 hsA), smul_zero, sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hsA), indicator_of_notMem hsA,
        indicator_of_mem hsA, smul_zero, zero_sub, neg_smul]
  have hf_norm_sq : ‖f‖ ^ 2 = μ.real A * μ.real Aᶜ := by
    rw [lp2_norm_sq_eq_integral]
    have hcongr : (fun s => ‖f s‖ ^ 2) =ᵐ[μ]
        fun s =>
          A.indicator (fun _ => μ.real Aᶜ ^ 2) s + Aᶜ.indicator (fun _ => μ.real A ^ 2) s := by
      filter_upwards [hf_ae] with s hs
      rw [hs]
      by_cases hsA : s ∈ A
      · simp [hsA, norm_smul, Real.norm_of_nonneg hμAc_real_pos.le, b.orthonormal.1 0]
      · simp [hsA, norm_smul, Real.norm_of_nonneg hμA_real_pos.le, b.orthonormal.1 0]
    rw [integral_congr_ae hcongr,
      integral_add
        (IntegrableOn.integrable_indicator
          (integrableOn_const (measure_ne_top μ A) eNorm_ne_top) hA)
        (IntegrableOn.integrable_indicator
          (integrableOn_const (measure_ne_top μ Aᶜ) eNorm_ne_top) hA.compl),
      integral_indicator hA, integral_indicator hA.compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    have hsum_meas : μ.real A + μ.real Aᶜ = 1 := by linarith
    calc μ.real A * μ.real Aᶜ ^ 2 + μ.real Aᶜ * μ.real A ^ 2
        = μ.real A * μ.real Aᶜ * (μ.real Aᶜ + μ.real A) := by ring
      _ = μ.real A * μ.real Aᶜ := by rw [add_comm, hsum_meas, mul_one]
  have horth_basis : ∀ m : ℕ, ⟪f, constBasisLp μ b m⟫_ℝ = 0 := by
    intro m
    rw [lp2_real_inner_eq_integral]
    have hcongr : (fun s => ⟪f s, constBasisLp μ b m s⟫_ℝ) =ᵐ[μ]
        fun s => A.indicator (fun _ => μ.real Aᶜ * ⟪b 0, b m⟫_ℝ) s +
          Aᶜ.indicator (fun _ => -μ.real A * ⟪b 0, b m⟫_ℝ) s := by
      filter_upwards [hf_ae, Lp.coeFn_const (p := 2) (μ := μ) (b m)] with s hfs hcs
      rw [hfs, constBasisLp_apply, hcs, Function.const_apply]
      by_cases hsA : s ∈ A
      · simp [hsA, real_inner_smul_left]
      · simp [hsA, real_inner_smul_left]
    rw [integral_congr_ae hcongr,
      integral_add
        (IntegrableOn.integrable_indicator
          (integrableOn_const (measure_ne_top μ A) eNorm_ne_top) hA)
        (IntegrableOn.integrable_indicator
          (integrableOn_const (measure_ne_top μ Aᶜ) eNorm_ne_top) hA.compl),
      integral_indicator hA, integral_indicator hA.compl,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    ring
  have horth_closure : ∀ v ∈ (Submodule.span ℝ (Set.range (constBasisLp μ b))).topologicalClosure,
      ⟪f, v⟫_ℝ = 0 := by
    intro v hv
    have hclosed : IsClosed {w : Lp H 2 μ | ⟪f, w⟫_ℝ = 0} :=
      isClosed_singleton.preimage (continuous_const.inner continuous_id)
    let Korth : Submodule ℝ (Lp H 2 μ) :=
      { carrier := {w : Lp H 2 μ | ⟪f, w⟫_ℝ = 0}
        zero_mem' := inner_zero_right f
        add_mem' := fun {x y} hx hy => by
          simp only [mem_ofPred_eq, inner_add_right] at hx hy ⊢
          rw [hx, hy, add_zero]
        smul_mem' := fun c {x} hx => by
          simp only [mem_ofPred_eq, real_inner_smul_right] at hx ⊢
          rw [hx, mul_zero] }
    have hspan : Submodule.span ℝ (Set.range (constBasisLp μ b)) ≤ Korth := by
      rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact horth_basis m
    exact hclosed.closure_subset_iff.2 hspan hv
  intro htop
  have hff : ⟪f, f⟫_ℝ = 0 := horth_closure f (htop ▸ Submodule.mem_top)
  rw [real_inner_self_eq_norm_sq, hf_norm_sq] at hff
  exact (mul_pos hμA_real_pos hμAc_real_pos).ne' hff

/-- **Proposition 7.4(ii)** (non-basis formulation): `{1_S ⊗ b_n}` is not a Hilbert basis of
`Lp H 2 μ`. -/
theorem not_exists_hilbertBasis_constBasisLp [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ H) (hnontriv : ∃ A : Set S, MeasurableSet A ∧ 0 < μ A ∧ μ A < 1) :
    ¬ ∃ hb : HilbertBasis ℕ ℝ (Lp H 2 μ), ⇑hb = constBasisLp μ b := by
  rintro ⟨hb, hhb⟩
  have hdense := hb.dense_span
  rw [hhb] at hdense
  exact topologicalClosure_span_constBasisLp_ne_top μ b hnontriv hdense

/-- **Subsection 7.4**: Bochner expectation `E(f) = ∫_S f(t) dμ(t) ∈ H` for `f ∈ Lp H 2 μ`. -/
@[expose] noncomputable def bochnerExpectation (f : Lp H 2 μ) : H :=
  ∫ s, f s ∂μ

lemma bochnerExpectation_def (f : Lp H 2 μ) :
    bochnerExpectation μ f = ∫ s, f s ∂μ :=
  rfl

/-- **Subsection 7.4**: The closed linear subspace `D ⊆ Lp H 2 μ` spanned by `{1_S ⊗ b_n}`. -/
@[expose] noncomputable def constBasisSubspace [IsFiniteMeasure μ]
    (b : HilbertBasis ℕ ℝ H) : Submodule ℝ (Lp H 2 μ) :=
  (Submodule.span ℝ (Set.range (constBasisLp μ b))).topologicalClosure

lemma constBasisSubspace_def [IsFiniteMeasure μ] (b : HilbertBasis ℕ ℝ H) :
    constBasisSubspace μ b = (Submodule.span ℝ (Set.range (constBasisLp μ b))).topologicalClosure :=
  rfl

lemma constBasisSubspace_nonempty [IsFiniteMeasure μ] (b : HilbertBasis ℕ ℝ H) :
    ((constBasisSubspace μ b : Set (Lp H 2 μ))).Nonempty :=
  ⟨0, (constBasisSubspace μ b).zero_mem⟩

lemma isClosed_constBasisSubspace [IsFiniteMeasure μ] (b : HilbertBasis ℕ ℝ H) :
    IsClosed ((constBasisSubspace μ b : Set (Lp H 2 μ))) :=
  Submodule.isClosed_topologicalClosure _

lemma convex_constBasisSubspace [IsFiniteMeasure μ] (b : HilbertBasis ℕ ℝ H) :
    Convex ℝ ((constBasisSubspace μ b : Set (Lp H 2 μ))) :=
  (constBasisSubspace μ b).convex

private lemma constBasisSubspace_eq_range_const [IsProbabilityMeasure μ] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) :
    constBasisSubspace μ b = LinearMap.range (Lp.constₗ 2 μ ℝ : H →ₗ[ℝ] Lp H 2 μ) := by
  apply le_antisymm
  · have hclosed : IsClosed ((LinearMap.range (Lp.constₗ 2 μ ℝ : H →ₗ[ℝ] Lp H 2 μ) :
        Submodule ℝ (Lp H 2 μ)) : Set (Lp H 2 μ)) := by
      have hiso : Isometry (Lp.constL 2 μ ℝ : H →L[ℝ] Lp H 2 μ) := by
        rw [AddMonoidHomClass.isometry_iff_norm]
        intro x
        have hnorm_sq : ‖Lp.constL 2 μ ℝ x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [lp2_norm_sq_eq_integral]
          have hcongr : (fun s => ‖(Lp.const 2 μ x) s‖ ^ 2) =ᵐ[μ] fun _ => ‖x‖ ^ 2 := by
            filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) x] with s hs
            rw [hs, Function.const_apply]
          change ∫ s, ‖(Lp.const 2 μ x) s‖ ^ 2 ∂μ = ‖x‖ ^ 2
          rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
        nlinarith [norm_nonneg (Lp.constL 2 μ ℝ x), norm_nonneg x]
      exact hiso.isUniformInducing.isComplete_range.isClosed
    rw [constBasisSubspace_def]
    refine hclosed.closure_subset_iff.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨b n, (constBasisLp_apply μ b n).symm⟩
  · rintro _ ⟨c, rfl⟩
    have hsum : HasSum (fun n : ℕ => b.repr c n • constBasisLp μ b n) (Lp.const 2 μ c) := by
      have hmap := (b.hasSum_repr c).map (Lp.constL 2 μ ℝ) (Lp.constL 2 μ ℝ).continuous
      have heq : (fun i : ℕ => (Lp.constL 2 μ ℝ) (b.repr c i • b i)) =
          fun n : ℕ => b.repr c n • constBasisLp μ b n := by
        ext n
        rw [ContinuousLinearMap.map_smul]
        rfl
      have hmap' : HasSum (fun i : ℕ => (Lp.constL 2 μ ℝ) (b.repr c i • b i))
          ((Lp.constL 2 μ ℝ) c) := hmap
      rwa [heq] at hmap'
    refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma bochnerExpectation_add [IsProbabilityMeasure μ] (f g : Lp H 2 μ) :
    bochnerExpectation μ (f + g) = bochnerExpectation μ f + bochnerExpectation μ g := by
  simp only [bochnerExpectation_def]
  rw [integral_congr_ae (Lp.coeFn_add f g)]
  exact integral_add ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two)

private lemma bochnerExpectation_smul (c : ℝ) (f : Lp H 2 μ) :
    bochnerExpectation μ (c • f) = c • bochnerExpectation μ f := by
  simp only [bochnerExpectation_def]
  rw [integral_congr_ae (Lp.coeFn_smul c f)]
  exact integral_smul c (f : S → H)

/-- **Theorem 7.1**: For every `f ∈ Lp H 2 μ`,
`P_D(f) = 1_S ⊗ E(f) = ∑_{n=0}^∞ ⟪E(f), b_n⟫_ℝ • (1_S ⊗ b_n)
  = ∑_{n=0}^∞ ⟪1_S ⊗ E(f), 1_S ⊗ b_n⟫_{L_2} • (1_S ⊗ b_n)`. -/
theorem theorem_7_1 [IsProbabilityMeasure μ] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (f : Lp H 2 μ) :
    metricProj (constBasisSubspace μ b : Set (Lp H 2 μ))
        (constBasisSubspace_nonempty μ b) (isClosed_constBasisSubspace μ b)
        (convex_constBasisSubspace μ b) f = Lp.const 2 μ (bochnerExpectation μ f) ∧
      HasSum (fun n : ℕ => ⟪bochnerExpectation μ f, b n⟫_ℝ • constBasisLp μ b n)
        (metricProj (constBasisSubspace μ b : Set (Lp H 2 μ))
          (constBasisSubspace_nonempty μ b) (isClosed_constBasisSubspace μ b)
          (convex_constBasisSubspace μ b) f) ∧
      HasSum (fun n : ℕ => ⟪Lp.const 2 μ (bochnerExpectation μ f), constBasisLp μ b n⟫_ℝ •
          constBasisLp μ b n)
        (metricProj (constBasisSubspace μ b : Set (Lp H 2 μ))
          (constBasisSubspace_nonempty μ b) (isClosed_constBasisSubspace μ b)
          (convex_constBasisSubspace μ b) f) := by
  have hmem : Lp.const 2 μ (bochnerExpectation μ f) ∈
      (constBasisSubspace μ b : Set (Lp H 2 μ)) := by
    rw [constBasisSubspace_eq_range_const μ b]
    exact ⟨bochnerExpectation μ f, rfl⟩
  have hproj : metricProj (constBasisSubspace μ b : Set (Lp H 2 μ))
      (constBasisSubspace_nonempty μ b) (isClosed_constBasisSubspace μ b)
      (convex_constBasisSubspace μ b) f = Lp.const 2 μ (bochnerExpectation μ f) := by
    symm
    rw [eq_metricProj_iff_inner_ge_zero (constBasisSubspace_nonempty μ b)
      (isClosed_constBasisSubspace μ b) (convex_constBasisSubspace μ b) hmem]
    intro g hg
    rw [constBasisSubspace_eq_range_const μ b] at hg
    rcases hg with ⟨c, rfl⟩
    have hdiff : Lp.const 2 μ (bochnerExpectation μ f) - Lp.constₗ 2 μ ℝ c =
        Lp.const 2 μ (bochnerExpectation μ f - c) :=
      map_sub (Lp.constₗ 2 μ ℝ) (bochnerExpectation μ f) c
    rw [hdiff, lp2_real_inner_eq_integral]
    have hcongr :
        (fun s => ⟪(f - Lp.const 2 μ (bochnerExpectation μ f)) s,
          (Lp.const 2 μ (bochnerExpectation μ f - c)) s⟫_ℝ) =ᵐ[μ]
        fun s => ⟪bochnerExpectation μ f - c, f s - bochnerExpectation μ f⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub f (Lp.const 2 μ (bochnerExpectation μ f)),
        Lp.coeFn_const (p := 2) (μ := μ) (bochnerExpectation μ f),
        Lp.coeFn_const (p := 2) (μ := μ) (bochnerExpectation μ f - c)] with s hsub hc1 hc2
      rw [hsub, Pi.sub_apply, hc1, hc2, Function.const_apply, Function.const_apply,
        real_inner_comm]
    have hint_sub : Integrable (fun s => f s - bochnerExpectation μ f) μ :=
      ((Lp.memLp f).integrable one_le_two).sub (integrable_const (bochnerExpectation μ f))
    have hint_comm :
        ∫ s, ⟪bochnerExpectation μ f - c, f s - bochnerExpectation μ f⟫_ℝ ∂μ =
          ⟪bochnerExpectation μ f - c, ∫ s, f s - bochnerExpectation μ f ∂μ⟫_ℝ :=
      (innerSL ℝ (bochnerExpectation μ f - c)).integral_comp_comm hint_sub
    rw [integral_congr_ae hcongr, hint_comm,
      integral_sub ((Lp.memLp f).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    simp [bochnerExpectation_def]
  have hsum1 : HasSum (fun n : ℕ => ⟪bochnerExpectation μ f, b n⟫_ℝ • constBasisLp μ b n)
      (Lp.const 2 μ (bochnerExpectation μ f)) := by
    have hrepr := (b.hasSum_repr (bochnerExpectation μ f)).map
      (Lp.constL 2 μ ℝ) (Lp.constL 2 μ ℝ).continuous
    have heq : (fun i : ℕ => (Lp.constL 2 μ ℝ) ((b.repr (bochnerExpectation μ f)) i • b i)) =
        fun n : ℕ => ⟪bochnerExpectation μ f, b n⟫_ℝ • constBasisLp μ b n := by
      ext n
      rw [ContinuousLinearMap.map_smul, b.repr_apply_apply, real_inner_comm]
      rfl
    have hrepr' : HasSum
        (fun i : ℕ => (Lp.constL 2 μ ℝ) ((b.repr (bochnerExpectation μ f)) i • b i))
        ((Lp.constL 2 μ ℝ) (bochnerExpectation μ f)) := hrepr
    rwa [heq] at hrepr'
  have hsum2 : HasSum (fun n : ℕ => ⟪Lp.const 2 μ (bochnerExpectation μ f), constBasisLp μ b n⟫_ℝ •
      constBasisLp μ b n) (Lp.const 2 μ (bochnerExpectation μ f)) := by
    convert hsum1 using 1
    ext n
    rw [lp2_real_inner_eq_integral]
    have hcongr :
        (fun s => ⟪(Lp.const 2 μ (bochnerExpectation μ f)) s, constBasisLp μ b n s⟫_ℝ) =ᵐ[μ]
        fun _ => ⟪bochnerExpectation μ f, b n⟫_ℝ := by
      filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (bochnerExpectation μ f),
        Lp.coeFn_const (p := 2) (μ := μ) (b n)] with s hs1 hs2
      rw [constBasisLp_apply, hs1, hs2]
      rfl
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  rw [hproj]
  exact ⟨rfl, hsum1, hsum2⟩

/-- **Theorem 7.2**: For all `f, h ∈ Lp H 2 μ` with `h ≠ 0`, `P'_D(f)(h) = 1_S ⊗ E(h)`. -/
theorem theorem_7_2 [IsProbabilityMeasure μ] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (f h : Lp H 2 μ) (_hh : h ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (constBasisSubspace μ b : Set (Lp H 2 μ))
        (constBasisSubspace_nonempty μ b) (isClosed_constBasisSubspace μ b)
        (convex_constBasisSubspace μ b)) f h
      (Lp.const 2 μ (bochnerExpectation μ h)) := by
  refine hasGateauxDirDerivAt_of_eventually_eq (Filter.Eventually.of_forall fun t => ?_)
  rw [(theorem_7_1 μ b (f + t • h)).1, (theorem_7_1 μ b f).1,
    bochnerExpectation_add, bochnerExpectation_smul]
  have hlin : Lp.const 2 μ (bochnerExpectation μ f + t • bochnerExpectation μ h) -
      Lp.const 2 μ (bochnerExpectation μ f) =
      t • Lp.const 2 μ (bochnerExpectation μ h) := by
    change Lp.constₗ 2 μ ℝ (bochnerExpectation μ f + t • bochnerExpectation μ h) -
        Lp.constₗ 2 μ ℝ (bochnerExpectation μ f) =
        t • Lp.constₗ 2 μ ℝ (bochnerExpectation μ h)
    rw [map_add, map_smul, add_sub_cancel_left]
  exact hlin

/-- **Theorem 7.2** (differentiability on `Lp H 2 μ`): `P_D` is Gateaux directionally
differentiable everywhere on `Lp H 2 μ`. -/
theorem theorem_7_2_diffOn [IsProbabilityMeasure μ] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) :
    IsGateauxDirDifferentiableOn
      (metricProj (constBasisSubspace μ b : Set (Lp H 2 μ))
        (constBasisSubspace_nonempty μ b) (isClosed_constBasisSubspace μ b)
        (convex_constBasisSubspace μ b)) Set.univ :=
  fun f _ h hh => ⟨_, theorem_7_2 μ b f h hh⟩

end ConstantOrthonormalSystem

end Papers.arxiv_2310_16254
