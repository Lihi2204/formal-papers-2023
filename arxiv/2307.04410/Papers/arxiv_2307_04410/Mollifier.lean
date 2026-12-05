module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.HolderMollifier
public import Papers.arxiv_2307_04410.Defs

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Radial Mollification and Differential Commutation on $\mathbb{T}^3$

Defines radial mollifiers `IsRadialMollifier`, the canonical normalized bump `canonicalMollifier`,
the periodized kernel `periodizedKernel`, and periodic convolution `periodicMollify` on
$\mathbb{T}^3$, establishing $C^\infty$ smoothness, weak-gradient commutation $\nabla u_\varepsilon
= (\nabla u)_\varepsilon$, and preservation of the solenoidal property.

## Source correspondence

* Section 2.1 (`main.tex`, lines 378–408):
  * Friedrichs radial mollifier and periodic convolution $f_\varepsilon$: `IsRadialMollifier`,
    `canonicalMollifier`, `periodizedKernel`, `periodicMollify`.
  * Smoothness and divergence-free preservation: `isSmoothTorus_periodicMollify`,
    `isSmoothDivFree_periodicMollify`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Convolution

/-! ### 1. Radial Mollifiers and Periodized Kernels on $\mathbb{T}^3$ -/

/-- A smooth, nonnegative, unit-mass, compactly supported radial mollifier $\rho$ on
$\mathbb{R}^3$ with $\mathrm{supp}(\rho) \subseteq B(0, 1)$. -/
def IsRadialMollifier (ρ : Vec3 → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧
  (∀ x : Vec3, 0 ≤ ρ x) ∧
  (∀ x : Vec3, 1 ≤ ‖x‖ → ρ x = 0) ∧
  (∫ x : Vec3, ρ x = 1) ∧
  (∀ x y : Vec3, ‖x‖ = ‖y‖ → ρ x = ρ y)

/-- Definitional unfolding of `IsRadialMollifier`. -/
theorem isRadialMollifier_iff {ρ : Vec3 → ℝ} :
    IsRadialMollifier ρ ↔
      ContDiff ℝ ∞ ρ ∧ (∀ x : Vec3, 0 ≤ ρ x) ∧ (∀ x : Vec3, 1 ≤ ‖x‖ → ρ x = 0) ∧
        (∫ x : Vec3, ρ x = 1) ∧ (∀ x y : Vec3, ‖x‖ = ‖y‖ → ρ x = ρ y) := by rfl

namespace IsRadialMollifier

theorem contDiff {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) : ContDiff ℝ ∞ ρ := hρ.1
theorem continuous {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) : Continuous ρ := hρ.1.continuous
theorem nonneg {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) (x : Vec3) : 0 ≤ ρ x := hρ.2.1 x

theorem eq_zero_of_one_le_norm {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {x : Vec3}
    (hx : 1 ≤ ‖x‖) : ρ x = 0 := hρ.2.2.1 x hx

theorem integral_eq_one {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) : ∫ x : Vec3, ρ x = 1 :=
  hρ.2.2.2.1

theorem radial {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {x y : Vec3} (hxy : ‖x‖ = ‖y‖) :
    ρ x = ρ y := hρ.2.2.2.2 x y hxy

theorem even {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) (x : Vec3) : ρ (-x) = ρ x :=
  hρ.radial (norm_neg x)

theorem hasCompactSupport {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) : HasCompactSupport ρ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦
    Metric.mem_closedBall.2 (by
      rw [dist_zero_right]
      by_contra! hgt
      exact hx (hρ.eq_zero_of_one_le_norm hgt.le))

theorem integrable {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) : Integrable ρ volume :=
  hρ.continuous.integrable_of_hasCompactSupport hρ.hasCompactSupport

end IsRadialMollifier

/-- Canonical radial mollifier on $\mathbb{R}^3$ provided by
`MeasureTheory.normalizedRadialBump`. -/
def canonicalMollifier : Vec3 → ℝ := MeasureTheory.normalizedRadialBump

/-- `canonicalMollifier` is a valid radial mollifier. -/
theorem isRadialMollifier_canonicalMollifier : IsRadialMollifier canonicalMollifier := by
  refine ⟨MeasureTheory.contDiff_normalizedRadialBump,
    MeasureTheory.normalizedRadialBump_nonneg,
    fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm,
    MeasureTheory.integral_normalizedRadialBump, fun x y hxy ↦ ?_⟩
  simp [canonicalMollifier, MeasureTheory.normalizedRadialBump_apply,
    MeasureTheory.radialSmoothBump_apply, hxy]

/-- Periodized mollifier kernel $K_\varepsilon(z) = \rho_\varepsilon(\mathrm{principalLift}(z))$
on $\mathbb{T}^3$ ($\varepsilon \in (0, 1]$). -/
def periodizedKernel (ρ : Vec3 → ℝ) (ε : ℝ) (z : Torus3) : ℝ :=
  MeasureTheory.rescaledMollifier ρ ε (principalLift z)

/-- Pointwise evaluation of `periodizedKernel`. -/
@[simp]
theorem periodizedKernel_apply (ρ : Vec3 → ℝ) (ε : ℝ) (z : Torus3) :
    periodizedKernel ρ ε z = MeasureTheory.rescaledMollifier ρ ε (principalLift z) := by rfl

/-- Nonnegativity of `periodizedKernel`. -/
theorem periodizedKernel_nonneg {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (z : Torus3) : 0 ≤ periodizedKernel ρ ε z :=
  MeasureTheory.rescaledMollifier_nonneg hε hρ.nonneg (principalLift z)

/-- Inside `‖y‖ < π`, `periodizedKernel ρ ε (toTorus3 y) = rescaledMollifier ρ ε y`. -/
theorem periodizedKernel_toTorus3_of_norm_lt_pi (ρ : Vec3 → ℝ) (ε : ℝ) {y : Vec3}
    (hy : ‖y‖ < Real.pi) :
    periodizedKernel ρ ε (toTorus3 y) = MeasureTheory.rescaledMollifier ρ ε y := by
  rw [periodizedKernel_apply, principalLift_toTorus3_of_norm_lt_pi hy]

private lemma periodizedKernel_eq_zero_of_not_mem_image {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {z : Torus3}
    (hz : z ∉ toTorus3 '' Metric.closedBall (0 : Vec3) 1) :
    periodizedKernel ρ ε z = 0 := by
  have hgt : 1 < ‖principalLift z‖ := by
    by_contra! hle
    exact hz ⟨principalLift z, Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hle),
      toTorus3_principalLift z⟩
  rw [periodizedKernel_apply]
  exact MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
    (fun _ ↦ hρ.eq_zero_of_one_le_norm) (hε1.trans hgt.le)

/-- Measurability of the principal box `(-π, π]^3` in `Vec3`. -/
theorem measurableSet_principalBox :
    MeasurableSet {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioc (-Real.pi) Real.pi} := by
  have heq : {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioc (-Real.pi) Real.pi} =
      ⋂ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioc (-Real.pi) Real.pi := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- Any point outside `(-π, π]^3` has `Real.pi ≤ ‖x‖` (and hence `1 < ‖x‖`). -/
theorem pi_le_norm_of_not_mem_principalBox {x : Vec3}
    (hx : ¬ ∀ i : Fin 3, x i ∈ Set.Ioc (-Real.pi) Real.pi) :
    Real.pi ≤ ‖x‖ := by
  push Not at hx
  rcases hx with ⟨i, hi⟩
  rw [Set.mem_Ioc] at hi
  push Not at hi
  have hpi : Real.pi ≤ |x i| := by
    by_cases hle : -Real.pi < x i
    · have hgt : Real.pi < x i := hi hle
      rw [abs_of_pos (lt_trans Real.pi_pos hgt)]
      exact hgt.le
    · push Not at hle
      rw [abs_of_nonpos (hle.trans (neg_nonpos.mpr Real.pi_pos.le))]
      linarith
  exact hpi.trans (PiLp.norm_apply_le x i)

/-- For $\varepsilon \in (0, 1]$, `periodizedKernel ρ ε` is $C^\infty(\mathbb{T}^3)$. -/
theorem isSmoothTorus_periodizedKernel {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsSmoothTorus (periodizedKernel ρ ε) := by
  rw [isSmoothTorus_iff]
  refine contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_
  let K : Set Torus3 := toTorus3 '' Metric.closedBall (0 : Vec3) 1
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall (0 : Vec3) 1).image continuous_toTorus3).isClosed
  by_cases hx₀ : toTorus3 x₀ ∈ K
  · rcases hx₀ with ⟨y₀, hy₀, hy₀_eq⟩
    have hy₀_norm : ‖y₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₀
    let k : Vec3 := x₀ - y₀
    have hk_tor : toTorus3 k = 0 := by simp [k, map_sub, hy₀_eq]
    have hsm : ContDiff ℝ ∞ fun x : Vec3 ↦ MeasureTheory.rescaledMollifier ρ ε (x - k) :=
      (MeasureTheory.contDiff_rescaledMollifier ε hρ.contDiff).comp
        (contDiff_id.sub contDiff_const)
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    have hlt_pi : ‖x - k‖ < Real.pi := by
      have h1 : x - k = y₀ + (x - x₀) := by simp only [k]; abel
      rw [h1]
      have h2 : ‖y₀ + (x - x₀)‖ ≤ ‖y₀‖ + ‖x - x₀‖ := norm_add_le _ _
      have hx' : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      linarith [Real.two_le_pi]
    have hto : toTorus3 x = toTorus3 (x - k) := by
      calc toTorus3 x = toTorus3 ((x - k) + k) := by rw [sub_add_cancel]
        _ = toTorus3 (x - k) + toTorus3 k := map_add _ _ _
        _ = toTorus3 (x - k) := by rw [hk_tor, add_zero]
    rw [periodicLift_apply, hto, periodizedKernel_toTorus3_of_norm_lt_pi _ _ hlt_pi]
  · have hopen : IsOpen (toTorus3 ⁻¹' K)ᶜ := (hK_closed.preimage continuous_toTorus3).isOpen_compl
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx₀] with x hx
    rw [periodicLift_apply]
    exact periodizedKernel_eq_zero_of_not_mem_image hρ hε0 hε1 hx

/-- Evenness of `periodizedKernel` when $0 < \varepsilon \le 1$. -/
theorem periodizedKernel_neg {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (z : Torus3) :
    periodizedKernel ρ ε (-z) = periodizedKernel ρ ε z := by
  let K : Set Torus3 := toTorus3 '' Metric.closedBall (0 : Vec3) 1
  by_cases hz : z ∈ K
  · rcases hz with ⟨y, hy, rfl⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hlt : ‖y‖ < Real.pi := lt_of_le_of_lt hy_norm (by linarith [Real.two_le_pi])
    have hneg_lt : ‖-y‖ < Real.pi := by simpa [norm_neg] using hlt
    rw [← map_neg toTorus3 y, periodizedKernel_toTorus3_of_norm_lt_pi _ _ hneg_lt,
      periodizedKernel_toTorus3_of_norm_lt_pi _ _ hlt, MeasureTheory.rescaledMollifier_apply,
      MeasureTheory.rescaledMollifier_apply, smul_neg, hρ.even]
  · have hneg_not : -z ∉ K := by
      rintro ⟨y, hy, hy_eq⟩
      refine hz ⟨-y, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hy
      · rw [map_neg, hy_eq, neg_neg]
    rw [periodizedKernel_eq_zero_of_not_mem_image hρ hε0 hε1 hneg_not,
      periodizedKernel_eq_zero_of_not_mem_image hρ hε0 hε1 hz]

/-- Total integral $\int_{\mathbb{T}^3} K_\varepsilon(z)\,\mathrm{d}\mu_T(z) = 1$. -/
theorem integral_periodizedKernel {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ z, periodizedKernel ρ ε z ∂μT = 1 := by
  rw [integral_μT_eq_setIntegral_box _ (fun _ ↦ -Real.pi)]
  simp_rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let Q : Set Vec3 := {x : Vec3 | ∀ i, x i ∈ Set.Ioc (-Real.pi) Real.pi}
  have hQ_eq : ∀ x ∈ Q,
      periodizedKernel ρ ε (toTorus3 x) = MeasureTheory.rescaledMollifier ρ ε x := fun x hx ↦ by
    rw [periodizedKernel_apply, principalLift_toTorus3_of_mem_box hx]
  rw [setIntegral_congr_fun measurableSet_principalBox hQ_eq]
  have hcompl : ∀ x ∉ Q, MeasureTheory.rescaledMollifier ρ ε x = 0 := fun x hx ↦
    MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0 (fun _ ↦ hρ.eq_zero_of_one_le_norm)
      (hε1.trans (le_trans (by linarith [Real.two_le_pi]) (pi_le_norm_of_not_mem_principalBox hx)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    MeasureTheory.integral_rescaledMollifier hε0, hρ.integral_eq_one]

/-! ### 2. Periodic Mollification, Smoothness, and Derivative Commutation -/

/-- Periodic radial mollification $u_\varepsilon(z) = \int_{\mathbb{R}^3} \rho_\varepsilon(y)\,
u(z - \mathrm{toTorus3}(y))\,\mathrm{d}y$ on $\mathbb{T}^3$. -/
def periodicMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Vec3 → ℝ) (ε : ℝ) (u : Torus3 → F) (z : Torus3) : F :=
  ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y • u (z - toTorus3 y)

/-- Pointwise unfolding of `periodicMollify`. -/
theorem periodicMollify_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Vec3 → ℝ) (ε : ℝ) (u : Torus3 → F) (z : Torus3) :
    periodicMollify ρ ε u z =
      ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y • u (z - toTorus3 y) := by rfl

/-- `periodicMollify` agrees with the Euclidean convolution on `periodicLift u`. -/
theorem periodicLift_periodicMollify_eq_convolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : Vec3 → ℝ) (ε : ℝ) (u : Torus3 → F) (x : Vec3) :
    periodicLift (periodicMollify ρ ε u) x =
      (MeasureTheory.rescaledMollifier ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        periodicLift u) x := by
  rw [periodicLift_apply, periodicMollify_apply, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [ContinuousLinearMap.lsmul_apply, periodicLift_apply, map_sub]

/-- `periodicMollify` equals the $\mathbb{T}^3$ Haar convolution with `periodizedKernel`. -/
theorem periodicMollify_eq_torusIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (u : Torus3 → F) (z : Torus3) :
    periodicMollify ρ ε u z = ∫ w : Torus3, periodizedKernel ρ ε w • u (z - w) ∂μT := by
  rw [periodicMollify_apply, integral_μT_eq_setIntegral_box _ (fun _ ↦ -Real.pi)]
  simp_rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let Q : Set Vec3 := {x : Vec3 | ∀ i, x i ∈ Set.Ioc (-Real.pi) Real.pi}
  have hQ_eq : ∀ y ∈ Q,
      periodizedKernel ρ ε (toTorus3 y) • u (z - toTorus3 y) =
        MeasureTheory.rescaledMollifier ρ ε y • u (z - toTorus3 y) := fun y hy ↦ by
    rw [periodizedKernel_apply, principalLift_toTorus3_of_mem_box hy]
  rw [setIntegral_congr_fun measurableSet_principalBox hQ_eq]
  have hcompl : ∀ y ∉ Q, MeasureTheory.rescaledMollifier ρ ε y • u (z - toTorus3 y) = 0 :=
    fun y hy ↦ by
      rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
        (fun _ ↦ hρ.eq_zero_of_one_le_norm) (hε1.trans (le_trans (by linarith [Real.two_le_pi])
          (pi_le_norm_of_not_mem_principalBox hy))), zero_smul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm

/-- `periodicMollify` agrees with `MeasureTheory.convolution` against `periodizedKernel` on `μT`. -/
theorem periodicMollify_eq_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (u : Torus3 → F) :
    periodicMollify ρ ε u =
      periodizedKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μT] u := by
  ext z
  rw [periodicMollify_eq_torusIntegral hρ hε0 hε1 u z, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]

/-- Symmetric form `u_ε(z) = ∫ K_ε(z - w) • u(w) dμT(w)`. -/
theorem periodicMollify_eq_torusIntegral_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (u : Torus3 → F) (z : Torus3) :
    periodicMollify ρ ε u z = ∫ w : Torus3, periodizedKernel ρ ε (z - w) • u w ∂μT := by
  rw [periodicMollify_eq_torusIntegral hρ hε0 hε1 u z]
  simpa using (integral_sub_left_eq_self (fun w : Torus3 ↦ periodizedKernel ρ ε w • u (z - w))
    μT z).symm

/-- Periodic lift of any $L^1(\mu_T)$ field is locally integrable on $\mathbb{R}^3$. -/
theorem locallyIntegrable_periodicLift_of_memLp_one {F : Type*} [NormedAddCommGroup F]
    {u : Torus3 → F} (hu : MemLp u 1 μT) :
    LocallyIntegrable (periodicLift u) volume := by
  rw [locallyIntegrable_iff]
  intro s hs_compact
  obtain ⟨R, hR⟩ := hs_compact.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt (R / (2 * Real.pi))
  let L : ℝ := 2 * Real.pi
  let box : (Fin 3 → ℤ) → Set Vec3 :=
    fun k ↦ {x : Vec3 | ∀ i, x i ∈ Set.Ioc (L * (k i : ℝ)) (L * (k i : ℝ) + L)}
  let idx : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ) - 1) (N : ℤ)
  have hs_sub : s ⊆ ⋃ k ∈ idx, box k := fun x hx ↦ by
    have hxb : dist x 0 ≤ R := by simpa [Metric.mem_closedBall] using hR hx
    rw [dist_zero_right] at hxb
    have hL : 0 < L := by positivity
    let k : Fin 3 → ℤ := fun i ↦ ⌈x i / L⌉ - 1
    refine Set.mem_biUnion (x := k) (Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦ ?_)) ?_
    · rw [Finset.mem_Icc]
      have hcoord : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hxb
      dsimp only [L] at hL ⊢
      rw [abs_le] at hcoord
      have hdiv1 : -(R / (2 * Real.pi)) ≤ x i / (2 * Real.pi) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith) hL.le
      have hdiv2 : x i / (2 * Real.pi) ≤ R / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hcoord.2 hL.le
      have h1 : -(N : ℝ) < x i / (2 * Real.pi) := by linarith
      have h2 : x i / (2 * Real.pi) < (N : ℝ) := by linarith
      dsimp only [k, L]
      constructor
      · have hceil : (-(N : ℤ) : ℤ) ≤ ⌈x i / (2 * Real.pi)⌉ :=
          Int.le_ceil_iff.2 (by push_cast; linarith)
        omega
      · have hceil : ⌈x i / (2 * Real.pi)⌉ ≤ (N : ℤ) :=
          Int.ceil_le.2 (by push_cast; exact h2.le)
        omega
    · intro i
      rw [Set.mem_Ioc]
      have hc1 : (k i : ℝ) < x i / L := by
        dsimp [k]; push_cast; linarith [Int.ceil_lt_add_one (x i / L)]
      have hc2 : x i / L ≤ (k i : ℝ) + 1 := by
        dsimp [k]; push_cast; linarith [Int.le_ceil (x i / L)]
      constructor
      · linarith [(lt_div_iff₀ hL).1 hc1]
      · have := (div_le_iff₀ hL).1 hc2; linarith
  have hbox_int (k : Fin 3 → ℤ) : IntegrableOn (periodicLift u) (box k) volume := by
    have hmap : Measure.map toTorus3 (volume.restrict (box k)) = μT := by
      refine Measure.ext fun t ht ↦ ?_
      have hind1 : ∫⁻ x in box k, (toTorus3 ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
          volume (box k ∩ toTorus3 ⁻¹' t) := by
        rw [setLIntegral_indicator (ht.preimage continuous_toTorus3.measurable),
          setLIntegral_one, Set.inter_comm]
      have hind2 : ∫⁻ z, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μT = μT t := by
        rw [lintegral_indicator ht, setLIntegral_one]
      rw [Measure.map_apply continuous_toTorus3.measurable ht,
        Measure.restrict_apply (ht.preimage continuous_toTorus3.measurable), Set.inter_comm,
        ← hind1, ← hind2]
      dsimp only [box, L]
      have hind_eq : (toTorus3 ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
          fun x ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (toTorus3 x) := by
        ext x; by_cases hx : toTorus3 x ∈ t <;> simp [hx]
      rw [hind_eq]
      exact (lintegral_μT_eq_setLIntegral_box (t.indicator fun _ ↦ (1 : ℝ≥0∞))
        (fun i ↦ (2 * Real.pi) * (k i : ℝ))).symm
    have hqmp : QuasiMeasurePreserving toTorus3 (volume.restrict (box k)) μT :=
      ⟨continuous_toTorus3.aemeasurable, hmap.absolutelyContinuous⟩
    have haesm : AEStronglyMeasurable (periodicLift u) (volume.restrict (box k)) := by
      rw [show periodicLift u = u ∘ toTorus3 from funext (periodicLift_apply u)]
      exact hu.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [ofReal_norm]
    have hlin : ∫⁻ x in box k, ‖periodicLift u x‖ₑ = ∫⁻ z, ‖u z‖ₑ ∂μT := by
      dsimp only [box, L]
      simp_rw [periodicLift_apply]
      exact (lintegral_μT_eq_setLIntegral_box (fun z ↦ ‖u z‖ₑ)
        (fun i ↦ (2 * Real.pi) * (k i : ℝ))).symm
    rw [hlin, ← eLpNorm_one_eq_lintegral_eNorm]
    · exact hu.eLpNorm_lt_top
    · exact hu.aestronglyMeasurable
  exact (integrableOn_finset_iUnion.2 fun k _ ↦ hbox_int k).mono_set hs_sub

/-- For any $u \in L^1(\mu_T)$ and $\varepsilon > 0$, `periodicMollify ρ ε u` is smooth on
$\mathbb{T}^3$. -/
theorem isSmoothTorus_periodicMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε : 0 < ε)
    {u : Torus3 → F} (hu : MemLp u 1 μT) :
    IsSmoothTorus (periodicMollify ρ ε u) := by
  rw [isSmoothTorus_iff]
  have heq : periodicLift (periodicMollify ρ ε u) =
      MeasureTheory.rescaledMollifier ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        periodicLift u :=
    funext (periodicLift_periodicMollify_eq_convolution ρ ε u)
  rw [heq]
  exact (MeasureTheory.hasCompactSupport_rescaledMollifier hε
      (fun _ ↦ hρ.eq_zero_of_one_le_norm)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    (MeasureTheory.contDiff_rescaledMollifier (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) ε hρ.contDiff)
    (locallyIntegrable_periodicLift_of_memLp_one hu)

/-- Integrability of `y ↦ rescaledMollifier ρ ε y • u (z - toTorus3 y)` when `u ∈ L¹(μT)`. -/
theorem integrable_rescaledMollifier_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε : 0 < ε)
    {u : Torus3 → F} (hu : MemLp u 1 μT) (z : Torus3) :
    Integrable (fun y : Vec3 ↦ MeasureTheory.rescaledMollifier ρ ε y • u (z - toTorus3 y))
      volume := by
  obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
  have hcs := MeasureTheory.hasCompactSupport_rescaledMollifier hε
    (fun _ ↦ hρ.eq_zero_of_one_le_norm)
  have hcont : Continuous (MeasureTheory.rescaledMollifier ρ ε) :=
    (MeasureTheory.contDiff_rescaledMollifier ε hρ.contDiff).continuous
  have hconv := hcs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hcont
    (locallyIntegrable_periodicLift_of_memLp_one hu) x
  refine hconv.integrable.congr (Eventually.of_forall fun y ↦ ?_)
  simp [ContinuousLinearMap.lsmul_apply, periodicLift_apply, map_sub]

/-- Continuous linear maps commute with `periodicMollify`. -/
theorem periodicMollify_comp_clm {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    (L : F₁ →L[ℝ] F₂) {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε : 0 < ε)
    {u : Torus3 → F₁} (hu : MemLp u 1 μT) (z : Torus3) :
    L (periodicMollify ρ ε u z) = periodicMollify ρ ε (fun w ↦ L (u w)) z := by
  rw [periodicMollify_apply, periodicMollify_apply]
  rw [← L.integral_comp_comm (integrable_rescaledMollifier_smul_sub hρ hε hu z)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ L.map_smul _ _)

/-- Linearity of `periodicMollify` in `u`. -/
theorem periodicMollify_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : Torus3 → F}
    (hu₁ : MemLp u₁ 1 μT) (hu₂ : MemLp u₂ 1 μT) (z : Torus3) :
    periodicMollify ρ ε (fun w ↦ u₁ w + u₂ w) z =
      periodicMollify ρ ε u₁ z + periodicMollify ρ ε u₂ z := by
  simp only [periodicMollify_apply, smul_add]
  exact integral_add (integrable_rescaledMollifier_smul_sub hρ hε hu₁ z)
    (integrable_rescaledMollifier_smul_sub hρ hε hu₂ z)

theorem periodicMollify_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : Torus3 → F}
    (hu₁ : MemLp u₁ 1 μT) (hu₂ : MemLp u₂ 1 μT) (z : Torus3) :
    periodicMollify ρ ε (fun w ↦ u₁ w - u₂ w) z =
      periodicMollify ρ ε u₁ z - periodicMollify ρ ε u₂ z := by
  simp only [periodicMollify_apply, smul_sub]
  exact integral_sub (integrable_rescaledMollifier_smul_sub hρ hε hu₁ z)
    (integrable_rescaledMollifier_smul_sub hρ hε hu₂ z)

theorem periodicMollify_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Vec3 → ℝ) (ε c : ℝ) (u : Torus3 → F) (z : Torus3) :
    periodicMollify ρ ε (fun w ↦ c • u w) z = c • periodicMollify ρ ε u z := by
  simp only [periodicMollify_apply, smul_comm _ c, integral_smul]

theorem periodicMollify_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε : 0 < ε) (c : F) (z : Torus3) :
    periodicMollify ρ ε (fun _ ↦ c) z = c := by
  rw [periodicMollify_apply, integral_smul_const, MeasureTheory.integral_rescaledMollifier hε,
    hρ.integral_eq_one, one_smul]

/-- Spatial partial derivative of `periodicMollify` moves onto the rescaled kernel. -/
theorem torusPartialDeriv_periodicMollify_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε : 0 < ε) {u : Torus3 → F} (hu : MemLp u 1 μT) (j : Fin 3) (z : Torus3) :
    torusPartialDeriv j (periodicMollify ρ ε u) z =
      ∫ y : Vec3, fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y (EuclideanSpace.single j 1) •
        u (z - toTorus3 y) := by
  obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
  rw [torusPartialDeriv_periodicLift]
  have heq : periodicLift (periodicMollify ρ ε u) =
      MeasureTheory.rescaledMollifier ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        periodicLift u :=
    funext (periodicLift_periodicMollify_eq_convolution ρ ε u)
  rw [heq]
  have hcs0 := MeasureTheory.hasCompactSupport_rescaledMollifier hε
    (fun _ ↦ hρ.eq_zero_of_one_le_norm)
  have hc1 : ContDiff ℝ 1 (MeasureTheory.rescaledMollifier ρ ε) :=
    MeasureTheory.contDiff_rescaledMollifier ε (hρ.contDiff.of_le (WithTop.coe_le_coe.2 le_top))
  have hhd := hcs0.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hc1
    (locallyIntegrable_periodicLift_of_memLp_one hu) x
  rw [hhd.fderiv, convolution_def]
  simp only [periodicLift_apply, map_sub]
  let eval : (Vec3 →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j 1)
  have hint : Integrable (fun y : Vec3 ↦
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL Vec3
        (fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y) (u (toTorus3 x - toTorus3 y)))
      volume := by
    have hcs := hcs0.fderiv ℝ
    have hcont := hc1.continuous_fderiv one_ne_zero
    have hconv := hcs.convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL Vec3) hcont
      (locallyIntegrable_periodicLift_of_memLp_one hu) x
    exact hconv.integrable.congr
      (Eventually.of_forall fun y ↦ by simp [periodicLift_apply, map_sub])
  change eval (∫ t : Vec3,
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL Vec3
      (fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) t) (u (toTorus3 x - toTorus3 t))) = _
  rw [← eval.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [eval]

/-- Spatial partial derivative of `periodicMollify` as a torus integral against
$\partial_j K_\varepsilon$. -/
theorem torusPartialDeriv_periodicMollify_eq_torusIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : Torus3 → F} (hu : MemLp u 1 μT) (j : Fin 3)
    (z : Torus3) :
    torusPartialDeriv j (periodicMollify ρ ε u) z =
      ∫ w : Torus3, torusPartialDeriv j (periodizedKernel ρ ε) w • u (z - w) ∂μT := by
  rw [torusPartialDeriv_periodicMollify_eq_integral hρ hε0 hu j z,
    integral_μT_eq_setIntegral_box _ (fun _ ↦ -Real.pi)]
  simp_rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let Q : Set Vec3 := {x : Vec3 | ∀ i, x i ∈ Set.Ioc (-Real.pi) Real.pi}
  have hQ_eq : ∀ y ∈ Q,
      torusPartialDeriv j (periodizedKernel ρ ε) (toTorus3 y) • u (z - toTorus3 y) =
        fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y (EuclideanSpace.single j 1) •
          u (z - toTorus3 y) := fun y hy ↦ by
    rw [torusPartialDeriv_periodicLift]
    congr 2
    by_cases hlt : ‖y‖ < Real.pi
    · have hev : periodicLift (periodizedKernel ρ ε) =ᶠ[𝓝 y]
          MeasureTheory.rescaledMollifier ρ ε := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
        rw [periodicLift_apply, periodizedKernel_toTorus3_of_norm_lt_pi _ _ hw]
      exact hev.fderiv_eq
    · push Not at hlt
      have hgt1 : 1 < ‖y‖ := lt_of_lt_of_le (by linarith [Real.two_le_pi]) hlt
      have hev1 : MeasureTheory.rescaledMollifier ρ ε =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt1] with w hw
        exact MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
          (fun _ ↦ hρ.eq_zero_of_one_le_norm) (hε1.trans hw.le)
      let K : Set Torus3 := toTorus3 '' Metric.closedBall (0 : Vec3) 1
      have hK_closed : IsClosed K :=
        ((isCompact_closedBall (0 : Vec3) 1).image continuous_toTorus3).isClosed
      have hyK : toTorus3 y ∉ K := by
        rintro ⟨w, hw, hw_eq⟩
        have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hw_lt : ‖w‖ < Real.pi := lt_of_le_of_lt hw_norm (by linarith [Real.two_le_pi])
        have hbox : principalLift (toTorus3 y) = y := principalLift_toTorus3_of_mem_box hy
        have hw_eq' : principalLift (toTorus3 w) = w := principalLift_toTorus3_of_norm_lt_pi hw_lt
        rw [hw_eq, hbox] at hw_eq'
        rw [hw_eq'] at hlt
        linarith [Real.two_le_pi]
      have hopen : IsOpen (toTorus3 ⁻¹' K)ᶜ := (hK_closed.preimage continuous_toTorus3).isOpen_compl
      have hev2 : periodicLift (periodizedKernel ρ ε) =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds hyK] with w hw
        rw [periodicLift_apply]
        exact periodizedKernel_eq_zero_of_not_mem_image hρ hε0 hε1 hw
      rw [hev1.fderiv_eq, hev2.fderiv_eq]
  rw [setIntegral_congr_fun measurableSet_principalBox hQ_eq]
  have hcompl : ∀ y ∉ Q,
      fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y (EuclideanSpace.single j 1) •
        u (z - toTorus3 y) = 0 := fun y hy ↦ by
    have hgt : 1 < ‖y‖ :=
      lt_of_lt_of_le (by linarith [Real.two_le_pi]) (pi_le_norm_of_not_mem_principalBox hy)
    have hev : MeasureTheory.rescaledMollifier ρ ε =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
      exact MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
        (fun _ ↦ hρ.eq_zero_of_one_le_norm) (hε1.trans hw.le)
    rw [hev.fderiv_eq]
    simp
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm

/-- For fields with weak gradient `HasTorusWeakGrad u G`, spatial derivatives commute with
mollification: $\nabla(u_\varepsilon) = (\nabla u)_\varepsilon$. -/
theorem torusSpatialGrad_periodicMollify_eq_periodicMollify {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : Torus3 → Vec3}
    {G : Torus3 → Mat3} (hG : HasTorusWeakGrad u G) (z : Torus3) :
    torusSpatialGrad (periodicMollify ρ ε u) z = periodicMollify ρ ε G z := by
  ext ⟨i, j⟩
  have hcoord_mol : (fun w ↦ periodicMollify ρ ε u w i) =
      periodicMollify ρ ε (fun w ↦ u w i) :=
    funext fun w ↦ periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hρ hε0
      hG.memLp_left w
  have hui : MemLp (fun w ↦ u w i) 1 μT :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG.memLp_left
  rw [torusSpatialGrad_apply, hcoord_mol, torusPartialDeriv_periodicMollify_eq_torusIntegral
    hρ hε0 hε1 hui j z]
  rw [periodicMollify_eq_torusIntegral_sub hρ hε0 hε1 G z]
  have heval : (∫ w : Torus3, periodizedKernel ρ ε (z - w) • G w ∂μT) (i, j) =
      ∫ w : Torus3, periodizedKernel ρ ε (z - w) * G w (i, j) ∂μT := by
    let proj : Mat3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (i, j)
    have hint : Integrable (fun w : Torus3 ↦ periodizedKernel ρ ε (z - w) • G w) μT := by
      have hK := (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
      obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hK.continuousOn
      refine ((hG.memLp_right.integrable le_rfl).norm.const_mul M).mono' ?_ ?_
      · exact (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hG.aestronglyMeasurable_right
      · refine Eventually.of_forall fun w ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM (z - w) (Set.mem_univ _)) (norm_nonneg _)
    change proj (∫ w : Torus3, periodizedKernel ρ ε (z - w) • G w ∂μT) = _
    rw [← proj.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [proj, smul_eq_mul]
  rw [heval]
  let ψ : Torus3 → ℝ := fun w ↦ periodizedKernel ρ ε (z - w)
  have hψ_smooth : IsSmoothTorus ψ := by
    rw [isSmoothTorus_iff]
    have hfun : periodicLift ψ =
        fun x ↦ periodicLift (periodizedKernel ρ ε) (principalLift z - x) := by
      ext x
      simp only [ψ, periodicLift_apply, map_sub, toTorus3_principalLift]
    rw [hfun]
    exact (isSmoothTorus_iff.1 (isSmoothTorus_periodizedKernel hρ hε0 hε1)).comp
      (contDiff_const.sub contDiff_id)
  have hψ_deriv (w : Torus3) :
      torusPartialDeriv j ψ w = - torusPartialDeriv j (periodizedKernel ρ ε) (z - w) := by
    obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = w := ⟨principalLift w, toTorus3_principalLift w⟩
    obtain ⟨xz, rfl⟩ : ∃ xz : Vec3, toTorus3 xz = z := ⟨principalLift z, toTorus3_principalLift z⟩
    rw [torusPartialDeriv_periodicLift, ← map_sub toTorus3 xz x, torusPartialDeriv_periodicLift]
    have hfun : periodicLift ψ =
        periodicLift (periodizedKernel ρ ε) ∘ fun y : Vec3 ↦ xz - y := by
      ext y; simp only [Function.comp_def, ψ, periodicLift_apply, map_sub]
    rw [hfun]
    have hsm := (isSmoothTorus_iff.1 (isSmoothTorus_periodizedKernel hρ hε0 hε1)).differentiable
      (by simp)
    have hd := (hsm (xz - x)).hasFDerivAt.comp x ((hasFDerivAt_const xz x).sub (hasFDerivAt_id x))
    rw [hd.fderiv]
    simp
  have hweak := hG.ibp ψ i j hψ_smooth
  simp_rw [hψ_deriv, mul_neg, integral_neg] at hweak
  have hsub_int := integral_sub_left_eq_self
    (fun w : Torus3 ↦ torusPartialDeriv j (periodizedKernel ρ ε) w * u (z - w) i) μT z
  calc ∫ w : Torus3, torusPartialDeriv j (periodizedKernel ρ ε) w • u (z - w) i ∂μT
      = ∫ w : Torus3, torusPartialDeriv j (periodizedKernel ρ ε) w * u (z - w) i ∂μT := rfl
    _ = ∫ w : Torus3, torusPartialDeriv j (periodizedKernel ρ ε) (z - w) * u w i ∂μT := by
        simpa [sub_sub_cancel] using hsub_int.symm
    _ = ∫ w : Torus3, u w i * torusPartialDeriv j (periodizedKernel ρ ε) (z - w) ∂μT :=
        integral_congr_ae (Eventually.of_forall fun w ↦ mul_comm _ _)
    _ = ∫ w : Torus3, G w (i, j) * ψ w ∂μT := by linarith
    _ = ∫ w : Torus3, ψ w * G w (i, j) ∂μT :=
        integral_congr_ae (Eventually.of_forall fun w ↦ mul_comm _ _)

/-- Periodic mollification of any $H$-field is smooth and divergence-free. -/
theorem isSmoothDivFree_periodicMollify {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : Torus3 → Vec3} (hu : MemDivFreeH u) :
    IsSmoothDivFree (periodicMollify ρ ε u) := by
  rw [isSmoothDivFree_iff]
  refine ⟨isSmoothTorus_periodicMollify hρ hε0 (hu.memLp.mono_exponent one_le_two), fun z ↦ ?_⟩
  let ψ : Torus3 → ℝ := fun w ↦ periodizedKernel ρ ε (z - w)
  have hψ_smooth : IsSmoothTorus ψ := by
    rw [isSmoothTorus_iff]
    have hfun : periodicLift ψ =
        fun x ↦ periodicLift (periodizedKernel ρ ε) (principalLift z - x) := by
      ext x; simp only [ψ, periodicLift_apply, map_sub, toTorus3_principalLift]
    rw [hfun]
    exact (isSmoothTorus_iff.1 (isSmoothTorus_periodizedKernel hρ hε0 hε1)).comp
      (contDiff_const.sub contDiff_id)
  have hψ_deriv (j : Fin 3) (w : Torus3) :
      torusPartialDeriv j ψ w = - torusPartialDeriv j (periodizedKernel ρ ε) (z - w) := by
    obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = w := ⟨principalLift w, toTorus3_principalLift w⟩
    obtain ⟨xz, rfl⟩ : ∃ xz : Vec3, toTorus3 xz = z := ⟨principalLift z, toTorus3_principalLift z⟩
    rw [torusPartialDeriv_periodicLift, ← map_sub toTorus3 xz x, torusPartialDeriv_periodicLift]
    have hfun : periodicLift ψ =
        periodicLift (periodizedKernel ρ ε) ∘ fun y : Vec3 ↦ xz - y := by
      ext y; simp only [Function.comp_def, ψ, periodicLift_apply, map_sub]
    rw [hfun]
    have hsm := (isSmoothTorus_iff.1 (isSmoothTorus_periodizedKernel hρ hε0 hε1)).differentiable
      (by simp)
    have hd := (hsm (xz - x)).hasFDerivAt.comp x ((hasFDerivAt_const xz x).sub (hasFDerivAt_id x))
    rw [hd.fderiv]
    simp
  have hgrad_sm : IsSmoothTorus (torusGrad ψ) := by
    rw [isSmoothTorus_iff]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
    refine contDiff_pi.2 fun j ↦ ?_
    have hcoord_eq : (fun x : Vec3 ↦ (periodicLift (torusGrad ψ) x) j) =
        periodicLift (torusPartialDeriv j ψ) := by
      ext x; rw [periodicLift_apply, torusGrad_apply, periodicLift_apply]
    rw [hcoord_eq]
    exact isSmoothTorus_iff.1 (hψ_smooth.partialDeriv j)
  let gLp : Lp Vec3 2 μT := (hgrad_sm.memLp 2).toLp (torusGrad ψ)
  have horth : ∀ f ∈ divFreeHSubmodule, ⟪f, gLp⟫_ℝ = 0 := by
    intro f hf
    have hcont : Continuous fun v : Lp Vec3 2 μT ↦ ⟪v, gLp⟫_ℝ :=
      continuous_id.inner continuous_const
    have hspan : ∀ v ∈ smoothDivFreeL2Submodule, ⟪v, gLp⟫_ℝ = 0 := by
      intro v hv
      rw [smoothDivFreeL2Submodule_def] at hv
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        rw [inner_add_left, ha, hb, add_zero]) (fun r a _ ha ↦ by
        rw [inner_smul_left, ha, mul_zero]) hv
      rintro v ⟨w, hw_div, hw_eq⟩
      rw [isSmoothDivFree_iff] at hw_div
      rw [L2.inner_def]
      have hae : (fun y ↦ ⟪v y, gLp y⟫_ℝ) =ᵐ[μT] fun y ↦ ⟪w y, torusGrad ψ y⟫_ℝ := by
        filter_upwards [hw_eq, (hgrad_sm.memLp 2).coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]
      rw [integral_congr_ae hae]
      have hdot (y : Torus3) : ⟪w y, torusGrad ψ y⟫_ℝ =
          ∑ j : Fin 3, w y j * torusPartialDeriv j ψ y := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [RCLike.inner_apply, mul_comm]
      simp_rw [hdot]
      rw [integral_finsetSum Finset.univ (f := fun j y ↦ w y j * torusPartialDeriv j ψ y)
        fun j _ ↦ ((hw_div.1.coord j).continuous.mul
          (hψ_smooth.partialDeriv j).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)]
      have hibp : (∑ j : Fin 3, ∫ y, w y j * torusPartialDeriv j ψ y ∂μT) =
          - ∫ y, torusDiv w y * ψ y ∂μT := by
        have h1 (j : Fin 3) := integral_mul_torusPartialDeriv (hw_div.1.coord j) hψ_smooth j
        simp_rw [h1, Finset.sum_neg_distrib]
        rw [← integral_finsetSum Finset.univ
          (f := fun j y ↦ torusPartialDeriv j (fun w' ↦ w w' j) y * ψ y)
          fun j _ ↦ (((hw_div.1.coord j).partialDeriv j).continuous.mul
            hψ_smooth.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [torusDiv_def, Finset.sum_mul]
      rw [hibp]
      have hzero : (fun y ↦ torusDiv w y * ψ y) = fun _ ↦ (0 : ℝ) := by
        ext y; simp [hw_div.2 y]
      rw [hzero, integral_zero, neg_zero]
    let K : Submodule ℝ (Lp Vec3 2 μT) :=
      { carrier := {v | ⟪v, gLp⟫_ℝ = 0}
        zero_mem' := inner_zero_left _
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [inner_add_left, ha, hb, add_zero]
        smul_mem' := fun r _ ha ↦ by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [real_inner_smul_left, ha, mul_zero] }
    have hK_le : divFreeHSubmodule ≤ K := by
      rw [divFreeHSubmodule_def]
      exact smoothDivFreeL2Submodule.topologicalClosure_minimal (fun v hv ↦ hspan v hv)
        (isClosed_singleton.preimage hcont)
    exact hK_le hf
  rcases memDivFreeH_iff.1 hu with ⟨hu2, hu_mem⟩
  have h0 := horth (hu2.toLp u) hu_mem
  rw [L2.inner_def] at h0
  have hae : (fun y ↦ ⟪(hu2.toLp u) y, gLp y⟫_ℝ) =ᵐ[μT] fun y ↦ ⟪u y, torusGrad ψ y⟫_ℝ := by
    filter_upwards [hu2.coeFn_toLp, (hgrad_sm.memLp 2).coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]
  rw [integral_congr_ae hae] at h0
  have hdiv : torusDiv (periodicMollify ρ ε u) z = - ∫ y, ⟪u y, torusGrad ψ y⟫_ℝ ∂μT := by
    rw [torusDiv_def]
    have hcomp (i : Fin 3) :
        torusPartialDeriv i (fun w ↦ periodicMollify ρ ε u w i) z =
          - ∫ y, torusPartialDeriv i ψ y * u y i ∂μT := by
      have hcoord_mol : (fun w ↦ periodicMollify ρ ε u w i) =
          periodicMollify ρ ε (fun w ↦ u w i) :=
        funext fun w ↦ periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hρ hε0
          (hu2.mono_exponent one_le_two) w
      have hui : MemLp (fun w ↦ u w i) 1 μT :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hu2.mono_exponent one_le_two)
      rw [hcoord_mol, torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hui i z]
      have hsub := integral_sub_left_eq_self
        (fun w : Torus3 ↦ torusPartialDeriv i (periodizedKernel ρ ε) w * u (z - w) i) μT z
      change ∫ w : Torus3, torusPartialDeriv i (periodizedKernel ρ ε) w * u (z - w) i ∂μT = _
      rw [← hsub]
      simp_rw [sub_sub_cancel, hψ_deriv i, neg_mul, integral_neg]
      rw [neg_neg]
    simp_rw [hcomp, Finset.sum_neg_distrib]
    congr 1
    rw [← integral_finsetSum Finset.univ (f := fun i y ↦ torusPartialDeriv i ψ y * u y i)
      fun i _ ↦ ?_]
    · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply]
    · have hint_i : Integrable (fun w ↦ u w i) μT :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
          (hu2.mono_exponent one_le_two)).integrable le_rfl
      have hbd := (hψ_smooth.partialDeriv i).continuous
      obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hbd.continuousOn
      refine (hint_i.norm.const_mul M).mono' ?_ ?_
      · exact (hbd.aestronglyMeasurable).mul hint_i.aestronglyMeasurable
      · refine Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM y (Set.mem_univ _)) (abs_nonneg _)
  rw [hdiv, h0, neg_zero]

end Papers.arxiv_2307_04410

end
