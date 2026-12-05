module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Shared Carriers, Home Gaussian, Admissible Velocities, and Function Spaces

Basic spaces and structural definitions for Pierre Magal's return-to-home commuting model
(`arXiv:2309.17030`):

- The planar spatial domain `R2 := EuclideanSpace ℝ (Fin 2)` and Banach spaces
  `L1R2 := L¹(R2)` and `LInfR2 := L^∞(R2)` (`Remark 2.2`).
- Positive cones `l1PosCone : ConvexCone ℝ L1R2` and `lInfPosCone : ConvexCone ℝ LInfR2`,
  and the continuous linear total-mass functional `l1Mass : L1R2 →L[ℝ] ℝ`.
- The Gaussian home-location density `homeGaussian σ` (`(2.3)`) with mass `1` and first moment `y`.
- Spatial divergence `divR2`, Assumption 3.3 (`IsAdmissibleVelocity`) on velocity fields
  `C : R2 → R2`, and the regularity class `IsC1W11` (`C¹(R2) ∩ W^{1,1}(R2)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Spatial domain, `L¹`/`L^∞` spaces, positive cones, and total mass -/

/-- Planar spatial domain `ℝ²` endowed with the Euclidean inner product and norm. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Real Lebesgue space `L¹(ℝ²)` (`Remark 2.2`). -/
abbrev L1R2 : Type := Lp ℝ 1 (volume : Measure R2)

/-- Real essentially bounded Lebesgue space `L^∞(ℝ²)`. -/
abbrev LInfR2 : Type := Lp ℝ ∞ (volume : Measure R2)

/-- The positive cone `L¹₊(ℝ²) = {u ∈ L¹(ℝ²) | 0 ≤ u}` as a convex cone. -/
def l1PosCone : ConvexCone ℝ L1R2 where
  carrier := {u : L1R2 | 0 ≤ u}
  smul_mem' c hc u hu := by
    rw [Set.mem_ofPred] at hu ⊢
    rw [← Lp.coeFn_nonneg] at hu ⊢
    filter_upwards [hu, Lp.coeFn_smul c u] with x hx hcx
    rw [hcx, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le hx
  add_mem' _ hu _ hv :=
    Set.mem_ofPred.mpr (add_nonneg (Set.mem_ofPred.mp hu) (Set.mem_ofPred.mp hv))

@[simp]
theorem mem_l1PosCone_iff (u : L1R2) : u ∈ l1PosCone ↔ 0 ≤ u := by
  simp [l1PosCone]

theorem mem_l1PosCone_coe_iff (u : L1R2) : u ∈ (l1PosCone : Set L1R2) ↔ 0 ≤ u := by
  simp [l1PosCone]

theorem isClosed_l1PosCone : IsClosed (l1PosCone : Set L1R2) := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  rw [show (l1PosCone : Set L1R2) = Ici 0 by ext u; simp]
  exact isClosed_Ici

/-- The positive cone `L^∞₊(ℝ²) = {φ ∈ L^∞(ℝ²) | 0 ≤ φ}` as a convex cone. -/
def lInfPosCone : ConvexCone ℝ LInfR2 where
  carrier := {φ : LInfR2 | 0 ≤ φ}
  smul_mem' c hc φ hφ := by
    rw [Set.mem_ofPred] at hφ ⊢
    rw [← Lp.coeFn_nonneg] at hφ ⊢
    filter_upwards [hφ, Lp.coeFn_smul c φ] with x hx hcx
    rw [hcx, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le hx
  add_mem' _ hφ _ hψ :=
    Set.mem_ofPred.mpr (add_nonneg (Set.mem_ofPred.mp hφ) (Set.mem_ofPred.mp hψ))

@[simp]
theorem mem_lInfPosCone_iff (φ : LInfR2) : φ ∈ lInfPosCone ↔ 0 ≤ φ := by
  simp [lInfPosCone]

theorem norm_l1_eq_integral (u : L1R2) : ‖u‖ = ∫ x : R2, ‖u x‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.memLp u).aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm (Lp.memLp u).aestronglyMeasurable]

/-- Total mass functional `u ↦ ∫ x, u x` on `L¹(ℝ²)`. -/
def l1Mass : L1R2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x : R2, u x
      map_add' := fun u v ↦ by
        calc ∫ x : R2, (u + v) x
            = ∫ x : R2, (u x + v x) := integral_congr_ae (Lp.coeFn_add u v)
          _ = (∫ x : R2, u x) + ∫ x : R2, v x :=
              integral_add (memLp_one_iff_integrable.mp (Lp.memLp u))
                (memLp_one_iff_integrable.mp (Lp.memLp v))
      map_smul' := fun c u ↦ by
        calc ∫ x : R2, (c • u) x
            = ∫ x : R2, c • u x := integral_congr_ae (Lp.coeFn_smul c u)
          _ = c • ∫ x : R2, u x := integral_smul c (u : R2 → ℝ) }
    1 fun u ↦ by
      rw [one_mul]
      change ‖∫ x : R2, u x‖ ≤ ‖u‖
      calc ‖∫ x : R2, u x‖ ≤ ∫ x : R2, ‖u x‖ := norm_integral_le_integral_norm _
        _ = ‖u‖ := (norm_l1_eq_integral u).symm

@[simp]
theorem l1Mass_apply (u : L1R2) : l1Mass u = ∫ x : R2, u x := (rfl)

theorem l1Mass_nonneg_of_mem {u : L1R2} (hu : u ∈ l1PosCone) : 0 ≤ l1Mass u := by
  rw [l1Mass_apply]
  exact integral_nonneg_of_ae ((Lp.coeFn_nonneg u).mpr (mem_l1PosCone_iff u |>.mp hu))

theorem l1Mass_eq_norm_of_mem {u : L1R2} (hu : u ∈ l1PosCone) : l1Mass u = ‖u‖ := by
  rw [l1Mass_apply, norm_l1_eq_integral u]
  refine integral_congr_ae (((Lp.coeFn_nonneg u).mpr (mem_l1PosCone_iff u |>.mp hu)).mono
    fun x hx ↦ ?_)
  exact (Real.norm_of_nonneg hx).symm

theorem norm_l1Mass_le : ‖l1Mass‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Section 2: Home Gaussian distribution `(2.3)` -/

/-- Home Gaussian density `g(x₁, x₂) = (2πσ²)⁻¹ exp(-(x₁² + x₂²) / (2σ²))` (`(2.3)`). -/
def homeGaussian (σ : ℝ) (x : R2) : ℝ :=
  (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)))

theorem homeGaussian_def (σ : ℝ) (x : R2) :
    homeGaussian σ x =
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-((x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) := (rfl)

private lemma r2_norm_sq_eq (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma r2_finrank : Module.finrank ℝ R2 = 2 := by
  rw [finrank_euclideanSpace_fin]

theorem homeGaussian_eq_heatKernel (σ : ℝ) (x : R2) :
    homeGaussian σ x = TauCeti.heatKernel (σ ^ 2 / 2) x := by
  have hfin : -(Module.finrank ℝ R2 : ℝ) / 2 = -1 := by
    rw [r2_finrank]
    norm_num
  have h1 : 4 * Real.pi * (σ ^ 2 / 2) = 2 * Real.pi * σ ^ 2 := by ring
  have h2 : 4 * (σ ^ 2 / 2) = 2 * σ ^ 2 := by ring
  rw [homeGaussian_def, TauCeti.heatKernel_apply, hfin, r2_norm_sq_eq, h1, h2,
    Real.rpow_neg_one, neg_div]

theorem homeGaussian_pos {σ : ℝ} (hσ : 0 < σ) (x : R2) : 0 < homeGaussian σ x := by
  rw [homeGaussian_eq_heatKernel]
  exact TauCeti.heatKernel_pos (by positivity) x

theorem homeGaussian_nonneg {σ : ℝ} (hσ : 0 < σ) (x : R2) : 0 ≤ homeGaussian σ x :=
  (homeGaussian_pos hσ x).le

theorem contDiff_homeGaussian (σ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (homeGaussian σ) := by
  have heq : homeGaussian σ = TauCeti.heatKernel (σ ^ 2 / 2) :=
    funext (homeGaussian_eq_heatKernel σ)
  rw [heq]
  exact TauCeti.contDiff_heatKernel (σ ^ 2 / 2)

theorem integrable_homeGaussian {σ : ℝ} (hσ : 0 < σ) : Integrable (homeGaussian σ) := by
  have heq : homeGaussian σ = TauCeti.heatKernel (σ ^ 2 / 2) :=
    funext (homeGaussian_eq_heatKernel σ)
  rw [heq]
  exact TauCeti.integrable_heatKernel (by positivity)

theorem memLp_homeGaussian {σ : ℝ} (hσ : 0 < σ) {p : ℝ≥0∞} :
    MemLp (homeGaussian σ) p volume := by
  have heq : homeGaussian σ = TauCeti.heatKernel (σ ^ 2 / 2) :=
    funext (homeGaussian_eq_heatKernel σ)
  rw [heq]
  exact TauCeti.memLp_heatKernel (by positivity)

@[simp]
theorem integral_homeGaussian_sub {σ : ℝ} (hσ : 0 < σ) (y : R2) :
    ∫ x : R2, homeGaussian σ (x - y) = 1 := by
  rw [integral_sub_right_eq_self (homeGaussian σ) y]
  simp_rw [homeGaussian_eq_heatKernel]
  exact TauCeti.integral_heatKernel (by positivity)

theorem integrable_homeGaussian_sub_smul {σ : ℝ} (hσ : 0 < σ) (y : R2) :
    Integrable fun x : R2 ↦ homeGaussian σ (x - y) • x := by
  have hshift :
      (fun x : R2 ↦ homeGaussian σ x • (x + y)) =
        fun x ↦ homeGaussian σ x • x + homeGaussian σ x • y := by
    ext x; simp [smul_add]
  have hint0 : Integrable fun x : R2 ↦ homeGaussian σ x • x := by
    have hnorm : Integrable fun x : R2 ↦ ‖x‖ ^ (1 : ℝ) * TauCeti.heatKernel (σ ^ 2 / 2) x :=
      TauCeti.integrable_norm_rpow_mul_heatKernel (by positivity) zero_le_one
    refine hnorm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((contDiff_homeGaussian σ (k := 1)).continuous.smul continuous_id).aestronglyMeasurable
    · rw [Real.rpow_one, norm_smul, Real.norm_of_nonneg (homeGaussian_nonneg hσ x),
        homeGaussian_eq_heatKernel, mul_comm]
  have hint_sum : Integrable fun x : R2 ↦ homeGaussian σ x • (x + y) := by
    rw [hshift]
    exact hint0.add ((integrable_homeGaussian hσ).smul_const y)
  simpa only [sub_add_cancel] using hint_sum.comp_sub_right y

/-- First moment of the translated home Gaussian (`Section 2`):
`∫ x, g(x - y) • x dx = y`. -/
@[simp]
theorem integral_homeGaussian_sub_smul {σ : ℝ} (hσ : 0 < σ) (y : R2) :
    ∫ x : R2, homeGaussian σ (x - y) • x = y := by
  rw [← integral_add_right_eq_self (fun x ↦ homeGaussian σ (x - y) • x) y]
  have h1 : (fun z : R2 ↦ homeGaussian σ (z + y - y) • (z + y)) =
      fun z ↦ homeGaussian σ z • z + homeGaussian σ z • y := by
    ext z; simp [add_sub_cancel_right, smul_add]
  have hint0 : Integrable fun z : R2 ↦ homeGaussian σ z • z := by
    have hnorm : Integrable fun x : R2 ↦ ‖x‖ ^ (1 : ℝ) * TauCeti.heatKernel (σ ^ 2 / 2) x :=
      TauCeti.integrable_norm_rpow_mul_heatKernel (by positivity) zero_le_one
    refine hnorm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((contDiff_homeGaussian σ (k := 1)).continuous.smul continuous_id).aestronglyMeasurable
    · rw [Real.rpow_one, norm_smul, Real.norm_of_nonneg (homeGaussian_nonneg hσ x),
        homeGaussian_eq_heatKernel, mul_comm]
  have hodd : ∫ z : R2, homeGaussian σ z • z = 0 := by
    have hneg : (∫ z : R2, homeGaussian σ (-z) • (-z)) = ∫ z : R2, homeGaussian σ z • z :=
      integral_neg_eq_self (fun z ↦ homeGaussian σ z • z) volume
    have heven : ∀ z : R2, homeGaussian σ (-z) = homeGaussian σ z := fun z ↦ by
      rw [homeGaussian_eq_heatKernel, TauCeti.heatKernel_neg, ← homeGaussian_eq_heatKernel]
    have hsign : (∫ z : R2, homeGaussian σ (-z) • (-z)) = - ∫ z : R2, homeGaussian σ z • z := by
      simp_rw [heven, smul_neg, integral_neg]
    have h2 : (∫ z : R2, homeGaussian σ z • z) = - ∫ z : R2, homeGaussian σ z • z :=
      hneg.symm.trans hsign
    have hsum : (2 : ℝ) • (∫ z : R2, homeGaussian σ z • z) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h2
    exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  have hmass1 : ∫ z : R2, homeGaussian σ z = 1 := by
    simpa only [sub_zero] using integral_homeGaussian_sub hσ 0
  calc ∫ z : R2, homeGaussian σ (z + y - y) • (z + y)
      = ∫ z : R2, (homeGaussian σ z • z + homeGaussian σ z • y) := by simp_rw [h1]
    _ = (∫ z : R2, homeGaussian σ z • z) + ∫ z : R2, homeGaussian σ z • y :=
        integral_add hint0 ((integrable_homeGaussian hσ).smul_const y)
    _ = 0 + (∫ z : R2, homeGaussian σ z) • y := by rw [hodd, integral_smul_const]
    _ = y := by rw [zero_add, hmass1, one_smul]

/-- The shifted home Gaussian `g(· - y)` packaged as an element of `L¹₊(ℝ²)`. -/
def homeGaussianLp (σ : ℝ) (hσ : 0 < σ) (y : R2) : L1R2 :=
  (memLp_one_iff_integrable.mpr ((integrable_homeGaussian hσ).comp_sub_right y)).toLp
    (fun x ↦ homeGaussian σ (x - y))

theorem homeGaussianLp_ae_eq {σ : ℝ} (hσ : 0 < σ) (y : R2) :
    (homeGaussianLp σ hσ y : R2 → ℝ) =ᵐ[volume] fun x ↦ homeGaussian σ (x - y) :=
  MemLp.coeFn_toLp _

theorem homeGaussianLp_mem_pos {σ : ℝ} (hσ : 0 < σ) (y : R2) :
    homeGaussianLp σ hσ y ∈ l1PosCone := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg]
  exact (homeGaussianLp_ae_eq hσ y).mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]
    exact homeGaussian_nonneg hσ (x - y)

theorem l1Mass_homeGaussianLp {σ : ℝ} (hσ : 0 < σ) (y : R2) :
    l1Mass (homeGaussianLp σ hσ y) = 1 := by
  rw [l1Mass_apply]
  refine (integral_congr_ae (homeGaussianLp_ae_eq hσ y)).trans ?_
  exact integral_homeGaussian_sub hσ y

@[simp]
theorem norm_homeGaussianLp {σ : ℝ} (hσ : 0 < σ) (y : R2) :
    ‖homeGaussianLp σ hσ y‖ = 1 := by
  rw [← l1Mass_eq_norm_of_mem (homeGaussianLp_mem_pos hσ y), l1Mass_homeGaussianLp]

/-! ### Section 3: Spatial divergence and Assumption 3.3 (`IsAdmissibleVelocity`) -/

/-- Spatial divergence `∇_x · C(x) = ∂_{x₁} C(x)₁ + ∂_{x₂} C(x)₂` on `ℝ²`. -/
def divR2 (C : R2 → R2) (x : R2) : ℝ :=
  LinearMap.trace ℝ R2 ((fderiv ℝ C x : R2 →L[ℝ] R2) : R2 →ₗ[ℝ] R2)

theorem divR2_def (C : R2 → R2) (x : R2) :
    divR2 C x = LinearMap.trace ℝ R2 ((fderiv ℝ C x : R2 →L[ℝ] R2) : R2 →ₗ[ℝ] R2) := (rfl)

theorem divR2_eq_sum (C : R2 → R2) (x : R2) :
    divR2 C x = ∑ i : Fin 2, (fderiv ℝ C x (EuclideanSpace.single i 1)) i := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [divR2_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b]

theorem divR2_eq_add (C : R2 → R2) (x : R2) :
    divR2 C x = (fderiv ℝ C x (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ C x (EuclideanSpace.single 1 1)) 1 := by
  rw [divR2_eq_sum, Fin.sum_univ_two]

theorem divR2_add {C₁ C₂ : R2 → R2} {x : R2}
    (h₁ : DifferentiableAt ℝ C₁ x) (h₂ : DifferentiableAt ℝ C₂ x) :
    divR2 (fun y ↦ C₁ y + C₂ y) x = divR2 C₁ x + divR2 C₂ x := by
  simp only [divR2_def]
  have hf : fderiv ℝ (fun y ↦ C₁ y + C₂ y) x = fderiv ℝ C₁ x + fderiv ℝ C₂ x :=
    (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  rw [hf]
  exact map_add (LinearMap.trace ℝ R2) _ _

theorem divR2_smul {v : R2 → ℝ} {C : R2 → R2} {x : R2}
    (hv : DifferentiableAt ℝ v x) (hC : DifferentiableAt ℝ C x) :
    divR2 (fun y ↦ v y • C y) x = v x * divR2 C x + ⟪gradient v x, C x⟫_ℝ := by
  rw [divR2_eq_sum, divR2_eq_sum, Finset.mul_sum]
  have hf : fderiv ℝ (fun y ↦ v y • C y) x =
      v x • fderiv ℝ C x + (fderiv ℝ v x).smulRight (C x) :=
    (hv.hasFDerivAt.smul hC.hasFDerivAt).fderiv
  have hinner : ⟪gradient v x, C x⟫_ℝ =
      ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) * (C x) i := by
    have hC_decomp : C x = ∑ i : Fin 2, (C x) i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; fin_cases j <;> simp [EuclideanSpace.single]
    calc ⟪gradient v x, C x⟫_ℝ
        = fderiv ℝ v x (C x) := by
            rw [gradient, InnerProductSpace.toDual_symm_apply]
      _ = ∑ i : Fin 2, (C x) i * fderiv ℝ v x (EuclideanSpace.single i 1) := by
            conv_lhs => rw [hC_decomp]
            simp [map_smul, smul_eq_mul]
      _ = ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) * (C x) i := by
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, add_left_inj]

/-- Assumption 3.3 (`Magal-article.tex:625`): admissible velocity fields `C : ℝ² → ℝ²`:
(i) `C` is uniformly continuous and bounded;
(ii) `C` is `C¹`;
(iii) for `i = 0, 1`, `x ↦ ∂_{xᵢ} C(x)` is bounded and uniformly continuous. -/
structure IsAdmissibleVelocity (C : R2 → R2) : Prop where
  uniformContinuous : UniformContinuous C
  bounded : ∃ M : ℝ, ∀ x : R2, ‖C x‖ ≤ M
  contDiff : ContDiff ℝ 1 C
  partial_uniformContinuous : ∀ i : Fin 2,
    UniformContinuous (fun x ↦ fderiv ℝ C x (EuclideanSpace.single i 1))
  partial_bounded : ∀ i : Fin 2,
    ∃ M : ℝ, ∀ x : R2, ‖fderiv ℝ C x (EuclideanSpace.single i 1)‖ ≤ M

namespace IsAdmissibleVelocity

variable {C : R2 → R2}

theorem differentiable (hC : IsAdmissibleVelocity C) : Differentiable ℝ C :=
  hC.contDiff.differentiable one_ne_zero

theorem continuous (hC : IsAdmissibleVelocity C) : Continuous C :=
  hC.uniformContinuous.continuous

theorem norm_bounded (hC : IsAdmissibleVelocity C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R2, ‖C x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hC.bounded
  exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩

theorem fderiv_bounded (hC : IsAdmissibleVelocity C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R2, ‖fderiv ℝ C x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hC.partial_bounded 0
  obtain ⟨M₁, hM₁⟩ := hC.partial_bounded 1
  let M : ℝ := 2 * (max M₀ 0 + max M₁ 0)
  refine ⟨M, by positivity, fun x ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  calc ‖fderiv ℝ C x v‖
      = ‖v 0 • fderiv ℝ C x (EuclideanSpace.single 0 1) +
          v 1 • fderiv ℝ C x (EuclideanSpace.single 1 1)‖ := by
          conv_lhs => rw [hv, map_add, map_smul, map_smul]
    _ ≤ |v 0| * ‖fderiv ℝ C x (EuclideanSpace.single 0 1)‖ +
          |v 1| * ‖fderiv ℝ C x (EuclideanSpace.single 1 1)‖ :=
          (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
    _ ≤ ‖v‖ * max M₀ 0 + ‖v‖ * max M₁ 0 := add_le_add
          (mul_le_mul hv0 ((hM₀ x).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hv1 ((hM₁ x).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _))
    _ ≤ M * ‖v‖ := by
          dsimp only [M]
          nlinarith [norm_nonneg v, le_max_right M₀ 0, le_max_right M₁ 0]

theorem lipschitzWith (hC : IsAdmissibleVelocity C) : ∃ K : ℝ≥0, LipschitzWith K C := by
  obtain ⟨M, hM0, hM⟩ := hC.fderiv_bounded
  refine ⟨⟨M, hM0⟩, lipschitzWith_of_nnNorm_fderiv_le hC.differentiable fun x ↦ ?_⟩
  exact_mod_cast hM x

theorem divR2_continuous (hC : IsAdmissibleVelocity C) : Continuous (divR2 C) := by
  have heq : divR2 C = fun x ↦ (fderiv ℝ C x (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ C x (EuclideanSpace.single 1 1)) 1 := funext (divR2_eq_add C)
  rw [heq]
  have h0 : Continuous fun x ↦ (fderiv ℝ C x (EuclideanSpace.single 0 1)) 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp (hC.partial_uniformContinuous 0).continuous
  have h1 : Continuous fun x ↦ (fderiv ℝ C x (EuclideanSpace.single 1 1)) 1 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp (hC.partial_uniformContinuous 1).continuous
  exact h0.add h1

theorem divR2_uniformContinuous (hC : IsAdmissibleVelocity C) : UniformContinuous (divR2 C) := by
  have heq : divR2 C = fun x ↦ (fderiv ℝ C x (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ C x (EuclideanSpace.single 1 1)) 1 := funext (divR2_eq_add C)
  rw [heq]
  have hcoord : ∀ i : Fin 2, UniformContinuous fun y : R2 ↦ y i := fun i ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, PiLp.sub_apply] using
        PiLp.norm_apply_le (a - b) i).uniformContinuous
  exact ((hcoord 0).comp (hC.partial_uniformContinuous 0)).add
    ((hcoord 1).comp (hC.partial_uniformContinuous 1))

theorem divR2_bounded (hC : IsAdmissibleVelocity C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R2, |divR2 C x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hC.partial_bounded 0
  obtain ⟨M₁, hM₁⟩ := hC.partial_bounded 1
  refine ⟨max M₀ 0 + max M₁ 0, by positivity, fun x ↦ ?_⟩
  rw [divR2_eq_add]
  have h0 : |(fderiv ℝ C x (EuclideanSpace.single 0 1)) 0| ≤
      ‖fderiv ℝ C x (EuclideanSpace.single 0 1)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ C x (EuclideanSpace.single 0 1)) 0
  have h1 : |(fderiv ℝ C x (EuclideanSpace.single 1 1)) 1| ≤
      ‖fderiv ℝ C x (EuclideanSpace.single 1 1)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ C x (EuclideanSpace.single 1 1)) 1
  calc |(fderiv ℝ C x (EuclideanSpace.single 0 1)) 0 +
        (fderiv ℝ C x (EuclideanSpace.single 1 1)) 1|
      ≤ |(fderiv ℝ C x (EuclideanSpace.single 0 1)) 0| +
        |(fderiv ℝ C x (EuclideanSpace.single 1 1)) 1| := abs_add_le _ _
    _ ≤ ‖fderiv ℝ C x (EuclideanSpace.single 0 1)‖ +
        ‖fderiv ℝ C x (EuclideanSpace.single 1 1)‖ := add_le_add h0 h1
    _ ≤ max M₀ 0 + max M₁ 0 := add_le_add
        ((hM₀ x).trans (le_max_left _ _)) ((hM₁ x).trans (le_max_left _ _))

end IsAdmissibleVelocity

/-! ### Section 4: `C¹(ℝ²) ∩ W^{1,1}(ℝ²)` regularity predicate -/

/-- The classical Sobolev–differentiability space `C¹(ℝ²) ∩ W^{1,1}(ℝ²)`
(`Magal-article.tex:756`): `C¹` functions in `L¹(ℝ²)` whose first-order partial derivatives lie
in `L¹(ℝ²)`. -/
def IsC1W11 (v : R2 → ℝ) : Prop :=
  ContDiff ℝ 1 v ∧ Integrable v ∧
    ∀ i : Fin 2, Integrable (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1))

theorem isC1W11_def (v : R2 → ℝ) :
    IsC1W11 v ↔ ContDiff ℝ 1 v ∧ Integrable v ∧
      ∀ i : Fin 2, Integrable (fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1)) := Iff.rfl

namespace IsC1W11

theorem of_contDiff_hasCompactSupport {v : R2 → ℝ} (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) : IsC1W11 v := by
  refine ⟨hv, hv.continuous.integrable_of_hasCompactSupport hc, fun i ↦ ?_⟩
  have hcont : Continuous fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) :=
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hsupp : HasCompactSupport fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) := by
    refine (hc.fderiv ℝ).mono ?_
    intro x hx h0
    apply hx
    simp [h0]
  exact hcont.integrable_of_hasCompactSupport hsupp

theorem memLp {v : R2 → ℝ} (hv : IsC1W11 v) : MemLp v 1 volume :=
  memLp_one_iff_integrable.mpr hv.2.1

theorem integrable_fderiv {v : R2 → ℝ} (hv : IsC1W11 v) :
    Integrable fun x : R2 ↦ fderiv ℝ v x := by
  have hcont : Continuous (fderiv ℝ v) := hv.1.continuous_fderiv one_ne_zero
  obtain ⟨C, -, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : R2 →L[ℝ] ℝ),
      ‖L‖ ≤ C * (|L (EuclideanSpace.single 0 1)| + |L (EuclideanSpace.single 1 1)|) := by
    refine ⟨1, zero_le_one, fun L ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hw : w = w 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        w 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    have hw1 : |w 1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
    calc ‖L w‖
        = |w 0 * L (EuclideanSpace.single 0 1) + w 1 * L (EuclideanSpace.single 1 1)| := by
          conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            Real.norm_eq_abs]
      _ ≤ |w 0 * L (EuclideanSpace.single 0 1)| + |w 1 * L (EuclideanSpace.single 1 1)| :=
          abs_add_le _ _
      _ = |w 0| * |L (EuclideanSpace.single 0 1)| + |w 1| * |L (EuclideanSpace.single 1 1)| := by
          rw [abs_mul, abs_mul]
      _ ≤ ‖w‖ * |L (EuclideanSpace.single 0 1)| + ‖w‖ * |L (EuclideanSpace.single 1 1)| :=
          add_le_add (mul_le_mul_of_nonneg_right hw0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _))
      _ = 1 * (|L (EuclideanSpace.single 0 1)| + |L (EuclideanSpace.single 1 1)|) * ‖w‖ := by ring
  have hsum : Integrable fun x : R2 ↦
      C * (|fderiv ℝ v x (EuclideanSpace.single 0 1)| +
        |fderiv ℝ v x (EuclideanSpace.single 1 1)|) :=
    ((hv.2.2 0).norm.add (hv.2.2 1).norm).const_mul C
  exact hsum.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ hC (fderiv ℝ v x))

theorem integrable_gradient {v : R2 → ℝ} (hv : IsC1W11 v) :
    Integrable fun x : R2 ↦ gradient v x := by
  have hcont : Continuous (gradient v) := by
    have hgrad : gradient v = fun x ↦ (InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ v x) := rfl
    rw [hgrad]
    exact (InnerProductSpace.toDual ℝ R2).symm.continuous.comp (hv.1.continuous_fderiv one_ne_zero)
  refine hv.integrable_fderiv.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖(InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ v x)‖ ≤ ‖fderiv ℝ v x‖
  rw [LinearIsometryEquiv.norm_map]

theorem integrable_divR2_smul {v : R2 → ℝ} (hv : IsC1W11 v)
    {C : R2 → R2} (hC : IsAdmissibleVelocity C) :
    Integrable fun x : R2 ↦ divR2 (fun y ↦ v y • C y) x := by
  have hpt : (fun x : R2 ↦ divR2 (fun y ↦ v y • C y) x) =
      fun x ↦ v x * divR2 C x + ⟪gradient v x, C x⟫_ℝ := funext fun x ↦
    divR2_smul (hv.1.differentiable one_ne_zero x) (hC.differentiable x)
  rw [hpt]
  obtain ⟨M_C, _, hMC⟩ := hC.norm_bounded
  obtain ⟨M_div, _, hMdiv⟩ := hC.divR2_bounded
  have h1 : Integrable fun x : R2 ↦ v x * divR2 C x := by
    refine (hv.2.1.norm.const_mul M_div).mono'
      ((hv.1.continuous.mul hC.divR2_continuous).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |v x| * |divR2 C x| ≤ |v x| * M_div :=
          mul_le_mul_of_nonneg_left (hMdiv x) (abs_nonneg _)
      _ = M_div * |v x| := mul_comm _ _
  have h2 : Integrable fun x : R2 ↦ ⟪gradient v x, C x⟫_ℝ := by
    have hgrad_cont : Continuous (gradient v) :=
      (InnerProductSpace.toDual ℝ R2).symm.continuous.comp (hv.1.continuous_fderiv one_ne_zero)
    refine (hv.integrable_gradient.norm.const_mul M_C).mono'
      ((hgrad_cont.inner hC.continuous).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    calc ‖⟪gradient v x, C x⟫_ℝ‖ ≤ ‖gradient v x‖ * ‖C x‖ := norm_inner_le_norm _ _
      _ ≤ ‖gradient v x‖ * M_C := mul_le_mul_of_nonneg_left (hMC x) (norm_nonneg _)
      _ = M_C * ‖gradient v x‖ := mul_comm _ _
  exact h1.add h2

end IsC1W11

end Papers.arxiv_2309_17030

end
