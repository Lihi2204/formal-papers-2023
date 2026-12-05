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

public import PaperLib.Analysis.Semigroups.Constructions
public import Papers.arxiv_2309_17030.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Semigroups.Complexification
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Complex
public import TauCeti.MeasureTheory.Function.Lp.Convolution

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.Generator
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Complexification
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Purely Diffusive Model (Section 3.1 of Magal `arXiv:2309.17030`)

Formalizes Section 3.1 (`Magal-article.tex:490-613`) together with parabolic `C¹ ∩ W^{1,1}`
smoothing and analyticity bounds used in the mild perturbation analysis of Section 3.3:

1. Purely diffusive contraction semigroup `diffSemigroup ε` on `L¹(ℝ²)`, real-time operators
   `diffOp ε t`, infinitesimal generator `diffGen ε`, and convolution representation (`(3.2)`).
2. Positivity (`diffOp_mapsTo_posCone`, `(3.3)`) and mass conservation (`l1Mass_diffOp`, `(3.4)`).
3. Pseudo-resolvent, resolvent `diffResolvent`, resolvent identity, trivial kernel,
   Hille–Yosida limit `λ R_λ u → u`, positivity, mass formula, and complexification
   `diffComplexSemigroup` / `diffComplexResolvent` on `{Re z > 0}`.
4. Smooth heat representative `diffSmoothRep`, `C^∞` and `C¹ ∩ W^{1,1}` smoothing, gradient
   `O((ε² t)^{-1/2})` bound, generator domain inclusion `diffOp_mem_domain_of_pos`, and
   analyticity estimate `‖A T(t) u‖ ≤ (C₁ / t) ‖u‖`.
5. `C²_c(ℝ²)` Laplacian core `laplacianCc2Graph` and graph closure equality.
6. Irreducibility of the diffusive semigroup (`Lemma 3.2`, `diffSemigroup_irreducible`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter InnerProductSpace Laplacian MeasureTheory Set TauCeti.Semigroups Topology
open scoped Convolution ENNReal NNReal

private lemma r2_finrank_eq : Module.finrank ℝ R2 = 2 := by
  rw [finrank_euclideanSpace_fin]

private lemma single_norm_eq_one (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one i

/-! ### Section 1: Purely diffusive semigroup, operators, and generator -/

private def diffScale (ε : ℝ) : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩

/-- The purely diffusive contraction semigroup `{T_{ε²Δ}(t)}_{t ≥ 0}` on `L¹(ℝ²)`
(`Section 3.1`, `(3.2)`), defined by time-rescaling `TauCeti.heatSemigroup` by `ε²`. -/
def diffSemigroup (ε : ℝ) : ContractionSemigroup L1R2 :=
  (TauCeti.heatSemigroup (E := R2) (F := ℝ) ENNReal.one_ne_top).rescale (diffScale ε)

theorem diffSemigroup_def (ε : ℝ) :
    diffSemigroup ε =
      (TauCeti.heatSemigroup (E := R2) (F := ℝ) ENNReal.one_ne_top).rescale
        ⟨ε ^ 2, sq_nonneg ε⟩ :=
  (rfl)

private theorem diffSemigroup_eq_diffScale (ε : ℝ) :
    diffSemigroup ε =
      (TauCeti.heatSemigroup (E := R2) (F := ℝ) ENNReal.one_ne_top).rescale (diffScale ε) :=
  (rfl)

/-- Real-time diffusive semigroup operator `T_{ε²Δ}(t)` on `L¹(ℝ²)` (extended by `id` for
`t ≤ 0`). -/
def diffOp (ε t : ℝ) : L1R2 →L[ℝ] L1R2 :=
  (diffSemigroup ε).realOperator t

theorem diffOp_def (ε t : ℝ) : diffOp ε t = (diffSemigroup ε).realOperator t := (rfl)

/-- Infinitesimal generator `A` of the purely diffusive semigroup `diffSemigroup ε`. -/
def diffGen (ε : ℝ) : L1R2 →ₗ.[ℝ] L1R2 :=
  (diffSemigroup ε).toStronglyContinuousSemigroup.generator

theorem diffGen_def (ε : ℝ) :
    diffGen ε = (diffSemigroup ε).toStronglyContinuousSemigroup.generator :=
  (rfl)

@[simp]
theorem diffOp_zero (ε : ℝ) : diffOp ε 0 = ContinuousLinearMap.id ℝ L1R2 := by
  rw [diffOp_def, StronglyContinuousSemigroup.realOperator_zero]

theorem diffOp_zero_apply (ε : ℝ) (u : L1R2) : diffOp ε 0 u = u := by
  simp

theorem diffOp_of_nonpos (ε : ℝ) {t : ℝ} (ht : t ≤ 0) :
    diffOp ε t = ContinuousLinearMap.id ℝ L1R2 :=
  (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_of_nonpos ht

theorem diffOp_add (ε : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    diffOp ε (s + t) = (diffOp ε s).comp (diffOp ε t) :=
  (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_add s t hs ht

theorem diffOp_add_apply (ε : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : L1R2) :
    diffOp ε (s + t) u = diffOp ε s (diffOp ε t u) :=
  (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_add_apply s t hs ht u

theorem diffOp_norm_le (ε t : ℝ) : ‖diffOp ε t‖ ≤ 1 :=
  (diffSemigroup ε).contracting_real t

theorem diffOp_apply_norm_le (ε t : ℝ) (u : L1R2) : ‖diffOp ε t u‖ ≤ ‖u‖ := by
  simpa using (diffOp ε t).le_of_opNorm_le (diffOp_norm_le ε t) u

theorem continuous_diffOp_apply (ε : ℝ) (u : L1R2) :
    Continuous (fun t : ℝ ↦ diffOp ε t u) :=
  (diffSemigroup ε).toStronglyContinuousSemigroup.continuous_realOperator_apply u

theorem diffOp_eq_heatSemigroup_realOperator (ε t : ℝ) :
    diffOp ε t =
      (TauCeti.heatSemigroup (E := R2) (F := ℝ) ENNReal.one_ne_top).realOperator (ε ^ 2 * t) := by
  rw [diffOp_def, diffSemigroup_eq_diffScale]
  change ((TauCeti.heatSemigroup (E := R2) (F := ℝ)
      ENNReal.one_ne_top).rescale (diffScale ε)).toStronglyContinuousSemigroup.realOperator t = _
  rw [ContractionSemigroup.rescale_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.rescale_realOperator]
  rfl

theorem diffOp_ae_eq_heatKernel_convolution {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    (diffOp ε t u : R2 → ℝ) =ᵐ[volume] TauCeti.heatKernel (ε ^ 2 * t) ⋆ (u : R2 → ℝ) := by
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_pos hε) ht
  have hs' : (ε ^ 2 * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  rw [diffOp_eq_heatSemigroup_realOperator, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  refine (TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.one_ne_top hs' u).trans ?_
  rw [Real.coe_toNNReal _ hs.le]

theorem diffGen_domain_eq (ε : ℝ) :
    (diffGen ε).domain = (diffSemigroup ε).toStronglyContinuousSemigroup.domain := by
  rw [diffGen_def, StronglyContinuousSemigroup.generator_domain]

theorem isClosed_diffGen (ε : ℝ) : (diffGen ε).IsClosed :=
  (diffSemigroup ε).toStronglyContinuousSemigroup.isClosed_generator

theorem dense_diffGen_domain (ε : ℝ) : Dense ((diffGen ε).domain : Set L1R2) := by
  rw [diffGen_domain_eq]
  exact (diffSemigroup ε).toStronglyContinuousSemigroup.dense_domain

theorem diffOp_mem_domain_of_mem (ε t : ℝ) {u : L1R2} (hu : u ∈ (diffGen ε).domain) :
    diffOp ε t u ∈ (diffGen ε).domain := by
  rw [diffGen_domain_eq] at hu ⊢
  exact (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_mem_domain hu

theorem diffGen_diffOp_apply (ε t : ℝ) (u : (diffGen ε).domain) :
    diffGen ε ⟨diffOp ε t u, diffOp_mem_domain_of_mem ε t u.2⟩ = diffOp ε t (diffGen ε u) := by
  have hu : (u : L1R2) ∈ (diffSemigroup ε).toStronglyContinuousSemigroup.domain := by
    rw [← diffGen_domain_eq]
    exact u.2
  have h := (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_generator_map
    (s := t) ⟨(u : L1R2), hu⟩
  have hL :
      diffGen ε ⟨diffOp ε t u, diffOp_mem_domain_of_mem ε t u.2⟩ =
        (diffSemigroup ε).toStronglyContinuousSemigroup.generator
          ⟨(diffSemigroup ε).toStronglyContinuousSemigroup.realOperator t u, by
            rw [StronglyContinuousSemigroup.generator_domain]
            exact (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_mem_domain hu⟩ :=
    congrArg (diffSemigroup ε).toStronglyContinuousSemigroup.generator (Subtype.ext rfl)
  have hR :
      diffOp ε t (diffGen ε u) =
        (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator t
          ((diffSemigroup ε).toStronglyContinuousSemigroup.generator
            ⟨(u : L1R2), by rw [StronglyContinuousSemigroup.generator_domain]; exact hu⟩) :=
    congrArg ((diffSemigroup ε).toStronglyContinuousSemigroup.realOperator t)
      (congrArg (diffSemigroup ε).toStronglyContinuousSemigroup.generator (Subtype.ext rfl))
  exact hL.trans (h.trans hR.symm)

theorem diffGen_domain_eq_heatSemigroup_domain {ε : ℝ} (hε : 0 < ε) :
    (diffGen ε).domain =
      (TauCeti.heatSemigroup (E := R2) (F := ℝ)
        ENNReal.one_ne_top).toStronglyContinuousSemigroup.domain := by
  have hpos : (0 : ℝ≥0) < diffScale ε := NNReal.coe_pos.mp (sq_pos_of_pos hε)
  rw [diffGen_domain_eq, diffSemigroup_eq_diffScale,
    ContractionSemigroup.rescale_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.rescale_domain_of_pos _ hpos]

theorem diffGen_eq_smul_heatGenerator {ε : ℝ} (hε : 0 < ε) :
    diffGen ε =
      (ε ^ 2) •
        (TauCeti.heatSemigroup (E := R2) (F := ℝ)
          ENNReal.one_ne_top).toStronglyContinuousSemigroup.generator := by
  have hpos : (0 : ℝ≥0) < diffScale ε := NNReal.coe_pos.mp (sq_pos_of_pos hε)
  rw [diffGen_def, diffSemigroup_eq_diffScale,
    ContractionSemigroup.rescale_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.rescale_generator_of_pos _ hpos]
  rfl

/-! ### Section 2: Positivity `(3.3)` and mass conservation `(3.4)` -/

private theorem diffOp_ae_eq_heatKernel_convolution_of_ne {ε t : ℝ} (hε : ε ≠ 0) (ht : 0 < t)
    (u : L1R2) :
    (diffOp ε t u : R2 → ℝ) =ᵐ[volume] TauCeti.heatKernel (ε ^ 2 * t) ⋆ (u : R2 → ℝ) := by
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_ne_zero hε) ht
  have hs' : (ε ^ 2 * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  rw [diffOp_eq_heatSemigroup_realOperator, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  refine (TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.one_ne_top hs' u).trans ?_
  rw [Real.coe_toNNReal _ hs.le]

/-- Positivity of the purely diffusive semigroup (`(3.3)`): `T_{ε²Δ}(t)(L¹₊(ℝ²)) ⊆ L¹₊(ℝ²)`. -/
theorem diffOp_mapsTo_posCone (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) {u : L1R2} (hu : u ∈ l1PosCone) :
    diffOp ε t u ∈ l1PosCone := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [diffOp_zero] using hu
  rcases eq_or_ne ε 0 with rfl | hε
  · have h0 : diffOp 0 t u = u := by
      simp [diffOp_eq_heatSemigroup_realOperator]
    simpa [h0] using hu
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg] at hu ⊢
  filter_upwards [diffOp_ae_eq_heatKernel_convolution_of_ne hε ht_pos u] with x hx
  rw [Pi.zero_apply, hx, convolution_def]
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_ne_zero hε) ht_pos
  have hu_sub : ∀ᵐ y : R2, 0 ≤ (u : R2 → ℝ) (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hu
  refine integral_nonneg_of_ae (hu_sub.mono fun y hy ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact mul_nonneg (TauCeti.heatKernel_pos hs y).le hy

private theorem l1Mass_translateLp (y : R2) (u : L1R2) :
    l1Mass (volume.translateLp 1 y u) = l1Mass u := by
  rw [l1Mass_apply, l1Mass_apply,
    integral_congr_ae (Measure.coeFn_translateLp (mu := (volume : Measure R2)) y u)]
  exact integral_add_right_eq_self (u : R2 → ℝ) y

/-- Mass conservation (`(3.4)`): `∫ T_{ε²Δ}(t)(u) dx = ∫ u dx` for all `t ≥ 0` and `u ∈ L¹(ℝ²)`. -/
theorem l1Mass_diffOp (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : L1R2) :
    l1Mass (diffOp ε t u) = l1Mass u := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [diffOp_zero]
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [diffOp_eq_heatSemigroup_realOperator]
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_ne_zero hε) ht_pos
  have hs' : (ε ^ 2 * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  rw [diffOp_eq_heatSemigroup_realOperator, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hs' u, Real.coe_toNNReal _ hs.le,
    ← l1Mass.integral_comp_comm
      (TauCeti.integrable_smul_translateLp ENNReal.one_ne_top (TauCeti.integrable_heatKernel hs) u)]
  simp_rw [ContinuousLinearMap.map_smul, l1Mass_translateLp, smul_eq_mul, integral_mul_const,
    TauCeti.integral_heatKernel hs, one_mul]

/-- Mass conservation on the positive cone (`(3.4)`): `∫ T_{ε²Δ}(t)(u) dx = ‖u‖` for
`u ∈ L¹₊(ℝ²)`. -/
theorem l1Mass_diffOp_of_pos (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) {u : L1R2} (hu : u ∈ l1PosCone) :
    l1Mass (diffOp ε t u) = ‖u‖ := by
  rw [l1Mass_diffOp ε ht u, l1Mass_eq_norm_of_mem hu]

theorem norm_diffOp_eq_norm_of_mem_l1PosCone (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) {u : L1R2}
    (hu : u ∈ l1PosCone) : ‖diffOp ε t u‖ = ‖u‖ := by
  rw [← l1Mass_eq_norm_of_mem (diffOp_mapsTo_posCone ε ht hu), l1Mass_diffOp_of_pos ε ht hu]

/-! ### Section 3: Pseudo-resolvent, resolvent, and complexification -/

/-- Laplace-transform resolvent `R_λ = ∫₀^∞ e^{-λ t} T_{ε²Δ}(t) dt` for `λ > 0`. -/
def diffResolvent (ε lambda : ℝ) (hlam : 0 < lambda) : L1R2 →L[ℝ] L1R2 :=
  (diffSemigroup ε).resolvent lambda hlam

theorem diffResolvent_def (ε lambda : ℝ) (hlam : 0 < lambda) :
    diffResolvent ε lambda hlam = (diffSemigroup ε).resolvent lambda hlam :=
  (rfl)

theorem diffResolvent_apply (ε lambda : ℝ) (hlam : 0 < lambda) (u : L1R2) :
    diffResolvent ε lambda hlam u =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) • diffOp ε t u :=
  (diffSemigroup ε).resolvent_apply lambda hlam u

/-- First resolvent identity (`Section 3.1`): `R_λ - R_μ = (μ - λ) R_λ R_μ`. -/
theorem diffResolvent_identity (ε lambda mu : ℝ) (hlam : 0 < lambda) (hmu : 0 < mu) :
    diffResolvent ε lambda hlam - diffResolvent ε mu hmu =
      (mu - lambda) • (diffResolvent ε lambda hlam).comp (diffResolvent ε mu hmu) :=
  (diffSemigroup ε).resolvent_sub_resolvent lambda mu hlam hmu

theorem diffResolvent_identity_apply (ε lambda mu : ℝ) (hlam : 0 < lambda) (hmu : 0 < mu)
    (u : L1R2) :
    diffResolvent ε lambda hlam u - diffResolvent ε mu hmu u =
      (mu - lambda) • diffResolvent ε lambda hlam (diffResolvent ε mu hmu u) :=
  (diffSemigroup ε).resolvent_sub_resolvent_apply lambda mu hlam hmu u

theorem diffResolvent_comm (ε lambda mu : ℝ) (hlam : 0 < lambda) (hmu : 0 < mu) :
    (diffResolvent ε lambda hlam).comp (diffResolvent ε mu hmu) =
      (diffResolvent ε mu hmu).comp (diffResolvent ε lambda hlam) :=
  (diffSemigroup ε).resolvent_comm lambda mu hlam hmu

theorem diffResolvent_norm_le (ε lambda : ℝ) (hlam : 0 < lambda) :
    ‖diffResolvent ε lambda hlam‖ ≤ 1 / lambda :=
  (diffSemigroup ε).resolvent_norm_le lambda hlam

theorem diffResolvent_mem_domain (ε lambda : ℝ) (hlam : 0 < lambda) (u : L1R2) :
    diffResolvent ε lambda hlam u ∈ (diffGen ε).domain := by
  rw [diffGen_domain_eq]
  exact (diffSemigroup ε).resolvent_mem_domain lambda hlam u

theorem diffResolvent_rightInv (ε lambda : ℝ) (hlam : 0 < lambda) (u : L1R2) :
    lambda • diffResolvent ε lambda hlam u -
        diffGen ε ⟨diffResolvent ε lambda hlam u, diffResolvent_mem_domain ε lambda hlam u⟩ =
      u :=
  (diffSemigroup ε).resolventRightInv lambda hlam u

theorem diffResolvent_leftInv (ε lambda : ℝ) (hlam : 0 < lambda) (u : (diffGen ε).domain) :
    diffResolvent ε lambda hlam (lambda • (u : L1R2) - diffGen ε u) = u := by
  have hu : (u : L1R2) ∈ (diffSemigroup ε).toStronglyContinuousSemigroup.domain := by
    rw [← diffGen_domain_eq]
    exact u.2
  have h := (diffSemigroup ε).resolventLeftInv lambda hlam ⟨(u : L1R2), hu⟩
  have hG :
      diffGen ε u =
        (diffSemigroup ε).toStronglyContinuousSemigroup.generator
          ⟨(u : L1R2), by rw [StronglyContinuousSemigroup.generator_domain]; exact hu⟩ :=
    congrArg (diffSemigroup ε).toStronglyContinuousSemigroup.generator (Subtype.ext rfl)
  change (diffSemigroup ε).resolvent lambda hlam (lambda • (u : L1R2) - diffGen ε u) = (u : L1R2)
  rw [hG]
  exact h

theorem diffResolvent_injective (ε lambda : ℝ) (hlam : 0 < lambda) :
    Function.Injective (diffResolvent ε lambda hlam) := by
  intro u v huv
  have hu := diffResolvent_rightInv ε lambda hlam u
  have hv := diffResolvent_rightInv ε lambda hlam v
  have hsub :
      (⟨diffResolvent ε lambda hlam u, diffResolvent_mem_domain ε lambda hlam u⟩ :
          (diffGen ε).domain) =
        ⟨diffResolvent ε lambda hlam v, diffResolvent_mem_domain ε lambda hlam v⟩ :=
    Subtype.ext huv
  calc u
      = lambda • diffResolvent ε lambda hlam u -
          diffGen ε ⟨diffResolvent ε lambda hlam u,
            diffResolvent_mem_domain ε lambda hlam u⟩ := hu.symm
    _ = lambda • diffResolvent ε lambda hlam v -
          diffGen ε ⟨diffResolvent ε lambda hlam v,
            diffResolvent_mem_domain ε lambda hlam v⟩ := by
        rw [hsub, huv]
    _ = v := hv

/-- Trivial null space `N(R_λ) = {0}` for all `λ > 0` (`Section 3.1`). -/
theorem ker_diffResolvent_eq_bot (ε lambda : ℝ) (hlam : 0 < lambda) :
    LinearMap.ker (diffResolvent ε lambda hlam : L1R2 →ₗ[ℝ] L1R2) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (diffResolvent_injective ε lambda hlam)

theorem mem_resolventSet_diffGen (ε lambda : ℝ) (hlam : 0 < lambda) :
    lambda ∈ LinearPMap.resolventSet (diffGen ε) :=
  (diffSemigroup ε).mem_resolventSet_generator hlam

theorem linearPMap_resolvent_diffGen_eq (ε lambda : ℝ) (hlam : 0 < lambda) :
    LinearPMap.resolvent (diffGen ε) lambda = diffResolvent ε lambda hlam :=
  (diffSemigroup ε).generator_resolvent_eq hlam

/-- Totalized resolvent as a function of `λ : ℝ` (equal to `diffResolvent` on `λ > 0`). -/
def diffResolventFun (ε lambda : ℝ) : L1R2 →L[ℝ] L1R2 :=
  (diffSemigroup ε).resolventFun lambda

theorem diffResolventFun_def (ε lambda : ℝ) :
    diffResolventFun ε lambda = (diffSemigroup ε).resolventFun lambda :=
  (rfl)

@[simp]
theorem diffResolventFun_of_pos (ε : ℝ) {lambda : ℝ} (hlam : 0 < lambda) :
    diffResolventFun ε lambda = diffResolvent ε lambda hlam :=
  (diffSemigroup ε).resolventFun_of_pos hlam

/-- Hille–Yosida strong convergence `λ R_λ u → u` as `λ → +∞` (`Section 3.1`). -/
theorem tendsto_smul_diffResolventFun (ε : ℝ) (u : L1R2) :
    Tendsto (fun lambda : ℝ ↦ lambda • diffResolventFun ε lambda u) atTop (𝓝 u) := by
  simpa only [diffResolventFun_def, ContractionSemigroup.resolventFun_eq] using
    (diffSemigroup ε).toStronglyContinuousSemigroup.tendsto_smul_resolventFun_apply
      (diffSemigroup ε).hasGrowthBound u

theorem tendsto_smul_diffResolvent (ε : ℝ) (u : L1R2) :
    Tendsto (fun lambda : ℝ ↦ if h : 0 < lambda then lambda • diffResolvent ε lambda h u else 0)
      atTop (𝓝 u) := by
  refine (tendsto_smul_diffResolventFun ε u).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lambda hlam
  simp [hlam, diffResolventFun_of_pos]

/-- Positivity of the resolvent on `L¹₊(ℝ²)`: `R_λ(L¹₊(ℝ²)) ⊆ L¹₊(ℝ²)`. -/
theorem diffResolvent_mapsTo_posCone (ε lambda : ℝ) (hlam : 0 < lambda) {u : L1R2}
    (hu : u ∈ l1PosCone) : diffResolvent ε lambda hlam u ∈ l1PosCone := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  rw [mem_l1PosCone_iff, diffResolvent_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact smul_nonneg (Real.exp_pos _).le
    (mem_l1PosCone_iff _ |>.mp (diffOp_mapsTo_posCone ε ht.le hu))

/-- Mass of the resolvent: `∫ R_λ(u) dx = λ⁻¹ ∫ u dx`. -/
theorem l1Mass_diffResolvent (ε lambda : ℝ) (hlam : 0 < lambda) (u : L1R2) :
    l1Mass (diffResolvent ε lambda hlam u) = lambda⁻¹ * l1Mass u := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lambda * t)) • diffOp ε t u) (Ioi 0) :=
    (diffSemigroup ε).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      (diffSemigroup ε).hasGrowthBound lambda (by simpa using hlam) u
  rw [diffResolvent_apply, ← l1Mass.integral_comp_comm hint.integrable]
  have hfun :
      (fun t : ℝ ↦ l1Mass (Real.exp (-(lambda * t)) • diffOp ε t u)) =ᶠ[
          ae (volume.restrict (Ioi 0))]
        fun t ↦ (t ^ 0 * Real.exp (-(lambda * t))) * l1Mass u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [ContinuousLinearMap.map_smul, l1Mass_diffOp ε ht.le u, smul_eq_mul, pow_zero, one_mul]
  rw [integral_congr_ae hfun, integral_mul_const, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam]
  simp

/-- Complexification of the diffusive contraction semigroup on `L¹(ℝ²)_ℂ`. -/
def diffComplexSemigroup (ε : ℝ) : ContractionSemigroup (TauCeti.Complexification L1R2) :=
  (diffSemigroup ε).complexify

theorem diffComplexSemigroup_def (ε : ℝ) :
    diffComplexSemigroup ε = (diffSemigroup ε).complexify :=
  (rfl)

theorem isComplexLinear_diffComplexSemigroup (ε : ℝ) :
    (diffComplexSemigroup ε).toStronglyContinuousSemigroup.IsComplexLinear :=
  (diffSemigroup ε).isComplexLinear_complexify

/-- Complex-linear infinitesimal generator `A_ℂ` of `diffComplexSemigroup ε`. -/
def diffComplexGen (ε : ℝ) :
    TauCeti.Complexification L1R2 →ₗ.[ℂ] TauCeti.Complexification L1R2 :=
  (diffComplexSemigroup ε).toStronglyContinuousSemigroup.complexGenerator
    (isComplexLinear_diffComplexSemigroup ε)

theorem diffComplexGen_def (ε : ℝ) :
    diffComplexGen ε =
      (diffComplexSemigroup ε).toStronglyContinuousSemigroup.complexGenerator
        (isComplexLinear_diffComplexSemigroup ε) :=
  (rfl)

theorem mem_resolventSet_diffComplexGen (ε : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z ∈ LinearPMap.resolventSet (diffComplexGen ε) :=
  (diffComplexSemigroup ε).toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator
    (isComplexLinear_diffComplexSemigroup ε) (diffComplexSemigroup ε).hasGrowthBound hz

/-- Complex resolvent `R(z, A_ℂ) = (z I - A_ℂ)⁻¹` on the right half-plane `{Re z > 0}`. -/
def diffComplexResolvent (ε : ℝ) (z : ℂ) :
    TauCeti.Complexification L1R2 →L[ℂ] TauCeti.Complexification L1R2 :=
  LinearPMap.resolvent (diffComplexGen ε) z

theorem diffComplexResolvent_def (ε : ℝ) (z : ℂ) :
    diffComplexResolvent ε z = LinearPMap.resolvent (diffComplexGen ε) z :=
  (rfl)

theorem diffComplexResolvent_apply (ε : ℝ) {z : ℂ} (hz : 0 < z.re)
    (u : TauCeti.Complexification L1R2) :
    diffComplexResolvent ε z u =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) • (diffComplexSemigroup ε).realOperator t u :=
  (diffComplexSemigroup ε).toStronglyContinuousSemigroup.resolvent_complexGenerator_apply
    (isComplexLinear_diffComplexSemigroup ε) (diffComplexSemigroup ε).hasGrowthBound hz u

theorem norm_diffComplexResolvent_le (ε : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ‖diffComplexResolvent ε z‖ ≤ 1 / z.re := by
  rw [diffComplexResolvent_def, diffComplexGen_def]
  simpa using
    (diffComplexSemigroup ε).toStronglyContinuousSemigroup.norm_resolvent_complexGenerator_le
      (isComplexLinear_diffComplexSemigroup ε) (diffComplexSemigroup ε).hasGrowthBound hz

theorem analyticOnNhd_diffComplexResolvent (ε : ℝ) :
    AnalyticOnNhd ℂ (diffComplexResolvent ε) {z : ℂ | 0 < z.re} :=
  (diffComplexSemigroup ε).toStronglyContinuousSemigroup.analyticOnNhd_resolvent_complexGenerator
    (isComplexLinear_diffComplexSemigroup ε) (diffComplexSemigroup ε).hasGrowthBound

theorem diffComplexResolvent_ofReal (ε : ℝ) {lambda : ℝ} (hlam : 0 < lambda) :
    diffComplexResolvent ε lambda = (diffResolvent ε lambda hlam).complexify := by
  have hS :
      (diffComplexSemigroup ε).toStronglyContinuousSemigroup =
        (diffSemigroup ε).toStronglyContinuousSemigroup.complexify :=
    ContractionSemigroup.complexify_toStronglyContinuousSemigroup (diffSemigroup ε)
  have hgen :
      diffComplexGen ε =
        (diffSemigroup ε).toStronglyContinuousSemigroup.complexify.complexGenerator
          (diffSemigroup ε).toStronglyContinuousSemigroup.isComplexLinear_complexify := by
    have aux : ∀ (T₁ T₂ : StronglyContinuousSemigroup (TauCeti.Complexification L1R2))
        (_ : T₁ = T₂) (p₁ : T₁.IsComplexLinear) (p₂ : T₂.IsComplexLinear),
        T₁.complexGenerator p₁ = T₂.complexGenerator p₂ := by
      rintro T₁ _ rfl p₁ p₂; rfl
    rw [diffComplexGen_def]
    exact aux _ _ hS _ _
  rw [diffComplexResolvent_def, hgen,
    StronglyContinuousSemigroup.resolvent_complexify_complexGenerator_ofReal _
      (mem_resolventSet_diffGen ε lambda hlam),
    ← diffGen_def, linearPMap_resolvent_diffGen_eq ε lambda hlam]

/-! ### Section 4: Parabolic `C¹ ∩ W^{1,1}` smoothing and analyticity bounds -/

/-- Canonical smooth representative `(K_{ε² t} ⋆ u)(x)` of `T_{ε²Δ}(t) u` for `t > 0`. -/
def diffSmoothRep (ε t : ℝ) (u : L1R2) : R2 → ℝ :=
  TauCeti.heatKernel (ε ^ 2 * t) ⋆ (u : R2 → ℝ)

theorem diffSmoothRep_def (ε t : ℝ) (u : L1R2) :
    diffSmoothRep ε t u = TauCeti.heatKernel (ε ^ 2 * t) ⋆ (u : R2 → ℝ) :=
  (rfl)

theorem diffOp_ae_eq_diffSmoothRep {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    (diffOp ε t u : R2 → ℝ) =ᵐ[volume] diffSmoothRep ε t u :=
  diffOp_ae_eq_heatKernel_convolution hε ht u

theorem memLp_top_diffOp {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    MemLp (diffOp ε t u : R2 → ℝ) ∞ volume := by
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_pos hε) ht
  have hs' : (ε ^ 2 * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  rw [diffOp_eq_heatSemigroup_realOperator, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  refine (TauCeti.eLpNorm_heatSemigroup_top_le ENNReal.one_ne_top hs' u).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u)

private theorem exists_ae_norm_le_diffOp {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    ∃ M : ℝ, ∀ᵐ y : R2, ‖(diffOp ε t u : R2 → ℝ) y‖ ≤ M := by
  have hmem := memLp_top_diffOp hε ht u
  refine ⟨(eLpNorm (diffOp ε t u : R2 → ℝ) ∞ volume).toReal, ?_⟩
  have h := eNorm_ae_le_eLpNormEssSup (diffOp ε t u : R2 → ℝ) volume
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h
  filter_upwards [h] with y hy
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hmem.ne hy

theorem diffSmoothRep_eq_heatKernel_convolution_half {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (u : L1R2) :
    diffSmoothRep ε t u =
      TauCeti.heatKernel (ε ^ 2 * (t / 2)) ⋆ (diffOp ε (t / 2) u : R2 → ℝ) := by
  have hr : 0 < ε ^ 2 * (t / 2) := mul_pos (sq_pos_of_pos hε) (half_pos ht)
  have hsum : ε ^ 2 * (t / 2) + ε ^ 2 * (t / 2) = ε ^ 2 * t := by ring
  have hk_top : MemLp (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) ∞ volume :=
    TauCeti.memLp_heatKernel hr
  have hk_one : MemLp (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) 1 volume :=
    TauCeti.memLp_heatKernel hr
  have hk_int : Integrable (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) :=
    TauCeti.integrable_heatKernel hr
  have hu_int : Integrable (u : R2 → ℝ) := memLp_one_iff_integrable.mp (Lp.memLp u)
  have hnorm_conv_int :
      Integrable ((fun y : R2 ↦ ‖TauCeti.heatKernel (ε ^ 2 * (t / 2)) y‖) ⋆[
          ContinuousLinearMap.mul ℝ ℝ, volume] fun y : R2 ↦ ‖(u : R2 → ℝ) y‖) :=
    hk_int.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hu_int.norm
  have hfg : ∀ᵐ y : R2,
      ConvolutionExistsAt (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ)
        (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) y (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    Eventually.of_forall (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.lsmul ℝ ℝ)
      hk_top hk_one)
  have hgk : ∀ᵐ y : R2,
      ConvolutionExistsAt (fun z : R2 ↦ ‖TauCeti.heatKernel (ε ^ 2 * (t / 2)) z‖)
        (fun z : R2 ↦ ‖(u : R2 → ℝ) z‖) y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Eventually.of_forall (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℝ)
      hk_top.norm (Lp.memLp u).norm)
  ext x
  have hfgk :
      ConvolutionExistsAt (fun z : R2 ↦ ‖TauCeti.heatKernel (ε ^ 2 * (t / 2)) z‖)
        ((fun z : R2 ↦ ‖TauCeti.heatKernel (ε ^ 2 * (t / 2)) z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ,
          volume] fun z : R2 ↦ ‖(u : R2 → ℝ) z‖) x (ContinuousLinearMap.mul ℝ ℝ) volume :=
    ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℝ) hk_top.norm
      (memLp_one_iff_integrable.mpr hnorm_conv_int) x
  have hassoc :=
    convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun a b c ↦ mul_assoc a b c)
      (TauCeti.contDiff_heatKernel (ε ^ 2 * (t / 2)) (k := 0)).continuous.aestronglyMeasurable
      (TauCeti.contDiff_heatKernel (ε ^ 2 * (t / 2)) (k := 0)).continuous.aestronglyMeasurable
      (Lp.aestronglyMeasurable u) hfg hgk hfgk
  rw [TauCeti.heatKernel_convolution_heatKernel hr hr, hsum] at hassoc
  rw [diffSmoothRep_def, hassoc]
  refine integral_congr_ae ?_
  have hae := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
    (diffOp_ae_eq_heatKernel_convolution hε (half_pos ht) u)
  filter_upwards [hae] with y hy
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hy]

/-- Instantaneous `C^∞` smoothing: for `ε > 0` and `t > 0`, `diffSmoothRep ε t u` is `C^∞`. -/
theorem contDiff_diffSmoothRep {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    ContDiff ℝ (⊤ : ℕ∞) (diffSmoothRep ε t u) := by
  have hr : 0 < ε ^ 2 * (t / 2) := mul_pos (sq_pos_of_pos hε) (half_pos ht)
  obtain ⟨M, hM⟩ := exists_ae_norm_le_diffOp hε (half_pos ht) u
  rw [diffSmoothRep_eq_heatKernel_convolution_half hε ht u]
  exact TauCeti.contDiff_heatKernel_convolution hr hM

private theorem fderiv_diffSmoothRep_apply {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2)
    (x v : R2) :
    fderiv ℝ (diffSmoothRep ε t u) x v =
      ((fun z : R2 ↦ fderiv ℝ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) z v) ⋆
        (diffOp ε (t / 2) u : R2 → ℝ)) x := by
  have hr : 0 < ε ^ 2 * (t / 2) := mul_pos (sq_pos_of_pos hε) (half_pos ht)
  obtain ⟨M, hM⟩ := exists_ae_norm_le_diffOp hε (half_pos ht) u
  let g : R2 → ℝ := (diffOp ε (t / 2) u : R2 → ℝ)
  have hconv := TauCeti.iteratedFDeriv_heatKernel_convolution hr (Lp.aestronglyMeasurable _) hM 1 x
  have hint :
      Integrable fun z : R2 ↦
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) z).smulRight
          (g (x - z)) := by
    simpa only [ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
      convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ R2) ℝ)
        (TauCeti.integrable_iteratedFDeriv_heatKernel hr 1) (Lp.aestronglyMeasurable _) hM x
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ R2) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ R2) ℝ ![v]
  have hfderiv :
      fderiv ℝ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) ⋆ g) x v =
        iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε ^ 2 * (t / 2)) ⋆ g) x ![v] := by
    simp [iteratedFDeriv_one_apply]
  rw [diffSmoothRep_eq_heatKernel_convolution_half hε ht u]
  change fderiv ℝ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) ⋆ g) x v = _
  rw [hfderiv, hconv]
  change ev (∫ z : R2, _) = _
  rw [← ev.integral_comp_comm hint, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [ev, g, ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply]

/-- Parabolic `C¹ ∩ W^{1,1}` smoothing: for `ε > 0` and `t > 0`, `diffSmoothRep ε t u` lies in
`IsC1W11`. -/
theorem isC1W11_diffSmoothRep {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    IsC1W11 (diffSmoothRep ε t u) := by
  have hr : 0 < ε ^ 2 * (t / 2) := mul_pos (sq_pos_of_pos hε) (half_pos ht)
  refine (isC1W11_def _).mpr ⟨?_, ?_, fun i ↦ ?_⟩
  · exact (contDiff_diffSmoothRep hε ht u).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  · exact (memLp_one_iff_integrable.mp (Lp.memLp (diffOp ε t u))).congr
      (diffOp_ae_eq_diffSmoothRep hε ht u)
  · have h_eq :
        (fun x : R2 ↦ fderiv ℝ (diffSmoothRep ε t u) x (EuclideanSpace.single i 1)) =
          (fun z : R2 ↦
              fderiv ℝ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) z
                (EuclideanSpace.single i 1)) ⋆
            (diffOp ε (t / 2) u : R2 → ℝ) :=
      funext fun x ↦ fderiv_diffSmoothRep_apply hε ht u x (EuclideanSpace.single i 1)
    rw [h_eq]
    have hK1 :
        Integrable fun z : R2 ↦
          fderiv ℝ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) z
            (EuclideanSpace.single i 1) := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ R2) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ R2) ℝ ![EuclideanSpace.single i 1]
      have hint := ev.integrable_comp (TauCeti.integrable_iteratedFDeriv_heatKernel (E := R2) hr 1)
      simpa [ev, iteratedFDeriv_one_apply] using hint
    exact hK1.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (memLp_one_iff_integrable.mp (Lp.memLp (diffOp ε (t / 2) u)))

/-- Parabolic gradient smoothing estimate (`Section 3.3`):
`∫ ‖∂_{xᵢ} (K_{ε² t} ⋆ u)‖ ≤ (C₀ / √(ε² t)) ‖u‖₁`. -/
theorem exists_norm_partial_diffSmoothRep_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ε t : ℝ}, 0 < ε → 0 < t → ∀ (u : L1R2) (i : Fin 2),
      ∫ x : R2, ‖fderiv ℝ (diffSmoothRep ε t u) x (EuclideanSpace.single i 1)‖ ≤
        (C₀ / Real.sqrt (ε ^ 2 * t)) * ‖u‖ := by
  obtain ⟨C, hC⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := R2) 1
  refine ⟨max C 0 * Real.sqrt 2, by positivity, fun {ε t} hε ht u i ↦ ?_⟩
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_pos hε) ht
  have hr : 0 < ε ^ 2 * (t / 2) := mul_pos (sq_pos_of_pos hε) (half_pos ht)
  let k : R2 → ℝ := fun z ↦
    fderiv ℝ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) z (EuclideanSpace.single i 1)
  let g : R2 → ℝ := (diffOp ε (t / 2) u : R2 → ℝ)
  have hk_int : Integrable k := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ R2) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ R2) ℝ ![EuclideanSpace.single i 1]
    have hint := ev.integrable_comp (TauCeti.integrable_iteratedFDeriv_heatKernel (E := R2) hr 1)
    simpa [k, ev, iteratedFDeriv_one_apply] using hint
  have hg_int : Integrable g := memLp_one_iff_integrable.mp (Lp.memLp (diffOp ε (t / 2) u))
  have hconv_norm_int :
      Integrable ((fun z : R2 ↦ ‖k z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun z ↦ ‖g z‖) :=
    hk_int.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg_int.norm
  have hpt :
      ∀ x : R2, ‖fderiv ℝ (diffSmoothRep ε t u) x (EuclideanSpace.single i 1)‖ ≤
        ((fun z : R2 ↦ ‖k z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun z ↦ ‖g z‖) x := by
    intro x
    rw [fderiv_diffSmoothRep_apply hε ht u x (EuclideanSpace.single i 1), convolution_def,
      convolution_def]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    dsimp only
    rw [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, norm_mul]
  have hpart_le :
      ∫ z : R2, ‖k z‖ ≤ max C 0 * (Real.sqrt 2 / Real.sqrt (ε ^ 2 * t)) := by
    have hpt_k : ∀ z : R2, ‖k z‖ ≤ ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε ^ 2 * (t / 2)) :
        R2 → ℝ) z‖ := fun z ↦ by
      have h1 : ‖k z‖ ≤ ‖fderiv ℝ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ) z‖ *
          ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rwa [single_norm_eq_one i, mul_one, ← norm_iteratedFDeriv_one] at h1
    have hk_bound :
        ∫ z : R2, ‖k z‖ ≤ C * (ε ^ 2 * (t / 2)) ^ (-(1 : ℝ) / 2) := by
      have hC' := hC _ hr
      simp only [Nat.cast_one] at hC'
      exact (integral_mono hk_int.norm (TauCeti.integrable_iteratedFDeriv_heatKernel hr 1).norm
        hpt_k).trans hC'
    have hr_pow :
        (ε ^ 2 * (t / 2)) ^ (-(1 : ℝ) / 2) = Real.sqrt 2 / Real.sqrt (ε ^ 2 * t) := by
      have hdiv : ε ^ 2 * (t / 2) = (ε ^ 2 * t) / 2 := by ring
      rw [hdiv, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_div hs.le, inv_div]
    rw [hr_pow] at hk_bound
    exact hk_bound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  calc
    ∫ x : R2, ‖fderiv ℝ (diffSmoothRep ε t u) x (EuclideanSpace.single i 1)‖
        ≤ ∫ x : R2,
            ((fun z : R2 ↦ ‖k z‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun z ↦ ‖g z‖) x :=
          integral_mono (((isC1W11_def _).mp (isC1W11_diffSmoothRep hε ht u)).2.2 i).norm
            hconv_norm_int hpt
    _ = (∫ z : R2, ‖k z‖) * ∫ x : R2, ‖g x‖ :=
          integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hk_int.norm hg_int.norm
    _ ≤ (max C 0 * (Real.sqrt 2 / Real.sqrt (ε ^ 2 * t))) * ‖diffOp ε (t / 2) u‖ := by
          rw [← norm_l1_eq_integral (diffOp ε (t / 2) u)]
          exact mul_le_mul_of_nonneg_right hpart_le (norm_nonneg _)
    _ ≤ (max C 0 * Real.sqrt 2 / Real.sqrt (ε ^ 2 * t)) * ‖u‖ := by
          rw [mul_div_assoc']
          exact mul_le_mul_of_nonneg_left (diffOp_apply_norm_le ε (t / 2) u) (by positivity)

private theorem integrable_laplacian_heatKernel {s : ℝ} (hs : 0 < s) :
    Integrable (Δ (TauCeti.heatKernel s : R2 → ℝ)) := by
  have hcont : Continuous (Δ (TauCeti.heatKernel s : R2 → ℝ)) :=
    (TauCeti.contDiff_heatKernel s (k := 2)).continuous_laplacian
  refine ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := R2) hs 2).norm.const_mul
    (Module.finrank ℝ R2 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hle := TauCeti.norm_laplacian_le (TauCeti.heatKernel s : R2 → ℝ) y
  rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at hle

private theorem tendsto_genQuot_diffOp {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    Tendsto (fun h : ℝ ↦ (1 / h) • (diffOp ε h (diffOp ε t u) - diffOp ε t u)) (𝓝[>] 0)
      (𝓝 ((ε ^ 2) •
        TauCeti.convolutionLp ENNReal.one_ne_top
          (Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ)) volume u)) := by
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_pos hε) ht
  have hΔ_int : Integrable (Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ)) :=
    integrable_laplacian_heatKernel hs
  let kL : R2 → ℝ := Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ)
  let L : L1R2 := (ε ^ 2) • TauCeti.convolutionLp ENNReal.one_ne_top kL volume u
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨C, hC0, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := R2) 0 le_rfl
  let B : ℝ := 2 * C * ε ^ 2 * (ε ^ 2 * t) ^ (-1 : ℝ)
  let dom : R2 → ℝ := fun y ↦ B * TauCeti.heatKernel (8 * (ε ^ 2 * t)) y + ε ^ 2 * ‖kL y‖
  have hdom_int : Integrable dom :=
    ((TauCeti.integrable_heatKernel (by positivity)).const_mul B).add (hΔ_int.norm.const_mul _)
  have hk_tendsto :
      Tendsto
        (fun h : ℝ ↦ ∫ y : R2,
          ‖(1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
              TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y‖)
        (𝓝[>] 0) (𝓝 0) := by
    have ht_nhds : Ioo 0 t ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht
    have hpt : ∀ y : R2,
        Tendsto
          (fun h : ℝ ↦
            ‖(1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
                TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y‖)
          (𝓝[>] 0) (𝓝 0) := by
      intro y
      have hderiv :
          HasDerivAt (fun h : ℝ ↦ TauCeti.heatKernel (ε ^ 2 * t + ε ^ 2 * h) y)
            (ε ^ 2 * kL y) 0 := by
        have h1 :
            HasDerivAt (fun r : ℝ ↦ TauCeti.heatKernel r y) (kL y)
              (ε ^ 2 * t + ε ^ 2 * 0) := by
          simpa only [mul_zero, add_zero] using TauCeti.hasDerivAt_heatKernel hs y
        have h2 : HasDerivAt (fun h : ℝ ↦ ε ^ 2 * t + ε ^ 2 * h) (ε ^ 2) 0 := by
          simpa using ((hasDerivAt_id 0).const_mul (ε ^ 2)).const_add (ε ^ 2 * t)
        exact (h1.comp 0 h2).congr_deriv (mul_comm _ _)
      have hslope := hderiv.tendsto_slope_zero_right
      have hnorm :
          Tendsto
            (fun h : ℝ ↦
              ‖h⁻¹ • (TauCeti.heatKernel (ε ^ 2 * t + ε ^ 2 * (0 + h)) y -
                  TauCeti.heatKernel (ε ^ 2 * t + ε ^ 2 * 0) y) -
                ε ^ 2 * kL y‖)
            (𝓝[>] 0) (𝓝 0) := by
        have hsn := (hslope.sub_const (ε ^ 2 * kL y)).norm
        rwa [sub_self, norm_zero] at hsn
      refine hnorm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp only [smul_eq_mul, zero_add, mul_zero, add_zero, one_div, mul_add]
    have hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable
          (fun y : R2 ↦
            ‖(1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
                TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y‖)
          volume := by
      refine Eventually.of_forall fun h ↦ ?_
      have hc1 : Continuous (TauCeti.heatKernel (ε ^ 2 * (t + h)) : R2 → ℝ) :=
        (TauCeti.contDiff_heatKernel _ (k := 0)).continuous
      have hc2 : Continuous (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ) :=
        (TauCeti.contDiff_heatKernel _ (k := 0)).continuous
      have hc3 : Continuous kL := (TauCeti.contDiff_heatKernel _ (k := 2)).continuous_laplacian
      exact ((((hc1.sub hc2).const_smul (1 / h)).sub
        (hc3.const_smul (ε ^ 2))).norm).aestronglyMeasurable
    have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ y : R2,
        ‖‖(1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
            TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y‖‖ ≤ dom y := by
      filter_upwards [ht_nhds] with h hh
      refine ae_of_all _ fun y ↦ ?_
      have hh0 : 0 < h := hh.1
      have hht : h ≤ t := hh.2.le
      let a : ℝ := ε ^ 2 * t
      let b : ℝ := ε ^ 2 * (t + h)
      have ha : 0 < a := hs
      have hab : a ≤ b := by dsimp [a, b]; nlinarith [sq_nonneg ε]
      have hb2 : b ≤ 2 * a := by dsimp [a, b]; nlinarith [sq_nonneg ε]
      have hsub_eq :
          |TauCeti.heatKernel b y - TauCeti.heatKernel a y| =
            ‖iteratedFDeriv ℝ 0 (TauCeti.heatKernel b) y -
              iteratedFDeriv ℝ 0 (TauCeti.heatKernel a) y‖ := by
        rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
          Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      have hdiff_le := hC a b ha hab hb2 y
      rw [Real.rpow_zero, mul_one, ← hsub_eq] at hdiff_le
      have hK_comp : TauCeti.heatKernel (4 * b) y ≤ 2 * TauCeti.heatKernel (8 * a) y := by
        have h4b : 0 < 4 * b := by positivity
        have h4b8a : 4 * b ≤ 8 * a := by linarith
        have hcomp := TauCeti.heatKernel_le_mul_heatKernel h4b h4b8a y
        rw [r2_finrank_eq, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num,
          Real.rpow_one] at hcomp
        have hratio : 8 * a / (4 * b) ≤ 2 := by
          rw [div_le_iff₀ h4b]
          linarith
        exact hcomp.trans (mul_le_mul_of_nonneg_right hratio
          (TauCeti.heatKernel_pos (by positivity) y).le)
      have h1 :
          ‖(1 / h) * (TauCeti.heatKernel b y - TauCeti.heatKernel a y)‖ ≤
            B * TauCeti.heatKernel (8 * (ε ^ 2 * t)) y := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hh0)]
        have hba : b - a = ε ^ 2 * h := by dsimp [a, b]; ring
        simp only [Nat.cast_zero] at hdiff_le
        rw [hba, show (0 - 0 - 2 : ℝ) / 2 = -1 by norm_num] at hdiff_le
        calc (1 / h) * |TauCeti.heatKernel b y - TauCeti.heatKernel a y|
            ≤ (1 / h) * (C * (ε ^ 2 * h) * a ^ (-1 : ℝ) * TauCeti.heatKernel (4 * b) y) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ ≤ (1 / h) * (C * (ε ^ 2 * h) * a ^ (-1 : ℝ) *
                (2 * TauCeti.heatKernel (8 * a) y)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hK_comp (by positivity)
          _ = B * TauCeti.heatKernel (8 * (ε ^ 2 * t)) y := by
              dsimp only [B, a]
              field_simp [hh0.ne']
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add h1 ?_
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ε)]
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence dom hmeas hbound hdom_int
        (ae_of_all _ hpt)
  have hnorm_le : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖(1 / h) • (diffOp ε h (diffOp ε t u) - diffOp ε t u) - L‖ ≤
        (∫ y : R2,
          ‖(1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
              TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y‖) * ‖u‖ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hth : 0 < ε ^ 2 * (t + h) := mul_pos (sq_pos_of_pos hε) (add_pos ht hh)
    have hth' : (ε ^ 2 * (t + h)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hth).ne'
    have hs' : (ε ^ 2 * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
    have h1 :
        diffOp ε h (diffOp ε t u) =
          ∫ y : R2, TauCeti.heatKernel (ε ^ 2 * (t + h)) y • volume.translateLp 1 (-y) u := by
      rw [← diffOp_add_apply ε hh.le ht.le u, add_comm h t,
        diffOp_eq_heatSemigroup_realOperator, StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hth' u, Real.coe_toNNReal _ hth.le]
    have h2 :
        diffOp ε t u =
          ∫ y : R2, TauCeti.heatKernel (ε ^ 2 * t) y • volume.translateLp 1 (-y) u := by
      rw [diffOp_eq_heatSemigroup_realOperator, StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hs' u, Real.coe_toNNReal _ hs.le]
    have h3 :
        L = ∫ y : R2, (ε ^ 2 * kL y) • volume.translateLp 1 (-y) u := by
      dsimp only [L]
      rw [TauCeti.convolutionLp_apply ENNReal.one_ne_top hΔ_int u, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [smul_smul]
    let hi1 := TauCeti.integrable_smul_translateLp ENNReal.one_ne_top
      (TauCeti.integrable_heatKernel hth) u
    let hi2 := TauCeti.integrable_smul_translateLp ENNReal.one_ne_top
      (TauCeti.integrable_heatKernel hs) u
    let hi3 : Integrable (fun y : R2 ↦ (ε ^ 2 * kL y) • volume.translateLp 1 (-y) u) :=
      ((TauCeti.integrable_smul_translateLp ENNReal.one_ne_top hΔ_int u).smul (ε ^ 2)).congr
        (ae_of_all _ fun y ↦ by dsimp only [kL]; rw [Pi.smul_apply, smul_smul])
    let hi12 : Integrable fun y : R2 ↦ (1 / h) •
        (TauCeti.heatKernel (ε ^ 2 * (t + h)) y • volume.translateLp 1 (-y) u -
          TauCeti.heatKernel (ε ^ 2 * t) y • volume.translateLp 1 (-y) u) :=
      (hi1.sub hi2).smul (1 / h)
    have heq :
        (1 / h) • (diffOp ε h (diffOp ε t u) - diffOp ε t u) - L =
          ∫ y : R2,
            ((1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
                TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y) •
              volume.translateLp 1 (-y) u := by
      rw [h1, h2, h3, ← integral_sub hi1 hi2, ← integral_smul, ← integral_sub hi12 hi3]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [smul_sub, sub_smul, smul_smul]
      module
    rw [heq]
    calc
      ‖∫ y : R2,
            ((1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
                TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y) •
              volume.translateLp 1 (-y) u‖
          ≤ ∫ y : R2,
              ‖((1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
                  TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y) •
                volume.translateLp 1 (-y) u‖ :=
            norm_integral_le_integral_norm _
      _ = (∫ y : R2,
            ‖(1 / h) * (TauCeti.heatKernel (ε ^ 2 * (t + h)) y -
                TauCeti.heatKernel (ε ^ 2 * t) y) - ε ^ 2 * kL y‖) * ‖u‖ := by
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [norm_smul, LinearIsometryEquiv.norm_map]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le ?_
  simpa using hk_tendsto.mul_const ‖u‖

/-- Instantaneous analyticity domain inclusion: `T_{ε²Δ}(t) u ∈ D(A)` for all `ε > 0, t > 0`. -/
theorem diffOp_mem_domain_of_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    diffOp ε t u ∈ (diffGen ε).domain := by
  rw [diffGen_domain_eq]
  exact ((diffSemigroup ε).toStronglyContinuousSemigroup.mem_domain_iff_tendsto _).mpr
    ⟨_, tendsto_genQuot_diffOp hε ht u⟩

theorem diffGen_diffOp_eq_smul_convolutionLp {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    diffGen ε ⟨diffOp ε t u, diffOp_mem_domain_of_pos hε ht u⟩ =
      (ε ^ 2) •
        TauCeti.convolutionLp ENNReal.one_ne_top
          (Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ)) volume u := by
  have hmem : diffOp ε t u ∈ (diffSemigroup ε).toStronglyContinuousSemigroup.domain := by
    rw [← diffGen_domain_eq]
    exact diffOp_mem_domain_of_pos hε ht u
  have h := (diffSemigroup ε).toStronglyContinuousSemigroup.generator_eq_of_tendsto hmem
    (tendsto_genQuot_diffOp hε ht u)
  exact (congrArg (diffSemigroup ε).toStronglyContinuousSemigroup.generator
    (Subtype.ext rfl)).trans h

theorem diffGen_diffOp_ae_eq_laplacian {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2) :
    (diffGen ε ⟨diffOp ε t u, diffOp_mem_domain_of_pos hε ht u⟩ : R2 → ℝ) =ᵐ[volume]
      fun x ↦ ε ^ 2 * Δ (diffSmoothRep ε t u) x := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hr : 0 < ε ^ 2 * (t / 2) := mul_pos (sq_pos_of_pos hε) ht2
  have hsplit : diffOp ε t u = diffOp ε (t / 2) (diffOp ε (t / 2) u) := by
    rw [← diffOp_add_apply ε ht2.le ht2.le, add_halves]
  have hgen_eq :
      diffGen ε ⟨diffOp ε t u, diffOp_mem_domain_of_pos hε ht u⟩ =
        (ε ^ 2) •
          TauCeti.convolutionLp ENNReal.one_ne_top
            (Δ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ)) volume (diffOp ε (t / 2) u) := by
    have h1 := diffGen_diffOp_eq_smul_convolutionLp hε ht2 (diffOp ε (t / 2) u)
    convert h1 using 2
    exact Subtype.ext hsplit
  rw [hgen_eq]
  obtain ⟨M, hM⟩ := exists_ae_norm_le_diffOp hε ht2 u
  have hae_conv :=
    TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top
      (integrable_laplacian_heatKernel hr) (Lp.memLp (diffOp ε (t / 2) u))
  rw [Lp.toLp_coeFn] at hae_conv
  filter_upwards [Lp.coeFn_smul (ε ^ 2)
    (TauCeti.convolutionLp ENNReal.one_ne_top
      (Δ (TauCeti.heatKernel (ε ^ 2 * (t / 2)) : R2 → ℝ)) volume (diffOp ε (t / 2) u)),
    hae_conv] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, diffSmoothRep_eq_heatKernel_convolution_half hε ht u,
    TauCeti.laplacian_heatKernel_convolution hr (Lp.aestronglyMeasurable _) hM x]

/-- Analyticity bound for the diffusive semigroup (`Section 3.3`):
`‖A T_{ε²Δ}(t) u‖₁ ≤ (C₁ / t) ‖u‖₁` uniformly in `ε > 0`, `t > 0`, `u ∈ L¹(ℝ²)`. -/
theorem exists_norm_diffGen_diffOp_le :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : L1R2),
      ‖diffGen ε ⟨diffOp ε t u, diffOp_mem_domain_of_pos hε ht u⟩‖ ≤ (C₁ / t) * ‖u‖ := by
  obtain ⟨C, hC⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := R2) 2
  refine ⟨2 * max C 0, by positivity, fun {ε t} hε ht u ↦ ?_⟩
  have hs : 0 < ε ^ 2 * t := mul_pos (sq_pos_of_pos hε) ht
  have hΔ_norm :
      ∫ y : R2, ‖Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ) y‖ ≤
        (2 * max C 0) * (ε ^ 2 * t)⁻¹ := by
    have hpt :
        ∀ y : R2, ‖Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ) y‖ ≤
          (2 : ℝ) * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ) y‖ := fun y ↦ by
      have hle := TauCeti.norm_laplacian_le (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ) y
      rw [r2_finrank_eq, Nat.cast_ofNat, ← norm_iteratedFDeriv_one,
        norm_iteratedFDeriv_fderiv] at hle
      exact hle
    have h1 :
        ∫ y : R2, ‖Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ) y‖ ≤
          2 * (C * (ε ^ 2 * t) ^ (-1 : ℝ)) := by
      refine (integral_mono (integrable_laplacian_heatKernel hs).norm
        ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := R2) hs 2).norm.const_mul 2)
        hpt).trans ?_
      rw [integral_const_mul]
      have hC' := hC _ hs
      norm_num at hC'
      exact mul_le_mul_of_nonneg_left hC' zero_le_two
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left C 0) zero_le_two) (by positivity)
  rw [diffGen_diffOp_eq_smul_convolutionLp hε ht u, norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
  have hconv_le :=
    (TauCeti.convolutionLp ENNReal.one_ne_top
      (Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ)) volume).le_of_opNorm_le
      (TauCeti.norm_convolutionLp_le ENNReal.one_ne_top _) u
  calc
    ε ^ 2 *
        ‖TauCeti.convolutionLp ENNReal.one_ne_top
          (Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ)) volume u‖
        ≤ ε ^ 2 * ((∫ y : R2, ‖Δ (TauCeti.heatKernel (ε ^ 2 * t) : R2 → ℝ) y‖) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hconv_le (sq_nonneg ε)
    _ ≤ ε ^ 2 * (((2 * max C 0) * (ε ^ 2 * t)⁻¹) * ‖u‖) := by
          gcongr
    _ = (2 * max C 0 / t) * ‖u‖ := by
          field_simp [hε.ne', ht.ne']

/-! ### Section 5: `C²_c(ℝ²)` Laplacian core (`Magal-article.tex:560-575`) -/

theorem tendsto_diffOp_sub_of_contDiff_hasCompactSupport {ε : ℝ} (hε : 0 < ε) {φ : R2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {u v : L1R2} (hu : (u : R2 → ℝ) =ᵐ[volume] φ)
    (hv : (v : R2 → ℝ) =ᵐ[volume] fun x ↦ ε ^ 2 * Δ φ x) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (diffOp ε t u - u)) (𝓝[>] 0) (𝓝 v) := by
  let S :=
    (TauCeti.heatSemigroup (E := R2) (F := ℝ) ENNReal.one_ne_top).toStronglyContinuousSemigroup
  let w : L1R2 := (hφ.continuous_laplacian.memLp_of_hasCompactSupport hc.laplacian).toLp (Δ φ)
  have hw : (w : R2 → ℝ) =ᵐ[volume] Δ φ := MemLp.coeFn_toLp _
  have hS :
      Tendsto (fun s : ℝ ↦ (1 / s) • (S.realOperator s u - u)) (𝓝[>] 0) (𝓝 w) :=
    TauCeti.tendsto_heatSemigroup_sub ENNReal.one_ne_top hφ hc hu hw
  have hmul : Tendsto (fun t : ℝ ↦ ε ^ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id').tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos (sq_pos_of_pos hε) ht)
  have hv_eq : (ε ^ 2) • w = v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (ε ^ 2) w, hw, hv] with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3]
  rw [← hv_eq]
  refine ((hS.comp hmul).const_smul (ε ^ 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, diffOp_eq_heatSemigroup_realOperator, smul_smul]
  congr 1
  field_simp [hε.ne', ht.ne']

theorem mem_domain_diffGen_of_contDiff_hasCompactSupport {ε : ℝ} (hε : 0 < ε) {φ : R2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {u : L1R2} (hu : (u : R2 → ℝ) =ᵐ[volume] φ) :
    u ∈ (diffGen ε).domain := by
  have hv_mem : MemLp (fun x : R2 ↦ ε ^ 2 * Δ φ x) 1 volume :=
    ((hφ.continuous_laplacian.const_mul (ε ^ 2)).memLp_of_hasCompactSupport
      (hc.laplacian.comp_left (mul_zero _)))
  rw [diffGen_domain_eq]
  exact ((diffSemigroup ε).toStronglyContinuousSemigroup.mem_domain_iff_tendsto u).mpr
    ⟨_, tendsto_diffOp_sub_of_contDiff_hasCompactSupport hε hφ hc hu hv_mem.coeFn_toLp⟩

theorem diffGen_apply_of_contDiff_hasCompactSupport {ε : ℝ} (hε : 0 < ε) {φ : R2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {u v : L1R2} (hu : (u : R2 → ℝ) =ᵐ[volume] φ)
    (hv : (v : R2 → ℝ) =ᵐ[volume] fun x ↦ ε ^ 2 * Δ φ x) :
    diffGen ε ⟨u, mem_domain_diffGen_of_contDiff_hasCompactSupport hε hφ hc hu⟩ = v := by
  have hu_dom : u ∈ (diffSemigroup ε).toStronglyContinuousSemigroup.domain := by
    rw [← diffGen_domain_eq]
    exact mem_domain_diffGen_of_contDiff_hasCompactSupport hε hφ hc hu
  have h := (diffSemigroup ε).toStronglyContinuousSemigroup.generator_eq_of_tendsto hu_dom
    (tendsto_diffOp_sub_of_contDiff_hasCompactSupport hε hφ hc hu hv)
  exact (congrArg (diffSemigroup ε).toStronglyContinuousSemigroup.generator
    (Subtype.ext rfl)).trans h

/-- Graph of `ε² Δ` restricted to `C²_c(ℝ²)` embedded in `L¹(ℝ²) × L¹(ℝ²)` (`Section 3.1`). -/
def laplacianCc2Graph (ε : ℝ) : Set (L1R2 × L1R2) :=
  {p : L1R2 × L1R2 | ∃ φ : R2 → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
    (p.1 : R2 → ℝ) =ᵐ[volume] φ ∧ (p.2 : R2 → ℝ) =ᵐ[volume] fun x ↦ ε ^ 2 * Δ φ x}

theorem laplacianCc2Graph_def (ε : ℝ) :
    laplacianCc2Graph ε =
      {p : L1R2 × L1R2 | ∃ φ : R2 → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
        (p.1 : R2 → ℝ) =ᵐ[volume] φ ∧ (p.2 : R2 → ℝ) =ᵐ[volume] fun x ↦ ε ^ 2 * Δ φ x} :=
  (rfl)

theorem mem_laplacianCc2Graph_iff (ε : ℝ) (p : L1R2 × L1R2) :
    p ∈ laplacianCc2Graph ε ↔
      ∃ φ : R2 → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
        (p.1 : R2 → ℝ) =ᵐ[volume] φ ∧ (p.2 : R2 → ℝ) =ᵐ[volume] fun x ↦ ε ^ 2 * Δ φ x :=
  Iff.rfl

private theorem diffOp_pair_mem_closure_laplacianCc2Graph {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (u : L1R2) :
    (diffOp ε δ u, diffGen ε ⟨diffOp ε δ u, diffOp_mem_domain_of_pos hε hδ u⟩) ∈
      closure (laplacianCc2Graph ε) := by
  let w : R2 → ℝ := diffSmoothRep ε δ u
  have hw_smooth : ContDiff ℝ 2 w :=
    (contDiff_diffSmoothRep hε hδ u).of_le (by simp)
  have hw_c1w11 : IsC1W11 w := isC1W11_diffSmoothRep hε hδ u
  have hw_int : Integrable w := ((isC1W11_def _).mp hw_c1w11).2.1
  have hw_ae : (diffOp ε δ u : R2 → ℝ) =ᵐ[volume] w := diffOp_ae_eq_diffSmoothRep hε hδ u
  let v := diffGen ε ⟨diffOp ε δ u, diffOp_mem_domain_of_pos hε hδ u⟩
  have hv_ae : (v : R2 → ℝ) =ᵐ[volume] fun x ↦ ε ^ 2 * Δ w x :=
    diffGen_diffOp_ae_eq_laplacian hε hδ u
  have hΔw_int : Integrable (Δ w) := by
    have hv_int : Integrable (v : R2 → ℝ) := memLp_one_iff_integrable.mp (Lp.memLp v)
    have heq : (fun x : R2 ↦ (ε ^ 2)⁻¹ * (v : R2 → ℝ) x) =ᵐ[volume] Δ w :=
      hv_ae.mono fun x hx ↦ by
        dsimp only
        rw [hx, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]
    exact (hv_int.const_mul (ε ^ 2)⁻¹).congr heq
  let χ : ContDiffBump (0 : R2) := default
  let χR : ℝ → R2 → ℝ := fun R x ↦ χ (R⁻¹ • x)
  let φR : ℝ → R2 → ℝ := fun R x ↦ χR R x * w x
  have hχ_smooth : ContDiff ℝ 2 (χ : R2 → ℝ) := χ.contDiff
  have hχ_supp : HasCompactSupport (χ : R2 → ℝ) := χ.hasCompactSupport
  obtain ⟨M1, hM1⟩ :=
    (hχ_smooth.continuous_fderiv
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).norm.bounded_above_of_compact_support
      (hχ_supp.fderiv ℝ).norm
  obtain ⟨M2, hM2⟩ := hχ_smooth.continuous_laplacian.norm.bounded_above_of_compact_support
    hχ_supp.laplacian.norm
  have hχR_cont : ∀ R : ℝ, ContDiff ℝ 2 (χR R) := fun R ↦
    hχ_smooth.comp (contDiff_const_smul R⁻¹)
  have hφR_mem1 : ∀ R : ℝ, MemLp (φR R) 1 volume := fun R ↦
    memLp_one_iff_integrable.mpr <|
      (hw_int.bdd_mul (hχR_cont R).continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (χ.nonneg' _)]
          exact χ.le_one))
  have hφR_supp : ∀ {R : ℝ}, 0 < R → HasCompactSupport (φR R) := fun {R} hR ↦
    (hχ_supp.comp_smul (inv_ne_zero hR.ne')).mul_right
  have hΔφR_mem1 : ∀ {R : ℝ}, 0 < R → MemLp (fun x ↦ ε ^ 2 * Δ (φR R) x) 1 volume :=
    fun {R} hR ↦
      (((hχR_cont R).mul hw_smooth).continuous_laplacian.const_mul
        (ε ^ 2)).memLp_of_hasCompactSupport ((hφR_supp hR).laplacian.comp_left (mul_zero _))
  have hφR_lim : ∀ x : R2, Tendsto (fun R : ℝ ↦ φR R x) atTop (𝓝 (w x)) := fun x ↦ by
    have hev : ∀ᶠ R : ℝ in atTop, φR R x = w x := by
      filter_upwards [eventually_ge_atTop (max 1 ‖x‖)] with R hR
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
      have hball : R⁻¹ • x ∈ Metric.closedBall (0 : R2) χ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
          hRpos.le)]
        change R⁻¹ * ‖x‖ ≤ (1 : ℝ)
        rw [inv_mul_le_iff₀ hRpos, mul_one]
        exact le_trans (le_max_right _ _) hR
      simp [φR, χR, χ.one_of_mem_closedBall hball]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have h_tend1 :
      Tendsto (fun R : ℝ ↦ (hφR_mem1 R).toLp (φR R)) atTop (𝓝 (diffOp ε δ u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h1 :
        Tendsto (fun R : ℝ ↦ eLpNorm (φR R - w) 1 volume) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.one_ne_top
        (Eventually.of_forall fun R ↦ (hφR_mem1 R).aestronglyMeasurable) hw_c1w11.memLp (C := 2)
        (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
          change ‖φR R x - w x‖ₑ ≤ (2 : ℝ≥0) * ‖w x‖ₑ
          have hsub : ‖φR R x - w x‖ ≤ 1 * ‖w x‖ := by
            rw [show φR R x - w x = (χR R x - 1) * w x by dsimp [φR]; ring, Real.norm_eq_abs,
              abs_mul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h0 : 0 ≤ χR R x := χ.nonneg' _
            have h1' : χR R x ≤ 1 := χ.le_one
            rw [abs_of_nonpos (sub_nonpos.mpr h1')]
            linarith
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
            ← Real.norm_eq_abs]
          refine (ENNReal.ofReal_le_ofReal hsub).trans ?_
          rw [one_mul]
          exact le_mul_of_one_le_left zero_le (by norm_num))
        (ae_of_all _ hφR_lim)
    refine h1.congr' (Eventually.of_forall fun R ↦ eLpNorm_congr_ae ?_)
    exact ((hφR_mem1 R).coeFn_toLp.symm).sub hw_ae.symm
  have hχR_grad_bound : ∀ {R : ℝ}, 0 < R → ∀ x : R2, ‖gradient (χR R) x‖ ≤ M1 / R := by
    intro R hR x
    have hfd : fderiv ℝ (χR R) x = R⁻¹ • fderiv ℝ (χ : R2 → ℝ) (R⁻¹ • x) := by
      have hdiff : DifferentiableAt ℝ (χ : R2 → ℝ) (R⁻¹ • x) :=
        (hχ_smooth.differentiable (by norm_num)) _
      have hcomp := (hdiff.hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul R⁻¹)).fderiv
      change fderiv ℝ ((χ : R2 → ℝ) ∘ fun y : R2 ↦ R⁻¹ • y) x = _
      rw [hcomp]
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul]
    change ‖(InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ (χR R) x)‖ ≤ M1 / R
    rw [LinearIsometryEquiv.norm_map, hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by simpa [norm_norm] using hM1 (R⁻¹ • x)) hR.le
  have hχR_lap_bound : ∀ {R : ℝ}, 0 < R → ∀ x : R2, |Δ (χR R) x| ≤ M2 / R ^ 2 := by
    intro R hR x
    have hsc := congrFun (TauCeti.laplacian_comp_smul_right R⁻¹ (χ : R2 → ℝ)) x
    change Δ (χR R) x = R⁻¹ ^ 2 * Δ (χ : R2 → ℝ) (R⁻¹ • x) at hsc
    rw [hsc, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM2 _) (sq_nonneg R)
  have h_tend2 :
      Tendsto (fun R : ℝ ↦ if hR : 0 < R then (hΔφR_mem1 hR).toLp _ else 0) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let t1 : ℝ → R2 → ℝ := fun R x ↦ ε ^ 2 * (χR R x * Δ w x - Δ w x)
    let t2 : ℝ → R2 → ℝ := fun R x ↦ ε ^ 2 * (2 * ⟪gradient (χR R) x, gradient w x⟫_ℝ)
    let t3 : ℝ → R2 → ℝ := fun R x ↦ ε ^ 2 * (w x * Δ (χR R) x)
    have ht1_norm : Tendsto (fun R : ℝ ↦ ∫ x : R2, ‖t1 R x‖) atTop (𝓝 0) := by
      have hmem : ∀ R : ℝ, MemLp (t1 R) 1 volume := fun R ↦
        memLp_one_iff_integrable.mpr <|
          (((hΔw_int.bdd_mul (hχR_cont R).continuous.aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (χ.nonneg' _)]
              exact χ.le_one)).sub hΔw_int).const_mul _)
      have hev := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.one_ne_top (l := atTop)
        (f := t1) (g := 0) (Eventually.of_forall fun R ↦ (hmem R).aestronglyMeasurable)
        (bound := fun x : R2 ↦ ε ^ 2 * ‖Δ w x‖)
        (memLp_one_iff_integrable.mpr (hΔw_int.norm.const_mul (ε ^ 2))) (C := 1)
        (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
          simp only [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, t1]
          have hle : ‖ε ^ 2 * (χR R x * Δ w x - Δ w x)‖ ≤ ε ^ 2 * ‖Δ w x‖ := by
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ε),
              show χR R x * Δ w x - Δ w x = (χR R x - 1) * Δ w x by ring, norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr χ.le_one)]
            linarith [χ.nonneg' (R⁻¹ • x)]
          rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
            Real.eNorm_of_nonneg (by positivity)]
          exact ENNReal.ofReal_le_ofReal hle)
        (ae_of_all _ fun x ↦ by
          have hev1 : ∀ᶠ R : ℝ in atTop, t1 R x = 0 := by
            filter_upwards [eventually_ge_atTop (max 1 ‖x‖)] with R hR
            have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
            have hball : R⁻¹ • x ∈ Metric.closedBall (0 : R2) χ.rIn := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
              change R⁻¹ * ‖x‖ ≤ (1 : ℝ)
              rw [inv_mul_le_iff₀ hRpos, mul_one]
              exact le_trans (le_max_right _ _) hR
            simp [t1, χR, χ.one_of_mem_closedBall hball]
          exact tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm))
      refine (ENNReal.tendsto_toReal (by simp)).comp hev |>.congr' ?_
      filter_upwards with R
      simp only [Function.comp_apply, sub_zero]
      rw [eLpNorm_one_eq_lintegral_eNorm (hmem R).aestronglyMeasurable]
      exact (integral_norm_eq_lintegral_eNorm (hmem R).aestronglyMeasurable).symm
    have ht2_norm : Tendsto (fun R : ℝ ↦ ∫ x : R2, ‖t2 R x‖) atTop (𝓝 0) := by
      have h0 :
          Tendsto (fun R : ℝ ↦ (ε ^ 2 * 2 * M1 / R) * ∫ x : R2, ‖gradient w x‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const
          (∫ x : R2, ‖gradient w x‖)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        ?_ h0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hw_c1w11.integrable_gradient.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
      dsimp only [t2]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ε), Real.norm_of_nonneg zero_le_two]
      calc ε ^ 2 * (2 * ‖⟪gradient (χR R) x, gradient w x⟫_ℝ‖)
          ≤ ε ^ 2 * (2 * (‖gradient (χR R) x‖ * ‖gradient w x‖)) := by
            gcongr; exact norm_inner_le_norm _ _
        _ ≤ ε ^ 2 * (2 * ((M1 / R) * ‖gradient w x‖)) := by
            gcongr; exact hχR_grad_bound hR x
        _ = ε ^ 2 * 2 * M1 / R * ‖gradient w x‖ := by ring
    have ht3_norm : Tendsto (fun R : ℝ ↦ ∫ x : R2, ‖t3 R x‖) atTop (𝓝 0) := by
      have h0 :
          Tendsto (fun R : ℝ ↦ (ε ^ 2 * M2 / R ^ 2) * ∫ x : R2, ‖w x‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).mul_const (∫ x : R2, ‖w x‖)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        ?_ h0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hw_int.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
      dsimp only [t3]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ε), Real.norm_eq_abs]
      calc ε ^ 2 * (‖w x‖ * |Δ (χR R) x|)
          ≤ ε ^ 2 * (‖w x‖ * (M2 / R ^ 2)) := by
            gcongr; exact hχR_lap_bound hR x
        _ = ε ^ 2 * M2 / R ^ 2 * ‖w x‖ := by ring
    have hnorm_sum : ∀ᶠ R : ℝ in atTop,
        ‖(if hR : 0 < R then (hΔφR_mem1 hR).toLp _ else 0) - v‖ ≤
          (∫ x : R2, ‖t1 R x‖) + (∫ x : R2, ‖t2 R x‖) + ∫ x : R2, ‖t3 R x‖ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      split_ifs
      rw [norm_l1_eq_integral]
      have hae_sub :
          (fun x : R2 ↦ ‖((hΔφR_mem1 hR).toLp _ - v) x‖) =ᵐ[volume]
            fun x ↦ ‖t1 R x + t2 R x + t3 R x‖ := by
        filter_upwards [Lp.coeFn_sub ((hΔφR_mem1 hR).toLp _) v, (hΔφR_mem1 hR).coeFn_toLp,
          hv_ae] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
        have hleib := ((hχR_cont R).contDiffAt).laplacian_fun_mul hw_smooth.contDiffAt (x := x)
        change Δ (φR R) x = _ at hleib
        dsimp only [t1, t2, t3]
        rw [hleib]
        congr 1
        ring
      rw [integral_congr_ae hae_sub]
      have hi_t1 : Integrable (t1 R) :=
        (((hΔw_int.bdd_mul (hχR_cont R).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (χ.nonneg' _)]; exact χ.le_one)).sub hΔw_int).const_mul _)
      have hi_t2 : Integrable (t2 R) := by
        refine (hw_c1w11.integrable_gradient.norm.const_mul (ε ^ 2 * 2 * (M1 / R))).mono' ?_
          (ae_of_all _ fun x ↦ ?_)
        · have hgrad_w : Continuous (gradient w) :=
            (InnerProductSpace.toDual ℝ R2).symm.continuous.comp
              (hw_smooth.continuous_fderiv (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
          have hgrad_c : Continuous (gradient (χR R)) :=
            (InnerProductSpace.toDual ℝ R2).symm.continuous.comp
              ((hχR_cont R).continuous_fderiv (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
          exact ((hgrad_c.inner hgrad_w).const_mul (2 : ℝ) |>.const_mul
            (ε ^ 2)).aestronglyMeasurable
        · dsimp only [t2]
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ε),
            Real.norm_of_nonneg zero_le_two]
          calc ε ^ 2 * (2 * ‖⟪gradient (χR R) x, gradient w x⟫_ℝ‖)
              ≤ ε ^ 2 * (2 * (‖gradient (χR R) x‖ * ‖gradient w x‖)) := by
                gcongr; exact norm_inner_le_norm _ _
            _ ≤ ε ^ 2 * (2 * ((M1 / R) * ‖gradient w x‖)) := by
                gcongr; exact hχR_grad_bound hR x
            _ = ε ^ 2 * 2 * (M1 / R) * ‖gradient w x‖ := by ring
      have hi_t3 : Integrable (t3 R) := by
        refine (hw_int.norm.const_mul (ε ^ 2 * (M2 / R ^ 2))).mono'
          ((hw_smooth.continuous.mul
            (hχR_cont R).continuous_laplacian).const_mul (ε ^ 2)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        dsimp only [t3]
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ε), Real.norm_eq_abs]
        calc ε ^ 2 * (‖w x‖ * |Δ (χR R) x|)
            ≤ ε ^ 2 * (‖w x‖ * (M2 / R ^ 2)) := by
              gcongr; exact hχR_lap_bound hR x
          _ = ε ^ 2 * (M2 / R ^ 2) * ‖w x‖ := by ring
      have hi12 : Integrable fun x : R2 ↦ ‖t1 R x‖ + ‖t2 R x‖ := hi_t1.norm.add hi_t2.norm
      calc
        ∫ x : R2, ‖t1 R x + t2 R x + t3 R x‖
            ≤ ∫ x : R2, (‖t1 R x‖ + ‖t2 R x‖ + ‖t3 R x‖) := by
              refine integral_mono ((hi_t1.add hi_t2).add hi_t3).norm
                (hi12.add hi_t3.norm) fun x ↦ ?_
              exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ = (∫ x : R2, ‖t1 R x‖) + (∫ x : R2, ‖t2 R x‖) + ∫ x : R2, ‖t3 R x‖ := by
            rw [integral_add hi12 hi_t3.norm, integral_add hi_t1.norm hi_t2.norm]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_sum ?_
    simpa using (ht1_norm.add ht2_norm).add ht3_norm
  refine mem_closure_of_tendsto (h_tend1.prodMk_nhds h_tend2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
  split_ifs
  exact ⟨φR R, (hχR_cont R).mul hw_smooth, hφR_supp hR,
    (hφR_mem1 R).coeFn_toLp, (hΔφR_mem1 hR).coeFn_toLp⟩

/-- Graph closure characterization (`Section 3.1`): for `ε > 0`, the graph of `diffGen ε` is the
closure in `L¹(ℝ²) × L¹(ℝ²)` of the graph of `ε² Δ` on `C²_c(ℝ²)`. -/
theorem closure_laplacianCc2Graph_eq_diffGen_graph {ε : ℝ} (hε : 0 < ε) :
    closure (laplacianCc2Graph ε) = ((diffGen ε).graph : Set (L1R2 × L1R2)) := by
  refine subset_antisymm ?_ ?_
  · refine (isClosed_diffGen ε).closure_subset_iff.mpr ?_
    rintro ⟨u, v⟩ ⟨φ, hφ, hc, hu, hv⟩
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    refine ⟨⟨u, mem_domain_diffGen_of_contDiff_hasCompactSupport hε hφ hc hu⟩, rfl, ?_⟩
    dsimp only at hu hv ⊢
    exact diffGen_apply_of_contDiff_hasCompactSupport hε hφ hc hu hv
  · rintro ⟨u, v⟩ huv
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at huv
    obtain ⟨u', rfl, rfl⟩ := huv
    have hu_lim : Tendsto (fun δ : ℝ ↦ diffOp ε δ (u' : L1R2)) (𝓝[>] 0) (𝓝 (u' : L1R2)) := by
      have hc := ((continuous_diffOp_apply ε (u' : L1R2)).continuousAt (x := 0)).tendsto
      rw [diffOp_zero_apply] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hv_lim :
        Tendsto (fun δ : ℝ ↦ diffOp ε δ (diffGen ε u')) (𝓝[>] 0) (𝓝 (diffGen ε u')) := by
      have hc := ((continuous_diffOp_apply ε (diffGen ε u')).continuousAt (x := 0)).tendsto
      rw [diffOp_zero_apply] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine isClosed_closure.mem_of_tendsto (hu_lim.prodMk_nhds hv_lim) ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hcomm :
        diffGen ε ⟨diffOp ε δ (u' : L1R2), diffOp_mem_domain_of_pos hε hδ (u' : L1R2)⟩ =
          diffOp ε δ (diffGen ε u') := by
      convert diffGen_diffOp_apply ε δ u'
    rw [← hcomm]
    exact diffOp_pair_mem_closure_laplacianCc2Graph hε hδ (u' : L1R2)

/-! ### Section 6: Irreducibility (`Lemma 3.2`) -/

theorem heatKernel_convolution_nonneg_of_mem_l1PosCone {t : ℝ} (ht : 0 < t) {u : L1R2}
    (hu : u ∈ l1PosCone) (x : R2) : 0 ≤ (TauCeti.heatKernel t ⋆ (u : R2 → ℝ)) x := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg] at hu
  rw [convolution_def]
  have hu_sub : ∀ᵐ y : R2, 0 ≤ (u : R2 → ℝ) (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hu
  refine integral_nonneg_of_ae (hu_sub.mono fun y hy ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact mul_nonneg (TauCeti.heatKernel_pos ht y).le hy

/-- Strict pointwise positivity of heat convolution (`Lemma 3.2`): if `t > 0`, `u ∈ L¹₊(ℝ²)` and
`u ≠ 0`, then `(K_t ⋆ u)(x) > 0` for all `x ∈ ℝ²`. -/
theorem heatKernel_convolution_pos_of_mem_l1PosCone {t : ℝ} (ht : 0 < t) {u : L1R2}
    (hu : u ∈ l1PosCone) (hu0 : u ≠ 0) (x : R2) :
    0 < (TauCeti.heatKernel t ⋆ (u : R2 → ℝ)) x := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg] at hu
  have hu_sub : ∀ᵐ y : R2, 0 ≤ (u : R2 → ℝ) (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hu
  have hint :
      Integrable fun y : R2 ↦ (TauCeti.heatKernel t y) * (u : R2 → ℝ) (x - y) := by
    simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.lsmul ℝ ℝ)
        (TauCeti.memLp_heatKernel ht (q := ∞)) (Lp.memLp u) x
  have hnn : 0 ≤ᵐ[volume] fun y : R2 ↦ (TauCeti.heatKernel t y) * (u : R2 → ℝ) (x - y) :=
    hu_sub.mono fun y hy ↦ mul_nonneg (TauCeti.heatKernel_pos ht y).le hy
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint, pos_iff_ne_zero]
  intro hsupp
  have hae0 : (fun y : R2 ↦ TauCeti.heatKernel t y * (u : R2 → ℝ) (x - y)) =ᵐ[volume] 0 := by
    rwa [Filter.EventuallyEq, ae_iff]
  have hae_sub : (fun y : R2 ↦ (u : R2 → ℝ) (x - y)) =ᵐ[volume] 0 := by
    filter_upwards [hae0] with y hy
    simp only [Pi.zero_apply, mul_eq_zero] at hy
    exact hy.resolve_left (TauCeti.heatKernel_pos ht y).ne'
  have hae_u : (u : R2 → ℝ) =ᵐ[volume] 0 := by
    have hmp := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hae_sub
    filter_upwards [hmp] with z hz
    simpa [sub_sub_cancel] using hz
  exact hu0 (Lp.ext (hae_u.trans (Lp.coeFn_zero ℝ 1 volume).symm))

/-- Irreducibility of the purely diffusive semigroup (`Lemma 3.2`): for every `u ∈ L¹₊(ℝ²) \ {0}`,
`φ ∈ L^∞₊(ℝ²) \ {0}`, and `t > 0`, `∫ φ(x) (T_{ε²Δ}(t) u)(x) dx > 0`. -/
theorem diffSemigroup_irreducible {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) {u : L1R2}
    (hu : u ∈ l1PosCone) (hu0 : u ≠ 0) {φ : LInfR2} (hφ : φ ∈ lInfPosCone) (hφ0 : φ ≠ 0) :
    0 < ∫ x : R2, φ x * (diffOp ε t u) x := by
  have hφ_nn : 0 ≤ᵐ[volume] (φ : R2 → ℝ) :=
    (Lp.coeFn_nonneg φ).mpr (mem_lInfPosCone_iff φ |>.mp hφ)
  have hu_pos : ∀ᵐ x : R2, 0 < (diffOp ε t u : R2 → ℝ) x := by
    filter_upwards [diffOp_ae_eq_heatKernel_convolution hε ht u] with x hx
    rw [hx]
    exact heatKernel_convolution_pos_of_mem_l1PosCone (mul_pos (sq_pos_of_pos hε) ht) hu hu0 x
  have hint : Integrable fun x : R2 ↦ (φ : R2 → ℝ) x * (diffOp ε t u : R2 → ℝ) x :=
    Integrable.mul_of_top_right (memLp_one_iff_integrable.mp (Lp.memLp (diffOp ε t u)))
      (Lp.memLp φ)
  have hnn : 0 ≤ᵐ[volume] fun x : R2 ↦ (φ : R2 → ℝ) x * (diffOp ε t u : R2 → ℝ) x := by
    filter_upwards [hφ_nn, hu_pos] with x hx1 hx2
    exact mul_nonneg hx1 hx2.le
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint, pos_iff_ne_zero]
  intro hsupp
  have hae0 : (fun x : R2 ↦ (φ : R2 → ℝ) x * (diffOp ε t u : R2 → ℝ) x) =ᵐ[volume] 0 := by
    rwa [Filter.EventuallyEq, ae_iff]
  have hae_φ : (φ : R2 → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hae0, hu_pos] with x hx1 hx2
    simp only [Pi.zero_apply, mul_eq_zero] at hx1
    exact hx1.resolve_right hx2.ne'
  exact hφ0 (Lp.ext (hae_φ.trans (Lp.coeFn_zero ℝ ∞ volume).symm))

end Papers.arxiv_2309_17030

end
