module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2312_03295.Defs
public import TauCeti.Analysis.Sobolev.W1p.Multiplication

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2312_03295.EnergyMethod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Periodic-Dirichlet Sobolev Space `H¹_{per,0}((0, 1)²)` on the Channel Domain

Constructs the periodic-Dirichlet Sobolev Hilbert space `H¹_{per,0}((0, 1)²)` for Section 2
(`Channel_Domain.tex`) of Gie, Hong, Jung, and Lee (`arXiv:2312.03295`) and establishes the weak
formulation, Poincaré inequality, weighted integration by parts, Lax--Milgram well-posedness, and
weighted coercivity lower bound for `-ε Δu - u_y = f` on `Ω = (0, 1)²`.

## Main declarations

* `IsChannelPeriodicTest`, `ofChannelPeriodicTest`, `channelH1Per0Submodule`, `channelH1Per0`:
  the periodic-Dirichlet Sobolev space `H¹_{per,0}((0, 1)²)` as the closure in `W^{1,2}(Ω)` of
  `C²` `1`-periodic-in-`x` test functions vanishing near `y = 0` and `y = 1`.
* `IsWeakChannelSolution`: weak formulation of `\eqref{e:square}` on `H¹_{per,0}((0, 1)²)`.
* `channel_poincare_y`: 1D Poincaré inequality `‖w‖_{L²(Ω)} ≤ ‖∇w‖_{L²(Ω)}`.
* `setIntegral_mul_value_mul_grad_y_channel`, `setIntegral_value_mul_grad_y_channel`: weighted
  and unweighted integration-by-parts identities in `y`.
* `existsUnique_weakChannelSolution`: Lax--Milgram existence and uniqueness of `u^ε`.
* `mulChannelWeight`, `norm_value_mulChannelWeight_le`, `weighted_channel_energy_lower_bound`:
  linear-weight multiplier `(1 + y) w` and weighted coercivity estimate on `H¹_{per,0}((0, 1)²)`.

## Source correspondence

Corresponds to the periodic-Dirichlet boundary-value formulation `\eqref{e:square}` in
`Channel_Domain.tex`.

-/

public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology Gradient InnerProductSpace

/-! ### Channel Geometry, Fubini & Partial Derivative Helpers -/

private noncomputable def channelProjY : E2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (1 : Fin 2)

private lemma channelProjY_apply (p : E2) : channelProjY p = p 1 := rfl

private noncomputable def e2ToProdME : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma e2ToProdME_apply (p : E2) : e2ToProdME p = (p 0, p 1) := rfl

private lemma e2ToProdME_symm_apply (q : ℝ × ℝ) : e2ToProdME.symm q = mkE2 q.1 q.2 := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_e2ToProdME :
    MeasurePreserving e2ToProdME (volume : Measure E2) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma preimage_e2ToProdME_unitSquare :
    e2ToProdME ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = (channelOmega : Set E2) := by
  ext p
  simp only [mem_preimage, mem_prod, mem_Ioo, e2ToProdME_apply, mem_channelOmega_iff]
  tauto

/-- The unit channel `Ω = (0, 1)²` has Lebesgue measure `1`. -/
lemma volume_channelOmega : volume (channelOmega : Set E2) = 1 := by
  rw [← preimage_e2ToProdME_unitSquare,
    volume_preserving_e2ToProdME.measure_preimage
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet.nullMeasurableSet]
  simp [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]

/-- The channel `Ω = (0, 1)²` is contained in the closed ball `B̄(0, 2)`. -/
lemma channelOmega_subset_closedBall :
    (channelOmega : Set E2) ⊆ Metric.closedBall 0 2 := by
  intro p hp
  rw [mem_channelOmega_iff] at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg p]

private lemma setIntegral_channelOmega_eq_prod {g : E2 → ℝ} :
    ∫ p in (channelOmega : Set E2), g p =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g (mkE2 q.1 q.2) := by
  have hmp := volume_preserving_e2ToProdME.symm
  have hpre : e2ToProdME.symm ⁻¹' (channelOmega : Set E2) = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [← preimage_e2ToProdME_unitSquare]
    ext q
    simp
  rw [← hpre, ← hmp.setIntegral_preimage_emb e2ToProdME.symm.measurableEmbedding]
  simp_rw [e2ToProdME_symm_apply]

/-- Iterated Fubini formula (`x` outer, `y` inner) on the channel `Ω = (0, 1)²`. -/
lemma setIntegral_channelOmega_eq_xy {g : E2 → ℝ} (hg : Continuous g) :
    ∫ p in (channelOmega : Set E2), g p =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (mkE2 x y) := by
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ g (mkE2 q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume :=
    ((hg.comp continuous_mkE2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_channelOmega_eq_prod, Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- Iterated Fubini formula (`y` outer, `x` inner) on the channel `Ω = (0, 1)²`. -/
lemma setIntegral_channelOmega_eq_yx {g : E2 → ℝ} (hg : Continuous g) :
    ∫ p in (channelOmega : Set E2), g p =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g (mkE2 x y) := by
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ g (mkE2 q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume :=
    ((hg.comp continuous_mkE2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint' : Integrable (fun q : ℝ × ℝ ↦ g (mkE2 q.1 q.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [setIntegral_channelOmega_eq_prod, Measure.volume_eq_prod, setIntegral_prod _ hint,
    MeasureTheory.integral_integral_swap hint']
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- For a continuous function on `ℝ²`, its `y`-integral over `[0, 1]` is interval-integrable in
`x` on `[0, 1]`. -/
lemma intervalIntegrable_integral_channel {g : E2 → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, g (mkE2 x y)) volume 0 1 := by
  have hint : Integrable (fun q : ℝ × ℝ ↦ g (mkE2 q.1 q.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hg.comp continuous_mkE2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hleft := hint.integral_prod_left
  have heq : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, g (mkE2 x y)) =
      fun x ↦ ∫ y in Ioo (0 : ℝ) 1, g (mkE2 x y) := by
    funext x
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact hleft

private lemma hasDerivAt_mkE2_left (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mkE2 t y) (EuclideanSpace.single (0 : Fin 2) 1) x := by
  have hfun : (fun t : ℝ ↦ mkE2 t y) =
      fun t ↦ mkE2 0 y + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext t; ext i; fin_cases i <;> simp [mkE2_apply_zero, mkE2_apply_one]
  rw [hfun]
  simpa [one_smul] using ((hasDerivAt_id' x).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (mkE2 0 y)

private lemma hasDerivAt_mkE2_right (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mkE2 x t) (EuclideanSpace.single (1 : Fin 2) 1) y := by
  have hfun : (fun t : ℝ ↦ mkE2 x t) =
      fun t ↦ mkE2 x 0 + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext t; ext i; fin_cases i <;> simp [mkE2_apply_zero, mkE2_apply_one]
  rw [hfun]
  simpa [one_smul] using ((hasDerivAt_id' y).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (mkE2 x 0)

/-- Derivative of the horizontal slice `x ↦ u (mkE2 x (p 1))`. -/
lemma hasDerivAt_sliceX {u : E2 → ℝ} {p : E2} (hu : DifferentiableAt ℝ u p) :
    HasDerivAt (fun x ↦ u (mkE2 x (p 1)))
      (fderiv ℝ u p (EuclideanSpace.single (0 : Fin 2) 1)) (p 0) := by
  have hu' : HasFDerivAt u (fderiv ℝ u p) (mkE2 (p 0) (p 1)) := by
    rw [mkE2_eta]; exact hu.hasFDerivAt
  exact hu'.comp_hasDerivAt (p 0) (hasDerivAt_mkE2_left (p 0) (p 1))

/-- Derivative of the vertical slice `y ↦ u (mkE2 (p 0) y)`. -/
lemma hasDerivAt_sliceY {u : E2 → ℝ} {p : E2} (hu : DifferentiableAt ℝ u p) :
    HasDerivAt (fun y ↦ u (mkE2 (p 0) y))
      (fderiv ℝ u p (EuclideanSpace.single (1 : Fin 2) 1)) (p 1) := by
  have hu' : HasFDerivAt u (fderiv ℝ u p) (mkE2 (p 0) (p 1)) := by
    rw [mkE2_eta]; exact hu.hasFDerivAt
  exact hu'.comp_hasDerivAt (p 1) (hasDerivAt_mkE2_right (p 0) (p 1))

/-- Agreement of `partialX u` with the `0`-th component of the gradient `∇ u`. -/
lemma partialX_eq_gradient_zero {u : E2 → ℝ} {p : E2} (hu : DifferentiableAt ℝ u p) :
    partialX u p = (∇ u p) 0 := by
  rw [partialX_apply, (hasDerivAt_sliceX hu).deriv]
  have h0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ∇ u p⟫_ℝ = (∇ u p) 0 := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [← h0, real_inner_comm]
  exact (toDual_symm_apply (y := fderiv ℝ u p) (x := EuclideanSpace.single (0 : Fin 2) 1)).symm

/-- Agreement of `partialY u` with the `1`-st component of the gradient `∇ u`. -/
lemma partialY_eq_gradient_one' {u : E2 → ℝ} {p : E2} (hu : DifferentiableAt ℝ u p) :
    partialY u p = (∇ u p) 1 := by
  rw [partialY_apply, (hasDerivAt_sliceY hu).deriv]
  have h1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ∇ u p⟫_ℝ = (∇ u p) 1 := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [← h1, real_inner_comm]
  exact (toDual_symm_apply (y := fderiv ℝ u p) (x := EuclideanSpace.single (1 : Fin 2) 1)).symm

/-- Expansion of `⟪∇ u p, ∇ v p⟫_ℝ` in Cartesian partial derivatives. -/
lemma inner_gradient_eq_partials {u v : E2 → ℝ} {p : E2}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    ⟪∇ u p, ∇ v p⟫_ℝ = partialX u p * partialX v p + partialY u p * partialY v p := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, partialX_eq_gradient_zero hu,
    partialX_eq_gradient_zero hv, partialY_eq_gradient_one' hu, partialY_eq_gradient_one' hv]
  ring

/-- Derivative of the horizontal slice of `partialX u` for `C²` functions. -/
lemma hasDerivAt_partialX_sliceX {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (p : E2) :
    HasDerivAt (fun x ↦ partialX u (mkE2 x (p 1)))
      (fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1)) (p 0) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  have heval : HasFDerivAt
      (fun q ↦ fderiv ℝ u q (EuclideanSpace.single (0 : Fin 2) 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) 1)).comp
        (fderiv ℝ (fderiv ℝ u) p)) (mkE2 (p 0) (p 1)) := by
    rw [mkE2_eta]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) 1)).hasFDerivAt.comp
      p hfd.hasFDerivAt
  have hcomp := heval.comp_hasDerivAt (p 0) (hasDerivAt_mkE2_left (p 0) (p 1))
  have heq : (fun x ↦ fderiv ℝ u (mkE2 x (p 1)) (EuclideanSpace.single (0 : Fin 2) 1)) =
      fun x ↦ partialX u (mkE2 x (p 1)) := by
    funext x
    have hd := (hasDerivAt_sliceX (hu.differentiable (by norm_num) (mkE2 x (p 1)))).deriv
    simpa [partialX_apply, mkE2_apply_zero, mkE2_apply_one] using hd.symm
  simpa [Function.comp_def, heq] using hcomp

/-- Derivative of the vertical slice of `partialY u` for `C²` functions. -/
lemma hasDerivAt_partialY_sliceY {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (p : E2) :
    HasDerivAt (fun y ↦ partialY u (mkE2 (p 0) y))
      (fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1)) (p 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  have heval : HasFDerivAt
      (fun q ↦ fderiv ℝ u q (EuclideanSpace.single (1 : Fin 2) 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) 1)).comp
        (fderiv ℝ (fderiv ℝ u) p)) (mkE2 (p 0) (p 1)) := by
    rw [mkE2_eta]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) 1)).hasFDerivAt.comp
      p hfd.hasFDerivAt
  have hcomp := heval.comp_hasDerivAt (p 1) (hasDerivAt_mkE2_right (p 0) (p 1))
  have heq : (fun y ↦ fderiv ℝ u (mkE2 (p 0) y) (EuclideanSpace.single (1 : Fin 2) 1)) =
      fun y ↦ partialY u (mkE2 (p 0) y) := by
    funext y
    have hd := (hasDerivAt_sliceY (hu.differentiable (by norm_num) (mkE2 (p 0) y))).deriv
    simpa [partialY_apply, mkE2_apply_zero, mkE2_apply_one] using hd.symm
  simpa [Function.comp_def, heq] using hcomp

/-- Second pure `x`-derivative as the second Fréchet derivative along `e₀`. -/
lemma iteratedPartialXY_two_zero_eq_fderiv {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (p : E2) :
    iteratedPartialXY u 2 0 p =
      fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) := by
  rw [iteratedPartialXY_apply]
  simp only [iteratedDeriv_zero, iteratedDeriv_succ]
  exact (hasDerivAt_partialX_sliceX hu p).deriv

/-- Second pure `y`-derivative as the second Fréchet derivative along `e₁`. -/
lemma iteratedPartialXY_zero_two_eq_fderiv {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (p : E2) :
    iteratedPartialXY u 0 2 p =
      fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1) := by
  rw [iteratedPartialXY_apply]
  simp only [iteratedDeriv_zero, iteratedDeriv_succ]
  exact (hasDerivAt_partialY_sliceY hu p).deriv

/-- Cartesian expansion `Δ u = ∂_{xx} u + ∂_{yy} u` for `C²` functions on `ℝ²`. -/
lemma laplacian_eq_add_iteratedPartialXY {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (p : E2) :
    Δ u p = iteratedPartialXY u 2 0 p + iteratedPartialXY u 0 2 p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  have hcomp : ∀ v : E2,
      fderiv ℝ (fun y ↦ fderiv ℝ u y v) p v = fderiv ℝ (fderiv ℝ u) p v v := fun v ↦ by
    have hd := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hfd.hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) hd
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hfd,
    Fin.sum_univ_two, iteratedPartialXY_two_zero_eq_fderiv hu p,
    iteratedPartialXY_zero_two_eq_fderiv hu p]
  simp only [EuclideanSpace.basisFun_apply]
  rw [hcomp, hcomp]

/-! ### Channel Periodic-Dirichlet Sobolev Space `H¹_{per,0}((0, 1)²)` -/

/-- `C²` `1`-periodic-in-`x` test functions on `ℝ²` vanishing in a neighborhood of the horizontal
channel boundaries `y = 0` and `y = 1`. Their closure in `W^{1,2}((0, 1)²)` is the channel
periodic-Dirichlet Sobolev space `H¹_{per,0}((0, 1)²)`. -/
def IsChannelPeriodicTest (φ : E2 → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧
    (∀ x y : ℝ, φ (mkE2 (x + 1) y) = φ (mkE2 x y)) ∧
    (∃ δ > 0, ∀ p : E2, p 1 ≤ δ ∨ 1 - δ ≤ p 1 → φ p = 0)

lemma isChannelPeriodicTest_iff (φ : E2 → ℝ) :
    IsChannelPeriodicTest φ ↔
      ContDiff ℝ 2 φ ∧
        (∀ x y : ℝ, φ (mkE2 (x + 1) y) = φ (mkE2 x y)) ∧
        (∃ δ > 0, ∀ p : E2, p 1 ≤ δ ∨ 1 - δ ≤ p 1 → φ p = 0) := Iff.rfl

/-- Every `C²` function on `ℝ²` defines an element of `W^{1,2}(Ω)` on the channel `Ω = (0, 1)²`. -/
theorem exists_w1p_of_contDiff {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ u : TauCeti.W1p volume channelOmega 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (channelOmega : Set E2)] φ ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (channelOmega : Set E2)] ∇ φ :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    (hφ.of_le (by norm_num)).contDiffOn (isCompact_closedBall 0 2)
    channelOmega_subset_closedBall (subset_univ _)

/-- Canonical embedding of a channel periodic test function into `W^{1,2}((0, 1)²)`. -/
noncomputable def ofChannelPeriodicTest (φ : E2 → ℝ) (hφ : IsChannelPeriodicTest φ) :
    TauCeti.W1p volume channelOmega 2 :=
  Classical.choose (exists_w1p_of_contDiff hφ.1)

lemma value_ofChannelPeriodicTest_ae {φ : E2 → ℝ} (hφ : IsChannelPeriodicTest φ) :
    TauCeti.W1p.value (ofChannelPeriodicTest φ hφ)
      =ᵐ[volume.restrict (channelOmega : Set E2)] φ :=
  (Classical.choose_spec (exists_w1p_of_contDiff hφ.1)).1

lemma gradient_ofChannelPeriodicTest_ae {φ : E2 → ℝ} (hφ : IsChannelPeriodicTest φ) :
    TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ)
      =ᵐ[volume.restrict (channelOmega : Set E2)] ∇ φ :=
  (Classical.choose_spec (exists_w1p_of_contDiff hφ.1)).2

/-- The periodic-Dirichlet Sobolev subspace `H¹_{per,0}((0, 1)²) ⊂ W^{1,2}((0, 1)²)`:
the topological closure of the linear span of channel periodic test functions. -/
noncomputable def channelH1Per0Submodule : Submodule ℝ (TauCeti.W1p volume channelOmega 2) :=
  (Submodule.span ℝ {u : TauCeti.W1p volume channelOmega 2 |
    ∃ (φ : E2 → ℝ) (hφ : IsChannelPeriodicTest φ),
      u = ofChannelPeriodicTest φ hφ}).topologicalClosure

/-- The channel periodic-Dirichlet Hilbert space `H¹_{per,0}((0, 1)²)`. -/
abbrev channelH1Per0 : Type := channelH1Per0Submodule

/-- `channelH1Per0` is a complete Hilbert space as a closed subspace of `W^{1,2}((0, 1)²)`. -/
instance instCompleteSpaceChannelH1Per0 : CompleteSpace channelH1Per0 :=
  Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe

private lemma isChannelPeriodicTest_zero : IsChannelPeriodicTest (0 : E2 → ℝ) :=
  ⟨contDiff_const, fun _ _ ↦ rfl, ⟨1 / 4, by norm_num, fun _ _ ↦ rfl⟩⟩

private lemma isChannelPeriodicTest_add {φ ψ : E2 → ℝ}
    (hφ : IsChannelPeriodicTest φ) (hψ : IsChannelPeriodicTest ψ) :
    IsChannelPeriodicTest (fun p ↦ φ p + ψ p) := by
  rcases hφ.2.2 with ⟨δ₁, hδ₁, h0₁⟩
  rcases hψ.2.2 with ⟨δ₂, hδ₂, h0₂⟩
  refine ⟨hφ.1.add hψ.1, fun x y ↦ by dsimp only; rw [hφ.2.1 x y, hψ.2.1 x y],
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩⟩
  have hp1 : p 1 ≤ δ₁ ∨ 1 - δ₁ ≤ p 1 := by
    rcases hp with h | h
    · exact Or.inl (h.trans (min_le_left _ _))
    · exact Or.inr (by linarith [min_le_left δ₁ δ₂])
  have hp2 : p 1 ≤ δ₂ ∨ 1 - δ₂ ≤ p 1 := by
    rcases hp with h | h
    · exact Or.inl (h.trans (min_le_right _ _))
    · exact Or.inr (by linarith [min_le_right δ₁ δ₂])
  dsimp only
  rw [h0₁ p hp1, h0₂ p hp2, add_zero]

private lemma isChannelPeriodicTest_smul (c : ℝ) {φ : E2 → ℝ}
    (hφ : IsChannelPeriodicTest φ) :
    IsChannelPeriodicTest (fun p ↦ c * φ p) := by
  rcases hφ.2.2 with ⟨δ, hδ, h0⟩
  exact ⟨contDiff_const.mul hφ.1, fun x y ↦ by dsimp only; rw [hφ.2.1 x y],
    ⟨δ, hδ, fun p hp ↦ by dsimp only; rw [h0 p hp, mul_zero]⟩⟩

private lemma ofChannelPeriodicTest_ext_value {φ : E2 → ℝ} (hφ : IsChannelPeriodicTest φ)
    {u : TauCeti.W1p volume channelOmega 2}
    (hv : TauCeti.W1p.value u =ᵐ[volume.restrict (channelOmega : Set E2)] φ) :
    u = ofChannelPeriodicTest φ hφ := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  exact hv.trans (value_ofChannelPeriodicTest_ae hφ).symm

/-- A closed set containing every embedded channel periodic test function contains all of
`channelH1Per0Submodule`. -/
theorem channelH1Per0Submodule_subset_of_isClosed {s : Set (TauCeti.W1p volume channelOmega 2)}
    (hs : IsClosed s)
    (h : ∀ φ (hφ : IsChannelPeriodicTest φ), ofChannelPeriodicTest φ hφ ∈ s) :
    (channelH1Per0Submodule : Set (TauCeti.W1p volume channelOmega 2)) ⊆ s := by
  let S : Submodule ℝ (TauCeti.W1p volume channelOmega 2) :=
    { carrier := {u | ∃ (φ : E2 → ℝ) (hφ : IsChannelPeriodicTest φ),
        u = ofChannelPeriodicTest φ hφ}
      zero_mem' := ⟨0, isChannelPeriodicTest_zero,
        ofChannelPeriodicTest_ext_value isChannelPeriodicTest_zero
          (by simpa [← TauCeti.W1p.valueL_apply] using
            Lp.coeFn_zero ℝ 2 (volume.restrict (channelOmega : Set E2)))⟩
      add_mem' := by
        rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
        refine ⟨fun p ↦ φ p + ψ p, isChannelPeriodicTest_add hφ hψ,
          ofChannelPeriodicTest_ext_value (isChannelPeriodicTest_add hφ hψ) ?_⟩
        filter_upwards [TauCeti.W1p.value_add_ae (ofChannelPeriodicTest φ hφ)
          (ofChannelPeriodicTest ψ hψ), value_ofChannelPeriodicTest_ae hφ,
          value_ofChannelPeriodicTest_ae hψ] with p hadd h1 h2
        rw [hadd, Pi.add_apply, h1, h2]
      smul_mem' := by
        rintro c _ ⟨φ, hφ, rfl⟩
        refine ⟨fun p ↦ c * φ p, isChannelPeriodicTest_smul c hφ,
          ofChannelPeriodicTest_ext_value (isChannelPeriodicTest_smul c hφ) ?_⟩
        filter_upwards [TauCeti.W1p.value_smul_ae c (ofChannelPeriodicTest φ hφ),
          value_ofChannelPeriodicTest_ae hφ] with p hsmul h1
        rw [hsmul, Pi.smul_apply, smul_eq_mul, h1] }
  have hle : Submodule.span ℝ {u : TauCeti.W1p volume channelOmega 2 |
      ∃ (φ : E2 → ℝ) (hφ : IsChannelPeriodicTest φ), u = ofChannelPeriodicTest φ hφ} ≤ S :=
    Submodule.span_le.mpr subset_rfl
  rw [channelH1Per0Submodule, Submodule.topologicalClosure_coe]
  refine closure_minimal (fun u hu ↦ ?_) hs
  rcases hle hu with ⟨φ, hφ, rfl⟩
  exact h φ hφ

lemma ofChannelPeriodicTest_mem_channelH1Per0 {φ : E2 → ℝ} (hφ : IsChannelPeriodicTest φ) :
    ofChannelPeriodicTest φ hφ ∈ channelH1Per0Submodule :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)

lemma isClosed_channelH1Per0Submodule :
    IsClosed (channelH1Per0Submodule : Set (TauCeti.W1p volume channelOmega 2)) :=
  Submodule.isClosed_topologicalClosure _

/-- Weak formulation of the channel boundary-layer problem `\eqref{e:square}`:
`a_ε(u, v) = ∫_Ω f v` for all `v ∈ H¹_{per,0}((0, 1)²)`. -/
def IsWeakChannelSolution (ε : ℝ) (f : Lp ℝ 2 (volume.restrict (channelOmega : Set E2)))
    (u : channelH1Per0) : Prop :=
  ∀ v : channelH1Per0,
    TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
      (u : TauCeti.W1p volume channelOmega 2) (v : TauCeti.W1p volume channelOmega 2) =
      ∫ x in (channelOmega : Set E2),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume channelOmega 2) x

lemma isWeakChannelSolution_iff (ε : ℝ) (f : Lp ℝ 2 (volume.restrict (channelOmega : Set E2)))
    (u : channelH1Per0) :
    IsWeakChannelSolution ε f u ↔
      ∀ v : channelH1Per0,
        TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
          (u : TauCeti.W1p volume channelOmega 2) (v : TauCeti.W1p volume channelOmega 2) =
          ∫ x in (channelOmega : Set E2),
            f x * TauCeti.W1p.value (v : TauCeti.W1p volume channelOmega 2) x := Iff.rfl

/-! ### Poincaré Inequality, Weighted Integration by Parts & Lax--Milgram -/

private lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..y, g s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (g s) ^ 2 := by
  have hsq_nonneg : ∀ s, 0 ≤ (g s) ^ 2 := fun s ↦ sq_nonneg _
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · simp only [intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact intervalIntegral.integral_nonneg zero_le_one (fun s _ ↦ hsq_nonneg s)
  · set I := ∫ s in (0 : ℝ)..y, g s
    have hint1 : IntervalIntegrable g volume 0 y := hg.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 y :=
      (hg.pow 2).intervalIntegrable _ _
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..y, (y * g s - I) ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 (fun s _ ↦ sq_nonneg _)
    have hexp : ∫ s in (0 : ℝ)..y, (y * g s - I) ^ 2 =
        y ^ 2 * (∫ s in (0 : ℝ)..y, (g s) ^ 2) - 2 * y * I * I + I ^ 2 * y := by
      have hsub : (fun s ↦ (y * g s - I) ^ 2) =
          fun s ↦ (y ^ 2 * (g s) ^ 2 - (2 * y * I) * g s) + I ^ 2 := by funext s; ring
      rw [hsub, intervalIntegral.integral_add ((hint2.const_mul _).sub (hint1.const_mul _))
        intervalIntegrable_const, intervalIntegral.integral_sub (hint2.const_mul _)
        (hint1.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      ring
    have hle1 : I ^ 2 ≤ y * ∫ s in (0 : ℝ)..y, (g s) ^ 2 := by nlinarith
    have hmono : ∫ s in (0 : ℝ)..y, (g s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (g s) ^ 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := y) (c := 1) (f := fun s ↦ (g s) ^ 2) (μ := volume)
        ((hg.pow 2).intervalIntegrable _ _) ((hg.pow 2).intervalIntegrable _ _)
      have hrem : 0 ≤ ∫ s in y..1, (g s) ^ 2 :=
        intervalIntegral.integral_nonneg hy.2 (fun s _ ↦ hsq_nonneg s)
      linarith
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..y, (g s) ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 (fun s _ ↦ hsq_nonneg s)
    nlinarith [hy.2]

/-- One-dimensional Poincaré inequality in `y` on `H¹_{per,0}((0, 1)²)`:
`‖w‖_{L²(Ω)} ≤ ‖∇w‖_{L²(Ω)}`. -/
theorem channel_poincare_y (w : channelH1Per0) :
    ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖ ≤
      ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2)‖ := by
  have hclosed : IsClosed {u : TauCeti.W1p volume channelOmega 2 |
      ‖TauCeti.W1p.value u‖ ≤ ‖TauCeti.W1p.gradient u‖} := by
    have heq : {u : TauCeti.W1p volume channelOmega 2 |
        ‖TauCeti.W1p.value u‖ ≤ ‖TauCeti.W1p.gradient u‖} =
        {u : TauCeti.W1p volume channelOmega 2 |
          ‖TauCeti.W1p.valueL u‖ ≤ ‖TauCeti.W1p.gradientL u‖} := by
      ext u
      simp [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply]
    rw [heq]
    exact isClosed_le TauCeti.W1p.valueL.continuous.norm TauCeti.W1p.gradientL.continuous.norm
  refine channelH1Per0Submodule_subset_of_isClosed hclosed (fun φ hφ ↦ ?_) w.2
  change ‖TauCeti.W1p.value (ofChannelPeriodicTest φ hφ)‖ ≤
    ‖TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ)‖
  rcases hφ.2.2 with ⟨δ, hδ, h0⟩
  have hval_sq : ‖TauCeti.W1p.value (ofChannelPeriodicTest φ hφ)‖ ^ 2 =
      ∫ p in (channelOmega : Set E2), (φ p) ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [value_ofChannelPeriodicTest_ae hφ] with p hp
    rw [hp]
  have hgrad_sq : ‖TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ)‖ ^ 2 =
      ∫ p in (channelOmega : Set E2), ‖∇ φ p‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    filter_upwards [gradient_ofChannelPeriodicTest_ae hφ] with p hp
    rw [hp]
  have hφ_cont : Continuous φ := hφ.1.continuous
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ E2).symm.continuous.comp (hφ.1.continuous_fderiv (by norm_num))
  have hpy_cont : Continuous (partialY φ) := by
    have heq : partialY φ = fun p ↦ (∇ φ p) 1 :=
      funext fun p ↦ partialY_eq_gradient_one' (hφ.1.differentiable (by norm_num) p)
    rw [heq]
    exact channelProjY.continuous.comp hgrad_cont
  have hpt_le : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (φ (mkE2 x y)) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (partialY φ (mkE2 x s)) ^ 2 := by
    intro x _ y hy
    have hpy_slice : Continuous (fun s : ℝ ↦ partialY φ (mkE2 x s)) :=
      hpy_cont.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id))
    have hftc : ∫ s in (0 : ℝ)..y, partialY φ (mkE2 x s) = φ (mkE2 x y) - φ (mkE2 x 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ φ (mkE2 x s))
        (fun s _ ↦ ?_) (hpy_slice.intervalIntegrable _ _)
      have hd := hasDerivAt_sliceY (hφ.1.differentiable (by norm_num) (mkE2 x s))
      have hEq : fderiv ℝ φ (mkE2 x s) (EuclideanSpace.single (1 : Fin 2) 1) =
          partialY φ (mkE2 x s) := by
        simpa [partialY_apply, mkE2_apply_zero, mkE2_apply_one] using hd.deriv.symm
      simpa [mkE2_apply_zero, mkE2_apply_one, hEq] using hd
    have hφ0 : φ (mkE2 x 0) = 0 := h0 (mkE2 x 0) (Or.inl (by simp [mkE2_apply_one, hδ.le]))
    rw [hφ0, sub_zero] at hftc
    rw [← hftc]
    exact sq_intervalIntegral_le hpy_slice hy
  have hint_le : ∫ p in (channelOmega : Set E2), (φ p) ^ 2 ≤
      ∫ p in (channelOmega : Set E2), ‖∇ φ p‖ ^ 2 := by
    rw [setIntegral_channelOmega_eq_xy (g := fun p ↦ (φ p) ^ 2) (hφ_cont.pow 2),
      setIntegral_channelOmega_eq_xy (g := fun p ↦ ‖∇ φ p‖ ^ 2) (hgrad_cont.norm.pow 2)]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ (fun x hx ↦ ?_)
    · exact intervalIntegrable_integral_channel (g := fun p ↦ (φ p) ^ 2) (hφ_cont.pow 2)
    · exact intervalIntegrable_integral_channel (g := fun p ↦ ‖∇ φ p‖ ^ 2) (hgrad_cont.norm.pow 2)
    · calc ∫ y in (0 : ℝ)..1, (φ (mkE2 x y)) ^ 2
          ≤ ∫ _y in (0 : ℝ)..1, (∫ s in (0 : ℝ)..1, (partialY φ (mkE2 x s)) ^ 2) :=
            intervalIntegral.integral_mono_on zero_le_one
              (((hφ_cont.pow 2).comp (continuous_mkE2.comp
                (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
              intervalIntegrable_const (fun y hy ↦ hpt_le x hx y hy)
        _ = ∫ s in (0 : ℝ)..1, (partialY φ (mkE2 x s)) ^ 2 := by
            simp [intervalIntegral.integral_const]
        _ ≤ ∫ s in (0 : ℝ)..1, ‖∇ φ (mkE2 x s)‖ ^ 2 :=
            intervalIntegral.integral_mono_on zero_le_one
              (((hpy_cont.pow 2).comp (continuous_mkE2.comp
                (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
              (((hgrad_cont.norm.pow 2).comp (continuous_mkE2.comp
                (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
              (fun s _ ↦ by
                rw [partialY_eq_gradient_one' (hφ.1.differentiable (by norm_num) _),
                  EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                simp only [Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_left]
                exact sq_nonneg _)
  nlinarith [norm_nonneg (TauCeti.W1p.value (ofChannelPeriodicTest φ hφ)),
    norm_nonneg (TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ)), hval_sq, hgrad_sq, hint_le]

/-- Weighted integration by parts in `y` on `H¹_{per,0}((0, 1)²)`:
`∫_Ω ψ w w_y = -1/2 ∫_Ω (∂_y ψ) w²` for any `ψ ∈ C^∞(ℝ²)`. -/
theorem setIntegral_mul_value_mul_grad_y_channel {ψ : E2 → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (channelOmega : Set E2), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (channelOmega : Set E2), ‖∇ ψ x‖ ≤ M)
    (w : channelH1Per0) :
    ∫ x in (channelOmega : Set E2),
        ψ x * TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x *
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1 =
      -(1 / 2 : ℝ) * ∫ x in (channelOmega : Set E2),
        (∇ ψ x) 1 * (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x) ^ 2 := by
  have hcont_lhs : Continuous (fun u : TauCeti.W1p volume channelOmega 2 ↦
      ∫ x in (channelOmega : Set E2),
        ψ x * TauCeti.W1p.value u x * (TauCeti.W1p.gradient u x) 1) := by
    let L₁ : TauCeti.W1p volume channelOmega 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (channelOmega : Set E2)) :=
      TauCeti.W1p.valueL.comp (TauCeti.W1p.contDiffSMulL ψ hψ hM hψM hgradM)
    let L₂ : TauCeti.W1p volume channelOmega 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (channelOmega : Set E2)) :=
      (channelProjY.compLpL 2 (volume.restrict (channelOmega : Set E2))).comp
        TauCeti.W1p.gradientL
    have heq : (fun u : TauCeti.W1p volume channelOmega 2 ↦
        ∫ x in (channelOmega : Set E2),
          ψ x * TauCeti.W1p.value u x * (TauCeti.W1p.gradient u x) 1) =
        fun u ↦ ⟪L₁ u, L₂ u⟫_ℝ := by
      funext u
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgradM u,
        channelProjY.coeFn_compLpL (TauCeti.W1p.gradient u)] with x h1 h2
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.contDiffSMulL_apply, TauCeti.W1p.gradientL_apply, h1, h2,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, channelProjY_apply]
      ring
    rw [heq]
    exact L₁.continuous.inner L₂.continuous
  have hψy_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 ↦ (∇ ψ x) 1) :=
    channelProjY.contDiff.comp ((InnerProductSpace.toDual ℝ E2).symm.contDiff.comp
      (hψ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl))
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    hψy_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    ((InnerProductSpace.toDual ℝ E2).symm.continuous.comp
      (hψy_cd.continuous_fderiv (by simp))).continuousOn
  let M' : ℝ := max 0 (max M₁ M₂)
  have hM'0 : 0 ≤ M' := le_max_left _ _
  have hψyM : ∀ x ∈ (channelOmega : Set E2), |(∇ ψ x) 1| ≤ M' := fun x hx ↦
    (hM₁ x (channelOmega_subset_closedBall hx)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hgradψyM : ∀ x ∈ (channelOmega : Set E2), ‖∇ (fun y : E2 ↦ (∇ ψ y) 1) x‖ ≤ M' :=
    fun x hx ↦ (hM₂ x (channelOmega_subset_closedBall hx)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hcont_rhs : Continuous (fun u : TauCeti.W1p volume channelOmega 2 ↦
      -(1 / 2 : ℝ) * ∫ x in (channelOmega : Set E2),
        (∇ ψ x) 1 * (TauCeti.W1p.value u x) ^ 2) := by
    let L₃ : TauCeti.W1p volume channelOmega 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (channelOmega : Set E2)) :=
      TauCeti.W1p.valueL.comp
        (TauCeti.W1p.contDiffSMulL (fun x : E2 ↦ (∇ ψ x) 1) hψy_cd hM'0 hψyM hgradψyM)
    have heq : (fun u : TauCeti.W1p volume channelOmega 2 ↦
        -(1 / 2 : ℝ) * ∫ x in (channelOmega : Set E2),
          (∇ ψ x) 1 * (TauCeti.W1p.value u x) ^ 2) =
        fun u ↦ -(1 / 2 : ℝ) * ⟪L₃ u, TauCeti.W1p.valueL u⟫_ℝ := by
      funext u
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψy_cd hM'0 hψyM hgradψyM u] with x hx
      simp only [L₃, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.contDiffSMulL_apply, hx, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    rw [heq]
    exact continuous_const.mul (L₃.continuous.inner TauCeti.W1p.valueL.continuous)
  have hclosed := isClosed_eq hcont_lhs hcont_rhs
  refine channelH1Per0Submodule_subset_of_isClosed hclosed (fun φ hφ ↦ ?_) w.2
  change ∫ x in (channelOmega : Set E2),
      ψ x * TauCeti.W1p.value (ofChannelPeriodicTest φ hφ) x *
        (TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ) x) 1 =
    -(1 / 2 : ℝ) * ∫ x in (channelOmega : Set E2),
      (∇ ψ x) 1 * (TauCeti.W1p.value (ofChannelPeriodicTest φ hφ) x) ^ 2
  have hlhs_ae : ∫ x in (channelOmega : Set E2),
      ψ x * TauCeti.W1p.value (ofChannelPeriodicTest φ hφ) x *
        (TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ) x) 1 =
      ∫ x in (channelOmega : Set E2), ψ x * φ x * (∇ φ x) 1 := by
    refine integral_congr_ae ?_
    filter_upwards [value_ofChannelPeriodicTest_ae hφ,
      gradient_ofChannelPeriodicTest_ae hφ] with x h1 h2
    rw [h1, h2]
  have hrhs_ae : ∫ x in (channelOmega : Set E2),
      (∇ ψ x) 1 * (TauCeti.W1p.value (ofChannelPeriodicTest φ hφ) x) ^ 2 =
      ∫ x in (channelOmega : Set E2), (∇ ψ x) 1 * (φ x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [value_ofChannelPeriodicTest_ae hφ] with x h1
    rw [h1]
  rw [hlhs_ae, hrhs_ae]
  have hφ_cont : Continuous φ := hφ.1.continuous
  have hgradφ_cont : Continuous (fun x ↦ (∇ φ x) 1) :=
    channelProjY.continuous.comp ((InnerProductSpace.toDual ℝ E2).symm.continuous.comp
      (hφ.1.continuous_fderiv (by norm_num)))
  have h1_cont : Continuous (fun x ↦ ψ x * φ x * (∇ φ x) 1) :=
    (hψ.continuous.mul hφ_cont).mul hgradφ_cont
  have h2_cont : Continuous (fun x ↦ (∇ ψ x) 1 * (φ x) ^ 2) :=
    hψy_cd.continuous.mul (hφ_cont.pow 2)
  rw [setIntegral_channelOmega_eq_xy h1_cont, setIntegral_channelOmega_eq_xy h2_cont]
  rcases hφ.2.2 with ⟨δ, hδ, h0⟩
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..1, ψ (mkE2 x y) * φ (mkE2 x y) * (∇ φ (mkE2 x y)) 1 =
        -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, (∇ ψ (mkE2 x y)) 1 * (φ (mkE2 x y)) ^ 2 := by
    intro x
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ (∇ ψ (mkE2 x y)) 1 * (φ (mkE2 x y)) ^ 2)
        volume 0 1 :=
      (h2_cont.comp (continuous_mkE2.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun y : ℝ ↦ 2 * (ψ (mkE2 x y) * φ (mkE2 x y) * (∇ φ (mkE2 x y)) 1)) volume 0 1 :=
      ((continuous_const.mul h1_cont).comp (continuous_mkE2.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hftc : ∫ y in (0 : ℝ)..1,
        ((∇ ψ (mkE2 x y)) 1 * (φ (mkE2 x y)) ^ 2 +
          2 * (ψ (mkE2 x y) * φ (mkE2 x y) * (∇ φ (mkE2 x y)) 1)) =
        ψ (mkE2 x 1) * (φ (mkE2 x 1)) ^ 2 - ψ (mkE2 x 0) * (φ (mkE2 x 0)) ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ ψ (mkE2 x y) * (φ (mkE2 x y)) ^ 2) (fun y _ ↦ ?_) (hi1.add hi2)
      have hdψ : HasDerivAt (fun t ↦ ψ (mkE2 x t)) ((∇ ψ (mkE2 x y)) 1) y := by
        have hd := hasDerivAt_sliceY ((hψ.differentiable (by simp)) (mkE2 x y))
        have h1 : fderiv ℝ ψ (mkE2 x y) (EuclideanSpace.single (1 : Fin 2) 1) =
            (∇ ψ (mkE2 x y)) 1 := by
          have heq := partialY_eq_gradient_one' ((hψ.differentiable (by simp)) (mkE2 x y))
          rw [partialY_apply, hd.deriv] at heq
          exact heq
        simpa [mkE2_apply_zero, mkE2_apply_one, h1] using hd
      have hdφ : HasDerivAt (fun t ↦ φ (mkE2 x t)) ((∇ φ (mkE2 x y)) 1) y := by
        have hd := hasDerivAt_sliceY ((hφ.1.differentiable (by norm_num)) (mkE2 x y))
        have h1 : fderiv ℝ φ (mkE2 x y) (EuclideanSpace.single (1 : Fin 2) 1) =
            (∇ φ (mkE2 x y)) 1 := by
          have heq := partialY_eq_gradient_one' ((hφ.1.differentiable (by norm_num)) (mkE2 x y))
          rw [partialY_apply, hd.deriv] at heq
          exact heq
        simpa [mkE2_apply_zero, mkE2_apply_one, h1] using hd
      convert hdψ.mul (hdφ.pow 2) using 1
      simp only [Pi.pow_apply]
      ring
    have hφ0 : φ (mkE2 x 0) = 0 := h0 (mkE2 x 0) (Or.inl (by simp [mkE2_apply_one, hδ.le]))
    have hφ1 : φ (mkE2 x 1) = 0 := h0 (mkE2 x 1) (Or.inr (by simp [mkE2_apply_one]; linarith))
    rw [hφ0, hφ1] at hftc
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self] at hftc
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    linarith
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]

/-- Skew-symmetry of the constant convection term on `H¹_{per,0}((0, 1)²)`: `∫_Ω w w_y = 0`. -/
theorem setIntegral_value_mul_grad_y_channel (w : channelH1Per0) :
    ∫ x in (channelOmega : Set E2),
        TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x *
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1 = 0 := by
  have h := setIntegral_mul_value_mul_grad_y_channel (ψ := fun _ ↦ (1 : ℝ)) (M := 1)
    contDiff_const zero_le_one (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [gradient]) w
  simpa [gradient] using h

/-- Existence and uniqueness of the weak solution `u^ε ∈ H¹_{per,0}((0, 1)²)` of `\eqref{e:square}`
for every `ε > 0` and `f ∈ L²(Ω)` by Lax--Milgram. -/
theorem existsUnique_weakChannelSolution {ε : ℝ} (hε : 0 < ε)
    (f : Lp ℝ 2 (volume.restrict (channelOmega : Set E2))) :
    ∃! u : channelH1Per0, IsWeakChannelSolution ε f u := by
  let B : channelH1Per0 →L[ℝ] channelH1Per0 →L[ℝ] ℝ :=
    (TauCeti.PDE.energyFormH1L (memLp_energyIntegrand_convectionDiff channelOmega ε)).bilinearComp
      channelH1Per0Submodule.subtypeL channelH1Per0Submodule.subtypeL
  have hB_apply : ∀ u v : channelH1Per0,
      B u v = TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        (u : TauCeti.W1p volume channelOmega 2) (v : TauCeti.W1p volume channelOmega 2) :=
    fun u v ↦ by
      simp [B, ContinuousLinearMap.bilinearComp_apply, TauCeti.PDE.energyFormH1L_apply]
  have hcoer : IsCoercive B := by
    refine ⟨ε / 2, half_pos hε, fun w ↦ ?_⟩
    rw [hB_apply, energyFormH1_convectionDiff_eq]
    have hdrift : ∫ x in (channelOmega : Set E2),
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1 *
          TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x = 0 := by
      simpa [mul_comm] using setIntegral_value_mul_grad_y_channel w
    rw [hdrift, sub_zero, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner,
      real_inner_self_eq_norm_sq]
    have hpoinc := channel_poincare_y w
    have hsq : ‖w‖ ^ 2 = ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 :=
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (w : TauCeti.W1p volume channelOmega 2)
    have hv_sq : ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 :=
      mul_self_le_mul_self (norm_nonneg _) hpoinc |> fun h ↦ by simpa [sq] using h
    nlinarith [hsq, hv_sq]
  let ℓ : StrongDual ℝ channelH1Per0 :=
    (innerSL ℝ f).comp (TauCeti.W1p.valueL.comp channelH1Per0Submodule.subtypeL)
  have hℓ : ∀ v : channelH1Per0,
      ℓ v = ∫ x in (channelOmega : Set E2),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume channelOmega 2) x := fun v ↦ by
    simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      TauCeti.W1p.valueL_apply, Submodule.subtypeL_apply, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])
  simpa only [isWeakChannelSolution_iff, ← hB_apply, ← hℓ] using hcoer.existsUnique_forall_eq ℓ

private noncomputable def channelWeight (p : E2) : ℝ := 1 + p 1

private lemma contDiff_channelWeight : ContDiff ℝ (⊤ : ℕ∞) channelWeight :=
  contDiff_const.add channelProjY.contDiff

private lemma gradient_channelWeight (p : E2) :
    ∇ channelWeight p = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have hdf : HasFDerivAt channelWeight channelProjY p :=
    (channelProjY.hasFDerivAt (x := p)).const_add (1 : ℝ)
  rw [gradient, hdf.fderiv]
  apply (InnerProductSpace.toDual ℝ E2).injective
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, channelProjY_apply]

private lemma channelWeight_abs_le : ∀ p ∈ (channelOmega : Set E2), |channelWeight p| ≤ 2 := by
  intro p hp
  rw [mem_channelOmega_iff] at hp
  rw [channelWeight, abs_le]
  constructor <;> linarith

private lemma channelWeight_grad_le : ∀ p ∈ (channelOmega : Set E2), ‖∇ channelWeight p‖ ≤ 2 := by
  intro p _
  rw [gradient_channelWeight p, PiLp.norm_single, norm_one]
  norm_num

/-- Multiplication by the linear weight `ψ(x, y) = 1 + y` on `H¹_{per,0}((0, 1)²)`. -/
noncomputable def mulChannelWeight (w : channelH1Per0) : channelH1Per0 :=
  ⟨TauCeti.W1p.contDiffSMul channelWeight contDiff_channelWeight (by norm_num)
      channelWeight_abs_le channelWeight_grad_le (w : TauCeti.W1p volume channelOmega 2), by
    let T : TauCeti.W1p volume channelOmega 2 →L[ℝ] TauCeti.W1p volume channelOmega 2 :=
      TauCeti.W1p.contDiffSMulL channelWeight contDiff_channelWeight (by norm_num)
        channelWeight_abs_le channelWeight_grad_le
    have hclosed : IsClosed {u : TauCeti.W1p volume channelOmega 2 |
        T u ∈ channelH1Per0Submodule} :=
      (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    have hmem : T (w : TauCeti.W1p volume channelOmega 2) ∈ channelH1Per0Submodule := by
      refine channelH1Per0Submodule_subset_of_isClosed hclosed (fun φ hφ ↦ ?_) w.2
      rcases hφ.2.2 with ⟨δ, hδ, h0⟩
      have hψφ : IsChannelPeriodicTest (fun p ↦ channelWeight p * φ p) :=
        ⟨(contDiff_channelWeight.of_le (by simp)).mul hφ.1,
          fun x y ↦ by simp only [channelWeight, mkE2_apply_one, hφ.2.1 x y],
          ⟨δ, hδ, fun p hp ↦ by dsimp only; rw [h0 p hp, mul_zero]⟩⟩
      have heq : T (ofChannelPeriodicTest φ hφ) = ofChannelPeriodicTest _ hψφ := by
        refine ofChannelPeriodicTest_ext_value hψφ ?_
        filter_upwards [TauCeti.W1p.value_contDiffSMul_ae contDiff_channelWeight (by norm_num)
          channelWeight_abs_le channelWeight_grad_le (ofChannelPeriodicTest φ hφ),
          value_ofChannelPeriodicTest_ae hφ] with p h1 h2
        simpa [T, TauCeti.W1p.contDiffSMulL_apply, smul_eq_mul, h2] using h1
      change T (ofChannelPeriodicTest φ hφ) ∈ channelH1Per0Submodule
      rw [heq]
      exact ofChannelPeriodicTest_mem_channelH1Per0 hψφ
    simpa only [T, TauCeti.W1p.contDiffSMulL_apply] using hmem⟩

private lemma value_mulChannelWeight_ae (w : channelH1Per0) :
    ∀ᵐ x ∂volume.restrict (channelOmega : Set E2),
      TauCeti.W1p.value (mulChannelWeight w : TauCeti.W1p volume channelOmega 2) x =
        channelWeight x * TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x :=
  TauCeti.W1p.value_contDiffSMul_ae contDiff_channelWeight (by norm_num)
    channelWeight_abs_le channelWeight_grad_le (w : TauCeti.W1p volume channelOmega 2)

private lemma gradient_mulChannelWeight_ae (w : channelH1Per0) :
    ∀ᵐ x ∂volume.restrict (channelOmega : Set E2),
      TauCeti.W1p.gradient (mulChannelWeight w : TauCeti.W1p volume channelOmega 2) x =
        channelWeight x • TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x +
          TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x • ∇ channelWeight x :=
  TauCeti.W1p.gradient_contDiffSMul_ae contDiff_channelWeight (by norm_num)
    channelWeight_abs_le channelWeight_grad_le (w : TauCeti.W1p volume channelOmega 2)

/-- `L²` norm bound for the linear-weight multiplier `(1 + y) w` on `Ω = (0, 1)²`:
`‖(1 + y) w‖_{L²(Ω)} ≤ 2 ‖w‖_{L²(Ω)}`. -/
theorem norm_value_mulChannelWeight_le (w : channelH1Per0) :
    ‖TauCeti.W1p.value (mulChannelWeight w : TauCeti.W1p volume channelOmega 2)‖ ≤
      2 * ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖ := by
  have hv_ae := value_mulChannelWeight_ae w
  have hlp : eLpNorm (TauCeti.W1p.value (mulChannelWeight w : TauCeti.W1p volume channelOmega 2)) 2
      (volume.restrict (channelOmega : Set E2)) ≤
      ENNReal.ofReal 2 *
        eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)) 2
          (volume.restrict (channelOmega : Set E2)) := by
    calc eLpNorm (TauCeti.W1p.value (mulChannelWeight w : TauCeti.W1p volume channelOmega 2)) 2
          (volume.restrict (channelOmega : Set E2))
        ≤ eLpNorm ((2 : ℝ) • (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) : E2 → ℝ)) 2
            (volume.restrict (channelOmega : Set E2)) :=
          eLpNorm_mono_ae
            (Lp.memLp (TauCeti.W1p.value
              (mulChannelWeight w : TauCeti.W1p volume channelOmega 2))).aestronglyMeasurable
            (by
              filter_upwards [hv_ae, ae_restrict_mem channelOmega.isOpen.measurableSet] with
                x hxv hx
              rw [hxv, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              exact mul_le_mul_of_nonneg_right (channelWeight_abs_le x hx) (abs_nonneg _))
      _ = ENNReal.ofReal 2 *
            eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)) 2
              (volume.restrict (channelOmega : Set E2)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num)]
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (TauCeti.W1p.value (mulChannelWeight w : TauCeti.W1p volume channelOmega 2)) 2
          (volume.restrict (channelOmega : Set E2))).toReal
      ≤ (ENNReal.ofReal 2 *
          eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)) 2
            (volume.restrict (channelOmega : Set E2))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2))).eLpNorm_ne_top) hlp
    _ = 2 * (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)) 2
          (volume.restrict (channelOmega : Set E2))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]

/-- Weighted coercivity lower bound on `H¹_{per,0}((0, 1)²)` using weight `ψ(x, y) = 1 + y`:
`ε ‖∇w‖²_{L²} + (1/2) ‖w‖²_{L²} ≤ a_ε(w, (1 + y) w)`. -/
theorem weighted_channel_energy_lower_bound {ε : ℝ} (hε : 0 < ε) (w : channelH1Per0) :
    ε * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        (w : TauCeti.W1p volume channelOmega 2)
        (mulChannelWeight w : TauCeti.W1p volume channelOmega 2) := by
  have hv_ae := value_mulChannelWeight_ae w
  have hg_ae := gradient_mulChannelWeight_ae w
  have hint_g1 : Integrable (fun x ↦ channelWeight x *
      ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x‖ ^ 2)
      (volume.restrict (channelOmega : Set E2)) := by
    have hsq := (Lp.memLp (TauCeti.W1p.gradient
      (w : TauCeti.W1p volume channelOmega 2))).norm.integrable_sq
    refine (hsq.const_mul 2).mono'
      (contDiff_channelWeight.continuous.aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem channelOmega.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x‖)]
    exact mul_le_mul_of_nonneg_right (channelWeight_abs_le x hx) (sq_nonneg _)
  have hint_g2 : Integrable (fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x *
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1)
      (volume.restrict (channelOmega : Set E2)) :=
    (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2))).integrable_mul
      (channelProjY.comp_memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2)))
  have hdiff_eq : ∫ x in (channelOmega : Set E2),
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x,
        TauCeti.W1p.gradient (mulChannelWeight w : TauCeti.W1p volume channelOmega 2) x⟫_ℝ =
      ∫ x in (channelOmega : Set E2), channelWeight x *
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x‖ ^ 2 := by
    have hcongr : ∫ x in (channelOmega : Set E2),
        ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x,
          TauCeti.W1p.gradient (mulChannelWeight w : TauCeti.W1p volume channelOmega 2) x⟫_ℝ =
        ∫ x in (channelOmega : Set E2),
          (channelWeight x * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x‖ ^ 2 +
            TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x *
              (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with x hx
      rw [hx, gradient_channelWeight x, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_comm,
        EuclideanSpace.inner_single_left]
      simp
    rw [hcongr, integral_add hint_g1 hint_g2, setIntegral_value_mul_grad_y_channel w, add_zero]
  have hdiff_ge : ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 ≤
      ∫ x in (channelOmega : Set E2), channelWeight x *
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_mono_ae (Lp.memLp (TauCeti.W1p.gradient
      (w : TauCeti.W1p volume channelOmega 2))).norm.integrable_sq hint_g1 ?_
    filter_upwards [ae_restrict_mem channelOmega.isOpen.measurableSet] with x hx
    rw [mem_channelOmega_iff] at hx
    exact le_mul_of_one_le_left (sq_nonneg _) (by rw [channelWeight]; linarith)
  have hdrift_eq : ∫ x in (channelOmega : Set E2),
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1 *
        TauCeti.W1p.value (mulChannelWeight w : TauCeti.W1p volume channelOmega 2) x =
      -(1 / 2 : ℝ) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖ ^ 2 := by
    have hcongr : ∫ x in (channelOmega : Set E2),
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1 *
          TauCeti.W1p.value (mulChannelWeight w : TauCeti.W1p volume channelOmega 2) x =
        ∫ x in (channelOmega : Set E2),
          channelWeight x * TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2) x *
            (TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2) x) 1 := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      rw [hx]
      ring
    rw [hcongr, setIntegral_mul_value_mul_grad_y_channel contDiff_channelWeight (by norm_num)
      channelWeight_abs_le channelWeight_grad_le w]
    congr 1
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [gradient_channelWeight x])
  rw [energyFormH1_convectionDiff_eq_integral, hdiff_eq, hdrift_eq, neg_mul, sub_neg_eq_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hdiff_ge hε.le) le_rfl

end Papers.arxiv_2312_03295
