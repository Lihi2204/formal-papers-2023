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

public import Papers.arxiv_2312_03295.Defs
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Boundary-Fitted Polar Coordinates and Shared Coordinate-Calculus Helpers

Formalizes shared measure, determinant, angle, and second-order chain-rule helpers together with
the boundary-fitted polar coordinate system on the unit disk, its Jacobian, `L²` change-of-
variables bounds, convection-diffusion PDE transformation identity, and branch-cut-free smooth
inverse coordinates for `arXiv:2312.03295` under standard Lean axioms.

## Main declarations

* `measurePreserving_prodToE2CLE`, `volume_y_eq_zero`, `det_prod_clm`,
  `lintegral_change_of_vars`, `eLpNorm_le_of_lintegral_bound`, `eLpNorm_coordDomain_le_strip`,
  `aestronglyMeasurable_of_change_of_vars`: shared measure and `L²` change-of-variables helpers.
* `eq_of_cos_eq_of_sin_eq_Ioo`, `exists_angle_Ioo`, `deriv_comp_curve`,
  `iteratedDeriv_two_comp_curve`, `laplacian_eq_fderiv_single`, `mkE2_eq_smul_single`,
  `hasDerivAt_mkE2_comp`, `partialY_eq_fderiv_single`, `laplacian_eq_sum_iteratedPartialXY`:
  shared angle and calculus helpers, including `Δ u = u_xx + u_yy`.
* `polarMapProd`, `polarMap`, `contDiff_polarMap`, `polarMap_mem_circleOmega`, `polarMap_injOn`,
  `polarMap_image`, `ae_mem_polarMap_image`: boundary-fitted polar coordinates on the unit disk.
* `hasFDerivAt_polarMapProd`, `hasFDerivAt_polarMap`, `abs_det_fderiv_polarMapProd`,
  `lintegral_circleOmega_eq_coordDomain`, `eLpNorm_circleOmega_eq_coordDomain_L2`,
  `eLpNorm_circleOmega_le_coordDomain`, `eLpNorm_circleOmega_le_coordDomainStrip`,
  `memLp_circleOmega_of_coordDomain`, `convectionDiffOp_polarMap`: polar Jacobian, `L²` transfer,
  and PDE transformation `L_ε u = P_ε (u ∘ polarMap)`.
* `polarEta`, `polarCos`, `polarSin`, `contDiffAt_polarEta`, `contDiffAt_polarCos`,
  `contDiffAt_polarSin`, `polarEta_mem_Icc_of_mem_closure_circleOmega`,
  `polarEta_eq_zero_of_mem_frontier_circleOmega`, `polarEta_gt_three_fourths_near_zero`:
  branch-cut-free smooth inverse polar coordinates on `ℝ² \ {0}`.

## Source correspondence

Corresponds to the polar boundary-fitted coordinate transformation (`Circular_Domain.tex:29-43`)
of `arXiv:2312.03295`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology

/-! ### Shared Measure, Determinant, Angle, and Calculus Helpers -/

/-- The coordinate equivalence `prodToE2CLE : ℝ × ℝ ≃L[ℝ] E2` preserves Lebesgue volume. -/
theorem measurePreserving_prodToE2CLE : MeasurePreserving prodToE2CLE volume volume := by
  have hcomp : MeasurePreserving
      (fun p : ℝ × ℝ ↦ WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have heq : (fun p : ℝ × ℝ ↦ WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)) =
      prodToE2CLE := by
    funext p
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- The horizontal axis `{q : E2 | q 1 = 0}` has zero 2D Lebesgue measure. -/
lemma volume_y_eq_zero : volume {q : E2 | q 1 = 0} = 0 := by
  let S : Submodule ℝ E2 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : mkE2 0 1 ∈ S := htop.symm ▸ Submodule.mem_top
    have hzero : (mkE2 0 1) 1 = 0 := hmem
    rw [mkE2_apply_one] at hzero
    exact one_ne_zero hzero
  have hS : (S : Set E2) = {q : E2 | q 1 = 0} := by
    ext q
    rfl
  rw [← hS]
  exact Measure.addHaar_submodule volume S hne

/-- Determinant of a continuous linear endomorphism of `ℝ × ℝ` in standard coordinates. -/
lemma det_prod_clm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, b, LinearEquiv.finTwoArrow]

/-- Change-of-variables formula for Lebesgue integrals via a smooth map `Φ₀ : ℝ × ℝ → ℝ × ℝ`
composed with `prodToE2CLE`. -/
lemma lintegral_change_of_vars {Φ₀ : ℝ × ℝ → ℝ × ℝ}
    {D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {s : Set (ℝ × ℝ)} {Ω : Set E2}
    (hs : MeasurableSet s) (hD : ∀ p, HasFDerivAt Φ₀ (D p) p)
    (hInj : Set.InjOn (fun p ↦ prodToE2CLE (Φ₀ p)) s)
    (hΩ_ae : (fun p ↦ prodToE2CLE (Φ₀ p)) '' s =ᵐ[volume] Ω) (g : E2 → ℝ≥0∞) :
    ∫⁻ q in Ω, g q =
      ∫⁻ p in s, ENNReal.ofReal |LinearMap.det (D p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| *
        g (prodToE2CLE (Φ₀ p)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hInj0 : Set.InjOn Φ₀ s := fun p hp q hq h ↦ hInj hp hq (by dsimp only; rw [h])
  rw [← Measure.restrict_congr_set hΩ_ae]
  have himg : (fun p ↦ prodToE2CLE (Φ₀ p)) '' s = prodToE2CLE '' (Φ₀ '' s) :=
    Set.image_comp prodToE2CLE Φ₀ s
  rw [himg, ← measurePreserving_prodToE2CLE.setLIntegral_comp_emb
    prodToE2CLE.toHomeomorph.measurableEmbedding]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p _ ↦ (hD p).hasFDerivWithinAt) hInj0 (fun r ↦ g (prodToE2CLE r))

/-- `L²` norm upper bound from a lintegral change-of-variables formula with bounded Jacobian. -/
lemma eLpNorm_le_of_lintegral_bound {Φ : ℝ × ℝ → E2} {s : Set (ℝ × ℝ)} {Ω : Set E2}
    {J : ℝ × ℝ → ℝ} {M : ℝ} (hs : MeasurableSet s) (hM : 0 < M)
    (hlint : ∀ g : E2 → ℝ≥0∞, ∫⁻ q in Ω, g q = ∫⁻ p in s, ENNReal.ofReal (J p) * g (Φ p))
    (hJ : ∀ p ∈ s, J p ≤ M ^ 2) {g : E2 → ℝ}
    (hmeas : AEStronglyMeasurable (fun p ↦ g (Φ p)) (volume.restrict s) →
      AEStronglyMeasurable g (volume.restrict Ω)) :
    eLpNorm g 2 (volume.restrict Ω) ≤
      ENNReal.ofReal M * eLpNorm (fun p ↦ g (Φ p)) 2 (volume.restrict s) := by
  by_cases hf : AEStronglyMeasurable (fun p ↦ g (Φ p)) (volume.restrict s)
  · have hg : AEStronglyMeasurable g (volume.restrict Ω) := hmeas hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat]
    rw [hlint (fun q ↦ ‖g q‖ₑ ^ (2 : ℝ))]
    have hle : ∫⁻ p in s, ENNReal.ofReal (J p) * ‖g (Φ p)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (M ^ 2) * ∫⁻ p in s, ‖g (Φ p)‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hs ?_
      filter_upwards with p hp
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hJ p hp)) zero_le
    calc
      (∫⁻ p in s, ENNReal.ofReal (J p) * ‖g (Φ p)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ (ENNReal.ofReal (M ^ 2) * ∫⁻ p in s, ‖g (Φ p)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hle (by norm_num)
      _ = ENNReal.ofReal (M ^ 2) ^ (1 / (2 : ℝ)) *
          (∫⁻ p in s, ‖g (Φ p)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal M * (∫⁻ p in s, ‖g (Φ p)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg M) (by norm_num),
          ← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]
        norm_num
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM).ne']
    exact le_top

/-- If `f` vanishes on `coordDomain R \ coordDomainStrip R`, then its `L²` seminorm on
`coordDomain R` is bounded by its `L²` seminorm on `coordDomainStrip R`. -/
lemma eLpNorm_coordDomain_le_strip {R : ℝ} {f : ℝ × ℝ → ℝ}
    (hsupp : ∀ p ∈ coordDomain R, 3 * R / 4 ≤ p.1 → f p = 0) :
    eLpNorm f 2 (volume.restrict (coordDomain R)) ≤
      eLpNorm f 2 (volume.restrict (coordDomainStrip R)) := by
  by_cases hf : AEStronglyMeasurable f (volume.restrict (coordDomainStrip R))
  · have hsub : coordDomainStrip R ⊆ coordDomain R := by
      intro p hp
      rw [coordDomainStrip_def] at hp
      rw [coordDomain_def]
      exact ⟨⟨hp.1.1, by linarith [hp.1.1, hp.1.2]⟩, hp.2⟩
    have hmeas_strip : MeasurableSet (coordDomainStrip R) := by
      rw [coordDomainStrip_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
    have hmeas_dom : MeasurableSet (coordDomain R) := by
      rw [coordDomain_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
    have hind : AEStronglyMeasurable ((coordDomainStrip R).indicator f)
        (volume.restrict (coordDomain R)) := by
      rw [aestronglyMeasurable_indicator_iff hmeas_strip,
        Measure.restrict_restrict_of_subset hsub]
      exact hf
    have hae_eq : (coordDomainStrip R).indicator f =ᵐ[volume.restrict (coordDomain R)] f := by
      refine ae_restrict_of_forall_mem hmeas_dom fun p hp ↦ ?_
      by_cases hps : p ∈ coordDomainStrip R
      · exact Set.indicator_of_mem hps f
      · rw [Set.indicator_of_notMem hps]
        have hge : 3 * R / 4 ≤ p.1 := by
          rw [coordDomain_def] at hp
          rw [coordDomainStrip_def] at hps
          by_contra hlt
          exact hps ⟨⟨hp.1.1, by linarith⟩, hp.2⟩
        exact (hsupp p hp hge).symm
    have hf_dom : AEStronglyMeasurable f (volume.restrict (coordDomain R)) := hind.congr hae_eq
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_dom,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)
    rw [← lintegral_indicator hmeas_strip, ← lintegral_indicator hmeas_dom]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ coordDomainStrip R
    · simp [Set.indicator_of_mem hp, Set.indicator_of_mem (hsub hp)]
    · rw [Set.indicator_of_notMem hp]
      by_cases hpR : p ∈ coordDomain R
      · rw [Set.indicator_of_mem hpR]
        have hge : 3 * R / 4 ≤ p.1 := by
          rw [coordDomain_def] at hpR
          rw [coordDomainStrip_def] at hp
          by_contra hlt
          exact hp ⟨⟨hpR.1.1, by linarith⟩, hpR.2⟩
        simp [hsupp p hpR hge]
      · simp [Set.indicator_of_notMem hpR]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

/-- Transfer of `AEStronglyMeasurable` along a smooth injective change of variables. -/
lemma aestronglyMeasurable_of_change_of_vars {Φ₀ : ℝ × ℝ → ℝ × ℝ}
    {D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {s : Set (ℝ × ℝ)} {Ω : Set E2}
    (hs : MeasurableSet s) (hD : ∀ p, HasFDerivAt Φ₀ (D p) p)
    (hInj : Set.InjOn (fun p ↦ prodToE2CLE (Φ₀ p)) s)
    (hΩ_ae : (fun p ↦ prodToE2CLE (Φ₀ p)) '' s =ᵐ[volume] Ω) {g : E2 → ℝ}
    (hg : AEStronglyMeasurable (fun p ↦ g (prodToE2CLE (Φ₀ p))) (volume.restrict s)) :
    AEStronglyMeasurable g (volume.restrict Ω) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hInj0 : Set.InjOn Φ₀ s := fun p hp q hq h ↦ hInj hp hq (by dsimp only; rw [h])
  have he : MeasurableEmbedding prodToE2CLE := prodToE2CLE.toHomeomorph.measurableEmbedding
  have he0 : MeasurableEmbedding (s.domRestrict Φ₀) :=
    measurableEmbedding_of_fderivWithin hs (fun p _ ↦ (hD p).hasFDerivWithinAt) hInj0
  rw [← Measure.restrict_congr_set hΩ_ae]
  have himg : (fun p ↦ prodToE2CLE (Φ₀ p)) '' s = prodToE2CLE '' (Φ₀ '' s) :=
    Set.image_comp prodToE2CLE Φ₀ s
  rw [himg]
  have hmap : volume.restrict (prodToE2CLE '' (Φ₀ '' s)) =
      (volume.restrict (Φ₀ '' s)).map prodToE2CLE := by
    rw [← measurePreserving_prodToE2CLE.map_eq, he.restrict_map,
      Set.preimage_image_eq _ he.injective]
  rw [hmap, he.aestronglyMeasurable_map_iff,
    ← restrict_map_withDensity_abs_det_fderiv_eq_addHaar volume hs
      (fun p _ ↦ (hD p).hasFDerivWithinAt) hInj0,
    he0.aestronglyMeasurable_map_iff]
  have hcomp_eq : (g ∘ prodToE2CLE) ∘ s.domRestrict Φ₀ =
      (fun p ↦ g (prodToE2CLE (Φ₀ p))) ∘ (Subtype.val : s → ℝ × ℝ) := rfl
  rw [hcomp_eq, ← (MeasurableEmbedding.subtype_coe hs).aestronglyMeasurable_map_iff,
    map_comap_subtype_coe hs, restrict_withDensity hs]
  exact hg.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Injectivity of `τ ↦ (cos τ, sin τ)` on the open interval `(0, 2π)`. -/
lemma eq_of_cos_eq_of_sin_eq_Ioo {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Ioo 0 (2 * Real.pi)) (h2 : θ₂ ∈ Ioo 0 (2 * Real.pi))
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    θ₁ = θ₂ := by
  have hcos : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hc, hs]
    nlinarith [Real.sin_sq_add_cos_sq θ₂]
  have hsub : θ₁ - θ₂ = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h1.1, h2.2])
      (by linarith [h1.2, h2.1])).mp hcos
  linarith

/-- Surjectivity of `τ ↦ (cos τ, sin τ)` from `(0, 2π)` onto the unit circle minus `(1, 0)`. -/
lemma exists_angle_Ioo {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
    (hnot : ¬(0 ≤ u ∧ v = 0)) :
    ∃ τ ∈ Ioo 0 (2 * Real.pi), Real.cos τ = u ∧ Real.sin τ = v := by
  have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v]
  have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v]
  set θ := Real.arccos u
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg u
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi u
  have hcos : Real.cos θ = u := Real.cos_arccos hu1 hu2
  have hsin_abs : Real.sin θ = |v| := by
    rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · refine ⟨θ, ⟨?_, by linarith [Real.pi_pos]⟩, hcos, by rwa [abs_of_nonneg hv] at hsin_abs⟩
    by_contra hle
    have hθ_zero : θ = 0 := le_antisymm (not_lt.mp hle) hθ0
    have hu_one : u = 1 := by rw [← hcos, hθ_zero, Real.cos_zero]
    have hv_zero : v = 0 := by
      have : |v| = 0 := by rw [← hsin_abs, hθ_zero, Real.sin_zero]
      exact abs_eq_zero.mp this
    exact hnot ⟨by linarith, hv_zero⟩
  · push Not at hv
    have hsin_pos : 0 < Real.sin θ := by
      rw [hsin_abs, abs_of_neg hv]
      linarith
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (by
      intro h; rw [← h, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos)
    have hθ_lt : θ < Real.pi := lt_of_le_of_ne hθpi (by
      intro h; rw [h, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos)
    refine ⟨2 * Real.pi - θ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, hcos]
    · rw [Real.sin_two_pi_sub, hsin_abs, abs_of_neg hv, neg_neg]

/-- First-order chain rule along a smooth curve `γ : ℝ → E2`. -/
lemma deriv_comp_curve {u : E2 → ℝ} {γ : ℝ → E2} {v₁ : E2} {t₀ : ℝ}
    (hu : DifferentiableAt ℝ u (γ t₀)) (hγ : HasDerivAt γ v₁ t₀) :
    deriv (fun t ↦ u (γ t)) t₀ = fderiv ℝ u (γ t₀) v₁ :=
  (hu.hasFDerivAt.comp_hasDerivAt t₀ hγ).deriv

/-- Second-order chain rule along a twice-differentiable curve `γ : ℝ → E2`. -/
lemma iteratedDeriv_two_comp_curve {u : E2 → ℝ} {γ γ' : ℝ → E2} {v₂ : E2} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u (γ t₀)) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' v₂ t₀) :
    iteratedDeriv 2 (fun t ↦ u (γ t)) t₀ =
      fderiv ℝ (fderiv ℝ u) (γ t₀) (γ' t₀) (γ' t₀) + fderiv ℝ u (γ t₀) v₂ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev_u : ∀ᶠ y in 𝓝 (γ t₀), DifferentiableAt ℝ u y := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hev : deriv (fun t ↦ u (γ t)) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ u (γ t) (γ' t) := by
    filter_upwards [(hγ t₀).continuousAt.eventually hev_u] with t ht
    exact deriv_comp_curve ht (hγ t)
  rw [hev.deriv_eq]
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ u) (γ t₀) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : HasDerivAt (fun t ↦ fderiv ℝ u (γ t))
      (fderiv ℝ (fderiv ℝ u) (γ t₀) (γ' t₀)) t₀ :=
    hfderiv.hasFDerivAt.comp_hasDerivAt t₀ (hγ t₀)
  exact (hF.clm_apply hγ').deriv

/-- Expression for the 2D Laplacian `Δ u x` in terms of `fderiv (fderiv u)` on the standard basis.
-/
lemma laplacian_eq_fderiv_single {u : E2 → ℝ} (x : E2) :
    Δ u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  have h := congrFun
    (laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [h, Fin.sum_univ_two]
  simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Standard basis expansion `mkE2 a b = a • e₀ + b • e₁` in `E2`. -/
lemma mkE2_eq_smul_single (a b : ℝ) :
    mkE2 a b = a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [mkE2_apply_zero, mkE2_apply_one, EuclideanSpace.single]

/-- Derivative of a curve `s ↦ mkE2 (fx s) (fy s)` into `E2`. -/
lemma hasDerivAt_mkE2_comp {fx fy : ℝ → ℝ} {fx' fy' t : ℝ}
    (hfx : HasDerivAt fx fx' t) (hfy : HasDerivAt fy fy' t) :
    HasDerivAt (fun s ↦ mkE2 (fx s) (fy s)) (mkE2 fx' fy') t := by
  have hcomp : (fun s ↦ mkE2 (fx s) (fy s)) = fun s ↦ prodToE2CLE (fx s, fy s) := rfl
  rw [hcomp]
  exact prodToE2CLE.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hfx hfy)

/-- Expression for `partialY u x` via `fderiv ℝ u x` applied to `e₁`. -/
lemma partialY_eq_fderiv_single {u : E2 → ℝ} {x : E2} (hu : DifferentiableAt ℝ u x) :
    partialY u x = fderiv ℝ u x (EuclideanSpace.single 1 1) := by
  rw [partialY_apply]
  have hγ : HasDerivAt (fun y ↦ mkE2 (x 0) y) (mkE2 0 1) (x 1) :=
    hasDerivAt_mkE2_comp (hasDerivAt_const _ _) (hasDerivAt_id _)
  have hmk : mkE2 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [mkE2_eq_smul_single]; simp
  rw [hmk] at hγ
  have hu' : DifferentiableAt ℝ u (mkE2 (x 0) (x 1)) := by rwa [mkE2_eta]
  simpa [mkE2_eta] using deriv_comp_curve hu' hγ

/-- Cartesian Laplacian decomposition `Δ u(x) = u_xx(x) + u_yy(x)` for `C²` functions on `ℝ²`. -/
theorem laplacian_eq_sum_iteratedPartialXY {u : E2 → ℝ} {x : E2} (hu : ContDiffAt ℝ 2 u x) :
    Δ u x = iteratedPartialXY u 2 0 x + iteratedPartialXY u 0 2 x := by
  rw [laplacian_eq_fderiv_single, iteratedPartialXY_apply, iteratedPartialXY_apply]
  simp only [iteratedDeriv_zero]
  have hmk0 : mkE2 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [mkE2_eq_smul_single]; simp
  have hmk1 : mkE2 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [mkE2_eq_smul_single]; simp
  have hu' : ContDiffAt ℝ 2 u (mkE2 (x 0) (x 1)) := by rwa [mkE2_eta]
  have hx : iteratedDeriv 2 (fun t ↦ u (mkE2 t (x 1))) (x 0) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
    have h := iteratedDeriv_two_comp_curve (γ := fun t ↦ mkE2 t (x 1))
      (γ' := fun _ ↦ EuclideanSpace.single 0 1) (v₂ := 0) (t₀ := x 0) hu'
      (fun t ↦ by rw [← hmk0]; exact hasDerivAt_mkE2_comp (hasDerivAt_id t) (hasDerivAt_const _ _))
      (hasDerivAt_const _ _)
    simpa [mkE2_eta] using h
  have hy : iteratedDeriv 2 (fun t ↦ u (mkE2 (x 0) t)) (x 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    have h := iteratedDeriv_two_comp_curve (γ := fun t ↦ mkE2 (x 0) t)
      (γ' := fun _ ↦ EuclideanSpace.single 1 1) (v₂ := 0) (t₀ := x 1) hu'
      (fun t ↦ by rw [← hmk1]; exact hasDerivAt_mkE2_comp (hasDerivAt_const _ _) (hasDerivAt_id t))
      (hasDerivAt_const _ _)
    simpa [mkE2_eta] using h
  rw [hx, hy]

/-! ### Polar Boundary-Fitted Coordinates (Circular Domain) -/

/-- Boundary-fitted polar coordinate map `(η, τ) ↦ ((1 - η) cos τ, (1 - η) sin τ)` into `ℝ × ℝ`
(`Circular_Domain.tex:29`). -/
noncomputable def polarMapProd (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.1) * Real.cos p.2, (1 - p.1) * Real.sin p.2)

lemma polarMapProd_apply (p : ℝ × ℝ) :
    polarMapProd p = ((1 - p.1) * Real.cos p.2, (1 - p.1) * Real.sin p.2) := rfl

/-- Boundary-fitted polar coordinate map `(η, τ) ↦ ((1 - η) cos τ, (1 - η) sin τ)` into `E2`
(`Circular_Domain.tex:29`). -/
noncomputable def polarMap (p : ℝ × ℝ) : E2 :=
  mkE2 ((1 - p.1) * Real.cos p.2) ((1 - p.1) * Real.sin p.2)

lemma polarMap_apply (p : ℝ × ℝ) :
    polarMap p = mkE2 ((1 - p.1) * Real.cos p.2) ((1 - p.1) * Real.sin p.2) := rfl

lemma polarMap_eq_comp : polarMap = fun p ↦ prodToE2CLE (polarMapProd p) := rfl

/-- The boundary-fitted polar map is `C^∞` everywhere on `ℝ × ℝ`. -/
theorem contDiff_polarMap : ContDiff ℝ (⊤ : ℕ∞) polarMap := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 - p.1) * Real.cos p.2) :=
    (contDiff_const.sub contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 - p.1) * Real.sin p.2) :=
    (contDiff_const.sub contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  exact prodToE2CLE.contDiff.comp (h1.prodMk h2)

/-- `polarMap` maps `coordDomain 1 = (0, 1) × (0, 2π)` into `circleOmega`. -/
theorem polarMap_mem_circleOmega {p : ℝ × ℝ} (hp : p ∈ coordDomain 1) :
    polarMap p ∈ (circleOmega : Set E2) := by
  rw [coordDomain_def] at hp
  rw [mem_circleOmega_iff, polarMap_apply, mkE2_apply_zero, mkE2_apply_one]
  have hsq : ((1 - p.1) * Real.cos p.2) ^ 2 + ((1 - p.1) * Real.sin p.2) ^ 2 = (1 - p.1) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  rw [hsq]
  nlinarith [hp.1.1, hp.1.2]

/-- `polarMap` is injective on `coordDomain 1 = (0, 1) × (0, 2π)`. -/
theorem polarMap_injOn : Set.InjOn polarMap (coordDomain 1) := by
  intro p hp q hq heq
  rw [coordDomain_def] at hp hq
  rw [polarMap_apply, polarMap_apply, mkE2_inj] at heq
  have hp1 : 0 < 1 - p.1 := by linarith [hp.1.2]
  have hq1 : 0 < 1 - q.1 := by linarith [hq.1.2]
  have hr2 : (1 - p.1) ^ 2 = (1 - q.1) ^ 2 := by
    have h1 : ((1 - p.1) * Real.cos p.2) ^ 2 + ((1 - p.1) * Real.sin p.2) ^ 2 = (1 - p.1) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    have h2 : ((1 - q.1) * Real.cos q.2) ^ 2 + ((1 - q.1) * Real.sin q.2) ^ 2 = (1 - q.1) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    rw [← h1, ← h2, heq.1, heq.2]
  have h1 : p.1 = q.1 := by nlinarith
  have hcos : Real.cos p.2 = Real.cos q.2 := by
    have h := heq.1
    rw [h1] at h
    exact mul_left_cancel₀ hq1.ne' h
  have hsin : Real.sin p.2 = Real.sin q.2 := by
    have h := heq.2
    rw [h1] at h
    exact mul_left_cancel₀ hq1.ne' h
  exact Prod.ext h1 (eq_of_cos_eq_of_sin_eq_Ioo hp.2 hq.2 hcos hsin)

/-- Image of `coordDomain 1` under `polarMap`: the unit disk slit along `[0, 1) × {0}`. -/
theorem polarMap_image :
    polarMap '' coordDomain 1 = (circleOmega : Set E2) \ {q : E2 | 0 ≤ q 0 ∧ q 1 = 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨polarMap_mem_circleOmega hp, ?_⟩
    rintro ⟨hx, hy⟩
    rw [coordDomain_def] at hp
    rw [polarMap_apply, mkE2_apply_zero] at hx
    rw [polarMap_apply, mkE2_apply_one] at hy
    have hr : 0 < 1 - p.1 := by linarith [hp.1.2]
    have hsin : Real.sin p.2 = 0 := (mul_eq_zero.mp hy).resolve_left hr.ne'
    rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    have hk1 : (k : ℝ) = 1 := by
      have hpos : (0 : ℝ) < k := by nlinarith [hp.2.1, Real.pi_pos]
      have hlt : (k : ℝ) < 2 := by nlinarith [hp.2.2, Real.pi_pos]
      have hki : k = 1 := by
        have h1 : (0 : ℤ) < k := by exact_mod_cast hpos
        have h2 : k < (2 : ℤ) := by exact_mod_cast hlt
        omega
      exact_mod_cast hki
    have hp2 : p.2 = Real.pi := by rw [← hk, hk1, one_mul]
    rw [hp2, Real.cos_pi] at hx
    linarith
  · rintro ⟨hqΩ, hqslit⟩
    have hq_ne : q ≠ 0 := by
      intro h0
      exact hqslit ⟨by simp [h0], by simp [h0]⟩
    have hr_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hr_lt : ‖q‖ < 1 := by
      rw [mem_circleOmega_iff] at hqΩ
      nlinarith
    have huv : (q 0 / ‖q‖) ^ 2 + (q 1 / ‖q‖) ^ 2 = 1 := by
      field_simp [hr_pos.ne']
      linarith
    have hnot : ¬(0 ≤ q 0 / ‖q‖ ∧ q 1 / ‖q‖ = 0) := by
      rintro ⟨h1, h2⟩
      exact hqslit ⟨(div_nonneg_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith),
        (div_eq_zero_iff.mp h2).resolve_right hr_pos.ne'⟩
    obtain ⟨τ, hτ, hcos, hsin⟩ := exists_angle_Ioo huv hnot
    refine ⟨(1 - ‖q‖, τ), ?_, ?_⟩
    · rw [coordDomain_def]
      exact ⟨⟨by linarith, by linarith⟩, hτ⟩
    · rw [polarMap_apply, hcos, hsin]
      have hr1 : 1 - (1 - ‖q‖) = ‖q‖ := by ring
      rw [hr1, mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hr_pos.ne', mkE2_eta]

/-- Almost every point of `circleOmega` lies in the image `polarMap '' coordDomain 1`. -/
theorem ae_mem_polarMap_image :
    ∀ᵐ q ∂volume.restrict (circleOmega : Set E2), q ∈ polarMap '' coordDomain 1 := by
  rw [ae_iff, Measure.restrict_apply₀' circleOmega.isOpen.measurableSet.nullMeasurableSet]
  refine measure_mono_null (fun q hq ↦ ?_) volume_y_eq_zero
  rcases hq with ⟨hq1, hq2⟩
  rw [polarMap_image] at hq1
  by_contra h1
  exact hq1 ⟨hq2, fun h ↦ h1 h.2⟩

/-- Explicit Fréchet derivative of `polarMapProd` at `p = (η, τ)`. -/
theorem hasFDerivAt_polarMapProd (p : ℝ × ℝ) :
    HasFDerivAt polarMapProd
      (ContinuousLinearMap.prod
        ((-Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(1 - p.1) * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 - p.1) * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.1) * Real.cos q.2)
      ((-Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(1 - p.1) * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hf := (hasFDerivAt_const (1 : ℝ) p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have hg := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    convert hf.mul hg using 1
    · funext q; rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp
      ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.1) * Real.sin q.2)
      ((-Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - p.1) * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hf := (hasFDerivAt_const (1 : ℝ) p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have hg := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    convert hf.mul hg using 1
    · funext q; rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp
      ring
  exact h1.prodMk h2

/-- Explicit Fréchet derivative of `polarMap` at `p = (η, τ)`. -/
theorem hasFDerivAt_polarMap (p : ℝ × ℝ) :
    HasFDerivAt polarMap
      (prodToE2CLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.prod
          ((-Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-(1 - p.1) * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((-Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((1 - p.1) * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
  prodToE2CLE.hasFDerivAt.comp p (hasFDerivAt_polarMapProd p)

/-- Jacobian determinant `|det D(polarMapProd)(η, τ)| = 1 - η` for `η < 1`. -/
theorem abs_det_fderiv_polarMapProd {p : ℝ × ℝ} (hp : p.1 < 1) :
    |LinearMap.det (fderiv ℝ polarMapProd p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = 1 - p.1 := by
  rw [(hasFDerivAt_polarMapProd p).fderiv, det_prod_clm]
  have hdet :
      (-Real.cos p.2) * ((1 - p.1) * Real.cos p.2) -
        (-(1 - p.1) * Real.sin p.2) * (-Real.sin p.2) = -(1 - p.1) := by
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add]
  rw [hdet, abs_neg, abs_of_pos (by linarith)]

private lemma polarMap_image_ae_eq :
    polarMap '' coordDomain 1 =ᵐ[volume] (circleOmega : Set E2) := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun q hq ↦ ?_) volume_y_eq_zero,
    measure_mono_null (fun q hq ↦ ?_) volume_y_eq_zero⟩
  · rw [polarMap_image] at hq
    exact False.elim (hq.2 hq.1.1)
  · rw [polarMap_image] at hq
    by_contra h1
    exact hq.2 ⟨hq.1, fun h ↦ h1 h.2⟩

/-- Lebesgue integral change of variables on the unit disk in polar coordinates `(η, τ)`. -/
theorem lintegral_circleOmega_eq_coordDomain (g : E2 → ℝ≥0∞) :
    ∫⁻ q in (circleOmega : Set E2), g q =
      ∫⁻ p in coordDomain 1, ENNReal.ofReal (1 - p.1) * g (polarMap p) := by
  have hs : MeasurableSet (coordDomain 1) := by
    rw [coordDomain_def]
    exact measurableSet_Ioo.prod measurableSet_Ioo
  have h := lintegral_change_of_vars hs hasFDerivAt_polarMapProd polarMap_injOn
    polarMap_image_ae_eq g
  rw [h]
  refine setLIntegral_congr_fun hs fun p hp ↦ ?_
  rw [coordDomain_def] at hp
  have hdet : |LinearMap.det (fderiv ℝ polarMapProd p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = 1 - p.1 :=
    abs_det_fderiv_polarMapProd hp.1.2
  rw [← (hasFDerivAt_polarMapProd p).fderiv, hdet, polarMap_eq_comp]

/-- Exact `L²` norm formula on the unit disk in boundary-fitted polar coordinates. -/
theorem eLpNorm_circleOmega_eq_coordDomain_L2 {g : E2 → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (circleOmega : Set E2))) :
    eLpNorm g 2 (volume.restrict (circleOmega : Set E2)) =
      (∫⁻ p in coordDomain 1, ENNReal.ofReal (1 - p.1) * ‖g (polarMap p)‖ₑ ^ (2 : ℝ)) ^
        (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
    ENNReal.toReal_ofNat, lintegral_circleOmega_eq_coordDomain]

/-- `L²` norm bound on the unit disk from polar coordinates (since `0 < 1 - η < 1`). -/
theorem eLpNorm_circleOmega_le_coordDomain (g : E2 → ℝ) :
    eLpNorm g 2 (volume.restrict (circleOmega : Set E2)) ≤
      eLpNorm (fun p ↦ g (polarMap p)) 2 (volume.restrict (coordDomain 1)) := by
  have hs : MeasurableSet (coordDomain 1) := by
    rw [coordDomain_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  simpa using eLpNorm_le_of_lintegral_bound (M := 1) hs zero_lt_one
    lintegral_circleOmega_eq_coordDomain
    (fun p hp ↦ by rw [coordDomain_def] at hp; linarith [hp.1.1])
    (aestronglyMeasurable_of_change_of_vars hs hasFDerivAt_polarMapProd polarMap_injOn
      polarMap_image_ae_eq)

/-- `L²` norm bound on the unit disk restricted to the collar strip `coordDomainStrip 1`. -/
theorem eLpNorm_circleOmega_le_coordDomainStrip {g : E2 → ℝ}
    (hsupp : ∀ p ∈ coordDomain 1, 3 / 4 ≤ p.1 → g (polarMap p) = 0) :
    eLpNorm g 2 (volume.restrict (circleOmega : Set E2)) ≤
      eLpNorm (fun p ↦ g (polarMap p)) 2 (volume.restrict (coordDomainStrip 1)) :=
  (eLpNorm_circleOmega_le_coordDomain g).trans
    (eLpNorm_coordDomain_le_strip (by simpa using hsupp))

/-- `L²` membership transfer from `coordDomain 1` to `circleOmega`. -/
theorem memLp_circleOmega_of_coordDomain {g : E2 → ℝ}
    (hg : MemLp (fun p ↦ g (polarMap p)) 2 (volume.restrict (coordDomain 1))) :
    MemLp g 2 (volume.restrict (circleOmega : Set E2)) :=
  (eLpNorm_circleOmega_le_coordDomain g).trans_lt hg

/-- Convection-diffusion PDE transformation identity in polar coordinates
(`Circular_Domain.tex:33-38`): `L_ε u (polarMap p) = P_ε (u ∘ polarMap) p` for `η < 1`. -/
theorem convectionDiffOp_polarMap {ε : ℝ} {u : E2 → ℝ} {p : ℝ × ℝ}
    (hp : p.1 < 1) (hu : ContDiffAt ℝ 2 u (polarMap p)) :
    convectionDiffOp ε u (polarMap p) = polarTransformedOp ε (u ∘ polarMap) p := by
  rcases p with ⟨η₀, τ₀⟩
  change η₀ < 1 at hp
  set r := 1 - η₀
  set c := Real.cos τ₀
  set s := Real.sin τ₀
  set e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  set L := fderiv ℝ u (polarMap (η₀, τ₀))
  set B := fderiv ℝ (fderiv ℝ u) (polarMap (η₀, τ₀))
  have hr : r ≠ 0 := by linarith
  have hu1 : DifferentiableAt ℝ u (polarMap (η₀, τ₀)) := hu.differentiableAt (by norm_num)
  have hη1 : ∀ η, HasDerivAt (fun t ↦ polarMap (t, τ₀)) (mkE2 (-c) (-s)) η := fun η ↦ by
    have hfx : HasDerivAt (fun t ↦ (1 - t) * c) (-c) η := by
      simpa using ((hasDerivAt_id η).const_sub (1 : ℝ)).mul_const c
    have hfy : HasDerivAt (fun t ↦ (1 - t) * s) (-s) η := by
      simpa using ((hasDerivAt_id η).const_sub (1 : ℝ)).mul_const s
    exact hasDerivAt_mkE2_comp hfx hfy
  have hτ1 : ∀ τ, HasDerivAt (fun t ↦ polarMap (η₀, t))
      (mkE2 (-r * Real.sin τ) (r * Real.cos τ)) τ := fun τ ↦ by
    have hfx : HasDerivAt (fun t ↦ r * Real.cos t) (-r * Real.sin τ) τ := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos τ).const_mul r
    have hfy : HasDerivAt (fun t ↦ r * Real.sin t) (r * Real.cos τ) τ := by
      simpa using (Real.hasDerivAt_sin τ).const_mul r
    exact hasDerivAt_mkE2_comp hfx hfy
  have hτ2 : HasDerivAt (fun τ ↦ mkE2 (-r * Real.sin τ) (r * Real.cos τ))
      (mkE2 (-r * c) (-r * s)) τ₀ := by
    have hfx : HasDerivAt (fun τ ↦ -r * Real.sin τ) (-r * c) τ₀ := by
      simpa using (Real.hasDerivAt_sin τ₀).const_mul (-r)
    have hfy : HasDerivAt (fun τ ↦ r * Real.cos τ) (-r * s) τ₀ := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos τ₀).const_mul r
    exact hasDerivAt_mkE2_comp hfx hfy
  have hv_eta : partialEta (u ∘ polarMap) (η₀, τ₀) = -c * L e₀ - s * L e₁ := by
    rw [partialEta_apply]
    have h := deriv_comp_curve (γ := fun t ↦ polarMap (t, τ₀)) hu1 (hη1 η₀)
    rw [mkE2_eq_smul_single] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    change deriv (fun t ↦ u (polarMap (t, τ₀))) η₀ = -c * L e₀ - s * L e₁
    rw [h]
    ring
  have hv_tau : partialTau (u ∘ polarMap) (η₀, τ₀) = -r * s * L e₀ + r * c * L e₁ := by
    rw [partialTau_apply]
    have h := deriv_comp_curve (γ := fun t ↦ polarMap (η₀, t)) hu1 (hτ1 τ₀)
    rw [mkE2_eq_smul_single] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    change deriv (fun t ↦ u (polarMap (η₀, t))) τ₀ = -r * s * L e₀ + r * c * L e₁
    rw [h]
  have hv_eta2 : iteratedPartialEtaTau (u ∘ polarMap) 2 0 (η₀, τ₀) =
      c ^ 2 * B e₀ e₀ + c * s * (B e₀ e₁ + B e₁ e₀) + s ^ 2 * B e₁ e₁ := by
    rw [iteratedPartialEtaTau_apply]
    simp only [iteratedDeriv_zero]
    have h := iteratedDeriv_two_comp_curve (γ := fun t ↦ polarMap (t, τ₀))
      (γ' := fun _ ↦ mkE2 (-c) (-s)) (v₂ := 0) hu hη1 (hasDerivAt_const _ _)
    rw [mkE2_eq_smul_single] at h
    simp only [map_zero, add_zero, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
    change iteratedDeriv 2 (fun t ↦ u (polarMap (t, τ₀))) η₀ = _
    rw [h]
    ring
  have hv_tau2 : iteratedPartialEtaTau (u ∘ polarMap) 0 2 (η₀, τ₀) =
      r ^ 2 * s ^ 2 * B e₀ e₀ - r ^ 2 * s * c * (B e₀ e₁ + B e₁ e₀) +
        r ^ 2 * c ^ 2 * B e₁ e₁ - r * c * L e₀ - r * s * L e₁ := by
    rw [iteratedPartialEtaTau_apply]
    simp only [iteratedDeriv_zero]
    have h := iteratedDeriv_two_comp_curve (γ := fun t ↦ polarMap (η₀, t))
      (γ' := fun τ ↦ mkE2 (-r * Real.sin τ) (r * Real.cos τ))
      (v₂ := mkE2 (-r * c) (-r * s)) hu hτ1 hτ2
    rw [mkE2_eq_smul_single (-r * Real.sin τ₀), mkE2_eq_smul_single (-r * c)] at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
    change iteratedDeriv 2 (fun t ↦ u (polarMap (η₀, t))) τ₀ = _
    rw [h]
    ring
  rw [convectionDiffOp_apply, polarTransformedOp_apply, laplacian_eq_fderiv_single,
    partialY_eq_fderiv_single hu1, hv_eta, hv_tau, hv_eta2, hv_tau2]
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ₀]
  change -ε * (B e₀ e₀ + B e₁ e₁) - L e₁ =
    (1 / r ^ 2) *
      (-ε *
          (r ^ 2 * s ^ 2 * B e₀ e₀ - r ^ 2 * s * c * (B e₀ e₁ + B e₁ e₀) +
              r ^ 2 * c ^ 2 * B e₁ e₁ - r * c * L e₀ - r * s * L e₁ -
            r * (-c * L e₀ - s * L e₁) +
            r ^ 2 * (c ^ 2 * B e₀ e₀ + c * s * (B e₀ e₁ + B e₁ e₀) + s ^ 2 * B e₁ e₁)) +
        r ^ 2 * s * (-c * L e₀ - s * L e₁) - r * c * (-r * s * L e₀ + r * c * L e₁))
  field_simp [hr]
  linear_combination (ε * B e₀ e₀ + ε * B e₁ e₁ + L e₁) * r * hs2

/-! #### Branch-Cut-Free Smooth Inverse Polar Coordinates -/

/-- Radial boundary-fitted inverse coordinate `η(q) = 1 - ‖q‖`. -/
noncomputable def polarEta (q : E2) : ℝ := 1 - ‖q‖

lemma polarEta_apply (q : E2) : polarEta q = 1 - ‖q‖ := rfl

/-- Cosine angular coordinate `cos τ(q) = q₀ / ‖q‖`. -/
noncomputable def polarCos (q : E2) : ℝ := q 0 / ‖q‖

lemma polarCos_apply (q : E2) : polarCos q = q 0 / ‖q‖ := rfl

/-- Sine angular coordinate `sin τ(q) = q₁ / ‖q‖`. -/
noncomputable def polarSin (q : E2) : ℝ := q 1 / ‖q‖

lemma polarSin_apply (q : E2) : polarSin q = q 1 / ‖q‖ := rfl

/-- `polarEta` is `C^∞` at every nonzero point `q ∈ ℝ² \ {0}`. -/
theorem contDiffAt_polarEta {q : E2} (hq : q ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) polarEta q :=
  contDiffAt_const.sub (contDiffAt_id.norm ℝ hq)

/-- `polarCos` is `C^∞` at every nonzero point `q ∈ ℝ² \ {0}`. -/
theorem contDiffAt_polarCos {q : E2} (hq : q ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) polarCos q :=
  (EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.div
    (contDiffAt_id.norm ℝ hq) (norm_ne_zero_iff.mpr hq)

/-- `polarSin` is `C^∞` at every nonzero point `q ∈ ℝ² \ {0}`. -/
theorem contDiffAt_polarSin {q : E2} (hq : q ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) polarSin q :=
  (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.div
    (contDiffAt_id.norm ℝ hq) (norm_ne_zero_iff.mpr hq)

/-- Euclidean norm of `polarMap p` equals `1 - p.1` for `p.1 < 1`. -/
lemma norm_polarMap {p : ℝ × ℝ} (hp : p.1 < 1) : ‖polarMap p‖ = 1 - p.1 := by
  have hsq : ‖polarMap p‖ ^ 2 = (1 - p.1) ^ 2 := by
    rw [polarMap_apply, mkE2_norm_sq]
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  nlinarith [norm_nonneg (polarMap p)]

lemma polarEta_polarMap {p : ℝ × ℝ} (hp : p.1 < 1) : polarEta (polarMap p) = p.1 := by
  rw [polarEta_apply, norm_polarMap hp]
  ring

lemma polarCos_polarMap {p : ℝ × ℝ} (hp : p.1 < 1) : polarCos (polarMap p) = Real.cos p.2 := by
  rw [polarCos_apply, norm_polarMap hp, polarMap_apply, mkE2_apply_zero,
    mul_div_cancel_left₀ _ (by linarith)]

lemma polarSin_polarMap {p : ℝ × ℝ} (hp : p.1 < 1) : polarSin (polarMap p) = Real.sin p.2 := by
  rw [polarSin_apply, norm_polarMap hp, polarMap_apply, mkE2_apply_one,
    mul_div_cancel_left₀ _ (by linarith)]

lemma polarSin_neg_iff {q : E2} (hq : q ≠ 0) : polarSin q < 0 ↔ q 1 < 0 := by
  rw [polarSin_apply, div_neg_iff]
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨h, hpos⟩

/-- On `closure circleOmega`, the inverse radial coordinate satisfies `polarEta q ∈ [0, 1]`. -/
theorem polarEta_mem_Icc_of_mem_closure_circleOmega {q : E2}
    (hq : q ∈ closure (circleOmega : Set E2)) :
    polarEta q ∈ Icc 0 1 := by
  rw [coe_circleOmega_eq_ball] at hq
  have hmem : q ∈ Metric.closedBall (0 : E2) 1 := Metric.closure_ball_subset_closedBall hq
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  rw [polarEta_apply]
  exact ⟨by linarith, by linarith [norm_nonneg q]⟩

/-- On the unit circle boundary `frontier circleOmega`, `polarEta q = 0`. -/
theorem polarEta_eq_zero_of_mem_frontier_circleOmega {q : E2}
    (hq : q ∈ frontier (circleOmega : Set E2)) :
    polarEta q = 0 := by
  have hle : 0 ≤ polarEta q := (polarEta_mem_Icc_of_mem_closure_circleOmega hq.1).1
  have hnot : q ∉ (circleOmega : Set E2) := by
    rw [← circleOmega.isOpen.interior_eq]
    exact hq.2
  rw [coe_circleOmega_eq_ball, Metric.mem_ball, dist_zero_right] at hnot
  rw [polarEta_apply] at hle ⊢
  linarith

/-- Near the origin (`‖q‖ < 1 / 4`), the inverse radial coordinate satisfies
`3 / 4 < polarEta q`. -/
theorem polarEta_gt_three_fourths_near_zero {q : E2} (hq : ‖q‖ < 1 / 4) :
    3 / 4 < polarEta q := by
  rw [polarEta_apply]
  linarith

end Papers.arxiv_2312_03295
