module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.EllipsoidFourierKernels

import PaperLib.Analysis.MvPolynomial.SphericalZonal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier-Radon Fubini Integrability and Change-of-Variables Geometry

This module establishes the Fubini integrability bridges (`radon_two_f0_bridge`,
`radon_ge_three_f0_bridge`), spherical exponential zonal evaluation
(`integral_toSphere_cexp_inner`), open-domain radius-to-height diffeomorphism lemmas (`openRadDom`,
`openImgDom`, `height_image_openRadDom`, `height_openRadDom_alg`, `height_injOn_openRadDom`,
`height_hasDerivWithinAt_openRadDom`), and real/imaginary partial Fourier slice congruence lemmas
used in `EllipsoidFourierBridge`.

## Main declarations

* `Papers.arxiv_2306_08180.radonTwoFourierIntegrand`,
  `Papers.arxiv_2306_08180.radonHighFourierIntegrand`,
  `Papers.arxiv_2306_08180.radon_two_f0_bridge`,
  `Papers.arxiv_2306_08180.radon_ge_three_f0_bridge`.
* `Papers.arxiv_2306_08180.integral_toSphere_cexp_inner`,
  `Papers.arxiv_2306_08180.openRadDom`, `Papers.arxiv_2306_08180.openImgDom`,
  `Papers.arxiv_2306_08180.height_image_openRadDom`,
  `Papers.arxiv_2306_08180.height_openRadDom_alg`,
  `Papers.arxiv_2306_08180.height_injOn_openRadDom`,
  `Papers.arxiv_2306_08180.height_hasDerivWithinAt_openRadDom`,
  `Papers.arxiv_2306_08180.setIntegral_openImgDom_eq_volterraSlice`,
  `Papers.arxiv_2306_08180.complex_mul_partialFourierSlice_re_im`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4.1).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Product Fourier-Radon integrands and Fubini integrability bridges -/

/-- Product Fourier-Radon integrand for `n = 2`. -/
def radonTwoFourierIntegrand (j : ℕ) (s p : ℝ) (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (q : EuclideanSpace ℝ (Fin 1) × ℝ) : ℂ :=
  Complex.exp (-((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) * (((radonEllipsoidDomain j (s * p ^ 2)).indicator
    (fun x₁ ↦ ellipsoidHyperboloidWeight j s (s * p ^ 2) x₁ *
      f₀ (snocVec (by norm_num : 1 ≤ 2) (q.1 + finOneEquivReal.symm x₁)
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁))) q.2 : ℝ) : ℂ)

/-- Definitional unfolding of `radonTwoFourierIntegrand`. -/
theorem radonTwoFourierIntegrand_def (j : ℕ) (s p : ℝ) (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    radonTwoFourierIntegrand j s p f₀ ξ = fun q ↦
      Complex.exp (-((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (((radonEllipsoidDomain j (s * p ^ 2)).indicator
          (fun x₁ ↦ ellipsoidHyperboloidWeight j s (s * p ^ 2) x₁ *
            f₀ (snocVec (by norm_num : 1 ≤ 2) (q.1 + finOneEquivReal.symm x₁)
              (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁))) q.2 : ℝ) : ℂ) := by
  rfl

/-- Evaluation formula for `radonTwoFourierIntegrand`. -/
@[simp, grind =]
theorem radonTwoFourierIntegrand_apply (j : ℕ) (s p : ℝ) (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (q : EuclideanSpace ℝ (Fin 1) × ℝ) :
    radonTwoFourierIntegrand j s p f₀ ξ q =
      Complex.exp (-((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (((radonEllipsoidDomain j (s * p ^ 2)).indicator
          (fun x₁ ↦ ellipsoidHyperboloidWeight j s (s * p ^ 2) x₁ *
            f₀ (snocVec (by norm_num : 1 ≤ 2) (q.1 + finOneEquivReal.symm x₁)
              (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁))) q.2 : ℝ) : ℂ) := by
  rfl

/-- Product Fourier-Radon integrand for `3 ≤ n`. -/
def radonHighFourierIntegrand {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s p : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin (n - 1)))
    (q : EuclideanSpace ℝ (Fin (n - 1)) ×
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) : ℂ :=
  Complex.exp (-((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) *
    (((radonEllipsoidRadiusDomain j (s * p ^ 2)).indicator (fun r ↦ r ^ (n - 2) *
      ellipsoidHyperboloidWeight j s (s * p ^ 2) r * f₀ (snocVec (by omega)
        (r • (q.2.2 : EuclideanSpace ℝ (Fin (n - 1))) + q.1)
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) q.2.1 : ℝ) : ℂ)

/-- Definitional unfolding of `radonHighFourierIntegrand`. -/
theorem radonHighFourierIntegrand_def {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s p : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    radonHighFourierIntegrand hn j s p f₀ ξ = fun q ↦
      Complex.exp (-((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (((radonEllipsoidRadiusDomain j (s * p ^ 2)).indicator (fun r ↦ r ^ (n - 2) *
          ellipsoidHyperboloidWeight j s (s * p ^ 2) r * f₀ (snocVec (by omega)
            (r • (q.2.2 : EuclideanSpace ℝ (Fin (n - 1))) + q.1)
            (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) q.2.1 : ℝ) : ℂ) := by
  rfl

/-- Evaluation formula for `radonHighFourierIntegrand`. -/
@[simp, grind =]
theorem radonHighFourierIntegrand_apply {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s p : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin (n - 1)))
    (q : EuclideanSpace ℝ (Fin (n - 1)) ×
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) :
    radonHighFourierIntegrand hn j s p f₀ ξ q =
      Complex.exp (-((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (((radonEllipsoidRadiusDomain j (s * p ^ 2)).indicator (fun r ↦ r ^ (n - 2) *
          ellipsoidHyperboloidWeight j s (s * p ^ 2) r * f₀ (snocVec (by omega)
            (r • (q.2.2 : EuclideanSpace ℝ (Fin (n - 1))) + q.1)
            (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) q.2.1 : ℝ) : ℂ) := by
  rfl

private lemma integrable_slabFourier_of_bound {n j : ℕ} (hn : 1 ≤ n) {β : Type*}
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] {s p a b C : ℝ} {D : ℝ → Set ℝ}
    (hD : MeasurableSet (D (s * p ^ 2))) {r_of : β → ℝ}
    {v_of : β → EuclideanSpace ℝ (Fin (n - 1))} (hr : Measurable r_of) (hv : Measurable v_of)
    {w : ℝ → ℝ} (hw_m : Measurable w)
    (hw_bd : ∀ q, r_of q ∈ D (s * p ^ 2) →
      ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q) ∈ Icc a b → |w (r_of q)| ≤ C)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀_m : Measurable f₀)
    (hf₀_supp : Function.support f₀ ⊆ slabSet hn a b)
    (hfp : (∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)),
      ∫⁻ q : β, slabInd hn j s D r_of v_of (fun x ↦ ‖f₀ x‖ₑ) p y q ∂ν) < ⊤)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin (n - 1)) × β ↦
      Complex.exp (-((⟪z.1, ξ⟫_ℝ : ℂ) * Complex.I)) * (((D (s * p ^ 2)).indicator
        (fun r ↦ w r * f₀ (snocVec hn (v_of z.2 + z.1)
          (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) (r_of z.2) : ℝ) : ℂ))
      (volume.prod ν) := by
  classical
  have hF_m : Measurable (fun z : EuclideanSpace ℝ (Fin (n - 1)) × β ↦
      Complex.exp (-((⟪z.1, ξ⟫_ℝ : ℂ) * Complex.I)) * (((D (s * p ^ 2)).indicator
        (fun r ↦ w r * f₀ (snocVec hn (v_of z.2 + z.1)
          (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) (r_of z.2) : ℝ) : ℂ)) :=
    ((Continuous.measurable (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)))).comp measurable_fst).mul <|
      Complex.continuous_ofReal.measurable.comp (Measurable.ite
        (hD.preimage (hr.comp measurable_snd)) ((hw_m.comp (hr.comp measurable_snd)).mul
          (hf₀_m.comp ((continuous_snocVec hn).measurable.comp (((hv.comp measurable_snd).add
            measurable_fst).prodMk ((continuous_height_prod j s).measurable.comp
              (measurable_const.prodMk (hr.comp measurable_snd))))))) measurable_const)
  refine ⟨hF_m.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hF_m.eNorm.aemeasurable]
  have hpt : ∀ y q, ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
      (((D (s * p ^ 2)).indicator (fun r ↦ w r * f₀ (snocVec hn (v_of q + y)
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) (r_of q) : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal C * slabInd hn j s D r_of v_of (fun x ↦ ‖f₀ x‖ₑ) p y q := fun y q ↦ by
    rw [slabInd_apply, eNorm_mul, enorm_cexp_neg_inner_mul_I, one_mul, ← ofReal_norm,
      Complex.norm_real, ofReal_norm]
    by_cases hrq : r_of q ∈ D (s * p ^ 2)
    · rw [indicator_of_mem hrq, indicator_of_mem hrq, eNorm_mul]
      by_cases hf0 : f₀ (snocVec hn (v_of q + y)
          (ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q))) = 0
      · simp [hf0]
      · have hω : ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q) ∈ Icc a b := by
          simpa [mem_slabSet_iff, lastCoord_snocVec] using
            hf₀_supp (Function.mem_support.mpr hf0)
        rw [Real.eNorm_eq_ofReal_abs]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hw_bd q hrq hω)) bot_le
    · simp [hrq]
  calc (∫⁻ y, ∫⁻ q, ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (((D (s * p ^ 2)).indicator (fun r ↦ w r * f₀ (snocVec hn (v_of q + y)
            (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) (r_of q) : ℝ) : ℂ)‖ₑ ∂ν)
      ≤ ENNReal.ofReal C * ∫⁻ y, ∫⁻ q,
          slabInd hn j s D r_of v_of (fun x ↦ ‖f₀ x‖ₑ) p y q ∂ν := by
        simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun y ↦ lintegral_mono (hpt y)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp

/-- Measurable representative and product Fubini integrability bridge for `n = 2`. -/
theorem radon_two_f0_bridge {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsL2CompactSupportOn (slabSet (by norm_num : 1 ≤ 2) a b) f) :
    ∃ f₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
      Measurable f₀ ∧ IsL2CompactSupportOn (slabSet (by norm_num : 1 ≤ 2) a b) f₀ ∧
        f₀ =ᵐ[volume] f ∧ ∀ᵐ p ∂(volume.restrict (Icc a b)), p ∈ Ioo a b ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin 1),
            radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y =
              radonEllipsoidHyperboloid (le_refl 2) j s f₀ (s * p ^ 2) y) ∧
          (∀ ξ : EuclideanSpace ℝ (Fin 1),
            Integrable (radonTwoFourierIntegrand j s p f₀ ξ) (volume.prod volume)) := by
  obtain ⟨f₀, hf₀_meas, hf₀_slab, hf_ae⟩ := exists_measurable_slab_rep (by norm_num : 1 ≤ 2) hf
  have hΦ_m := measurable_slabInd (by norm_num : 1 ≤ 2) j s
    (measurableSet_radonEllipsoidDomainProd j s) measurable_id
    finOneEquivReal.symm.continuous.measurable hf₀_meas.eNorm
  have hfin_p : ∀ᵐ p ∂(volume.restrict (Icc a b)), (∫⁻ y : EuclideanSpace ℝ (Fin 1), ∫⁻ x₁ : ℝ,
      slabInd (by norm_num : 1 ≤ 2) j s (radonEllipsoidDomain j) id finOneEquivReal.symm
        (fun x ↦ ‖f₀ x‖ₑ) p y x₁) < ⊤ :=
    ae_lt_top hΦ_m.lintegral_prod_right'.lintegral_prod_right' (lt_of_le_of_lt
      (lintegral_radon_two_le hj hs ha hab hf₀_meas.eNorm fun x hx ↦ by
        simp [by_contra fun hne ↦ hx (hf₀_slab.support_subset (Function.mem_support.mpr hne))])
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀_slab.integrable.hasFiniteIntegral)).ne
  refine ⟨f₀, hf₀_meas, hf₀_slab, hf_ae, ?_⟩
  filter_upwards [ae_mem_Ioo_of_Icc a b, radon_congr_ae_of_slab (le_refl 2) hj hs ha hab hf
    hf₀_slab hf_ae.symm, hfin_p] with p hp hr hfp
  refine ⟨hp, hr, fun ξ ↦ ?_⟩
  have hw_m : Measurable fun r ↦ ellipsoidHyperboloidWeight j s (s * p ^ 2) r := by
    simp_rw [ellipsoidHyperboloidWeight_def]; measurability
  refine (integrable_slabFourier_of_bound (by norm_num : 1 ≤ 2) (ν := volume)
    (measurableSet_radonEllipsoidDomain j (s * p ^ 2)) measurable_id
    finOneEquivReal.symm.continuous.measurable hw_m (fun x₁ _ hω ↦ by
      obtain ⟨hw0, hwC⟩ := weight_nonneg_and_le hj hs ha ⟨hp.1.le, hp.2.le⟩ hω
      rwa [abs_of_nonneg hw0]) hf₀_meas hf₀_slab.support_subset hfp ξ).congr
    (.of_forall fun z ↦ by
      by_cases hz : z.2 ∈ radonEllipsoidDomain j (s * p ^ 2) <;>
        simp [hz, radonTwoFourierIntegrand_apply, add_comm])

/-- Measurable representative and product Fubini integrability bridge for `3 ≤ n`. -/
theorem radon_ge_three_f0_bridge {n j : ℕ} (hn : 3 ≤ n) (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn (slabSet (by omega) a b) f) :
    ∃ f₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f₀ ∧ IsL2CompactSupportOn (slabSet (by omega) a b) f₀ ∧
        f₀ =ᵐ[volume] f ∧ ∀ᵐ p ∂(volume.restrict (Icc a b)), p ∈ Ioo a b ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin (n - 1)),
            radonEllipsoidHyperboloid (by omega) j s f (s * p ^ 2) y =
              radonEllipsoidHyperboloid (by omega) j s f₀ (s * p ^ 2) y) ∧
          (∀ ξ : EuclideanSpace ℝ (Fin (n - 1)),
            Integrable (radonHighFourierIntegrand hn j s p f₀ ξ)
              (volume.prod (volume.prod volume.toSphere))) := by
  obtain ⟨f₀, hf₀_meas, hf₀_slab, hf_ae⟩ := exists_measurable_slab_rep (by omega : 1 ≤ n) hf
  have hΦ_m := measurable_slabInd (by omega : 1 ≤ n) j s
    (measurableSet_radonEllipsoidRadiusDomainProd j s)
    (β := ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) measurable_fst
    (measurable_fst.smul (continuous_subtype_val.measurable.comp measurable_snd)) hf₀_meas.eNorm
  have hfin_p : ∀ᵐ p ∂(volume.restrict (Icc a b)), (∫⁻ y, ∫⁻ q,
      slabInd (by omega : 1 ≤ n) j s (radonEllipsoidRadiusDomain j) Prod.fst
        (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
          q.1 • (q.2 : EuclideanSpace ℝ (Fin (n - 1)))) (fun x ↦ ‖f₀ x‖ₑ) p y q
        ∂(volume.prod volume.toSphere)) < ⊤ :=
    ae_lt_top hΦ_m.lintegral_prod_right'.lintegral_prod_right' (lt_of_le_of_lt
      (lintegral_radon_ge_three_le hn hj hs ha hab hf₀_meas.eNorm fun x hx ↦ by
        simp [by_contra fun hne ↦ hx (hf₀_slab.support_subset (Function.mem_support.mpr hne))])
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀_slab.integrable.hasFiniteIntegral)).ne
  refine ⟨f₀, hf₀_meas, hf₀_slab, hf_ae, ?_⟩
  filter_upwards [ae_mem_Ioo_of_Icc a b, radon_congr_ae_of_slab (by omega) hj hs ha hab hf
    hf₀_slab hf_ae.symm, hfin_p] with p hp hr hfp
  refine ⟨hp, hr, fun ξ ↦ ?_⟩
  have hw_m : Measurable (fun r : ℝ ↦
      r ^ (n - 2) * ellipsoidHyperboloidWeight j s (s * p ^ 2) r) := by
    simp_rw [ellipsoidHyperboloidWeight_def]; measurability
  exact integrable_slabFourier_of_bound (by omega : 1 ≤ n) (ν := volume.prod volume.toSphere)
    (measurableSet_radonEllipsoidRadiusDomain j (s * p ^ 2)) measurable_fst
    (measurable_fst.smul (continuous_subtype_val.measurable.comp measurable_snd)) hw_m
    (fun q hrq hω ↦ by
      have hr0 : 0 ≤ q.1 := by rcases hj with rfl | rfl <;> simp_all
      obtain ⟨hw0, hwC⟩ := weight_nonneg_and_le hj hs ha ⟨hp.1.le, hp.2.le⟩ hω
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) hw0)]
      exact mul_le_mul (pow_le_pow_left₀ hr0 (radius_mem_Icc_of_height_mem hj hs ha
        ⟨hp.1.le, hp.2.le⟩ hω).2 _) hwC hw0
        (pow_nonneg (mul_nonneg (ha.trans hab).le (Real.sqrt_nonneg s)) _))
    hf₀_meas hf₀_slab.support_subset hfp ξ

/-! ### 2. Spherical zonal integration and open-domain radius-to-height geometry -/

/-- Evenness of `ellipsoidHyperboloidHeight` in the radial parameter `r`. -/
theorem height_neg (j : ℕ) (s t r : ℝ) :
    ellipsoidHyperboloidHeight j s t (-r) = ellipsoidHyperboloidHeight j s t r := by
  simp [ellipsoidHyperboloidHeight_def]

/-- Evenness of `ellipsoidHyperboloidWeight` in the radial parameter `r`. -/
theorem weight_neg (j : ℕ) (s t r : ℝ) :
    ellipsoidHyperboloidWeight j s t (-r) = ellipsoidHyperboloidWeight j s t r := by
  simp [ellipsoidHyperboloidWeight_def]

/-- Zonal sphere integral evaluation of `Θ ↦ exp (i ⟪r Θ, ξ⟫)` on `S^{n-2}` (`3 ≤ n`). -/
theorem integral_toSphere_cexp_inner {n : ℕ} (hn : 3 ≤ n) (r : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    (∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        Complex.exp ((⟪r • (Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ : ℂ) * Complex.I)
        ∂volume.toSphere) =
      ((MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi,
        Real.cos (r * ‖ξ‖ * Real.cos φ) * (Real.sin φ) ^ (n - 3) : ℝ) : ℂ) := by
  have : IsFiniteMeasure (volume.toSphere :
      Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 → ℂ := fun Θ ↦
    Complex.exp ((⟪r • (Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ : ℂ) * Complex.I)
  have hg_int : Integrable g volume.toSphere := (integrable_const (1 : ℝ)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun Θ ↦ by simp [g, Complex.norm_exp_ofReal_mul_I])
  let e₀ : EuclideanSpace ℝ (Fin (n - 1)) :=
    WithLp.toLp 2 (fun i : Fin (n - 1) ↦ if i.1 = 0 then (1 : ℝ) else 0)
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [e₀]
    · intro i _ hi; simp [e₀, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 :=
    if hξ : ξ = 0 then ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩
    else ⟨‖ξ‖⁻¹ • ξ, mem_sphere_zero_iff_norm.mpr
      (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)])⟩
  have hinner : ∀ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      ⟪r • (Θ : EuclideanSpace ℝ (Fin (n - 1))), ξ⟫_ℝ = r * ‖ξ‖ *
        ⟪(u : EuclideanSpace ℝ (Fin (n - 1))), (Θ : EuclideanSpace ℝ (Fin (n - 1)))⟫_ℝ :=
    fun Θ ↦ by
      by_cases hξ : ξ = 0
      · simp [hξ]
      · have hu : (u : EuclideanSpace ℝ (Fin (n - 1))) = ‖ξ‖⁻¹ • ξ := by simp [u, hξ]
        rw [real_inner_smul_left, hu, real_inner_smul_left,
          real_inner_comm ξ (Θ : EuclideanSpace ℝ (Fin (n - 1)))]
        field_simp [norm_ne_zero_iff.mpr hξ]
  have hsymm := intervalIntegral.integral_comp_sub_left
    (fun φ ↦ Real.sin (r * ‖ξ‖ * Real.cos φ) * (Real.sin φ) ^ (n - 3)) Real.pi (a := 0)
    (b := Real.pi)
  simp only [sub_self, sub_zero, Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, Real.sin_neg,
    neg_mul, intervalIntegral.integral_neg] at hsymm
  have hsin_zero : (∫ φ in (0 : ℝ)..Real.pi,
      Real.sin (r * ‖ξ‖ * Real.cos φ) * (Real.sin φ) ^ (n - 3)) = 0 := by linarith
  refine Complex.ext ?_ ?_
  · rw [← RCLike.re_eq_complex_re, ← integral_re hg_int]
    simp_rw [g, RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re, hinner]
    convert MvPolynomial.integral_zonal_toSphere (n := n - 1) (by omega) u
      (g := fun t ↦ Real.cos (r * ‖ξ‖ * t))
      (MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn u (by fun_prop)) using 2
  · rw [← RCLike.im_eq_complex_im, ← integral_im hg_int]
    simp_rw [g, RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im, hinner]
    simpa [Nat.sub_sub, hsin_zero] using MvPolynomial.integral_zonal_toSphere (n := n - 1)
      (by omega) u (g := fun t ↦ Real.sin (r * ‖ξ‖ * t))
      (MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn u (by fun_prop))

/-- Open positive radial domain `(0, p √s)` (`j = 0`) or `(0, ∞)` (`j = 1`). -/
def openRadDom (j : ℕ) (s p : ℝ) : Set ℝ := if j = 0 then Ioo 0 (p * Real.sqrt s) else Ioi 0

/-- Definitional unfolding of `openRadDom`. -/
theorem openRadDom_def (j : ℕ) (s p : ℝ) :
    openRadDom j s p = if j = 0 then Ioo 0 (p * Real.sqrt s) else Ioi 0 := by rfl

/-- Evaluation of `openRadDom` at `j = 0`. -/
@[simp]
theorem openRadDom_zero (s p : ℝ) : openRadDom 0 s p = Ioo 0 (p * Real.sqrt s) := by
  simp [openRadDom]

/-- Evaluation of `openRadDom` at `j = 1`. -/
@[simp]
theorem openRadDom_one (s p : ℝ) : openRadDom 1 s p = Ioi 0 := by
  simp [openRadDom]

/-- Open image height domain `(0, p)` (`j = 0`) or `(p, ∞)` (`j = 1`). -/
def openImgDom (j : ℕ) (p : ℝ) : Set ℝ := if j = 0 then Ioo 0 p else Ioi p

/-- Definitional unfolding of `openImgDom`. -/
theorem openImgDom_def (j : ℕ) (p : ℝ) :
    openImgDom j p = if j = 0 then Ioo 0 p else Ioi p := by rfl

/-- Evaluation of `openImgDom` at `j = 0`. -/
@[simp]
theorem openImgDom_zero (p : ℝ) : openImgDom 0 p = Ioo 0 p := by
  simp [openImgDom]

/-- Evaluation of `openImgDom` at `j = 1`. -/
@[simp]
theorem openImgDom_one (p : ℝ) : openImgDom 1 p = Ioi p := by
  simp [openImgDom]

/-- Measurability of `openRadDom j s p`. -/
theorem measurableSet_openRadDom (j : ℕ) (s p : ℝ) : MeasurableSet (openRadDom j s p) := by
  dsimp only [openRadDom]; split_ifs <;> [exact measurableSet_Ioo; exact measurableSet_Ioi]

/-- Measurability of `openImgDom j p`. -/
theorem measurableSet_openImgDom (j : ℕ) (p : ℝ) : MeasurableSet (openImgDom j p) := by
  dsimp only [openImgDom]; split_ifs <;> [exact measurableSet_Ioo; exact measurableSet_Ioi]

/-- Positivity of elements of `openRadDom j s p` for `j = 0` or `j = 1`. -/
theorem pos_of_mem_openRadDom {j : ℕ} (hj : j = 0 ∨ j = 1) {s p r : ℝ}
    (hr : r ∈ openRadDom j s p) : 0 < r := by
  rcases hj with rfl | rfl
  · rw [openRadDom_zero] at hr; exact hr.1
  · rw [openRadDom_one] at hr; exact hr

/-- A.e. decomposition of `radonEllipsoidDomain j (s * p^2)` into `-openRadDom ∪ openRadDom`. -/
theorem radonEllipsoidDomain_ae_eq_union {j : ℕ} (hj : j = 0 ∨ j = 1) {s p : ℝ}
    (hs : 0 < s) (hp : 0 < p) :
    radonEllipsoidDomain j (s * p ^ 2) =ᵐ[volume]
      (Neg.neg '' openRadDom j s p) ∪ openRadDom j s p := by
  rcases hj with rfl | rfl
  · rw [radonEllipsoidDomain_zero, show Real.sqrt (s * p ^ 2) = p * Real.sqrt s by
      rw [Real.sqrt_mul hs.le, Real.sqrt_sq hp.le, mul_comm]]
    simp only [openRadDom, ↓reduceIte, image_neg_Ioo, neg_zero]
    rw [show Ioo (-(p * Real.sqrt s)) 0 ∪ Ioo 0 (p * Real.sqrt s) =
        Ioo (-(p * Real.sqrt s)) (p * Real.sqrt s) \ {(0 : ℝ)} by
      ext x; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, h2.ne⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1.ne'⟩),
        fun ⟨⟨h1, h2⟩, h0⟩ ↦ (lt_or_gt_of_ne h0).imp (⟨h1, ·⟩) (⟨·, h2⟩)⟩]
    exact ((MeasureTheory.sdiff_null_ae_eq_self Real.volume_singleton).trans
      MeasureTheory.Ioo_ae_eq_Icc).symm
  · rw [radonEllipsoidDomain_one]
    simp only [openRadDom, Nat.one_ne_zero, ↓reduceIte, image_neg_Ioi, neg_zero]
    rw [show Iio (0 : ℝ) ∪ Ioi 0 = (univ : Set ℝ) \ {(0 : ℝ)} by
      ext x; simp only [mem_union, mem_Iio, mem_Ioi, Set.mem_sdiff, mem_univ, mem_singleton_iff,
        true_and]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩]
    exact (MeasureTheory.sdiff_null_ae_eq_self Real.volume_singleton).symm

/-- A.e. equivalence between `radonEllipsoidRadiusDomain j (s * p^2)` and `openRadDom j s p`. -/
theorem radonEllipsoidRadiusDomain_ae_eq_openRadDom {j : ℕ} (hj : j = 0 ∨ j = 1) {s p : ℝ}
    (hs : 0 < s) (hp : 0 < p) :
    radonEllipsoidRadiusDomain j (s * p ^ 2) =ᵐ[volume] openRadDom j s p := by
  rcases hj with rfl | rfl
  · rw [radonEllipsoidRadiusDomain_zero, show Real.sqrt (s * p ^ 2) = p * Real.sqrt s by
      rw [Real.sqrt_mul hs.le, Real.sqrt_sq hp.le, mul_comm]]
    exact MeasureTheory.Ioo_ae_eq_Icc.symm
  · rw [radonEllipsoidRadiusDomain_one]; simp only [openRadDom, Nat.one_ne_zero, ↓reduceIte]
    rw [show Ioi (0 : ℝ) = Ici (0 : ℝ) \ {(0 : ℝ)} by ext x; simp [lt_iff_le_and_ne, ne_comm]]
    exact (MeasureTheory.sdiff_null_ae_eq_self Real.volume_singleton).symm

private lemma height_mem_openImgDom {j : ℕ} (hj : j = 0 ∨ j = 1) {s p r : ℝ} (hs : 0 < s)
    (hp : 0 < p) (hr : r ∈ openRadDom j s p) :
    ellipsoidHyperboloidHeight j s (s * p ^ 2) r ∈ openImgDom j p := by
  rw [ellipsoidHyperboloidHeight_def]
  rcases hj with rfl | rfl
  · simp only [openRadDom, openImgDom, ↓reduceIte, mem_Ioo] at hr ⊢
    have hr2 : r ^ 2 < s * p ^ 2 := by
      have h := sq_lt_sq' (by linarith [hr.1]) hr.2
      rwa [mul_pow, Real.sq_sqrt hs.le, mul_comm (p ^ 2) s] at h
    refine ⟨Real.sqrt_pos.mpr (by
      rw [zero_add, pow_one, neg_one_mul]; exact div_pos (by linarith) hs), ?_⟩
    rw [Real.sqrt_lt' hp, zero_add, pow_one, neg_one_mul]
    exact (div_lt_iff₀ hs).mpr (by nlinarith [sq_pos_of_pos hr.1])
  · simp only [openRadDom, openImgDom, Nat.one_ne_zero, ↓reduceIte, mem_Ioi] at hr ⊢
    rw [Real.lt_sqrt hp.le, show ((-1 : ℝ) ^ (1 + 1)) = 1 by norm_num, one_mul]
    exact (lt_div_iff₀ hs).mpr (by nlinarith [sq_pos_of_pos hr])

/-- Bijective image identity for `ellipsoidHyperboloidHeight` on `openRadDom j s p`. -/
theorem height_image_openRadDom {j : ℕ} (hj : j = 0 ∨ j = 1) {s p : ℝ} (hs : 0 < s)
    (hp : 0 < p) :
    (fun r ↦ ellipsoidHyperboloidHeight j s (s * p ^ 2) r) '' openRadDom j s p =
      openImgDom j p := by
  refine subset_antisymm (image_subset_iff.mpr fun _ hr ↦ height_mem_openImgDom hj hs hp hr) ?_
  intro ω hω
  let r := Real.sqrt (s * ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)))
  have harg : 0 < s * ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)) := by
    rcases hj with rfl | rfl <;> simp only [openImgDom, ↓reduceIte, Nat.one_ne_zero, mem_Ioo,
      mem_Ioi] at hω <;> exact mul_pos hs (by simp; nlinarith)
  refine ⟨r, ?_, ?_⟩
  · rcases hj with rfl | rfl
    · simp only [openImgDom, openRadDom, ↓reduceIte, mem_Ioo] at hω ⊢
      refine ⟨Real.sqrt_pos.mpr harg, ?_⟩
      rw [Real.sqrt_lt' (mul_pos hp (Real.sqrt_pos.mpr hs)), mul_pow, Real.sq_sqrt hs.le]
      simp only [pow_zero, one_mul]; nlinarith [sq_pos_of_pos hω.1]
    · simp only [openRadDom, Nat.one_ne_zero, ↓reduceIte, mem_Ioi]; exact Real.sqrt_pos.mpr harg
  · dsimp only; rw [ellipsoidHyperboloidHeight_def, Real.sq_sqrt harg.le]
    have hω_nn : 0 ≤ ω := by
      rcases hj with rfl | rfl
      · exact (by simpa [openImgDom] using hω : 0 < ω ∧ ω < p).1.le
      · exact (hp.trans (by simpa [openImgDom] using hω : p < ω)).le
    have hid : (s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * (s * ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)))) / s =
        ω ^ 2 := by rw [pow_succ]; rcases hj with rfl | rfl <;> field_simp [hs.ne'] <;> ring
    rw [hid, Real.sqrt_sq hω_nn]

/-- Algebraic identities linking `r ∈ openRadDom j s p` and its slice height `ω`. -/
theorem height_openRadDom_alg {j : ℕ} (hj : j = 0 ∨ j = 1) {s p r : ℝ} (hs : 0 < s)
    (hp : 0 < p) (hr : r ∈ openRadDom j s p) :
    let ω := ellipsoidHyperboloidHeight j s (s * p ^ 2) r
    0 < r ∧ 0 < ω ∧ 0 < (-1 : ℝ) ^ j * (p - ω) ∧
      r ^ 2 = s * ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)) ∧
      s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2 = s * ω ^ 2 ∧
      s * p ^ 2 + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2 =
        (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) + s * ω ^ 2 ∧
      r = Real.sqrt s * Real.sqrt ((-1 : ℝ) ^ j * (p - ω)) * Real.sqrt (p + ω) := by
  let ω := ellipsoidHyperboloidHeight j s (s * p ^ 2) r
  have hr_pos : 0 < r := by rcases hj with rfl | rfl <;> simp_all [openRadDom]
  have hω_img := height_mem_openImgDom hj hs hp hr
  have hω_pos : 0 < ω := by
    rcases hj with rfl | rfl
    · exact (by simpa [openImgDom] using hω_img : 0 < ω ∧ ω < p).1
    · exact hp.trans (by simpa [openImgDom] using hω_img)
  have hsub_pos : 0 < (-1 : ℝ) ^ j * (p - ω) := by
    rcases hj with rfl | rfl <;> simp only [openImgDom, ↓reduceIte, Nat.one_ne_zero, mem_Ioo,
      mem_Ioi] at hω_img <;> simp <;> linarith
  have hω_sq := height_sq_of_pos hs hω_pos
  have hr2 : r ^ 2 = s * ((-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2)) := by
    rw [show ω = ellipsoidHyperboloidHeight j s (s * p ^ 2) r from rfl, hω_sq]
    rcases hj with rfl | rfl <;> field_simp [hs.ne'] <;> ring
  have hden : s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2 = s * ω ^ 2 := by
    rw [show ω = ellipsoidHyperboloidHeight j s (s * p ^ 2) r from rfl, hω_sq]; field_simp [hs.ne']
  have hnum : s * p ^ 2 + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2 =
      (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) + s * ω ^ 2 := by
    rw [← hden, hr2]; field_simp [hs.ne']; ring
  refine ⟨hr_pos, hω_pos, hsub_pos, hr2, hden, hnum, ?_⟩
  calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr_pos.le).symm
    _ = Real.sqrt (s * (((-1 : ℝ) ^ j * (p - ω)) * (p + ω))) := by rw [hr2]; congr 2; ring
    _ = Real.sqrt s * Real.sqrt ((-1 : ℝ) ^ j * (p - ω)) * Real.sqrt (p + ω) := by
        rw [← mul_assoc, Real.sqrt_mul (mul_pos hs hsub_pos).le, Real.sqrt_mul hs.le]

/-- Injectivity of `r ↦ ellipsoidHyperboloidHeight j s (s * p^2) r` on `openRadDom j s p`. -/
theorem height_injOn_openRadDom {j : ℕ} (hj : j = 0 ∨ j = 1) {s p : ℝ} (hs : 0 < s)
    (hp : 0 < p) :
    Set.InjOn (fun r ↦ ellipsoidHyperboloidHeight j s (s * p ^ 2) r) (openRadDom j s p) := by
  intro r₁ hr₁ r₂ hr₂ heq
  obtain ⟨_, hpos1, _⟩ := height_openRadDom_alg hj hs hp hr₁
  obtain ⟨_, hpos2, _⟩ := height_openRadDom_alg hj hs hp hr₂
  have hsq := congrArg (· ^ 2) heq
  dsimp only at hsq; rw [height_sq_of_pos hs hpos1, height_sq_of_pos hs hpos2] at hsq
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀
    (pow_ne_zero (j + 1) (by norm_num : (-1 : ℝ) ≠ 0))
    (by have := congrArg (· * s - s * p ^ 2) hsq; field_simp [hs.ne'] at this; linarith)
  nlinarith

/-- Derivative formula within `openRadDom j s p` for `ellipsoidHyperboloidHeight`. -/
theorem height_hasDerivWithinAt_openRadDom {j : ℕ} (hj : j = 0 ∨ j = 1) {s p r : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hr : r ∈ openRadDom j s p) :
    HasDerivWithinAt (fun u ↦ ellipsoidHyperboloidHeight j s (s * p ^ 2) u)
      ((-1 : ℝ) ^ (j + 1) * r / (s * ellipsoidHyperboloidHeight j s (s * p ^ 2) r))
      (openRadDom j s p) r := by
  obtain ⟨_, hpos, _⟩ := height_openRadDom_alg hj hs hp hr
  have harg : (s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s ≠ 0 := fun h0 ↦ by
    rw [ellipsoidHyperboloidHeight_def, h0, Real.sqrt_zero] at hpos; exact lt_irrefl 0 hpos
  have hin : HasDerivAt (fun u : ℝ ↦ (s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * u ^ 2) / s)
      (2 * ((-1 : ℝ) ^ (j + 1) * r / s)) r := by
    convert (((hasDerivAt_pow 2 r).const_mul ((-1 : ℝ) ^ (j + 1))).const_add
      (s * p ^ 2)).div_const s using 1; ring
  simp_rw [ellipsoidHyperboloidHeight_def]
  refine (hin.sqrt harg).hasDerivWithinAt.congr_deriv ?_
  have hne : Real.sqrt ((s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s) ≠ 0 := by
    rw [← ellipsoidHyperboloidHeight_def]; exact hpos.ne'
  field_simp [hs.ne', hne]

/-- Restricting an integral over `openImgDom j p` to `volterraSlice j a b p` when `G` vanishes
outside `[a, b]`. -/
theorem setIntegral_openImgDom_eq_volterraSlice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {j : ℕ} (hj : j = 0 ∨ j = 1) {a b p : ℝ} (ha : 0 < a) (hp : p ∈ Ioo a b)
    {G : ℝ → E} (hG : ∀ ω ∉ Icc a b, G ω = 0) :
    ∫ ω in openImgDom j p, G ω = ∫ ω in volterraSlice j a b p, G ω := by
  have hind : (openImgDom j p).indicator G = (openImgDom j p ∩ Icc a b).indicator G := by
    ext ω; by_cases hω : ω ∈ Icc a b <;> by_cases hω' : ω ∈ openImgDom j p <;> simp [hω, hω', hG]
  rw [← integral_indicator (measurableSet_openImgDom j p), hind,
    integral_indicator ((measurableSet_openImgDom j p).inter measurableSet_Icc)]
  refine setIntegral_congr_set ?_
  rcases hj with rfl | rfl
  · rw [show openImgDom 0 p ∩ Icc a b = Ico a p by
      ext ω; simp only [openImgDom, ↓reduceIte, mem_inter_iff, mem_Ioo, mem_Icc, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨ha.trans_le h1, h2⟩, h1, h2.le.trans hp.2.le⟩⟩,
      volterraSlice_zero]; exact Ico_ae_eq_Icc
  · rw [show openImgDom 1 p ∩ Icc a b = Ioc p b by
      ext ω; simp only [openImgDom, Nat.one_ne_zero, ↓reduceIte, mem_inter_iff, mem_Ioi,
        mem_Icc, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hp.1.le.trans h1.le, h2⟩⟩,
      volterraSlice_one]; exact Ioc_ae_eq_Icc

/-- A.e. agreement of `partialFourierSlice hn f₀ ξ` and `partialFourierSlice hn f ξ` when
`f₀ =ᵐ[volume] f`. -/
theorem partialFourierSlice_f0_eq_ae {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {f f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn S f) (hf₀ : Integrable f₀ volume) (hae : f₀ =ᵐ[volume] f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    partialFourierSlice hn f₀ ξ =ᵐ[volume] partialFourierSlice hn f ξ := by
  have hdiff_int : Integrable (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      ‖f₀ (snocVec hn q.1 q.2) - f (snocVec hn q.1 q.2)‖) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [Function.comp_def, splitLastCLE_symm_apply] using
      (measurePreserving_splitLastCLE_symm hn).integrable_comp_of_integrable
        (hf₀.sub hf.integrable).norm
  have hdiff_ae : (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      ‖f₀ (snocVec hn q.1 q.2) - f (snocVec hn q.1 q.2)‖) =ᵐ[volume.prod volume] 0 := by
    rw [← Measure.volume_eq_prod]
    exact ((measurePreserving_splitLastCLE_symm hn).quasiMeasurePreserving.ae_eq_comp hae).mono
      fun q hq ↦ by simp [splitLastCLE_symm_apply] at hq; simp [hq]
  have hω_int_zero : (fun ω : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
      ‖f₀ (snocVec hn y ω) - f (snocVec hn y ω)‖) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hdiff_int.integral_prod_right).mp ((integral_prod_symm _ hdiff_int).symm.trans
        (integral_eq_zero_of_ae hdiff_ae))
  filter_upwards [hω_int_zero, hdiff_int.prod_left_ae] with ω hω0 hω_int
  have hslice_ae : (fun y ↦ f₀ (snocVec hn y ω)) =ᵐ[volume] (fun y ↦ f (snocVec hn y ω)) :=
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hω_int).mp hω0).mono
      fun _ hy ↦ sub_eq_zero.mp (norm_eq_zero.mp hy)
  rw [partialFourierSlice_def, partialFourierSlice_def]
  exact integral_congr_ae (hslice_ae.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])

/-- Vanishing of `partialFourierSlice hn f₀ ξ ω` for `ω ∉ [a, b]`. -/
theorem partialFourierSlice_vanish_of_notMem {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀_supp : Function.support f₀ ⊆ slabSet hn a b)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) {ω : ℝ} (hω : ω ∉ Icc a b) :
    partialFourierSlice hn f₀ ξ ω = 0 := by
  rw [partialFourierSlice_def]; refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  have hfx : f₀ (snocVec hn y ω) = 0 := by
    by_contra hne
    have hmem := hf₀_supp (Function.mem_support.mpr hne)
    rw [mem_slabSet_iff, lastCoord_snocVec] at hmem; exact hω hmem
  simp [hfx]

/-- Extraction of real and imaginary parts from a scalar-multiplied complex Volterra slice
identity. -/
theorem complex_mul_partialFourierSlice_re_im {n j : ℕ} (hn : 1 ≤ n) (hj : j = 0 ∨ j = 1)
    {a b c : ℝ} {f f₀ : EuclideanSpace ℝ (Fin n) → ℝ} {W : ℝ × ℝ → ℝ}
    {lhs : ℝ → ℂ} {ξ : EuclideanSpace ℝ (Fin (n - 1))}
    (hslice_eq : partialFourierSlice hn f₀ ξ =ᵐ[volume.restrict (Icc a b)]
      partialFourierSlice hn f ξ)
    (hmain : ∀ᵐ p ∂(volume.restrict (Icc a b)), lhs p = c * ∫ ω in volterraSlice j a b p,
      (W (p, ω) : ℂ) * partialFourierSlice hn f₀ ξ ω)
    (hint_re : ∀ᵐ p ∂(volume.restrict (Icc a b)), IntegrableOn
      (fun ω ↦ W (p, ω) * (partialFourierSlice hn f₀ ξ ω).re) (volterraSlice j a b p) volume)
    (hint_im : ∀ᵐ p ∂(volume.restrict (Icc a b)), IntegrableOn
      (fun ω ↦ W (p, ω) * (partialFourierSlice hn f₀ ξ ω).im) (volterraSlice j a b p) volume) :
    (fun p ↦ (lhs p).re) =ᵐ[volume.restrict (Icc a b)] (fun p ↦ c * ∫ ω in volterraSlice j a b p,
      W (p, ω) * (partialFourierSlice hn f ξ ω).re) ∧
    (fun p ↦ (lhs p).im) =ᵐ[volume.restrict (Icc a b)] (fun p ↦ c * ∫ ω in volterraSlice j a b p,
      W (p, ω) * (partialFourierSlice hn f ξ ω).im) := by
  have hint_c : ∀ᵐ p ∂(volume.restrict (Icc a b)), IntegrableOn
      (fun ω ↦ (W (p, ω) : ℂ) * partialFourierSlice hn f₀ ξ ω) (volterraSlice j a b p) volume := by
    filter_upwards [hint_re, hint_im] with p hre him
    rw [show (fun ω ↦ (W (p, ω) : ℂ) * partialFourierSlice hn f₀ ξ ω) = fun ω ↦
        ((W (p, ω) * (partialFourierSlice hn f₀ ξ ω).re : ℝ) : ℂ) +
          ((W (p, ω) * (partialFourierSlice hn f₀ ξ ω).im : ℝ) : ℂ) * Complex.I by
      ext ω; apply Complex.ext <;> simp]
    exact hre.ofReal.add (him.ofReal.mul_const Complex.I)
  refine ⟨?_, ?_⟩ <;> filter_upwards [ae_restrict_mem measurableSet_Icc, hmain, hint_c] with
      p hp hp_eq hp_int
  · rw [hp_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← RCLike.re_eq_complex_re, ← integral_re hp_int]
    exact congrArg (c * ·) (setIntegral_congr_ae (measurableSet_volterraSlice j a b p)
      ((ae_imp_of_ae_restrict hslice_eq).mono fun _ hω hωs ↦ by
        simp [hω (volterraSlice_subset_Icc hj hp hωs)]))
  · rw [hp_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← RCLike.im_eq_complex_im, ← integral_im hp_int]
    exact congrArg (c * ·) (setIntegral_congr_ae (measurableSet_volterraSlice j a b p)
      ((ae_imp_of_ae_restrict hslice_eq).mono fun _ hω hωs ↦ by
        simp [hω (volterraSlice_subset_Icc hj hp hωs)]))

end Papers.arxiv_2306_08180

end
end
