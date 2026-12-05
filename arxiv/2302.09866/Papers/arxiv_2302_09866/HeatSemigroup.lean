module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v2, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.DuhamelModulus

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Spatial Gradient Estimates for the Damped Heat Semigroup and Mild Solutions

Re-exports the damped periodic heat semigroup (`TorusDampedSemigroup`) and Duhamel modulus of
continuity (`DuhamelModulus`) APIs for the Schelling hydrodynamic limit PDE (`arXiv:2302.09866v2`),
and establishes spatial Fréchet differentiability, directional-derivative commutation, `C^1`
regularity, and `O(√(t / γ))` gradient bounds under standard Lean axioms.

## Main declarations

* `hasFDerivAt_torusDampedSemigroup_proj`,
  `fderiv_torusDampedSemigroup_proj`,
  `fderiv_torusDampedSemigroup_proj_apply`: spatial Fréchet differentiability of
  `x ↦ S_t^{λ, γ} v₀ (torusProj x)` for `C^1` periodic `v₀`, convolution formula for the spatial
  derivative, and commutation with directional derivatives.
* `contDiff_torusDuhamelIntegral_proj`,
  `exists_norm_fderiv_torusDuhamelIntegral_proj_le`: `C^1` spatial regularity and
  `O(√(t / γ))` Fréchet derivative bound for the Duhamel integral of bounded measurable forcing.
* `hasFDerivAt_torusDuhamel_proj`, `fderiv_torusDuhamel_proj_eq`:
  spatial Fréchet differentiability and derivative decomposition for mild solutions
  `x ↦ torusDuhamel lam γ v₀ w t (torusProj x)`.

## Source correspondence (`schelling_fin1_arxiv_fev2023_v2.tex`)

* `\label{lapl_semigroup}`, `\label{lem:estimatesv0}`: `hasFDerivAt_torusDampedSemigroup_proj`,
  `fderiv_torusDampedSemigroup_proj`, `fderiv_torusDampedSemigroup_proj_apply`,
  `contDiff_torusDuhamelIntegral_proj`, `exists_norm_fderiv_torusDuhamelIntegral_proj_le`,
  `hasFDerivAt_torusDuhamel_proj`, `fderiv_torusDuhamel_proj_eq`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology WithLp
open scoped ContDiff Convolution

namespace Papers.arxiv_2302_09866

/-! ### 5. Spatial Gradient Estimates for `torusDampedSemigroup` and `torusDuhamel` -/

private lemma exists_bound_fderiv_periodic {d : ℕ} {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj x))) :
    (∃ M₀, ∀ x : EuclideanSpace ℝ (Fin d), ‖v₀ (torusProj x)‖ ≤ M₀) ∧
    (∃ M₁, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)) x‖ ≤ M₁) := by
  have hv₀_cont : Continuous v₀ :=
    (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2 hv₀.continuous
  refine ⟨⟨‖(⟨v₀, hv₀_cont⟩ : C(UnitAddTorus (Fin d), ℝ))‖,
    fun x ↦ (ContinuousMap.mk v₀ hv₀_cont).norm_coe_le_norm (torusProj x)⟩, ?_⟩
  have hper_f (m : Fin d → ℤ) : Function.Periodic
      (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))
      (toLp 2 fun i ↦ (m i : ℝ)) :=
    fun z ↦ by dsimp only; rw [torusProj_add_int]
  have hper (m : Fin d → ℤ) : Function.Periodic
      (fun y : Fin d → ℝ ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)) (toLp 2 y))
      (fun i ↦ (m i : ℝ)) := fun y ↦ by
    dsimp only
    rw [show toLp 2 (y + fun i ↦ (m i : ℝ)) = toLp 2 y + toLp 2 (fun i ↦ (m i : ℝ)) by
        ext i; simp,
      ← fderiv_comp_add_right (toLp 2 fun i ↦ (m i : ℝ)),
      show (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj (z + toLp 2 fun i ↦ (m i : ℝ)))) =
        fun z ↦ v₀ (torusProj z) from funext (hper_f m)]
  obtain ⟨G, hG, hGx⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    ((hv₀.continuous_fderiv one_ne_zero).comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))) hper
  exact ⟨‖(⟨G, hG⟩ : C(UnitAddTorus (Fin d), _))‖, fun x ↦ by
    rw [show fderiv ℝ (fun z ↦ v₀ (torusProj z)) x = G (torusProj x) from (hGx x.ofLp).symm]
    exact (ContinuousMap.mk G hG).norm_coe_le_norm _⟩

/-- Fréchet differentiability of `x ↦ S_t^{λ, γ} v₀ (torusProj x)` when `v₀ ∘ torusProj` is
`C^1` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_torusDampedSemigroup_proj {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj x)))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ torusDampedSemigroup lam γ t v₀ (torusProj z))
      (if t ≤ 0 then fderiv ℝ (fun z ↦ v₀ (torusProj z)) x else
        Real.exp (-lam * t) •
          (TauCeti.heatKernel (γ * t / 2) ⋆
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))) x) x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [le_refl, ↓reduceIte, torusDampedSemigroup_zero]
    exact (hv₀.differentiable one_ne_zero x).hasFDerivAt
  · simp only [not_le.2 ht_pos, ↓reduceIte]
    have hγt : 0 < γ * t / 2 := div_pos (mul_pos hγ ht_pos) zero_lt_two
    obtain ⟨⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩⟩ := exists_bound_fderiv_periodic hv₀
    have hv₀_cont : Continuous v₀ :=
      (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2 hv₀.continuous
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
        torusDampedSemigroup lam γ t v₀ (torusProj z)) =
      fun z ↦ Real.exp (-lam * t) *
        ∫ y : EuclideanSpace ℝ (Fin d),
          TauCeti.heatKernel (γ * t / 2) y * v₀ (torusProj (z - y)) := funext fun z ↦ by
      rw [torusDampedSemigroup_eq_integral_heatKernel hγ ht_pos hv₀_cont.aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          obtain ⟨y, rfl⟩ := surjective_torusProj d w
          simpa [Real.norm_eq_abs] using hM₀ y) z, convolution_def]
      rfl
    rw [heq]
    have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
      (F := fun z y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel (γ * t / 2) y * v₀ (torusProj (z - y)))
      (F' := fun z y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel (γ * t / 2) y •
          fderiv ℝ (fun w ↦ v₀ (torusProj w)) (z - y))
      (bound := fun y ↦ TauCeti.heatKernel (γ * t / 2) y * M₁) (x₀ := x) univ_mem
      (Eventually.of_forall fun z ↦
        ((TauCeti.contDiff_heatKernel (γ * t / 2) (k := 0)).continuous.mul
          (hv₀.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (((TauCeti.integrable_heatKernel hγt).mul_const M₀).mono'
        ((TauCeti.contDiff_heatKernel (γ * t / 2) (k := 0)).continuous.mul
          (hv₀.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hγt y)]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hM₀ (x - y))
            (TauCeti.heatKernel_pos hγt y).le))
      ((TauCeti.contDiff_heatKernel (γ * t / 2) (k := 0)).continuous.smul
        ((hv₀.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun y z _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hγt y).le]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (TauCeti.heatKernel_pos hγt y).le)
      ((TauCeti.integrable_heatKernel hγt).mul_const M₁)
      (ae_of_all _ fun y z _ ↦ by
        have hcomp := (hv₀.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const y)
        simp only [Function.comp_def, ContinuousLinearMap.comp_id] at hcomp
        exact hcomp.const_mul (TauCeti.heatKernel (γ * t / 2) y))
    simpa [convolution_def, smul_eq_mul] using hdiff.const_mul (Real.exp (-lam * t))

/-- Spatial Fréchet derivative of `x ↦ S_t^{λ, γ} v₀ (torusProj x)` for `t > 0` and `C^1`
periodic `v₀`: `D (S_t^{λ, γ} v₀ ∘ π) = e^{-λ t} (K_{γ t / 2} ⋆ D (v₀ ∘ π))`. -/
theorem fderiv_torusDampedSemigroup_proj {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj x)))
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ torusDampedSemigroup lam γ t v₀ (torusProj z)) x =
      Real.exp (-lam * t) •
        (TauCeti.heatKernel (γ * t / 2) ⋆
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))) x := by
  have h := (hasFDerivAt_torusDampedSemigroup_proj (lam := lam) hγ ht.le hv₀ x).fderiv
  simpa [not_le.2 ht] using h

/-- Commutation of directional derivatives with `torusDampedSemigroup`: if `dv₀` descends the
directional derivative `z ↦ D(v₀ ∘ π)(z)(ξ)`, then
`D(S_t^{λ, γ} v₀ ∘ π)(x)(ξ) = S_t^{λ, γ} dv₀ (π x)`. -/
theorem fderiv_torusDampedSemigroup_proj_apply {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {v₀ dv₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj x)))
    (ξ : EuclideanSpace ℝ (Fin d))
    (hdv₀ : ∀ z : EuclideanSpace ℝ (Fin d),
      dv₀ (torusProj z) = fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj w)) z ξ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
        torusDampedSemigroup lam γ t v₀ (torusProj z)) x ξ =
      torusDampedSemigroup lam γ t dv₀ (torusProj x) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hdv₀ x]
  · have hγt : 0 < γ * t / 2 := div_pos (mul_pos hγ ht_pos) zero_lt_two
    obtain ⟨_, ⟨M₁, hM₁⟩⟩ := exists_bound_fderiv_periodic hv₀
    have hdv₀_lift : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ dv₀ (torusProj z) := by
      rw [show (fun z ↦ dv₀ (torusProj z)) = fun z ↦ fderiv ℝ (fun w ↦ v₀ (torusProj w)) z ξ from
        funext hdv₀]
      exact (hv₀.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdv₀_cont : Continuous dv₀ :=
      (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2 hdv₀_lift
    have hdv₀_b : ∀ z : UnitAddTorus (Fin d), |dv₀ z| ≤ M₁ * ‖ξ‖ := fun z ↦ by
      obtain ⟨w, rfl⟩ := surjective_torusProj d z
      rw [hdv₀ w, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM₁ w) (norm_nonneg _))
    rw [fderiv_torusDampedSemigroup_proj hγ ht_pos hv₀ x,
      torusDampedSemigroup_eq_integral_heatKernel hγ ht_pos hdv₀_cont.aestronglyMeasurable
        (ae_of_all _ hdv₀_b) x,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, convolution_def, convolution_def]
    congr 1
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hint : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel (γ * t / 2) y • fderiv ℝ (fun w ↦ v₀ (torusProj w)) (x - y) :=
      ((TauCeti.integrable_heatKernel hγt).mul_const M₁).mono'
        ((TauCeti.contDiff_heatKernel (γ * t / 2) (k := 0)).continuous.smul
          ((hv₀.continuous_fderiv one_ne_zero).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hγt y).le]
          exact mul_le_mul_of_nonneg_left (hM₁ _) (TauCeti.heatKernel_pos hγt y).le)
    rw [ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hdv₀ (x - y)]

private lemma torusDuhamelIntegral_eq_heatDuhamelPotential {d : ℕ} {lam γ t M_w : ℝ} (hγ : 0 < γ)
    (ht : 0 ≤ t) {w : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hw_m : Measurable (Function.uncurry w)) (hw_b : ∀ s ∈ Icc 0 t, ∀ y, |w s y| ≤ M_w)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj x) =
      (2 / γ) * TauCeti.heatDuhamelPotential
        (fun r (y : EuclideanSpace ℝ (Fin d)) ↦
          Real.exp (-lam * (t - 2 * r / γ)) * w (2 * r / γ) (torusProj y))
        (γ * t / 2) x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  set c : ℝ := γ / 2
  have hc : 0 < c := by positivity
  have hscale := (intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
    (fun r ↦ (TauCeti.heatKernel (c * t - r) ⋆
      fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-lam * (t - 2 * r / γ)) * w (2 * r / γ) (torusProj y)) x) hc.ne').symm
  rw [mul_zero, smul_eq_mul, show c⁻¹ = 2 / γ by simp only [c]; field_simp,
    show c * t = γ * t / 2 by simp only [c]; ring, ← TauCeti.heatDuhamelPotential_def] at hscale
  rw [hscale]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hws_m : AEStronglyMeasurable (w s) :=
    (hw_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [torusDampedSemigroup_eq_integral_heatKernel hγ (sub_pos.2 hs.2) hws_m
    (ae_of_all _ (hw_b s ⟨hs.1.le, hs.2.le⟩)) x]
  have hcr : 2 * (c * s) / γ = s := by simp only [c]; field_simp
  have hct : γ * t / 2 - c * s = γ * (t - s) / 2 := by simp only [c]; ring
  rw [hcr, hct, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

/-- The spatial Duhamel integral `x ↦ ∫₀ᵗ S_{t-s}^{λ, γ}(w s)(torusProj x) ds` is `C^1` on
`EuclideanSpace ℝ (Fin d)` for jointly measurable bounded `w`. -/
theorem contDiff_torusDuhamelIntegral_proj {d : ℕ} {lam γ t M_w : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {w : ℝ → UnitAddTorus (Fin d) → ℝ} (hw_m : Measurable (Function.uncurry w))
    (hw_b : ∀ s ∈ Icc 0 t, ∀ y, |w s y| ≤ M_w) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj x)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [contDiff_const]
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj x)) =
    fun x ↦ (2 / γ) * TauCeti.heatDuhamelPotential
      (fun r (y : EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-lam * (t - 2 * r / γ)) * w (2 * r / γ) (torusProj y)) (γ * t / 2) x from
    funext fun x ↦ torusDuhamelIntegral_eq_heatDuhamelPotential hγ ht_pos.le hw_m hw_b x]
  have hwt_m : StronglyMeasurable (Function.uncurry
      fun r (y : EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-lam * (t - 2 * r / γ)) * w (2 * r / γ) (torusProj y)) :=
    ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-lam * (t - 2 * p.1 / γ))).mul
      (hw_m.comp ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        2 * p.1 / γ).prodMk ((measurable_torusProj d).comp measurable_snd)))).stronglyMeasurable
  have hwt_b : ∀ᵐ r ∂volume.restrict (Ioo 0 (γ * t / 2)),
      ∀ᵐ y : EuclideanSpace ℝ (Fin d),
        ‖Real.exp (-lam * (t - 2 * r / γ)) * w (2 * r / γ) (torusProj y)‖ ≤
          Real.exp (|lam| * t) * M_w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine ae_of_all _ fun y ↦ ?_
    have hr0 : 0 < r := hr.1
    have hr' : 2 * r / γ ∈ Icc 0 t := ⟨by positivity, by
      rw [div_le_iff₀ hγ]; linarith [hr.2]⟩
    have hM0 : 0 ≤ M_w := (abs_nonneg _).trans (hw_b 0 ⟨le_rfl, ht_pos.le⟩ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hw_b _ hr' _) (abs_nonneg _) (by positivity)
    calc -lam * (t - 2 * r / γ) ≤ |-lam * (t - 2 * r / γ)| := le_abs_self _
      _ = |lam| * (t - 2 * r / γ) := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hr'.2)]
      _ ≤ |lam| * t := mul_le_mul_of_nonneg_left (by linarith [hr'.1]) (abs_nonneg _)
  exact contDiff_const.mul
    (TauCeti.contDiff_heatDuhamelPotential hwt_m hwt_b (by positivity))

/-- **`O(√(t / γ))` spatial gradient bound for the Duhamel integral**: there exists a constant
`C > 0` depending only on `d` such that for all `lam ≥ 0`, `γ > 0`, `t ≥ 0`, and jointly
measurable `w` with `|w s y| ≤ M_w` on `[0, t] × 𝕋^d`,
`‖fderiv ℝ (x ↦ ∫₀ᵗ S_{t-s}^{λ, γ}(w s)(torusProj x) ds) x₀‖ ≤ C * M_w * √(t / γ)`. -/
theorem exists_norm_fderiv_torusDuhamelIntegral_proj_le (d : ℕ) :
    ∃ C > 0, ∀ {lam γ t M_w : ℝ}, 0 ≤ lam → 0 < γ → 0 ≤ t →
      ∀ {w : ℝ → UnitAddTorus (Fin d) → ℝ},
        Measurable (Function.uncurry w) →
        (∀ s ∈ Icc 0 t, ∀ y, |w s y| ≤ M_w) →
        ∀ x₀ : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj x)) x₀‖ ≤
            C * M_w * Real.sqrt (t / γ) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le
    (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)
  refine ⟨max C₀ 1 * √2, by positivity, fun {lam γ t M_w} hlam hγ ht {w} hw_m hw_b x₀ ↦ ?_⟩
  have hM0 : 0 ≤ M_w := (abs_nonneg _).trans (hw_b 0 ⟨le_rfl, ht⟩ 0)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  set wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦
    Real.exp (-lam * (t - 2 * r / γ)) * w (2 * r / γ) (torusProj y)
  have hwt_m : StronglyMeasurable (Function.uncurry wt) :=
    ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-lam * (t - 2 * p.1 / γ))).mul
      (hw_m.comp ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        2 * p.1 / γ).prodMk ((measurable_torusProj d).comp measurable_snd)))).stronglyMeasurable
  have hwt_b : ∀ᵐ r ∂volume.restrict (Ioo 0 (γ * t / 2)),
      ∀ᵐ y : EuclideanSpace ℝ (Fin d), ‖wt r y‖ ≤ M_w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine ae_of_all _ fun y ↦ ?_
    have hr0 : 0 < r := hr.1
    have hr' : 2 * r / γ ∈ Icc 0 t := ⟨by positivity, by
      rw [div_le_iff₀ hγ]; linarith [hr.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.2 (by nlinarith [hr'.2]))).trans (hw_b _ hr' _)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj x)) =
    fun x ↦ (2 / γ) * TauCeti.heatDuhamelPotential wt (γ * t / 2) x :=
    funext fun x ↦ torusDuhamelIntegral_eq_heatDuhamelPotential hγ ht_pos.le hw_m hw_b x
  rw [heq, fderiv_const_mul ((TauCeti.contDiff_heatDuhamelPotential hwt_m hwt_b
    (by positivity)).differentiable one_ne_zero x₀), norm_smul, Real.norm_of_nonneg (by positivity)]
  have hbd := hC₀ hwt_m hwt_b (by positivity) x₀
  have hsqrt : (2 / γ) * √(γ * t / 2) = √2 * √(t / γ) := by
    have h1 : (2 / γ) * √(γ * t / 2) = √((2 / γ) ^ 2 * (γ * t / 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h1, ← Real.sqrt_mul (by norm_num)]
    congr 1; field_simp
  calc (2 / γ) * ‖fderiv ℝ (TauCeti.heatDuhamelPotential wt (γ * t / 2)) x₀‖
      ≤ (2 / γ) * (C₀ * M_w * √(γ * t / 2)) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ ≤ (2 / γ) * (max C₀ 1 * M_w * √(γ * t / 2)) := by
        gcongr; exact le_max_left _ _
    _ = max C₀ 1 * M_w * ((2 / γ) * √(γ * t / 2)) := by ring
    _ = max C₀ 1 * √2 * M_w * √(t / γ) := by rw [hsqrt]; ring

/-- Spatial Fréchet differentiability of `x ↦ torusDuhamel lam γ v₀ w t (torusProj x)` for `C^1`
periodic `v₀` and jointly measurable bounded `w`. -/
theorem hasFDerivAt_torusDuhamel_proj {d : ℕ} {lam γ t M_w : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {w : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj x)))
    (hw_m : Measurable (Function.uncurry w))
    (hw_b : ∀ s ∈ Icc 0 t, ∀ y, |w s y| ≤ M_w)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ torusDuhamel lam γ v₀ w t (torusProj x))
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
          torusDampedSemigroup lam γ t v₀ (torusProj z)) x₀ +
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj z)) x₀) x₀ := by
  have h1 := (hasFDerivAt_torusDampedSemigroup_proj (lam := lam) hγ ht hv₀
    x₀).differentiableAt.hasFDerivAt
  have h2 := ((contDiff_torusDuhamelIntegral_proj (lam := lam) hγ ht hw_m hw_b).differentiable
    one_ne_zero x₀).hasFDerivAt
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ torusDuhamel lam γ v₀ w t (torusProj x)) =
      fun x ↦ torusDampedSemigroup lam γ t v₀ (torusProj x) +
        ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj x) from
    funext fun x ↦ torusDuhamel_def lam γ v₀ w t (torusProj x)]
  exact h1.fun_add h2

/-- Decomposition of `fderiv` of a mild solution into the semigroup and Duhamel integral parts. -/
theorem fderiv_torusDuhamel_proj_eq {d : ℕ} {lam γ t M_w : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {w : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj x)))
    (hw_m : Measurable (Function.uncurry w))
    (hw_b : ∀ s ∈ Icc 0 t, ∀ y, |w s y| ≤ M_w)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ torusDuhamel lam γ v₀ w t (torusProj x)) x₀ =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
          torusDampedSemigroup lam γ t v₀ (torusProj z)) x₀ +
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (w s) (torusProj z)) x₀ :=
  (hasFDerivAt_torusDuhamel_proj hγ ht hv₀ hw_m hw_b x₀).fderiv

end Papers.arxiv_2302_09866
