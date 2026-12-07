module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
public import Papers.arxiv_2312_01368.WeakGradient

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Ornstein–Uhlenbeck Flow, Semigroup Law, and Second Moment Bound

This module establishes the Ornstein–Uhlenbeck semigroup `ouFlow` and the finite second-moment
property for measures with finite relative Fisher information (`arXiv:2312.01368`, Section 2,
`main.tex` lines 140–170):

* **Part 1 (`ouFlow`)**: Ornstein–Uhlenbeck semigroup `P_t^* ν` via Mehler's representation
  `e^{-t} X + √(1 - e^{-2t}) Z`, identified with `PaperLib.ProbabilityTheory.ouLaw`, together with
  Gaussian invariance (`ouFlow_stdGaussianMeasure`), the semigroup property (`ouFlow_add`), and
  positive-time smooth density (`ouFlow_eq_withDensity_ouSmoothedPDF`).
* **Part 2 (Finite second moment)**: If `gaussianRelFisherInfo d ν ≠ ⊤`, then `∫ ‖x‖^2 dν < ∞`
  (`integrable_norm_sq_of_gaussianRelFisherInfo_ne_top`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2312_01368

/-! ### Part 1: Ornstein–Uhlenbeck Flow and Mehler Representation (Equation (3)) -/

/-- The Ornstein–Uhlenbeck semigroup `P_t^* ν` at time `t` on `EuclideanSpace ℝ (Fin d)`, defined
via Mehler's representation `e^{-t} X + √(1 - e^{-2t}) Z` with `X ~ ν` independent of `Z ~ γ`. -/
@[expose] def ouFlow (d : ℕ) (t : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (ν.prod (stdGaussianMeasure d)).map fun p ↦
    Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2

/-- Definitional unfolding of `ouFlow`. -/
theorem ouFlow_def (d : ℕ) (t : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ouFlow d t ν =
      (ν.prod (stdGaussianMeasure d)).map fun p ↦
        Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2 := rfl

/-- `ouFlow d t ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureOuFlow (d : ℕ) (t : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ouFlow d t ν) :=
  ⟨by rw [ouFlow_def, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

/-- At time `t = 0`, `ouFlow d 0 ν = ν` for every measure `ν`. -/
@[simp]
theorem ouFlow_zero (d : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ouFlow d 0 ν = ν := by
  rw [ouFlow_def]
  have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(0 : ℝ)) • p.1 + Real.sqrt (1 - Real.exp (-2 * (0 : ℝ))) • p.2) = Prod.fst :=
    funext fun p ↦ by simp
  rw [hfun]; exact Measure.fst_prod

private lemma one_sub_exp_neg_two_mul_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-2 * t) := by
  have := Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0); linarith

private lemma one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * t) := by
  have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0); linarith

private lemma sqrt_one_sub_sq_sigma {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 - (Real.sqrt (1 - Real.exp (-2 * t))) ^ 2) = Real.exp (-t) := by
  rw [Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg ht), sub_sub_cancel,
    show Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

private lemma ouFlow_eq_ouLaw (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ouFlow d t ν =
      PaperLib.ProbabilityTheory.ouLaw ν (Real.sqrt (1 - Real.exp (-2 * t))) := by
  rw [ouFlow_def, PaperLib.ProbabilityTheory.ouLaw_def, ← stdGaussianMeasure_eq_stdGaussian d]
  congr 1
  funext p
  rw [PaperLib.ProbabilityTheory.ouPerturb_def, sqrt_one_sub_sq_sigma ht]

/-- Invariance of the standard Gaussian measure under the Ornstein–Uhlenbeck flow
(Mehler's representation): for `0 ≤ t`,
`ouFlow d t (stdGaussianMeasure d) = stdGaussianMeasure d`. -/
theorem ouFlow_stdGaussianMeasure (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ouFlow d t (stdGaussianMeasure d) = stdGaussianMeasure d := by
  rw [ouFlow_eq_ouLaw d ht, stdGaussianMeasure_eq_stdGaussian d]
  have hσ₀ : 0 ≤ Real.sqrt (1 - Real.exp (-2 * t)) := Real.sqrt_nonneg _
  have hσ₁ : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_pos (-2 * t)]⟩
  exact PaperLib.ProbabilityTheory.ouLaw_stdGaussian hσ₀ hσ₁

private lemma sigma_lt_one {t : ℝ} : Real.sqrt (1 - Real.exp (-2 * t)) < 1 :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.exp_pos (-2 * t)])

/-- Positive-time Ornstein–Uhlenbeck flow `ouFlow d t ν` has Lebesgue density
`PaperLib.ProbabilityTheory.ouSmoothedPDF ν (Real.sqrt (1 - Real.exp (-2 * t)))`. -/
theorem ouFlow_eq_withDensity_ouSmoothedPDF (d : ℕ) {t : ℝ} (ht : 0 < t)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ouFlow d t ν =
      volume.withDensity
        fun u ↦ ENNReal.ofReal
          (PaperLib.ProbabilityTheory.ouSmoothedPDF ν (Real.sqrt (1 - Real.exp (-2 * t))) u) := by
  rw [ouFlow_eq_ouLaw d ht.le]
  exact PaperLib.ProbabilityTheory.ouLaw_eq_withDensity ν
    (Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos ht))

/-- Semigroup property of the Ornstein–Uhlenbeck flow:
`ouFlow d (s + t) ν = ouFlow d t (ouFlow d s ν)` for all `0 ≤ s` and `0 ≤ t`. -/
theorem ouFlow_add (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ouFlow d (s + t) ν = ouFlow d t (ouFlow d s ν) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  let γ := stdGaussianMeasure d
  let a₁ := Real.exp (-s)
  let b₁ := Real.sqrt (1 - Real.exp (-2 * s))
  let a₂ := Real.exp (-t)
  let b₂ := Real.sqrt (1 - Real.exp (-2 * t))
  let b := Real.sqrt (1 - Real.exp (-2 * (s + t)))
  have hb₁_pos : 0 < b₁ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos hs_pos)
  have hb₂_pos : 0 < b₂ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos ht_pos)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos (add_pos hs_pos ht_pos))
  have hb_sq : (a₂ * b₁) ^ 2 + b₂ ^ 2 = b ^ 2 := by
    dsimp [a₂, b₁, b₂, b]
    rw [mul_pow, Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg hs),
      Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg ht),
      Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg (add_pos hs_pos ht_pos).le),
      ← Real.exp_nat_mul]
    have hexp : Real.exp ((2 : ℕ) * -t) * Real.exp (-2 * s) = Real.exp (-2 * (s + t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show Real.exp ((2 : ℕ) * -t) * (1 - Real.exp (-2 * s)) =
      Real.exp ((2 : ℕ) * -t) - Real.exp ((2 : ℕ) * -t) * Real.exp (-2 * s) by ring,
      show Real.exp ((2 : ℕ) * -t) = Real.exp (-2 * t) by congr 1; ring]
  let α : ℝ := a₂ * b₁ / b
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    have hsq : α ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hb_pos)]
      linarith [sq_pos_of_pos hb₂_pos]
    nlinarith
  let r : ℝ := -Real.log α
  have hr_pos : 0 < r := neg_pos.mpr (Real.log_neg hα_pos hα_lt1)
  have hexp_r : Real.exp (-r) = α := by simp [r, Real.exp_log hα_pos]
  have hsqrt_r : Real.sqrt (1 - Real.exp (-2 * r)) = b₂ / b := by
    have h1 : 1 - Real.exp (-2 * r) = (b₂ / b) ^ 2 := by
      have he : Real.exp (-2 * r) = α ^ 2 := by
        rw [show -2 * r = (2 : ℕ) * (-r) by ring, Real.exp_nat_mul, hexp_r]
      rw [he, div_pow, div_pow, one_sub_div (sq_pos_of_pos hb_pos).ne']
      congr 1; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hou_γ : (γ.prod γ).map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      α • p.1 + (b₂ / b) • p.2) = γ := by
    have heq := ouFlow_stdGaussianMeasure d hr_pos.le
    rw [ouFlow_def] at heq
    rw [hexp_r, hsqrt_r] at heq
    exact heq
  have hcomb : (γ.prod γ).map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (a₂ * b₁) • p.1 + b₂ • p.2) = γ.map (fun z ↦ b • z) := by
    have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (a₂ * b₁) • p.1 + b₂ • p.2) =
        (fun z ↦ b • z) ∘ (fun p ↦ α • p.1 + (b₂ / b) • p.2) := by
      funext p
      dsimp only [α, Function.comp_apply]
      rw [smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hb_pos.ne', mul_div_cancel₀ _ hb_pos.ne']
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hou_γ]
  have hf₁ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a₁ • p.1 + b₁ • p.2) := by fun_prop
  have hf₂ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a₂ • p.1 + b₂ • p.2) := by fun_prop
  have hid : Measurable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := measurable_id
  rw [ouFlow_def, ouFlow_def, ouFlow_def]
  change (ν.prod γ).map (fun p ↦ Real.exp (-(s + t)) • p.1 + b • p.2) =
    (((ν.prod γ).map (fun p ↦ a₁ • p.1 + b₁ • p.2)).prod γ).map (fun p ↦ a₂ • p.1 + b₂ • p.2)
  conv_rhs =>
    arg 2; arg 2
    rw [← Measure.map_id (μ := γ)]
  rw [Measure.map_prod_map _ _ hf₁ hid, Measure.map_map hf₂ (hf₁.prodMap hid)]
  have hmp_assoc := MeasureTheory.measurePreserving_prodAssoc ν γ γ
  have hmap_assoc : (ν.prod γ).prod γ =
      (ν.prod (γ.prod γ)).map (MeasurableEquiv.prodAssoc :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ≃ᵐ
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)).symm :=
    hmp_assoc.symm.map_eq.symm
  rw [hmap_assoc, Measure.map_map (hf₂.comp (hf₁.prodMap hid)) (MeasurableEquiv.measurable _)]
  have hfun_eq : (((fun p ↦ a₂ • p.1 + b₂ • p.2) ∘ Prod.map (fun p ↦ a₁ • p.1 + b₁ • p.2) id) ∘
      ⇑(MeasurableEquiv.prodAssoc :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ≃ᵐ
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)).symm) =
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(s + t)) • q.1 + q.2) ∘
      Prod.map id (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (a₂ * b₁) • p.1 + b₂ • p.2) := by
    funext ⟨x, z₁, z₂⟩
    change a₂ • (a₁ • x + b₁ • z₁) + b₂ • z₂ =
      Real.exp (-(s + t)) • x + ((a₂ * b₁) • z₁ + b₂ • z₂)
    rw [smul_add, smul_smul, smul_smul,
      show a₂ * a₁ = Real.exp (-(s + t)) by dsimp [a₂, a₁]; rw [← Real.exp_add]; ring_nf]
    module
  have hm_add : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(s + t)) • q.1 + q.2) := by fun_prop
  have hm_comb : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (a₂ * b₁) • p.1 + b₂ • p.2) := by fun_prop
  have hm_b : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ b • z) := by fun_prop
  rw [hfun_eq, ← Measure.map_map hm_add (hid.prodMap hm_comb),
    ← Measure.map_prod_map _ _ hid hm_comb, Measure.map_id, hcomb,
    ← Measure.map_id (μ := ν), Measure.map_prod_map _ _ hid hm_b,
    Measure.map_id, Measure.map_map hm_add (hid.prodMap hm_b)]
  rfl

/-! ### Part 2: Finite Second Moment from Finite Relative Fisher Information -/

/-- The standard Gaussian measure is absolutely continuous with respect to Lebesgue measure. -/
theorem stdGaussianMeasure_ac_volume (d : ℕ) :
    stdGaussianMeasure d ≪ volume := by
  rw [stdGaussianMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- An integrable nonnegative density `ρ` of a probability measure
`(stdGaussianMeasure d).withDensity` integrates to `1` and is `stdGaussianMeasure d`-integrable. -/
theorem integrable_density_of_withDensity_prob {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_meas : AEMeasurable ρ (stdGaussianMeasure d))
    (hν : ν = (stdGaussianMeasure d).withDensity fun x ↦ ENNReal.ofReal (ρ x)) :
    Integrable ρ (stdGaussianMeasure d) ∧ ∫ x, ρ x ∂(stdGaussianMeasure d) = 1 := by
  let γ := stdGaussianMeasure d
  have hlint : ∫⁻ x, ENNReal.ofReal (ρ x) ∂γ = 1 := by
    have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ) hν
    simpa [γ, withDensity_apply _ MeasurableSet.univ, measure_univ] using h.symm
  have hfin : HasFiniteIntegral ρ γ := by
    change ∫⁻ x, ‖ρ x‖ₑ ∂γ < ⊤
    have heq : (fun x ↦ ‖ρ x‖ₑ) = fun x ↦ ENNReal.ofReal (ρ x) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hρ_nn x)]
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  have hint : Integrable ρ γ := ⟨hρ_meas.aestronglyMeasurable, hfin⟩
  have h_int_eq : ∫ x, ρ x ∂γ = 1 := by
    have h0 := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ_nn) hint.1
    rw [h0, hlint, ENNReal.toReal_one]
  exact ⟨hint, h_int_eq⟩

/-- Integrability with respect to `stdGaussianMeasure d` is equivalent to weighted Lebesgue
integrability against `stdGaussianDensity d`. -/
theorem integrable_mul_stdGaussianDensity_iff {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F} :
    Integrable f (stdGaussianMeasure d) ↔
      Integrable (fun x ↦ stdGaussianDensity d x • f x) volume := by
  rw [stdGaussianMeasure_eq_withDensity d, integrable_withDensity_iff_integrable_smul'
    (measurable_stdGaussianDensity d).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d _)]

private lemma integral_mul_stdGaussianDensity {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, f x ∂(stdGaussianMeasure d) = ∫ x, stdGaussianDensity d x • f x ∂volume := by
  rw [stdGaussianMeasure_eq_withDensity d]
  refine (integral_withDensity_eq_integral_toReal_smul
    (measurable_stdGaussianDensity d).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d x)]

private lemma integrable_smul_hasCompactSupport {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : LocallyIntegrable u volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) (hcpt : HasCompactSupport φ) :
    Integrable (fun x ↦ φ x • u x) volume := by
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hφ.continuousOn
  have hdom : Integrable (fun x ↦ max C 0 * ‖(tsupport φ).indicator u x‖) volume :=
    ((integrable_indicator_iff measurableSet_closure).mpr
      (hu.integrableOn_isCompact hcpt)).norm.const_mul (max C 0)
  refine hdom.mono' (hφ.aestronglyMeasurable.smul hu.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [norm_smul, Real.norm_eq_abs, indicator_of_mem hx]
    exact mul_le_mul ((hC x hx).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  · have h0 : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp only [h0, zero_smul, norm_zero, indicator_of_notMem hx, mul_zero]
    exact le_rfl

private lemma integrable_smul_grad_hasCompactSupport {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : LocallyIntegrable ρ volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcpt : HasCompactSupport φ) :
    Integrable (fun x ↦ ρ x • ∇ φ x) volume := by
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hρ_on : IntegrableOn ρ (tsupport φ) volume := hρ.integrableOn_isCompact hcpt
  have hind : Integrable (fun x ↦ max C 0 * ‖(tsupport φ).indicator ρ x‖) volume :=
    ((integrable_indicator_iff measurableSet_closure).mpr hρ_on).norm.const_mul (max C 0)
  refine hind.mono' (hρ.aestronglyMeasurable.smul hgrad_cont.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [norm_smul, indicator_of_mem hx, Real.norm_eq_abs]
    calc |ρ x| * ‖∇ φ x‖ ≤ |ρ x| * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (abs_nonneg _)
      _ = max C 0 * |ρ x| := mul_comm _ _
  · have hgrad0 : ∇ φ x = 0 := by
      simp [gradient, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
    simp [hgrad0, indicator_of_notMem hx]

private lemma antitone_deriv_nonpos {μ : ℝ → ℝ} (hanti : Antitone μ) (r : ℝ) :
    deriv μ r ≤ 0 := by
  by_cases hdiff : DifferentiableAt ℝ μ r
  · have htend := hdiff.hasDerivAt.tendsto_slope_zero_right
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
    have hle : μ (r + h) ≤ μ r := hanti (by linarith [hh.out])
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hh.out.le
  · rw [deriv_zero_of_not_differentiableAt hdiff]

private lemma exists_radial_cutoff {d : ℕ} (R : ℕ) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 χ ∧
      (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, χ x = 1) ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1) ∧
      (∀ x, ∃ c ≤ (0 : ℝ), HasGradientAt χ (c • x) x ∧ ‖c • x‖ ≤ 4) := by
  let a : ℝ := (R : ℝ) ^ 2
  let b : ℝ := ((R : ℝ) + 1) ^ 2
  have hab : a < b := by dsimp [a, b]; nlinarith [Nat.cast_nonneg (α := ℝ) R]
  let τ : ℝ := 2 / (b - a)
  have h1τ : (1 : ℝ) < τ * (b - a) := by
    dsimp [τ]; rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; norm_num
  obtain ⟨μ, hμ_smooth, hμ_anti, hμ_nn, hμ_zero, hμ_one, hμ_bd, hμ_supp⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le hab zero_le_one h1τ
  have hμ_le1 : ∀ r, μ r ≤ 1 := fun r ↦ by
    rcases le_or_gt r a with h | h
    · exact (hμ_one r h).le
    · exact (hμ_anti h.le).trans (hμ_one a le_rfl).le
  have hsupp_sub : tsupport (fun x : EuclideanSpace ℝ (Fin d) ↦ μ (‖x‖ ^ 2)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (hμ_zero _ (by dsimp [b]; nlinarith [norm_nonneg x]))
  refine ⟨fun x ↦ μ (‖x‖ ^ 2), ?_, fun x ↦ hμ_nn _, fun x ↦ hμ_le1 _, ?_, ?_, hsupp_sub,
    fun x ↦ ?_⟩
  · exact (hμ_smooth.of_le (by simp)).comp (contDiff_id.norm_sq ℝ)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hμ_one _ (by nlinarith [norm_nonneg x])
  · exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1)).of_isClosed_subset
      (isClosed_tsupport _) hsupp_sub
  · refine ⟨2 * deriv μ (‖x‖ ^ 2),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (antitone_deriv_nonpos hμ_anti _), ?_, ?_⟩
    · have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine ((hasFDerivAt_id x).norm_sq).congr_fderiv ?_
        ext v
        simp
      have hμd : HasDerivAt μ (deriv μ (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
        ((hμ_smooth.of_le (by simp)).differentiable one_ne_zero _).hasDerivAt
      have hcomp := hμd.comp_hasFDerivAt x (hasGradientAt_iff_hasFDerivAt.mp hsq)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        smul_apply, smul_eq_mul]
      ring
    · by_cases hx : ‖x‖ ^ 2 ∈ Ioo a b
      · have hx_lt : ‖x‖ < (R : ℝ) + 1 := by
          have : ‖x‖ ^ 2 < ((R : ℝ) + 1) ^ 2 := hx.2
          nlinarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) R]
        have hτ : |deriv μ (‖x‖ ^ 2)| ≤ τ := hμ_bd _
        have hba : b - a = 2 * (R : ℝ) + 1 := by dsimp [a, b]; ring
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |deriv μ (‖x‖ ^ 2)| * ‖x‖
            ≤ 2 * τ * ((R : ℝ) + 1) := by gcongr
          _ = 4 * ((R : ℝ) + 1) / (2 * (R : ℝ) + 1) := by dsimp [τ]; rw [hba]; ring
          _ ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) R]
      · rw [hμ_supp _ hx, mul_zero, zero_smul, norm_zero]; norm_num

/-- Spatial gradient of `stdGaussianDensity d` at `x` is `-(stdGaussianDensity d x) • x`. -/
theorem hasGradientAt_stdGaussianDensity {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (stdGaussianDensity d) (-(stdGaussianDensity d x) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (-innerSL ℝ x) x := by
    have hf := ((hasFDerivAt_id x).norm_sq).const_mul (-(1 / 2 : ℝ))
    refine hf.congr_fderiv ?_
    ext v
    simp only [neg_apply, innerSL_apply_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
    ring
  have hexp := (Real.hasDerivAt_exp _).comp_hasFDerivAt x hnorm
  have hmul := hexp.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.exp ∘ fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) y) =
      stdGaussianDensity d := by
    ext y
    simp only [Function.comp_apply, stdGaussianDensity_apply]
    rw [show -(1 / 2 : ℝ) * ‖y‖ ^ 2 = -‖y‖ ^ 2 / 2 by ring]
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_apply, neg_apply, innerSL_apply_apply, stdGaussianDensity_apply, smul_eq_mul]
  rw [show -(1 / 2 : ℝ) * ‖x‖ ^ 2 = -‖x‖ ^ 2 / 2 by ring]
  ring

private lemma integrable_norm_sq_of_hasWeakGradient {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hg : HasWeakGradient ρ g)
    (hρ_int : Integrable ρ (stdGaussianMeasure d))
    (hρ_one : ∫ x, ρ x ∂(stdGaussianMeasure d) = 1)
    (hI_int : Integrable (fun x ↦ ‖g x‖ ^ 2 / ρ x) (stdGaussianMeasure d)) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * ρ x) (stdGaussianMeasure d) ∧
      ∫ x, ‖x‖ ^ 2 * ρ x ∂(stdGaussianMeasure d) ≤
        2 * (d : ℝ) + ∫ x, ‖g x‖ ^ 2 / ρ x ∂(stdGaussianMeasure d) := by
  let γ := stdGaussianMeasure d
  let γd := stdGaussianDensity d
  set I := ∫ x, ‖g x‖ ^ 2 / ρ x ∂γ
  have hstam : ∀ᵐ x ∂γ, ρ x = 0 → g x = 0 :=
    stdGaussianMeasure_ac_volume d (hg.ae_eq_zero_of_eq_zero hρ_nn)
  have hbound_R : ∀ R : ℕ,
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖x‖ ^ 2 * ρ x ∂γ ≤ 2 * (d : ℝ) + I := fun R ↦ by
    obtain ⟨χ, hχ_smooth, hχ_nn, hχ_le1, hχ_one, hχ_cpt, hχ_supp, hχ_grad⟩ :=
      exists_radial_cutoff (d := d) R
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * γd y
    have hγd_smooth : ContDiff ℝ 1 γd := by
      dsimp only [γd]
      rw [show stdGaussianDensity d =
          fun y ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) from
        funext (stdGaussianDensity_def d)]
      exact contDiff_const.mul ((contDiff_id.norm_sq ℝ).neg.div_const 2 |>.exp)
    have hψ_smooth : ContDiff ℝ 1 ψ := hχ_smooth.mul hγd_smooth
    have hψ_grad : ∀ x, ∃ c ≤ (0 : ℝ),
        HasGradientAt ψ (((c - χ x) * γd x) • x) x := fun x ↦ by
      obtain ⟨c, hc, hcg, _⟩ := hχ_grad x
      have hmul := (hasGradientAt_iff_hasFDerivAt.mp hcg).mul
        (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_stdGaussianDensity x))
      refine ⟨c, hc, ?_⟩
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hmul.congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
        real_inner_smul_left]
      dsimp [γd]
      ring
    have hibp_sum :
        ∑ i : Fin d, ∫ x, ⟪ρ x • ∇ (fun y ↦ ψ y * y i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ
            ∂volume =
          -∑ i : Fin d, ∫ x, ψ x * x i * g x i ∂volume := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ y * y i
      have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      have hφ_smooth : ContDiff ℝ 1 φ := hψ_smooth.mul hcoord
      have hφ_cpt : HasCompactSupport φ := (hχ_cpt.mul_right).mul_right
      have hint_l : Integrable (fun x ↦ ρ x • ∇ φ x) volume :=
        integrable_smul_grad_hasCompactSupport hg.1 hφ_smooth hφ_cpt
      have hint_r : Integrable (fun x ↦ φ x • g x) volume :=
        integrable_smul_hasCompactSupport hg.2.1 hφ_smooth.continuous hφ_cpt
      have hwe := congrArg (fun w ↦ ⟪EuclideanSpace.single i (1 : ℝ), w⟫_ℝ)
        (hg.2.2 φ hφ_smooth hφ_cpt)
      rw [← innerSL_apply_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)),
        ← (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm hint_l,
        inner_neg_right,
        ← innerSL_apply_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)),
        ← (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm hint_r] at hwe
      have hl : ∫ x, ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (ρ x • ∇ φ x)) ∂volume =
          ∫ x, ⟪ρ x • ∇ (fun y ↦ ψ y * y i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [innerSL_apply_apply, real_inner_comm]
      have hr : -∫ x, ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (φ x • g x)) ∂volume =
          -∫ x, ψ x * x i * g x i ∂volume := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        simp only [innerSL_apply_apply, inner_smul_right, EuclideanSpace.inner_single_left,
          conj_trivial, φ]
        ring
      rw [← hl, ← hr]
      exact hwe
    have hgrad_id : ∀ x (i : Fin d),
        ⟪ρ x • ∇ (fun y ↦ ψ y * y i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ρ x * x i * ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ + ρ x * ψ x := by
      intro x i
      have hψd : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
        (hψ_smooth.differentiable one_ne_zero x).hasFDerivAt
      have hcd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ψ y * y i) x =
          ψ x • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
            x i • fderiv ℝ ψ x := (hψd.mul hcd).fderiv
      have hψ_grad_eq : (fderiv ℝ ψ x) (EuclideanSpace.single i (1 : ℝ)) =
          ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
          (y := fderiv ℝ ψ x) (x := EuclideanSpace.single i (1 : ℝ))).symm
      rw [real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply, hfd, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hψ_grad_eq]
      have hsi : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
      change ρ x * (ψ x * (EuclideanSpace.single i (1 : ℝ)) i +
          x i * ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
        ρ x * x i * ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ + ρ x * ψ x
      rw [hsi]
      ring
    have hpt_integrable : ∀ i : Fin d,
        Integrable (fun x ↦ ψ x * x i * g x i) volume ∧
        Integrable (fun x ↦ ρ x * x i * ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
          ρ x * ψ x) volume := fun i ↦ by
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ y * y i
      have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      have hφ_smooth : ContDiff ℝ 1 φ := hψ_smooth.mul hcoord
      have hφ_cpt : HasCompactSupport φ := (hχ_cpt.mul_right).mul_right
      have hint_l : Integrable (fun x ↦ ρ x • ∇ φ x) volume :=
        integrable_smul_grad_hasCompactSupport hg.1 hφ_smooth hφ_cpt
      have hint_r : Integrable (fun x ↦ φ x • g x) volume :=
        integrable_smul_hasCompactSupport hg.2.1 hφ_smooth.continuous hφ_cpt
      refine ⟨?_, ?_⟩
      · have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hint_r
        refine h.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        simp only [innerSL_apply_apply, inner_smul_right, EuclideanSpace.inner_single_left,
          conj_trivial, φ]
        ring
      · have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hint_l
        refine h.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [innerSL_apply_apply, real_inner_comm]
        exact hgrad_id x i
    have hlhs_sum :
        ∑ i : Fin d, ∫ x, ⟪ρ x • ∇ (fun y ↦ ψ y * y i) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ
            ∂volume =
          ∫ x, ρ x * ⟪x, ∇ ψ x⟫_ℝ + (d : ℝ) * ρ x * ψ x ∂volume := by
      have heq1 :
          (∑ i : Fin d, ∫ x, ⟪ρ x • ∇ (fun y ↦ ψ y * y i) x,
              EuclideanSpace.single i (1 : ℝ)⟫_ℝ ∂volume) =
            ∑ i : Fin d, ∫ x, (ρ x * x i * ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
              ρ x * ψ x) ∂volume :=
        Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun x ↦ hgrad_id x i)
      rw [heq1, ← integral_finsetSum Finset.univ fun i _ ↦ (hpt_integrable i).2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h_in : ∑ i : Fin d, ρ x * x i * ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ρ x * ⟪x, ∇ ψ x⟫_ℝ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, PiLp.inner_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      rw [h_in]; ring
    have hrhs_sum :
        -∑ i : Fin d, ∫ x, ψ x * x i * g x i ∂volume =
          ∫ x, -(ψ x * ⟪x, g x⟫_ℝ) ∂volume := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ (hpt_integrable i).1, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp [PiLp.inner_apply, mul_comm]
    have h_eq : ∫ x, ρ x * ⟪x, ∇ ψ x⟫_ℝ + (d : ℝ) * ρ x * ψ x ∂volume =
        ∫ x, -(ψ x * ⟪x, g x⟫_ℝ) ∂volume := by
      rw [← hlhs_sum, ← hrhs_sum, hibp_sum]
    have h_diff_int : Integrable (fun x ↦ ψ x * ⟪x, g x⟫_ℝ) volume := by
      have hs := integrable_finsetSum Finset.univ fun i _ ↦ (hpt_integrable i).1
      refine hs.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp [PiLp.inner_apply, mul_comm]
    have h_lhs_int : Integrable (fun x ↦ ρ x * ⟪x, ∇ ψ x⟫_ℝ + (d : ℝ) * ρ x * ψ x) volume := by
      have hs := integrable_finsetSum Finset.univ fun i _ ↦ (hpt_integrable i).2
      refine hs.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h_in : ∑ i : Fin d, ρ x * x i * ⟪∇ ψ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ρ x * ⟪x, ∇ ψ x⟫_ℝ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, PiLp.inner_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      rw [h_in]; ring
    have h_zero : ∫ x, ρ x * ⟪x, ∇ ψ x⟫_ℝ + (d : ℝ) * ρ x * ψ x + ψ x * ⟪x, g x⟫_ℝ ∂volume = 0 := by
      rw [integral_add h_lhs_int h_diff_int, h_eq, integral_neg, neg_add_cancel]
    have h_upper_int : Integrable
        (fun x ↦ γd x * ((d : ℝ) * ρ x + (1 / 2 : ℝ) * (‖g x‖ ^ 2 / ρ x))) volume := by
      change Integrable
        (fun x ↦ stdGaussianDensity d x • ((d : ℝ) * ρ x + (1 / 2 : ℝ) * (‖g x‖ ^ 2 / ρ x)))
        volume
      rw [← integrable_mul_stdGaussianDensity_iff]
      exact (hρ_int.const_mul d).add (hI_int.const_mul (1 / 2))
    have h_chi_norm_int : Integrable (fun x ↦ χ x * (‖x‖ ^ 2 * ρ x) * γd x) volume := by
      have h_bd : Integrable (fun x ↦ ((R : ℝ) + 1) ^ 2 * (ρ x * γd x)) volume := by
        have hρv : Integrable (fun x ↦ γd x * ρ x) volume :=
          integrable_mul_stdGaussianDensity_iff.mp hρ_int
        exact (hρv.congr (ae_of_all _ fun x ↦ mul_comm _ _)).const_mul _
      refine h_bd.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((hχ_smooth.continuous.aestronglyMeasurable.mul
          (((continuous_norm.pow 2).aestronglyMeasurable).mul hg.1.aestronglyMeasurable)).mul
          hγd_smooth.continuous.aestronglyMeasurable)
      · rw [Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (hχ_nn x) (mul_nonneg (sq_nonneg _) (hρ_nn x)))
            (stdGaussianDensity_nonneg d x))]
        by_cases hx : x ∈ tsupport χ
        · have hx_b : ‖x‖ ≤ (R : ℝ) + 1 := by
            have hmem := hχ_supp hx
            rwa [Metric.mem_closedBall, dist_zero_right] at hmem
          have hsq : ‖x‖ ^ 2 ≤ ((R : ℝ) + 1) ^ 2 := by nlinarith [norm_nonneg x]
          calc χ x * (‖x‖ ^ 2 * ρ x) * γd x
              ≤ 1 * (‖x‖ ^ 2 * ρ x) * γd x :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hχ_le1 x)
                  (mul_nonneg (sq_nonneg _) (hρ_nn x))) (stdGaussianDensity_nonneg d x)
            _ ≤ 1 * (((R : ℝ) + 1) ^ 2 * ρ x) * γd x :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hsq (hρ_nn x)) zero_le_one)
                  (stdGaussianDensity_nonneg d x)
            _ = ((R : ℝ) + 1) ^ 2 * (ρ x * γd x) := by ring
        · have h0 : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
          simp only [h0, zero_mul]
          exact mul_nonneg (sq_nonneg _) (mul_nonneg (hρ_nn x) (stdGaussianDensity_nonneg d x))
    have h_stam_vol : ∀ᵐ x ∂volume, ρ x = 0 → g x = 0 := hg.ae_eq_zero_of_eq_zero hρ_nn
    have h_ptwise : ∀ᵐ x ∂volume,
        (1 / 2 : ℝ) * (χ x * (‖x‖ ^ 2 * ρ x) * γd x) ≤
          γd x * ((d : ℝ) * ρ x + (1 / 2 : ℝ) * (‖g x‖ ^ 2 / ρ x)) -
            (ρ x * ⟪x, ∇ ψ x⟫_ℝ + (d : ℝ) * ρ x * ψ x + ψ x * ⟪x, g x⟫_ℝ) := by
      filter_upwards [h_stam_vol] with x hst
      obtain ⟨c, hc, hψg⟩ := hψ_grad x
      have hgrad_ψ : ∇ ψ x = ((c - χ x) * γd x) • x := hψg.gradient
      have hterm1 : ρ x * ⟪x, ∇ ψ x⟫_ℝ ≤ -(χ x * (‖x‖ ^ 2 * ρ x) * γd x) := by
        rw [hgrad_ψ, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hcn : c * (ρ x * ‖x‖ ^ 2 * γd x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc
            (mul_nonneg (mul_nonneg (hρ_nn x) (sq_nonneg _)) (stdGaussianDensity_nonneg d x))
        linarith
      have hterm2 : (d : ℝ) * ρ x * ψ x ≤ γd x * ((d : ℝ) * ρ x) := by
        have hψle : ψ x ≤ γd x := by
          dsimp [ψ]
          calc χ x * γd x ≤ 1 * γd x := mul_le_mul_of_nonneg_right (hχ_le1 x)
                (stdGaussianDensity_nonneg d x)
            _ = γd x := one_mul _
        calc (d : ℝ) * ρ x * ψ x ≤ (d : ℝ) * ρ x * γd x := by
              gcongr; exact mul_nonneg (Nat.cast_nonneg d) (hρ_nn x)
          _ = γd x * ((d : ℝ) * ρ x) := by ring
      have hterm3 : ψ x * ⟪x, g x⟫_ℝ ≤
          (1 / 2 : ℝ) * (χ x * (‖x‖ ^ 2 * ρ x) * γd x) +
            (1 / 2 : ℝ) * (γd x * (‖g x‖ ^ 2 / ρ x)) := by
        have h_inner_bd : ⟪x, g x⟫_ℝ ≤ (1 / 2 : ℝ) * (‖x‖ ^ 2 * ρ x + ‖g x‖ ^ 2 / ρ x) := by
          by_cases hρ0 : ρ x = 0
          · simp [hρ0, hst hρ0]
          · have hρp : 0 < ρ x := lt_of_le_of_ne (hρ_nn x) (Ne.symm hρ0)
            have hcs : ⟪x, g x⟫_ℝ ≤ ‖x‖ * ‖g x‖ :=
              (abs_le.mp (abs_real_inner_le_norm x (g x))).2
            have hsq : 0 ≤ (‖x‖ * Real.sqrt (ρ x) - ‖g x‖ / Real.sqrt (ρ x)) ^ 2 := sq_nonneg _
            have h_id : ‖x‖ * Real.sqrt (ρ x) * (‖g x‖ / Real.sqrt (ρ x)) = ‖x‖ * ‖g x‖ := by
              rw [mul_div_assoc', div_eq_iff (Real.sqrt_pos.mpr hρp).ne']
              ring
            have h_sq1 : (‖x‖ * Real.sqrt (ρ x)) ^ 2 = ‖x‖ ^ 2 * ρ x := by
              rw [mul_pow, Real.sq_sqrt (hρ_nn x)]
            have h_sq2 : (‖g x‖ / Real.sqrt (ρ x)) ^ 2 = ‖g x‖ ^ 2 / ρ x := by
              rw [div_pow, Real.sq_sqrt (hρ_nn x)]
            nlinarith
        have hψ_nn : 0 ≤ ψ x := mul_nonneg (hχ_nn x) (stdGaussianDensity_nonneg d x)
        calc ψ x * ⟪x, g x⟫_ℝ
            ≤ ψ x * ((1 / 2 : ℝ) * (‖x‖ ^ 2 * ρ x + ‖g x‖ ^ 2 / ρ x)) :=
              mul_le_mul_of_nonneg_left h_inner_bd hψ_nn
          _ = (1 / 2 : ℝ) * (χ x * (‖x‖ ^ 2 * ρ x) * γd x) +
                (1 / 2 : ℝ) * ((χ x * γd x) * (‖g x‖ ^ 2 / ρ x)) := by dsimp [ψ]; ring
          _ ≤ (1 / 2 : ℝ) * (χ x * (‖x‖ ^ 2 * ρ x) * γd x) +
                (1 / 2 : ℝ) * (γd x * (‖g x‖ ^ 2 / ρ x)) := by
              gcongr
              · exact div_nonneg (sq_nonneg _) (hρ_nn x)
              · calc χ x * γd x ≤ 1 * γd x :=
                      mul_le_mul_of_nonneg_right (hχ_le1 x) (stdGaussianDensity_nonneg d x)
                  _ = γd x := one_mul _
      linarith
    have h_sum_int :
        Integrable (fun x ↦ ρ x * ⟪x, ∇ ψ x⟫_ℝ + (d : ℝ) * ρ x * ψ x + ψ x * ⟪x, g x⟫_ℝ)
          volume :=
      h_lhs_int.add h_diff_int
    have h_int_le : (1 / 2 : ℝ) * ∫ x, χ x * (‖x‖ ^ 2 * ρ x) * γd x ∂volume ≤
        ∫ x, γd x * ((d : ℝ) * ρ x + (1 / 2 : ℝ) * (‖g x‖ ^ 2 / ρ x)) ∂volume -
          ∫ x, ρ x * ⟪x, ∇ ψ x⟫_ℝ + (d : ℝ) * ρ x * ψ x + ψ x * ⟪x, g x⟫_ℝ ∂volume := by
      rw [← integral_const_mul, ← integral_sub h_upper_int h_sum_int]
      exact integral_mono_ae (h_chi_norm_int.const_mul _) (h_upper_int.sub h_sum_int) h_ptwise
    rw [h_zero, sub_zero] at h_int_le
    have h_rhs_eq :
        ∫ x, γd x * ((d : ℝ) * ρ x + (1 / 2 : ℝ) * (‖g x‖ ^ 2 / ρ x)) ∂volume =
          (d : ℝ) + (1 / 2 : ℝ) * I := by
      have h_eq' :
          ∫ x, γd x * ((d : ℝ) * ρ x + (1 / 2 : ℝ) * (‖g x‖ ^ 2 / ρ x)) ∂volume =
            ∫ x, (d : ℝ) * ρ x + (1 / 2 : ℝ) * (‖g x‖ ^ 2 / ρ x) ∂γ := by
        rw [integral_mul_stdGaussianDensity]; rfl
      rw [h_eq', integral_add (hρ_int.const_mul d) (hI_int.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul, hρ_one, mul_one]
    rw [h_rhs_eq] at h_int_le
    have h_chi_le : ∫ x, χ x * (‖x‖ ^ 2 * ρ x) * γd x ∂volume ≤ 2 * (d : ℝ) + I := by linarith
    have h_ball_le :
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖x‖ ^ 2 * ρ x ∂γ ≤
          ∫ x, χ x * (‖x‖ ^ 2 * ρ x) * γd x ∂volume := by
      have h_eq_set :
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖x‖ ^ 2 * ρ x ∂γ =
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              χ x * (‖x‖ ^ 2 * ρ x) * γd x ∂volume := by
        have h_eq1 :
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖x‖ ^ 2 * ρ x ∂γ =
              ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
                γd x * (‖x‖ ^ 2 * ρ x) ∂volume := by
          dsimp [γ]
          rw [stdGaussianMeasure_eq_withDensity d,
            setIntegral_withDensity_eq_setIntegral_toReal_smul
              (measurable_stdGaussianDensity d).ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall]
          refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
          rw [smul_eq_mul, ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d x)]
        rw [h_eq1]
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
        rw [hχ_one x hx, one_mul, mul_comm]
      rw [h_eq_set]
      exact setIntegral_le_integral h_chi_norm_int
        (ae_of_all _ fun x ↦ mul_nonneg (mul_nonneg (hχ_nn x) (mul_nonneg (sq_nonneg _) (hρ_nn x)))
          (stdGaussianDensity_nonneg d x))
    exact h_ball_le.trans h_chi_le
  have h_nn : ∀ x, 0 ≤ ‖x‖ ^ 2 * ρ x := fun x ↦ mul_nonneg (sq_nonneg _) (hρ_nn x)
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hρ_nn x)
  have h_rhs_nn : 0 ≤ 2 * (d : ℝ) + I := by positivity
  have h_meas : AEMeasurable (fun x ↦ ‖x‖ ^ 2 * ρ x) γ :=
    ((continuous_norm.pow 2).aemeasurable.mul
      (hg.1.aestronglyMeasurable.aemeasurable.mono_ac (stdGaussianMeasure_ac_volume d)))
  have h_lintegral_le :
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * ρ x) ∂γ ≤ ENNReal.ofReal (2 * (d : ℝ) + I) := by
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun R x ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun y ↦ ENNReal.ofReal (‖y‖ ^ 2 * ρ y)) x
    have hF_meas : ∀ R : ℕ, AEMeasurable (F R) γ := fun R ↦
      h_meas.ennreal_ofReal.indicator measurableSet_closedBall
    have hF_mono : Monotone F := fun m n hmn x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) m
      · have hx' : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n :=
          Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hx
        simp [F, hx, hx']
      · simp [F, hx]
    have h_sup : ∀ x, ENNReal.ofReal (‖x‖ ^ 2 * ρ x) = ⨆ R : ℕ, F R x := fun x ↦ by
      obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
      have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hR
      refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
      · calc ENNReal.ofReal (‖x‖ ^ 2 * ρ x) = F R x := by simp [F, hx]
          _ ≤ ⨆ k : ℕ, F k x := le_iSup (fun k ↦ F k x) R
      · by_cases hxk : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) k
        · simp [F, hxk]
        · simp [F, hxk]
    simp_rw [h_sup]
    rw [lintegral_iSup' hF_meas (ae_of_all _ fun x m n hmn ↦ hF_mono hmn x)]
    refine iSup_le fun R ↦ ?_
    have h_int_on : IntegrableOn (fun x ↦ ‖x‖ ^ 2 * ρ x)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) γ := by
      refine (hρ_int.const_mul ((R : ℝ) ^ 2)).integrableOn.mono'
        (h_meas.aestronglyMeasurable.restrict)
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Real.norm_of_nonneg (h_nn x)]
      have hsq : ‖x‖ ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
      exact mul_le_mul_of_nonneg_right hsq (hρ_nn x)
    rw [lintegral_indicator measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal h_int_on (ae_of_all _ h_nn)]
    exact ENNReal.ofReal_le_ofReal (hbound_R R)
  have hfin_sq : HasFiniteIntegral (fun x ↦ ‖x‖ ^ 2 * ρ x) γ := by
    change ∫⁻ x, ‖‖x‖ ^ 2 * ρ x‖ₑ ∂γ < ⊤
    have heq : (fun x ↦ ‖‖x‖ ^ 2 * ρ x‖ₑ) = fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 * ρ x) :=
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_nn x)]
    rw [heq]
    exact lt_of_le_of_lt h_lintegral_le ENNReal.ofReal_lt_top
  have hint_sq : Integrable (fun x ↦ ‖x‖ ^ 2 * ρ x) γ := ⟨h_meas.aestronglyMeasurable, hfin_sq⟩
  refine ⟨hint_sq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff h_rhs_nn,
    ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ h_nn)]
  exact h_lintegral_le

/-- Extraction of a weakly differentiable density witness from finite relative Fisher
information `gaussianRelFisherInfo d ν ≠ ⊤`. -/
theorem exists_weakGradient_of_gaussianRelFisherInfo_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ, ∃ g : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d),
      (∀ x, 0 ≤ ρ x) ∧ HasWeakGradient ρ g ∧
        ν = (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
        Integrable (fun x ↦ ‖g x‖ ^ 2 / ρ x) (stdGaussianMeasure d) ∧
        gaussianRelFisherInfo d ν =
          ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 / ρ x ∂(stdGaussianMeasure d)) := by
  classical
  rw [gaussianRelFisherInfo_def] at hI
  split_ifs at hI with h
  · obtain ⟨ρ, g, hρ_nn, hg, hν, hint⟩ := h
    exact ⟨ρ, g, hρ_nn, hg, hν, hint,
      by rw [hν, gaussianRelFisherInfo_withDensity_of_hasWeakGradient hρ_nn hg hint]⟩
  · exact absurd rfl hI

/-- Every probability measure `ν` with finite relative Fisher information `I(ν | γ) < ∞` has
finite second moment `∫ ‖x‖^2 dν < ∞` and satisfies `∫ ‖x‖^2 dν ≤ 2 d + I(ν | γ)`. -/
theorem integrable_norm_sq_of_gaussianRelFisherInfo_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    Integrable (fun x ↦ ‖x‖ ^ 2) ν ∧
      ∫ x, ‖x‖ ^ 2 ∂ν ≤ 2 * (d : ℝ) + (gaussianRelFisherInfo d ν).toReal := by
  obtain ⟨ρ, g, hρ_nn, hg, hν, hint_I, hI_eq⟩ :=
    exists_weakGradient_of_gaussianRelFisherInfo_ne_top hI
  have hρ_meas_γ : AEMeasurable ρ (stdGaussianMeasure d) :=
    hg.1.aestronglyMeasurable.aemeasurable.mono_ac (stdGaussianMeasure_ac_volume d)
  obtain ⟨hρ_int, hρ_one⟩ := integrable_density_of_withDensity_prob hρ_nn hρ_meas_γ hν
  obtain ⟨hint_sq, h_le⟩ :=
    integrable_norm_sq_of_hasWeakGradient hρ_nn hg hρ_int hρ_one hint_I
  have hint_ν : Integrable (fun x ↦ ‖x‖ ^ 2) ν := by
    rw [hν, integrable_withDensity_iff_integrable_smul₀' hρ_meas_γ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_sq.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul, mul_comm]
  have h_int_eq : ∫ x, ‖x‖ ^ 2 ∂ν = ∫ x, ‖x‖ ^ 2 * ρ x ∂(stdGaussianMeasure d) := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hρ_meas_γ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ ‖x‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul, mul_comm]
  have hI_nn : 0 ≤ ∫ x, ‖g x‖ ^ 2 / ρ x ∂(stdGaussianMeasure d) :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hρ_nn x)
  refine ⟨hint_ν, ?_⟩
  rw [h_int_eq, hI_eq, ENNReal.toReal_ofReal hI_nn]
  exact h_le

end Papers.arxiv_2312_01368
