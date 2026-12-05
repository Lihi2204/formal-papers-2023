module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.Errata
public import Papers.arxiv_2305_18471.SeriesAndProb

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Example 1 Assumption Separation and AdaGrad Non-Vacuity (`arXiv:2305.18471v1`)

Formalization of Example 1 (`Main_Results.tex:344–346`) and the joint intended-domain
non-vacuity witness for Theorem 2 (`adaGrad_intended_domain_nonvacuity`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology ENNReal

section Helpers

private theorem norm_grad_bdd {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hsm : IsLSmooth L f) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖gradient f (adaGradIter η w₁ ν₀ g t ω)‖ ≤ M := by
  rcases isLSmooth_iff.mp hsm with ⟨hL0, _, hLip⟩
  refine ⟨L * ((t : ℝ) * (|η| * Real.sqrt (d : ℝ))) + ‖gradient f w₁‖, by positivity, fun ω ↦ ?_⟩
  have h1 := norm_add_le (gradient f (adaGradIter η w₁ ν₀ g t ω) - gradient f w₁) (gradient f w₁)
  rw [sub_add_cancel] at h1
  linarith [hLip (adaGradIter η w₁ ν₀ g t ω) w₁,
    mul_le_mul_of_nonneg_left (adaGradIter_sub_init_norm_le η w₁ hν₀ g t ω) hL0]

private theorem sm_pd {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hsm : IsLSmooth L f) (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) (l : Fin d) :
    StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ partialDeriv f l (adaGradIter η w₁ ν₀ g t ω)) := by
  simp_rw [partialDeriv_def]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).measurable.comp
    (stronglyMeasurable_grad_adaGradIter hsm.continuous_gradient η w₁ ν₀
      hg t).measurable).stronglyMeasurable

private theorem measurable_iter {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Measurable (adaGradIter η w₁ ν₀ g t) :=
  (stronglyMeasurable_adaGradIter η w₁ ν₀ hg t).measurable.mono ((gradFiltration g).le _) le_rfl

private theorem measurable_g_ofLp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) (l : Fin d) :
    Measurable (fun ω ↦ (g t ω).ofLp l) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).measurable.comp (hg t ht)

private theorem int_of_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Ω → ℝ} (hφ : Measurable φ) (C : ℝ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hC : ∀ ω, φ ω ≤ C) : Integrable φ μ :=
  (integrable_const C).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 ω)] using hC ω)

end Helpers

/-! ## Section 1: Example 1 Separation (`Main_Results.tex:344–346`) -/

section Example1

private theorem tg1D_prob : IsProbabilityMeasure truncatedGaussian1D := by
  constructor; have hc : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hm : 0 < truncatedGaussianMass := truncatedGaussianMass_def ▸ intervalIntegral.integral_pos
    (by norm_num) hc.continuousOn (fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)
    ⟨0, by norm_num, gaussianPDFReal_pos 0 1 0 one_ne_zero⟩
  have heq : truncatedGaussianDensity = (Set.Icc (-1 : ℝ) 1).indicator
      (fun x ↦ gaussianPDFReal 0 1 x / truncatedGaussianMass) := by
    ext x; simp [truncatedGaussianDensity_def, Set.indicator]
  have hi : Integrable truncatedGaussianDensity volume := heq.symm ▸
    ((hc.div_const _).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc)
  have h1 : ∫ x, truncatedGaussianDensity x = 1 := by
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_div, ← truncatedGaussianMass_def, div_self hm.ne']
  rw [truncatedGaussian1D_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ by
      rw [truncatedGaussianDensity_def]; split_ifs
      exacts [div_nonneg (gaussianPDFReal_nonneg 0 1 x) hm.le, le_rfl]), h1, ENNReal.ofReal_one]

private theorem tgProd_ae (d : ℕ) : IsProbabilityMeasure (truncatedGaussianProd d) ∧
    ∀ᵐ x ∂truncatedGaussianProd d, ∀ i : Fin d, |x.ofLp i| ≤ 1 := by
  have : IsProbabilityMeasure truncatedGaussian1D := tg1D_prob
  have hae1 : ∀ᵐ x ∂truncatedGaussian1D, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff, truncatedGaussian1D_def]
    change (volume.withDensity fun x ↦ ENNReal.ofReal (truncatedGaussianDensity x))
      (Set.Icc (-1 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply' _ (Set.Icc (-1 : ℝ) 1)ᶜ, setLIntegral_congr_fun (g := fun _ ↦ 0)
      measurableSet_Icc.compl fun x hx ↦ by
      simp [truncatedGaussianDensity_def, show x ∉ Set.Icc (-1 : ℝ) 1 from hx]]; simp
  have hmset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x.ofLp i| ≤ 1} :=
    (show {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x.ofLp i| ≤ 1} =
        ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x.ofLp i| ≤ 1} by ext x; simp) ▸
      MeasurableSet.iInter fun i ↦ measurableSet_le
        (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).measurable measurable_const
  refine ⟨truncatedGaussianProd_def d ▸ (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr inferInstance, ?_⟩
  rw [truncatedGaussianProd_def, ae_map_iff (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
    hmset, ae_all_iff]
  exact fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ truncatedGaussian1D) i)
    |>.quasiMeasurePreserving.ae (hae1.mono fun _ ht ↦ abs_le.mpr ht)

private theorem tgProd_int {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {φ : EuclideanSpace ℝ (Fin d) → E} (hφ : Continuous φ) :
    Integrable φ (truncatedGaussianProd d) := by
  obtain ⟨_, hae⟩ := tgProd_ae d
  obtain ⟨C, hC⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 fun _ ↦ ℝ)).bddAbove_image hφ.norm.continuousOn
  exact (integrable_const (max C 0)).mono' hφ.aestronglyMeasurable (hae.mono fun x hx ↦
    le_max_of_le_left (hC ⟨x, ⟨x.ofLp, fun i _ ↦ abs_le.mp (hx i), rfl⟩, rfl⟩))

/-- **Example 1 (`Main_Results.tex:344–346`)**: for `d ≥ 2`, linear regression
`f(w) = 𝔼[⟨w, X⟩^2]` with i.i.d. `[-1, 1]`-truncated standard Gaussian `X` satisfies
`IsLowerBoundedBy 0 f`, `IsLSmooth (2 * c) f` (with `c = truncatedGaussianSecondMoment ∈ (0, 1)`),
unbiasedness of `g(w, X) = 2 ⟨w, X⟩ X`, `IsAffineNoiseVariance` with `D₀ = 0`, and
coordinate-wise ratio divergence `𝔼[g(w(M))₀^2] / (∂₀ f(w(M)))^2 → +∞`, refuting
`IsCoordAffineNoiseVariance`. -/
theorem example1_linear_regression_separation {d : ℕ} (hd : 2 ≤ d) :
    let μ := truncatedGaussianProd d
    let c := truncatedGaussianSecondMoment
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ x, ⟪w, x⟫ ^ 2 ∂μ
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun w x ↦ (2 * ⟪w, x⟫) • x
    let wM : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun M ↦ EuclideanSpace.single i₀ 1 + EuclideanSpace.single i₁ M
    (0 < c ∧ c < 1) ∧ IsLowerBoundedBy 0 f ∧ IsLSmooth (2 * c) f ∧
      (∀ w, gradient f w = (2 * c) • w) ∧ (∀ w, ∫ x, g w x ∂μ = gradient f w) ∧
      (∀ w, ∫ x, ‖g w x‖ ^ 2 ∂μ ≤ ((d : ℝ) / c) * ‖gradient f w‖ ^ 2) ∧
      Tendsto (fun M : ℝ ↦ (∫ x, ((g (wM M) x).ofLp i₀) ^ 2 ∂μ) /
        (partialDeriv f i₀ (wM M)) ^ 2) atTop atTop ∧
      (∃ Ω : Type, ∃ mΩ : MeasurableSpace Ω, ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ (wSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (gSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
          IsUnbiasedStochasticGrad P f wSeq gSeq ∧
          IsAffineNoiseVariance P 0 ((d : ℝ) / c) f wSeq gSeq ∧
          ¬ ∃ D₀ D₁, IsCoordAffineNoiseVariance P D₀ D₁ f wSeq gSeq) := by
  intro μ c i₀ i₁ f g wM
  have hc := erratum_example1_second_moment_lt_one.1; have hc_pos := hc.1
  have hfeq : ∀ w, f w = c * ‖w‖ ^ 2 := fun w ↦ (erratum_example1_second_moment_lt_one.2 w).1
  have hhasgrad (w) : HasGradientAt f ((2 * c) • w) w := by
    rw [show f = fun z ↦ c * ‖z‖ ^ 2 from funext hfeq]
    have hd1 := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul c
    rw [hasFDerivAt_iff_hasGradientAt] at hd1; convert hd1 using 1
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]; ext h; simp [InnerProductSpace.toDual_apply_apply]
    ring
  have hgrad (w) : gradient f w = (2 * c) • w := (hhasgrad w).gradient
  have hunb (w) : ∫ x, g w x ∂μ = gradient f w := by
    rw [hgrad w]; refine ext_inner_left ℝ fun u ↦ ?_
    have hid : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, g w x⟫) = fun x ↦
        (1 / 2 : ℝ) * (⟪w + u, x⟫ ^ 2 - ⟪w - u, x⟫ ^ 2) := funext fun x ↦ by
      dsimp only [g]; rw [inner_smul_right, inner_add_left, inner_sub_left]; ring
    change (innerSL ℝ u) (∫ x, g w x ∂μ) = ⟪u, (2 * c) • w⟫
    rw [← (innerSL ℝ u).integral_comp_comm (tgProd_int (by dsimp only [g]; fun_prop)),
      show (fun x ↦ (innerSL ℝ u) (g w x)) = fun x ↦ ⟪u, g w x⟫ from rfl, hid,
      integral_const_mul, integral_sub (tgProd_int (by fun_prop)) (tgProd_int (by fun_prop)),
      (erratum_example1_second_moment_lt_one.2 (w + u)).1,
      (erratum_example1_second_moment_lt_one.2 (w - u)).1]
    have hpol : ‖w + u‖ ^ 2 - ‖w - u‖ ^ 2 = 4 * ⟪u, w⟫ := by
      rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm w u]; ring
    rw [show c * ‖w + u‖ ^ 2 - c * ‖w - u‖ ^ 2 = c * (‖w + u‖ ^ 2 - ‖w - u‖ ^ 2) by ring, hpol,
      inner_smul_right]; ring
  have hvar (w) : ∫ x, ‖g w x‖ ^ 2 ∂μ ≤ ((d : ℝ) / c) * ‖gradient f w‖ ^ 2 := by
    have hae : (fun x ↦ ‖g w x‖ ^ 2) ≤ᵐ[μ] fun x ↦ (4 * (d : ℝ)) * ⟪w, x⟫ ^ 2 :=
      (tgProd_ae d).2.mono fun x hx ↦ by
        have hnx : ‖x‖ ^ 2 ≤ (d : ℝ) := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
            simpa [Real.norm_eq_abs] using (sq_le_one_iff_abs_le_one (x.ofLp i)).mpr
              (hx i)).trans_eq (by simp)
        simp only [g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; nlinarith [sq_nonneg ⟪w, x⟫]
    refine (integral_mono_ae (tgProd_int (by dsimp only [g]; fun_prop))
      (tgProd_int (by fun_prop)) hae).trans_eq ?_
    rw [integral_const_mul, show (∫ x, ⟪w, x⟫ ^ 2 ∂μ) = f w from rfl, hfeq w, hgrad w, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]; field_simp [hc_pos.ne']; ring
  obtain ⟨_, hdiv, hproc⟩ := erratum_example1_ratio_tends_to_zero hd
  exact ⟨hc, isLowerBoundedBy_iff.mpr fun w ↦ (hfeq w).symm ▸ mul_nonneg hc_pos.le (sq_nonneg _),
    isLSmooth_iff.mpr ⟨by positivity, fun w ↦ (hhasgrad w).differentiableAt, fun u v ↦ by
      rw [hgrad u, hgrad v, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]⟩, hgrad, hunb, hvar, hdiv, hproc⟩

end Example1

/-! ## Section 2: Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private noncomputable def nvObj (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.cos (w.ofLp 0)) + (1 - Real.cos (w.ofLp 1))

private theorem nvObj_hg (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt nvObj (WithLp.toLp 2 ![Real.sin (w.ofLp 0), Real.sin (w.ofLp 1)]) w := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hs := ((Real.hasDerivAt_cos (w.ofLp 0)).const_sub 1).comp_hasFDerivAt w p0.hasFDerivAt
    |>.add (((Real.hasDerivAt_cos (w.ofLp 1)).const_sub 1).comp_hasFDerivAt w p1.hasFDerivAt)
  simp only [neg_neg] at hs
  change HasFDerivAt nvObj (Real.sin (w.ofLp 0) • p0 + Real.sin (w.ofLp 1) • p1) w at hs
  rw [hasFDerivAt_iff_hasGradientAt] at hs; convert hs using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext h
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p0, p1, Fin.sum_univ_two]; ring

private theorem nvObj_sm : IsLSmooth 1 nvObj := by
  refine isLSmooth_iff.mpr ⟨zero_le_one, fun w ↦ (nvObj_hg w).differentiableAt, fun u v ↦ ?_⟩
  have hsq (x y : ℝ) : (Real.sin x - Real.sin y) ^ 2 ≤ (x - y) ^ 2 := sq_le_sq.mpr <| by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by
        rw [mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring)
  rw [(nvObj_hg u).gradient, (nvObj_hg v).gradient, one_mul, ← sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _)]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linarith [hsq (u.ofLp 0) (v.ofLp 0), hsq (u.ofLp 1) (v.ofLp 1)]

private noncomputable def radBit (l : Fin 2) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if b then (1 : ℝ) else -1) • EuclideanSpace.single l 1

private noncomputable def radSt (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ (w₁, ν₀) | 1 => fun _ ↦ (w₁, ν₀)
  | t + 2 => fun ω ↦ let p := radSt η w₁ ν₀ (t + 1) ω
      let gt := gradient nvObj p.1 + (radBit 0 (ω (2 * (t + 1))) + radBit 1 (ω (2 * (t + 1) + 1)))
      let νt := p.2 + hadamardSq gt; (p.1 - η • hadamardMul (hadamardInvSqrt νt) gt, νt)

private noncomputable def radGrad (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  gradient nvObj (radSt η w₁ ν₀ t ω).1 + (radBit 0 (ω (2 * t)) + radBit 1 (ω (2 * t + 1)))

private theorem rad_cond (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) (ω : ℕ → Bool) :
    adaGradCond ν₀ (radGrad η w₁ ν₀) t ω = (radSt η w₁ ν₀ (t + 1) ω).2 := by
  induction t with | zero => simp [adaGradCond_zero, radSt] | succ _ ih =>
    rw [adaGradCond_succ, ih]; rfl

private theorem rad_iter (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) (ω : ℕ → Bool) :
    adaGradIter η w₁ ν₀ (radGrad η w₁ ν₀) t ω = (radSt η w₁ ν₀ t ω).1 := by
  induction t with | zero => simp [adaGradIter_zero, radSt] | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk; · simp [adaGradIter_one, radSt]
    · rw [adaGradIter_succ_of_pos η w₁ ν₀ _ hk ω, ih, rad_cond]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private noncomputable def bitFil : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ i ∈ Finset.range n, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hx ↦
    Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le hmn)
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private theorem bitFil_meas {n k : ℕ} (hk : k < n) :
    Measurable[bitFil n] (fun ω : ℕ → Bool ↦ ω k) := fun _ hA ↦
  (le_iSup₂ (f := fun i (_ : i ∈ Finset.range n) ↦ MeasurableSpace.comap
    (fun ω : ℕ → Bool ↦ ω i) inferInstance) k (Finset.mem_range.mpr hk)) _ ⟨_, hA, rfl⟩

private theorem meas_radSt (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ t : ℕ, Measurable[bitFil (2 * t)] (radSt η w₁ ν₀ t)
  | 0 => measurable_const | 1 => measurable_const
  | t + 2 => by
      let c (i : Fin 2) := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
      let mk := WithLp.measurable_toLp 2 (Fin 2 → ℝ)
      have hsq : Measurable (hadamardSq (d := 2)) := (funext hadamardSq_def).symm ▸
        mk.comp (measurable_pi_iff.mpr fun i ↦ (c i).pow_const 2)
      have hisq : Measurable (hadamardInvSqrt (d := 2)) := (funext hadamardInvSqrt_def).symm ▸
        mk.comp (measurable_pi_iff.mpr fun i ↦
          measurable_const.div (Real.continuous_sqrt.measurable.comp (c i)))
      have hmul : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          hadamardMul p.1 p.2) := (funext fun p : _ × _ ↦ hadamardMul_def p.1 p.2).symm ▸
        mk.comp (measurable_pi_iff.mpr fun i ↦
          ((c i).comp measurable_fst).mul ((c i).comp measurable_snd))
      have hp := (meas_radSt η w₁ ν₀ (t + 1)).mono
        (bitFil.mono (by omega : 2 * (t + 1) ≤ 2 * (t + 2))) le_rfl
      have hgt := (nvObj_sm.continuous_gradient.measurable.comp hp.fst).add
        (((Measurable.of_discrete (f := radBit 0)).comp (bitFil_meas (k := 2 * (t + 1))
          (by omega))).add ((Measurable.of_discrete (f := radBit 1)).comp
          (bitFil_meas (k := 2 * (t + 1) + 1) (by omega))))
      have hν := hp.snd.add (hsq.comp hgt)
      exact (hp.fst.sub ((hmul.comp ((hisq.comp hν).prodMk hgt)).const_smul η)).prodMk hν

/-- **Joint Intended-Domain Non-Vacuity Witness**: for every valid hyperparameter choice
`(η, w₁, ν₀)`, the smooth non-convex objective `f(w) = (1 - cos(w₀)) + (1 - cos(w₁))` on `ℝ²`
with unbiased independent coordinate Rademacher stochastic gradients on
`(ℕ → Bool, infinitePi Ber(1/2))` jointly satisfies `IsLowerBoundedBy 0 f`, `IsLSmooth 1 f`,
`¬ ConvexOn ℝ univ f`, `IsUnbiasedStochasticGrad`, `IsCoordAffineNoiseVariance` with
`D₀ = 2 > 0, D₁ = 2 > 0`, and non-degenerate coordinatewise noise `|(g_t - ∇f(w_t))_l| = 1`. -/
theorem adaGrad_intended_domain_nonvacuity (η : ℝ) (_hη : 0 < η)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin 2)) (_hν₀ : ∀ l, 0 < ν₀.ofLp l) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (D₀ D₁ : ℝ),
      IsProbabilityMeasure P ∧ ¬ ConvexOn ℝ Set.univ f ∧ IsLowerBoundedBy 0 f ∧
      IsLSmooth 1 f ∧ 0 < D₀ ∧ 0 < D₁ ∧ IsUnbiasedStochasticGrad P f (adaGradIter η w₁ ν₀ g) g ∧
      IsCoordAffineNoiseVariance P D₀ D₁ f (adaGradIter η w₁ ν₀ g) g ∧
      ∀ t ≥ 1, ∀ ω (l : Fin 2),
        |(g t ω - gradient f (adaGradIter η w₁ ν₀ g t ω)).ofLp l| = 1 := by
  let μB : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ μB
  let g := radGrad η w₁ ν₀; let w := adaGradIter η w₁ ν₀ g
  let ξ (t : ℕ) (ω : ℕ → Bool) := radBit 0 (ω (2 * t)) + radBit 1 (ω (2 * t + 1))
  have hnonconv : ¬ ConvexOn ℝ Set.univ nvObj := fun hc ↦ by
    have h := hc.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (WithLp.toLp 2 ![2 * Real.pi, 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [nvObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, sub_self, add_zero] at h
    rw [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring, Real.cos_pi, Real.cos_two_pi] at h
    linarith
  have hg_mb (s n : ℕ) (hsn : 2 * s + 1 < n) : Measurable[bitFil n] (g s) :=
    (nvObj_sm.continuous_gradient.measurable.comp ((meas_radSt η w₁ ν₀ s).mono
      (bitFil.mono (by omega : 2 * s ≤ n)) le_rfl).fst).add (((Measurable.of_discrete
        (f := radBit 0)).comp (bitFil_meas (by omega))).add
        ((Measurable.of_discrete (f := radBit 1)).comp (bitFil_meas hsn)))
  have hg_meas (s : ℕ) : Measurable (g s) :=
    (hg_mb s (2 * s + 2) (by omega)).mono (bitFil.le _) le_rfl
  have hg_eq (t : ℕ) (ω : ℕ → Bool) : g t ω = gradient nvObj (w t ω) + ξ t ω := by
    dsimp only [g, w, ξ]; rw [rad_iter]; rfl
  have hnc (b₀ b₁ : Bool) (l : Fin 2) : |(radBit 0 b₀ + radBit 1 b₁).ofLp l| = 1 ∧
      ((radBit 0 b₀ + radBit 1 b₁).ofLp l) ^ 2 = 1 := by
    have hv : (radBit 0 b₀ + radBit 1 b₁).ofLp l =
        if (if l = 0 then b₀ else b₁) then 1 else -1 := by
      fin_cases l <;> by_cases h0 : b₀ <;> by_cases h1 : b₁ <;> simp [radBit, h0, h1]
    rw [hv]; cases (if l = 0 then b₀ else b₁) <;> norm_num
  have hbit_int (l k) : Integrable (fun ω ↦ radBit l (ω k)) P :=
    (integrable_const (1 : ℝ)).mono' ((Measurable.of_discrete (f := radBit l)).comp
      (measurable_pi_apply k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      have hs : ‖(EuclideanSpace.single l 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        fin_cases l <;> rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> simp
      dsimp only [radBit]; rw [norm_smul, Real.norm_eq_abs, hs, mul_one]; cases ω k <;> norm_num)
  have hgrad_bd (z l) : |partialDeriv nvObj l z| ≤ 1 := by
    rw [partialDeriv_def, (nvObj_hg z).gradient]; fin_cases l <;> simp [Real.abs_sin_le_one]
  have hgrad_int (t : ℕ) : Integrable (fun ω ↦ gradient nvObj (w t ω)) P := by
    obtain ⟨C, hC0, hC⟩ := norm_grad_bdd nvObj_sm η w₁ _hν₀ g t
    exact (integrable_const C).mono' (nvObj_sm.continuous_gradient.measurable.comp
      (measurable_iter η w₁ ν₀ (fun s _ ↦ hg_meas s) t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using hC ω)
  have hbit_ce (t l k) (hk : 2 * t ≤ k) :
      P[fun ω ↦ radBit l (ω k) | gradFiltration g t] =ᵐ[P] 0 := by
    let Ck (i : ℕ) := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
    have hfil_le : gradFiltration g t ≤ ⨆ i ∈ ({i : ℕ | i < 2 * t} : Set ℕ), Ck i :=
      (gradFiltration_def g t ▸ inf_le_left).trans (iSup₂_le fun s hs ↦ (hg_mb s (2 * t)
        (by have := (Finset.mem_Ico.mp hs).2; omega)).comap_le.trans (iSup₂_le fun i hi ↦
          le_iSup₂ (f := fun j (_ : j < 2 * t) ↦ Ck j) i (Finset.mem_range.mp hi)))
    have hind : Indep (⨆ i ∈ ({k} : Set ℕ), Ck i)
        (⨆ i ∈ ({i : ℕ | i < 2 * t} : Set ℕ), Ck i) P :=
      indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) (iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ μB) (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
        (Set.disjoint_singleton_left.mpr fun (h : k < 2 * t) ↦ by omega)
    rw [iSup_singleton] at hind
    refine (condExp_indep_eq (measurable_pi_apply k).comap_le (Filtration.le _ t)
      ((Measurable.of_discrete (f := radBit l)).comp (comap_measurable
        fun ω : ℕ → Bool ↦ ω k)).stronglyMeasurable
      (indep_of_indep_of_le_right hind hfil_le)).trans ?_
    have hint_eq : ∫ ω, radBit l (ω k) ∂P = 0 := by
      rw [← integral_map (measurable_pi_apply k).aemeasurable (Measurable.of_discrete (f :=
          radBit l)).aestronglyMeasurable, Measure.infinitePi_map_eval (fun _ ↦ μB) k]
      dsimp only [μB]; rw [integral_bernoulliMeasure]; simp [radBit]; module
    filter_upwards with _; simp only [Function.comp_apply, hint_eq, Pi.zero_apply]
  refine ⟨nvObj, ℕ → Bool, inferInstance, P, g, 2, 2, inferInstance, hnonconv,
    isLowerBoundedBy_iff.mpr fun z ↦ add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (sub_nonneg.mpr (Real.cos_le_one _)), nvObj_sm, by norm_num, by norm_num, ?_, ?_,
    fun t _ ω l ↦ ?_⟩
  · rw [isUnbiasedStochasticGrad_iff]; intro t _
    have hgt_eq : g t = (fun ω ↦ gradient nvObj (w t ω)) +
        ((fun ω ↦ radBit 0 (ω (2 * t))) + fun ω ↦ radBit 1 (ω (2 * t + 1))) := funext (hg_eq t)
    have hnoise_int := (hbit_int 0 (2 * t)).add (hbit_int 1 (2 * t + 1))
    refine ⟨hg_meas t, hgt_eq ▸ (hgrad_int t).add hnoise_int, ?_⟩
    filter_upwards [condExp_add (hgrad_int t) hnoise_int (gradFiltration g t),
      condExp_add (hbit_int 0 (2 * t)) (hbit_int 1 (2 * t + 1)) (gradFiltration g t),
      hbit_ce t 0 (2 * t) le_rfl, hbit_ce t 1 (2 * t + 1) (by omega)] with ω ha hna hb0 hb1
    rw [hgt_eq]; exact ha.trans (by rw [condExp_of_stronglyMeasurable ((gradFiltration g).le t)
      (stronglyMeasurable_grad_adaGradIter nvObj_sm.continuous_gradient η w₁ ν₀
        (fun s _ ↦ hg_meas s) t) (hgrad_int t), Pi.add_apply, hna, Pi.add_apply, hb0, hb1,
      Pi.zero_apply, add_zero, add_zero])
  · rw [isCoordAffineNoiseVariance_iff]; refine ⟨by norm_num, by norm_num, fun t ht l ↦ ?_⟩
    have hg2_int := int_of_bd (μ := P) ((measurable_g_ofLp (fun s _ ↦ hg_meas s) ht l).pow_const
      2) 4 (fun _ ↦ sq_nonneg _) fun ω ↦ by
      dsimp only; rw [hg_eq t ω, PiLp.add_apply, ← partialDeriv_def]; dsimp only [ξ]
      nlinarith [abs_le.mp (hgrad_bd (w t ω) l),
        abs_le.mp (hnc (ω (2 * t)) (ω (2 * t + 1)) l).1.le]
    have hrhs_sm : StronglyMeasurable[gradFiltration g t]
        (fun ω ↦ 2 + 2 * (partialDeriv nvObj l (w t ω)) ^ 2) :=
      (measurable_const.add (measurable_const.mul ((sm_pd nvObj_sm η w₁ ν₀ (fun s _ ↦ hg_meas s)
        t l).pow 2).measurable)).stronglyMeasurable
    have hrhs_int := int_of_bd (μ := P) (hrhs_sm.measurable.mono ((gradFiltration g).le t) le_rfl)
      4 (fun _ ↦ by positivity) fun ω ↦ by have h2 := abs_le.mp (hgrad_bd (w t ω) l); nlinarith
    refine ⟨hg2_int, (condExp_mono (m := gradFiltration g t) hg2_int hrhs_int
      (ae_of_all _ fun ω ↦ by
        dsimp only; rw [hg_eq t ω, PiLp.add_apply, ← partialDeriv_def]
        nlinarith [(hnc (ω (2 * t)) (ω (2 * t + 1)) l).2,
          sq_nonneg (partialDeriv nvObj l (w t ω) - (ξ t ω).ofLp l)])).trans_eq
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((gradFiltration g).le t)
        hrhs_sm hrhs_int))⟩
  · rw [hg_eq t ω, add_sub_cancel_left]; exact (hnc (ω (2 * t)) (ω (2 * t + 1)) l).1

end NonVacuity

end Papers.arxiv_2305_18471

end
