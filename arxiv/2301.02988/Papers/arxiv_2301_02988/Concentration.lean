module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabgyun Jeong, "Sample-size-reduction of
   quantum states for the noisy linear problem", arXiv:2301.02988v1,
   https://arxiv.org/abs/2301.02988v1, DOI: https://doi.org/10.1016/j.aop.2022.169215. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.McDiarmid.Independent

/-!
# Concentration Inequalities: Lévy's Lemma (Lemma 3) and McDiarmid's Inequality (Lemma 7)

This module formalizes the two concentration inequalities used in `arXiv:2301.02988`:

- **Lemma 3** (`main.tex:156-161`, Eq. (10)): Lévy's inequality on the unit sphere `∂S^d`
  (`lemma_3_levy_inequality` for real spheres `Metric.sphere (0 : E) 1` of dimension `d ≥ 1`,
  and `lemma_3_levy_inequality_complex` for complex pure-state spheres in `ℂ^d`), proved
  unconditionally via Pisier's Gaussian Lipschitz concentration
  (`hasSubgaussianMGF_lipschitz_stdGaussian`) and the polar decomposition of `stdGaussian E`.
- **Lemma 7** (`main.tex:329-335`, Eq. (23)): McDiarmid's bounded-differences inequality
  (`lemma_7_mcdiarmid_inequality` two-sided, and `lemma_7_mcdiarmid_upper` one-sided),
  directly instantiated from `TauCeti.Probability.McDiarmid.Independent`.
-/

public section

namespace Papers.arxiv_2301_02988

open scoped BigOperators Real NNReal ENNReal
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Lemma 7 (`main.tex:329-335`): McDiarmid's Inequality -/

/-- **Lemma 7 (two-sided McDiarmid inequality, `main.tex:329-335`, Eq. (23))**:
If `X : ∀ i, Ω → β i` are independent a.e.-measurable random variables and `f` satisfies the
bounded-difference condition `|f x - f x'| ≤ c i` whenever `x` and `x'` differ only at `i`, then
for every `t ≥ 0`,
`Pr[|f(X) - E[f(X)]| ≥ t] ≤ 2 * exp(-2 * t^2 / ∑ i, (c i)^2)`. -/
theorem lemma_7_mcdiarmid_inequality {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {X : ∀ i, Ω → β i}
    (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) (f : (∀ i, β i) → ℝ) (hf : Measurable f)
    (c : ι → ℝ≥0)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P|} ≤
      2 * Real.exp (-2 * t ^ 2 / (∑ i, (c i : ℝ) ^ 2)) :=
  h.measureReal_abs_sub_integral_ge_le_of_bounded_differences hX f hf c hbd ht

/-- **Lemma 7 (one-sided upper-tail McDiarmid inequality, `main.tex:344-345`)**:
Under the same bounded-difference assumptions, for every `t ≥ 0`,
`Pr[f(X) - E[f(X)] ≥ t] ≤ exp(-2 * t^2 / ∑ i, (c i)^2)`. -/
theorem lemma_7_mcdiarmid_upper {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {X : ∀ i, Ω → β i}
    (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) (f : (∀ i, β i) → ℝ) (hf : Measurable f)
    (c : ι → ℝ≥0)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P} ≤
      Real.exp (-2 * t ^ 2 / (∑ i, (c i : ℝ) ^ 2)) :=
  h.measureReal_sub_integral_ge_le_of_bounded_differences hX f hf c hbd ht

/-! ### Pisier's Gaussian Lipschitz Concentration -/

/-- Any `1`-Lipschitz function `f : E → ℝ` has finite exponential moments of all orders under
`stdGaussian E`, via Fernique's theorem. -/
private theorem integrable_exp_mul_lipschitz_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : LipschitzWith 1 f) (t c : ℝ) :
    Integrable (fun x => Real.exp (t * (f x - c))) (stdGaussian E) := by
  obtain ⟨C, hC_pos, hC_int⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hC_int.const_mul (Real.exp (|t| * |f 0 - c| + t ^ 2 / (4 * C)))).mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlip : |f x - f 0| ≤ ‖x‖ := by
      have := hf.dist_le_mul x 0
      simpa [Real.dist_eq, dist_zero_right] using this
    have hfx : |f x - c| ≤ |f 0 - c| + ‖x‖ := by
      have : f x - c = (f x - f 0) + (f 0 - c) := by ring
      rw [this]
      exact le_trans (abs_add_le _ _) (by linarith)
    have htx : t * (f x - c) ≤ |t| * |f 0 - c| + |t| * ‖x‖ := by
      have h1 : t * (f x - c) ≤ |t| * |f x - c| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg t]
    have hsq : |t| * ‖x‖ ≤ C * ‖x‖ ^ 2 + t ^ 2 / (4 * C) := by
      have h4C : 0 < 4 * C := by positivity
      have hnn : 0 ≤ (2 * C * ‖x‖ - |t|) ^ 2 := sq_nonneg _
      have hexp : 4 * C * (C * ‖x‖ ^ 2 - |t| * ‖x‖) + t ^ 2 = (2 * C * ‖x‖ - |t|) ^ 2 := by
        rw [sub_sq, sq_abs]; ring
      have hdiv : 0 ≤ C * ‖x‖ ^ 2 - |t| * ‖x‖ + t ^ 2 / (4 * C) := by
        have hmul : 0 ≤ 4 * C * (C * ‖x‖ ^ 2 - |t| * ‖x‖ + t ^ 2 / (4 * C)) := by
          have hrew : 4 * C * (C * ‖x‖ ^ 2 - |t| * ‖x‖ + t ^ 2 / (4 * C)) =
              4 * C * (C * ‖x‖ ^ 2 - |t| * ‖x‖) + t ^ 2 := by field_simp
          linarith
        nlinarith
      linarith
    linarith

/-- Any `1`-Lipschitz function on `E` is integrable with respect to `stdGaussian E`. -/
private theorem integrable_lipschitz_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : LipschitzWith 1 f) :
    Integrable f (stdGaussian E) := by
  have hid : Integrable (fun x : E => ‖x‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  refine ((integrable_const |f 0|).add hid).mono' hf.continuous.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hlip : |f x - f 0| ≤ ‖x‖ := by
    have := hf.dist_le_mul x 0
    simpa [Real.dist_eq, dist_zero_right] using this
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have : |f x| - |f 0| ≤ |f x - f 0| := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

/-- MGF of a continuous linear functional under `stdGaussian E`:
`∫ y, exp (s * L y) ∂(stdGaussian E) = exp (‖L‖^2 * s^2 / 2)`. -/
private theorem integral_exp_mul_strongDual_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℝ E) (s : ℝ) :
    ∫ y, Real.exp (s * L y) ∂(stdGaussian E) = Real.exp (‖L‖ ^ 2 * s ^ 2 / 2) := by
  have hlaw : HasLaw L (gaussianReal 0 (‖L‖ ^ 2).toNNReal) (stdGaussian E) := by
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at hmap
    exact hmap
  have hmgf := ProbabilityTheory.mgf_gaussianReal hlaw s
  rw [Real.coe_toNNReal _ (sq_nonneg ‖L‖)] at hmgf
  simpa [ProbabilityTheory.mgf] using hmgf

/-- Smooth case of Pisier's Gaussian Lipschitz MGF bound via rotational invariance of
`(stdGaussian E).prod (stdGaussian E)`. -/
private theorem mgf_le_of_contDiff_lipschitz_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) (hg_lip : LipschitzWith 1 g) (t : ℝ) :
    ∫ y, Real.exp (t * (g y - ∫ x, g x ∂(stdGaussian E))) ∂(stdGaussian E) ≤
      Real.exp (Real.pi ^ 2 / 8 * t ^ 2) := by
  let γ : Measure E := stdGaussian E
  have hγ_int_g : Integrable g γ := integrable_lipschitz_stdGaussian hg_lip
  have hγ_int_exp : ∀ c : ℝ, Integrable (fun x => Real.exp (t * (g x - c))) γ := fun c =>
    integrable_exp_mul_lipschitz_stdGaussian hg_lip t c
  -- Step 1: By Jensen in `x ~ γ`, `exp(t (g y - E g)) ≤ ∫ x, exp(t (g y - g x)) ∂γ`.
  have hjensen_x : ∀ y : E,
      Real.exp (t * (g y - ∫ x, g x ∂γ)) ≤ ∫ x, Real.exp (t * (g y - g x)) ∂γ := by
    intro y
    have hmean : t * (g y - ∫ x, g x ∂γ) = ∫ x, t * (g y - g x) ∂γ := by
      rw [integral_const_mul, integral_sub (integrable_const (g y)) hγ_int_g, integral_const]
      simp [Measure.real, measure_univ]
    rw [hmean]
    have hfi : Integrable (fun x => t * (g y - g x)) γ :=
      ((integrable_const (g y)).sub hγ_int_g).const_mul t
    have hgi : Integrable (Real.exp ∘ fun x => t * (g y - g x)) γ := by
      have : (Real.exp ∘ fun x => t * (g y - g x)) =
          fun x => Real.exp ((-t) * (g x - g y)) := by
        funext x; simp [Function.comp]; ring_nf
      rw [this]
      exact integrable_exp_mul_lipschitz_stdGaussian hg_lip (-t) (g y)
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hfi hgi
  -- Step 2: Uniform probability measure `ν` on `(0, π/2]`.
  let ν : Measure ℝ :=
    ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / Real.pi)]
    have hmul : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
    rw [hmul, ENNReal.ofReal_one]
  -- Step 3: For every `(x, y)`, FTC + Jensen on `ν` gives
  -- `exp(t (g y - g x)) ≤ ∫ θ, exp((t * π / 2) * fderiv g (X_θ) (Y_θ)) ∂ν`.
  let Xrot : E × E → ℝ → E := fun p θ => Real.cos θ • p.1 + Real.sin θ • p.2
  let Yrot : E × E → ℝ → E := fun p θ => (-Real.sin θ) • p.1 + Real.cos θ • p.2
  let rotDeriv : E × E → ℝ → ℝ := fun p θ => fderiv ℝ g (Xrot p θ) (Yrot p θ)
  have hfderiv_cont : Continuous (fderiv ℝ g) := hg_smooth.continuous_fderiv (by simp)
  have hcont_p_fn : ∀ p : E × E, Continuous (fun θ : ℝ => rotDeriv p θ) := by
    intro p
    have hX : Continuous (fun θ : ℝ => Xrot p θ) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hY : Continuous (fun θ : ℝ => Yrot p θ) :=
      (Real.continuous_sin.neg.smul continuous_const).add
        (Real.continuous_cos.smul continuous_const)
    exact (hfderiv_cont.comp hX).clm_apply hY
  have hftc_jensen : ∀ p : E × E,
      Real.exp (t * (g p.2 - g p.1)) ≤
        ∫ θ, Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ) ∂ν := by
    intro p
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun s => g (Xrot p s)) (rotDeriv p θ) θ := by
      intro θ _
      have hpath : HasDerivAt (fun s => Xrot p s) (Yrot p θ) θ :=
        ((Real.hasDerivAt_cos θ).smul_const p.1).add ((Real.hasDerivAt_sin θ).smul_const p.2)
      exact (hg_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hpath
    have hcont_p : Continuous (fun θ : ℝ => rotDeriv p θ) := hcont_p_fn p
    have hftc : ∫ θ in (0 : ℝ)..(Real.pi / 2), rotDeriv p θ = g p.2 - g p.1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_p.intervalIntegrable 0 (Real.pi / 2))
      have h0 : Xrot p 0 = p.1 := by simp [Xrot]
      have hpi : Xrot p (Real.pi / 2) = p.2 := by simp [Xrot]
      rw [h0, hpi] at h
      exact h
    have hmean_ν : t * (g p.2 - g p.1) = ∫ θ, (t * (Real.pi / 2)) * rotDeriv p θ ∂ν := by
      rw [integral_const_mul]
      dsimp only [ν]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2), hftc,
        smul_eq_mul]
      field_simp
    rw [hmean_ν]
    have hcont_h : Continuous (fun θ => (t * (Real.pi / 2)) * rotDeriv p θ) :=
      continuous_const.mul hcont_p
    have hfi : Integrable (fun θ => (t * (Real.pi / 2)) * rotDeriv p θ) ν := by
      have hIcc : IntegrableOn (fun θ => (t * (Real.pi / 2)) * rotDeriv p θ)
          (Set.Icc 0 (Real.pi / 2)) volume := hcont_h.continuousOn.integrableOn_Icc
      exact (hIcc.mono_set Set.Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
    have hgi : Integrable (Real.exp ∘ fun θ => (t * (Real.pi / 2)) * rotDeriv p θ) ν := by
      have hIcc : IntegrableOn (Real.exp ∘ fun θ => (t * (Real.pi / 2)) * rotDeriv p θ)
          (Set.Icc 0 (Real.pi / 2)) volume :=
        (Real.continuous_exp.comp hcont_h).continuousOn.integrableOn_Icc
      exact (hIcc.mono_set Set.Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hfi hgi
  -- Step 4: Bound via `lintegral`, Tonelli, and rotational invariance of `γ.prod γ`.
  have hle_enn :
      ENNReal.ofReal (∫ y, Real.exp (t * (g y - ∫ x, g x ∂γ)) ∂γ) ≤
        ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hγ_int_exp _)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    have hstep1 :
        ∫⁻ y, ENNReal.ofReal (Real.exp (t * (g y - ∫ x, g x ∂γ))) ∂γ ≤
          ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (t * (g y - g x))) ∂γ ∂γ := by
      refine lintegral_mono fun y => ?_
      have hint_y : Integrable (fun x => Real.exp (t * (g y - g x))) γ := by
        have : (fun x => Real.exp (t * (g y - g x))) =
            fun x => Real.exp ((-t) * (g x - g y)) := by
          funext x; ring_nf
        rw [this]
        exact integrable_exp_mul_lipschitz_stdGaussian hg_lip (-t) (g y)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hjensen_x y)
    have hstep2 :
        ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (t * (g y - g x))) ∂γ ∂γ =
          ∫⁻ p : E × E, ENNReal.ofReal (Real.exp (t * (g p.2 - g p.1))) ∂(γ.prod γ) := by
      have hmeas : Measurable (fun p : E × E => ENNReal.ofReal (Real.exp (t * (g p.2 - g p.1)))) :=
        ENNReal.continuous_ofReal.measurable.comp <| Real.continuous_exp.measurable.comp <|
          continuous_const.measurable.mul <|
            (hg_lip.continuous.measurable.comp measurable_snd).sub
              (hg_lip.continuous.measurable.comp measurable_fst)
      rw [lintegral_prod_symm _ hmeas.aemeasurable]
    have hstep3 :
        ∫⁻ p : E × E, ENNReal.ofReal (Real.exp (t * (g p.2 - g p.1))) ∂(γ.prod γ) ≤
          ∫⁻ p : E × E, ∫⁻ θ,
            ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ∂ν ∂(γ.prod γ) := by
      refine lintegral_mono fun p => ?_
      have hcont_p : Continuous (fun θ : ℝ => Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) :=
        Real.continuous_exp.comp (continuous_const.mul (hcont_p_fn p))
      have hint_p : Integrable (fun θ => Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ν :=
        (hcont_p.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure
          ENNReal.ofReal_ne_top
      rw [← ofReal_integral_eq_lintegral_ofReal hint_p
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hftc_jensen p)
    have hmeas_rot : AEMeasurable
        (fun q : (E × E) × ℝ => ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv q.1 q.2)))
        ((γ.prod γ).prod ν) := by
      have hX_meas : Measurable (fun q : (E × E) × ℝ => Xrot q.1 q.2) :=
        ((Real.continuous_cos.measurable.comp measurable_snd).smul
          (measurable_fst.comp measurable_fst)).add
          ((Real.continuous_sin.measurable.comp measurable_snd).smul
            (measurable_snd.comp measurable_fst))
      have hY_meas : Measurable (fun q : (E × E) × ℝ => Yrot q.1 q.2) :=
        ((Real.continuous_sin.neg.measurable.comp measurable_snd).smul
          (measurable_fst.comp measurable_fst)).add
          ((Real.continuous_cos.measurable.comp measurable_snd).smul
            (measurable_snd.comp measurable_fst))
      have heval_cont : Continuous (fun z : StrongDual ℝ E × E => z.1 z.2) :=
        continuous_fst.clm_apply continuous_snd
      have hrot_meas : Measurable (fun q : (E × E) × ℝ => rotDeriv q.1 q.2) :=
        heval_cont.measurable2 (hfderiv_cont.measurable.comp hX_meas) hY_meas
      exact (ENNReal.continuous_ofReal.measurable.comp <| Real.continuous_exp.measurable.comp <|
        measurable_const.mul hrot_meas).aemeasurable
    have hstep4 :
        ∫⁻ θ, ∫⁻ p : E × E,
            ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ∂(γ.prod γ) ∂ν ≤
          ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) := by
      have hslice : ∀ θ : ℝ,
          ∫⁻ p : E × E,
              ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ∂(γ.prod γ) ≤
            ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) := by
        intro θ
        have hrot_inv : (γ.prod γ).map (ContinuousLinearMap.rotation θ) = γ.prod γ :=
          IsGaussian.map_rotation_eq_self (μ := γ) (by simp [γ]) θ
        have hmeas_q : Measurable (fun q : E × E =>
            ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * fderiv ℝ g q.1 q.2))) := by
          have heval_cont : Continuous (fun z : StrongDual ℝ E × E => z.1 z.2) :=
            continuous_fst.clm_apply continuous_snd
          have hf_meas : Measurable (fun q : E × E => fderiv ℝ g q.1 q.2) :=
            heval_cont.measurable2 (hfderiv_cont.measurable.comp measurable_fst) measurable_snd
          exact ENNReal.continuous_ofReal.measurable.comp <| Real.continuous_exp.measurable.comp <|
            measurable_const.mul hf_meas
        have hchange :
            ∫⁻ p : E × E,
                ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ∂(γ.prod γ) =
              ∫⁻ q : E × E,
                ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * fderiv ℝ g q.1 q.2))
                  ∂(γ.prod γ) := by
          conv_rhs =>
            rw [← hrot_inv,
              lintegral_map hmeas_q (ContinuousLinearMap.rotation θ).continuous.measurable]
          refine lintegral_congr fun p => ?_
          have h1 : (ContinuousLinearMap.rotation θ p).1 = Xrot p θ := by
            simp [ContinuousLinearMap.rotation_apply, Xrot]
          have h2 : (ContinuousLinearMap.rotation θ p).2 = Yrot p θ := by
            simp [ContinuousLinearMap.rotation_apply, Yrot, neg_smul]
          simp only [rotDeriv, h1, h2]
        rw [hchange, lintegral_prod _ hmeas_q.aemeasurable]
        have hinner : ∀ x : E,
            ∫⁻ y : E, ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * fderiv ℝ g x y)) ∂γ ≤
              ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) := by
          intro x
          let L : StrongDual ℝ E := fderiv ℝ g x
          have hL_norm : ‖L‖ ≤ 1 := by
            simpa [L] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hg_lip
          have hint_L : Integrable (fun y : E => Real.exp ((t * (Real.pi / 2)) * L y)) γ := by
            have hL_lip : LipschitzWith 1 (fun y : E => L y) :=
              L.lipschitzWith.weaken (by exact_mod_cast hL_norm)
            simpa using integrable_exp_mul_lipschitz_stdGaussian hL_lip (t * (Real.pi / 2)) 0
          rw [← ofReal_integral_eq_lintegral_ofReal hint_L
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
          rw [integral_exp_mul_strongDual_stdGaussian L (t * (Real.pi / 2))]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hL2 : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
          have hs2 : 0 ≤ (t * (Real.pi / 2)) ^ 2 / 2 := by positivity
          have h1 : ‖L‖ ^ 2 * (t * (Real.pi / 2)) ^ 2 / 2 ≤ 1 * ((t * (Real.pi / 2)) ^ 2 / 2) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hL2 hs2
          linarith [show 1 * ((t * (Real.pi / 2)) ^ 2 / 2) = Real.pi ^ 2 / 8 * t ^ 2 by ring]
        calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * fderiv ℝ g x y)) ∂γ ∂γ
            ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) ∂γ :=
              lintegral_mono hinner
          _ = ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) := by
              simp [measure_univ]
      calc ∫⁻ θ, ∫⁻ p : E × E,
              ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ∂(γ.prod γ) ∂ν
          ≤ ∫⁻ _θ, ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) ∂ν :=
            lintegral_mono hslice
        _ = ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) := by
            simp [measure_univ]
    calc ∫⁻ y, ENNReal.ofReal (Real.exp (t * (g y - ∫ x, g x ∂γ))) ∂γ
        ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (t * (g y - g x))) ∂γ ∂γ := hstep1
      _ = ∫⁻ p : E × E, ENNReal.ofReal (Real.exp (t * (g p.2 - g p.1))) ∂(γ.prod γ) := hstep2
      _ ≤ ∫⁻ p : E × E, ∫⁻ θ,
            ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ∂ν ∂(γ.prod γ) := hstep3
      _ = ∫⁻ θ, ∫⁻ p : E × E,
            ENNReal.ofReal (Real.exp ((t * (Real.pi / 2)) * rotDeriv p θ)) ∂(γ.prod γ) ∂ν :=
          lintegral_lintegral_swap hmeas_rot
      _ ≤ ENNReal.ofReal (Real.exp (Real.pi ^ 2 / 8 * t ^ 2)) := hstep4
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle_enn

/-- **Pisier's Gaussian Lipschitz concentration**:
Every `1`-Lipschitz function `f : E → ℝ` on a finite-dimensional real inner product space is
sub-Gaussian under `stdGaussian E` with variance proxy `π^2 / 4`. -/
theorem hasSubgaussianMGF_lipschitz_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : LipschitzWith 1 f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(stdGaussian E))
      ⟨Real.pi ^ 2 / 4, by positivity⟩ (stdGaussian E) := by
  let γ : Measure E := stdGaussian E
  refine ⟨fun t => integrable_exp_mul_lipschitz_stdGaussian hf t (∫ y, f y ∂γ), fun t => ?_⟩
  change ∫ x, Real.exp (t * (f x - ∫ y, f y ∂γ)) ∂γ ≤ Real.exp ((Real.pi ^ 2 / 4) * t ^ 2 / 2)
  rw [show (Real.pi ^ 2 / 4) * t ^ 2 / 2 = Real.pi ^ 2 / 8 * t ^ 2 by ring]
  have happrox : ∀ δ : ℝ, 0 < δ →
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂γ)) ∂γ ≤
        Real.exp (2 * |t| * δ) * Real.exp (Real.pi ^ 2 / 8 * t ^ 2) := by
    intro δ hδ
    obtain ⟨g, hg_smooth, hg_lip, hg_dist⟩ := hf.exists_contDiff_lipschitzWith_dist_lt hδ
    have hmean_diff : |(∫ y, g y ∂γ) - (∫ y, f y ∂γ)| ≤ δ := by
      rw [← integral_sub (integrable_lipschitz_stdGaussian hg_lip)
        (integrable_lipschitz_stdGaussian hf)]
      calc |∫ y, (g y - f y) ∂γ|
          ≤ ∫ y, |g y - f y| ∂γ := abs_integral_le_integral_abs
        _ ≤ ∫ _y, δ ∂γ := integral_mono (integrable_lipschitz_stdGaussian hg_lip |>.sub
              (integrable_lipschitz_stdGaussian hf) |>.abs) (integrable_const δ)
              fun y => by simpa [Real.dist_eq] using (hg_dist y).le
        _ = δ := by simp [Measure.real, measure_univ]
    have hpt : ∀ x : E,
        Real.exp (t * (f x - ∫ y, f y ∂γ)) ≤
          Real.exp (2 * |t| * δ) * Real.exp (t * (g x - ∫ y, g y ∂γ)) := by
      intro x
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx : |f x - g x| ≤ δ := by
        simpa [Real.dist_eq, abs_sub_comm] using (hg_dist x).le
      have hdiff : |(f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ)| ≤ 2 * δ := by
        have : (f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ) =
            (f x - g x) + ((∫ y, g y ∂γ) - (∫ y, f y ∂γ)) := by ring
        rw [this]
        exact le_trans (abs_add_le _ _) (by linarith)
      have hmul : t * ((f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ)) ≤ |t| * (2 * δ) := by
        have h1 : t * ((f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ)) ≤
            |t| * |(f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ)| := by
          rw [← abs_mul]; exact le_abs_self _
        nlinarith [abs_nonneg t]
      linarith
    calc ∫ x, Real.exp (t * (f x - ∫ y, f y ∂γ)) ∂γ
        ≤ ∫ x, Real.exp (2 * |t| * δ) * Real.exp (t * (g x - ∫ y, g y ∂γ)) ∂γ :=
          integral_mono (integrable_exp_mul_lipschitz_stdGaussian hf t _)
            ((integrable_exp_mul_lipschitz_stdGaussian hg_lip t _).const_mul _) hpt
      _ = Real.exp (2 * |t| * δ) * ∫ x, Real.exp (t * (g x - ∫ y, g y ∂γ)) ∂γ :=
          integral_const_mul _ _
      _ ≤ Real.exp (2 * |t| * δ) * Real.exp (Real.pi ^ 2 / 8 * t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mgf_le_of_contDiff_lipschitz_stdGaussian hg_smooth hg_lip t) (Real.exp_pos _).le
  have htend : Filter.Tendsto
      (fun n : ℕ => Real.exp (2 * |t| * ((n : ℝ) + 1)⁻¹) * Real.exp (Real.pi ^ 2 / 8 * t ^ 2))
      Filter.atTop (nhds (Real.exp (Real.pi ^ 2 / 8 * t ^ 2))) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := ((Real.continuous_exp.tendsto 0).comp
      (by simpa using h0.const_mul (2 * |t|))).mul_const (Real.exp (Real.pi ^ 2 / 8 * t ^ 2))
    simpa using h1
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => happrox _ (by positivity))

/-! ### Lemma 3 (`main.tex:156-161`): Lévy's Inequality on the Unit Sphere -/

/-- Second moment of the norm under `stdGaussian E`: `∫ x, ‖x‖^2 ∂(stdGaussian E) = finrank ℝ E`. -/
private theorem integral_norm_sq_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫ x : E, ‖x‖ ^ 2 ∂(stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hdecomp : ∀ x : E, ‖x‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), (inner ℝ (b i) x) ^ 2 := by
    intro x
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, b.repr_apply_apply]
  simp_rw [hdecomp]
  rw [MeasureTheory.integral_finsetSum]
  · have hterm : ∀ i : Fin (Module.finrank ℝ E),
        ∫ x : E, (inner ℝ (b i) x) ^ 2 ∂(stdGaussian E) = 1 := by
      intro i
      let L : StrongDual ℝ E := innerSL ℝ (b i)
      have hL_norm : ‖L‖ = 1 := by
        simp [L, innerSL_apply_norm, b.orthonormal.1 i]
      have hvar := variance_dual_stdGaussian (E := E) L
      have hmean := integral_strongDual_stdGaussian (E := E) L
      have hmem : MemLp L 2 (stdGaussian E) :=
        IsGaussian.memLp_dual (stdGaussian E) L 2 (by simp)
      rw [variance_eq_sub hmem, hmean, zero_pow (by norm_num), sub_zero, hL_norm, one_pow] at hvar
      simpa [L, Pi.pow_apply] using hvar
    simp [hterm]
  · intro i _
    exact (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (b i)) 2 (by simp)).integrable_sq

/-- Normalized zero-mean `1`-Lipschitz case of Lévy's inequality on `Metric.sphere (0 : E) 1`. -/
private theorem levy_unit_zero_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {F : Metric.sphere (0 : E) 1 → ℝ}
    (hF : LipschitzWith 1 F) (hmean : ∫ u, F u ∂(uniformSphereMeasure E) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (uniformSphereMeasure E).real {u | ε ≤ |F u|} ≤
      3 * Real.exp (-(Module.finrank ℝ E : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let σ : Measure (Metric.sphere (0 : E) 1) := uniformSphereMeasure E
  -- Every `1`-Lipschitz zero-mean function on the unit sphere satisfies `|F u| ≤ 2`.
  have hF_bdd : ∀ u : Metric.sphere (0 : E) 1, |F u| ≤ 2 := by
    intro u
    have hF_int : Integrable F σ := hF.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace F)
    have hsub : F u = ∫ v, (F u - F v) ∂σ := by
      rw [integral_sub (integrable_const (F u)) hF_int, integral_const, hmean, sub_zero]
      simp [Measure.real, σ, measure_univ]
    rw [hsub]
    calc |∫ v, (F u - F v) ∂σ|
        ≤ ∫ v, |F u - F v| ∂σ := abs_integral_le_integral_abs
      _ ≤ ∫ _v, (2 : ℝ) ∂σ := integral_mono
            (((integrable_const (F u)).sub hF_int).abs) (integrable_const 2) fun v => by
            have hlip : |F u - F v| ≤ dist u v := by
              simpa [Real.dist_eq] using hF.dist_le_mul u v
            have hdist : dist u v ≤ 2 := by
              rw [Subtype.dist_eq, dist_eq_norm]
              have hu : ‖(u : E)‖ = 1 := by simp
              have hv : ‖(v : E)‖ = 1 := by simp
              calc ‖(u : E) - (v : E)‖ ≤ ‖(u : E)‖ + ‖(v : E)‖ := norm_sub_le _ _
                _ = 2 := by rw [hu, hv]; norm_num
            exact le_trans hlip hdist
      _ = 2 := by simp [Measure.real, σ, measure_univ]
  -- If `ε > 2`, the deviation event is empty.
  by_cases hε2 : 2 < ε
  · have hempty : {u : Metric.sphere (0 : E) 1 | ε ≤ |F u|} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (hF_bdd u) hε2
    rw [hempty, measureReal_empty]
    positivity
  push Not at hε2
  -- If `finrank ℝ E = 1`, `3 * exp(-ε^2 / (64 π^2)) ≥ 3 * exp(-1) > 1 ≥ prob`.
  by_cases hd2 : Module.finrank ℝ E < 2
  · have hd1 : Module.finrank ℝ E = 1 := by omega
    rw [hd1, Nat.cast_one]
    have hprob_le : σ.real {u | ε ≤ |F u|} ≤ 1 := by
      simpa [Measure.real, σ, measure_univ] using measureReal_mono (μ := σ) (Set.subset_univ _)
    have hexp_ge : -(1 : ℝ) ≤ -1 * ε ^ 2 / (64 * Real.pi ^ 2) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hnum : ε ^ 2 ≤ 4 := by nlinarith
      have hden : 576 ≤ 64 * Real.pi ^ 2 := by nlinarith
      rw [neg_one_mul, neg_div, neg_le_neg_iff, div_le_one (by positivity)]
      linarith
    have h3 : (1 : ℝ) ≤ 3 * Real.exp (-1) := by
      have he : Real.exp (1 : ℝ) < 3 := by linarith [Real.exp_one_lt_d9]
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 1)]
      exact he.le
    calc σ.real {u | ε ≤ |F u|} ≤ 1 := hprob_le
      _ ≤ 3 * Real.exp (-1) := h3
      _ ≤ 3 * Real.exp (-1 * ε ^ 2 / (64 * Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) (by norm_num)
  push Not at hd2
  -- Now `2 ≤ d = finrank ℝ E` and `0 < ε ≤ 2`.
  let d : ℕ := Module.finrank ℝ E
  let γ : Measure E := stdGaussian E
  obtain ⟨v0, hv0⟩ := exists_ne (0 : E)
  let e0 : Metric.sphere (0 : E) 1 :=
    ⟨‖v0‖⁻¹ • v0, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
  -- Radial extension `Ftilde x = ‖x‖ * F (sphereDirection e0 x)`.
  let Ftilde : E → ℝ := fun x => ‖x‖ * F (sphereDirection e0 x)
  have hFtilde_lip : LipschitzWith 4 Ftilde := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    by_cases hx : x = 0
    · subst hx
      simp only [Ftilde, norm_zero, zero_mul, zero_sub, abs_neg, abs_mul, abs_norm, norm_neg,
        NNReal.coe_ofNat]
      have := hF_bdd (sphereDirection e0 y)
      nlinarith [norm_nonneg y]
    by_cases hy : y = 0
    · subst hy
      simp only [Ftilde, norm_zero, zero_mul, sub_zero, abs_mul, abs_norm, NNReal.coe_ofNat]
      have := hF_bdd (sphereDirection e0 x)
      nlinarith [norm_nonneg x]
    let u := sphereDirection e0 x
    let v := sphereDirection e0 y
    have hsplit : Ftilde x - Ftilde y = (‖x‖ - ‖y‖) * F u + ‖y‖ * (F u - F v) := by
      dsimp only [Ftilde, u, v]; ring
    rw [hsplit]
    have hterm1 : |(‖x‖ - ‖y‖) * F u| ≤ 2 * ‖x - y‖ := by
      rw [abs_mul]
      have h1 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
      nlinarith [hF_bdd u, abs_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - y)]
    have hterm2 : |‖y‖ * (F u - F v)| ≤ 2 * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg y)]
      have hlip : |F u - F v| ≤ ‖(u : E) - (v : E)‖ := by
        simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using hF.dist_le_mul u v
      have hmul_norm : ‖y‖ * ‖(u : E) - (v : E)‖ ≤ 2 * ‖x - y‖ := by
        have hscale : ‖y‖ • ((u : E) - (v : E)) = (‖y‖ - ‖x‖) • (u : E) + (x - y) := by
          have hxu : ‖x‖ • (u : E) = x := TauCeti.norm_smul_sphereDirection e0 x
          have hyv : ‖y‖ • (v : E) = y := TauCeti.norm_smul_sphereDirection e0 y
          rw [smul_sub, sub_smul, hxu, hyv]
          abel
        have h1 : ‖y‖ * ‖(u : E) - (v : E)‖ = ‖‖y‖ • ((u : E) - (v : E))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
        rw [h1, hscale]
        have hu1 : ‖(u : E)‖ = 1 := by simp
        calc ‖(‖y‖ - ‖x‖) • (u : E) + (x - y)‖
            ≤ ‖(‖y‖ - ‖x‖) • (u : E)‖ + ‖x - y‖ := norm_add_le _ _
          _ = |‖y‖ - ‖x‖| + ‖x - y‖ := by rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]
          _ ≤ ‖y - x‖ + ‖x - y‖ := add_le_add_left (abs_norm_sub_norm_le y x) _
          _ = 2 * ‖x - y‖ := by rw [norm_sub_rev]; ring
      exact le_trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg y)) hmul_norm
    calc |(‖x‖ - ‖y‖) * F u + ‖y‖ * (F u - F v)|
        ≤ |(‖x‖ - ‖y‖) * F u| + |‖y‖ * (F u - F v)| := abs_add_le _ _
      _ ≤ 2 * ‖x - y‖ + 2 * ‖x - y‖ := add_le_add hterm1 hterm2
      _ = ((4 : ℝ≥0) : ℝ) * ‖x - y‖ := by norm_num; ring
  -- Mean of `Ftilde` under `stdGaussian E` is `0` by polar decomposition.
  have hFtilde_mean : ∫ x, Ftilde x ∂γ = 0 := by
    have hpol := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm (E := E) e0
    have hmeas_pol : Measurable (fun x : E => (sphereDirection e0 x, ‖x‖)) :=
      (TauCeti.measurable_sphereDirection e0).prodMk continuous_norm.measurable
    have hmeas_g : AEStronglyMeasurable (fun p : Metric.sphere (0 : E) 1 × ℝ => p.2 * F p.1)
        ((uniformSphereMeasure E).prod (chiMeasure d 1)) :=
      (continuous_snd.mul (hF.continuous.comp continuous_fst)).aestronglyMeasurable
    have hint_eq := integral_map hmeas_pol.aemeasurable (hpol.symm ▸ hmeas_g)
    rw [hpol] at hint_eq
    have hprod : ∫ p : Metric.sphere (0 : E) 1 × ℝ, p.2 * F p.1 ∂(σ.prod (chiMeasure d 1)) =
        (∫ u, F u ∂σ) * (∫ r, r ∂(chiMeasure d 1)) := by
      have := TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) zero_lt_one
      have hcomm : (fun p : Metric.sphere (0 : E) 1 × ℝ => p.2 * F p.1) =
          fun p => F p.1 * id p.2 := by funext p; simp [mul_comm]
      rw [hcomm]
      exact integral_prod_mul (f := F) (g := id)
    calc ∫ x, Ftilde x ∂γ
        = ∫ p : Metric.sphere (0 : E) 1 × ℝ, p.2 * F p.1 ∂(σ.prod (chiMeasure d 1)) :=
          hint_eq.symm
      _ = (∫ u, F u ∂σ) * (∫ r, r ∂(chiMeasure d 1)) := hprod
      _ = 0 := by rw [hmean, zero_mul]
  -- Lower bound `μ_norm = ∫ x, ‖x‖ ∂γ ≥ √(d / 2)` using Poincaré inequality for `stdGaussian E`.
  let μ_norm : ℝ := ∫ x : E, ‖x‖ ∂γ
  have hμ_sq : (d : ℝ) / 2 ≤ μ_norm ^ 2 := by
    have hmem : MemLp (fun x : E => ‖x‖) 2 γ :=
      (IsGaussian.memLp_two_id (μ := γ)).norm
    have hvar_le : variance (fun x : E => ‖x‖) γ ≤ 1 := by
      have hP := TauCeti.Probability.poincareInequality_stdGaussian (E := E)
      have hv := hP.variance_le_of_lipschitzWith zero_le_one lipschitzWith_one_norm hmem
      simpa using hv
    rw [variance_eq_sub hmem] at hvar_le
    have hsq := integral_norm_sq_stdGaussian (E := E)
    have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    dsimp only [μ_norm, d, γ] at *
    simp only [Pi.pow_apply] at hvar_le
    linarith
  have hμ_nn : 0 ≤ μ_norm := integral_nonneg fun x => norm_nonneg x
  -- Sub-Gaussian tail for `‖x‖` (1-Lipschitz) and `Ftilde` (4-Lipschitz).
  have hsub_norm := hasSubgaussianMGF_lipschitz_stdGaussian (E := E) lipschitzWith_one_norm
  have htail_norm : γ.real {x | ‖x‖ ≤ μ_norm / 2} ≤
      Real.exp (-(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2)) := by
    have hsub_set : {x : E | ‖x‖ ≤ μ_norm / 2} ⊆ {x : E | μ_norm / 2 ≤ -(‖x‖ - μ_norm)} := by
      intro x hx; dsimp only [Set.mem_ofPred_eq] at *; linarith
    have h1 := measureReal_mono (μ := γ) hsub_set
    have h2 := hsub_norm.neg.measure_ge_le (by linarith : 0 ≤ μ_norm / 2)
    have hexp : -(μ_norm / 2) ^ 2 / (2 * ((⟨Real.pi ^ 2 / 4, by positivity⟩ : ℝ≥0) : ℝ)) ≤
        -(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2) := by
      dsimp only [NNReal.coe_mk]
      have hsimp : -(μ_norm / 2) ^ 2 / (2 * (Real.pi ^ 2 / 4)) =
          -(μ_norm ^ 2) / (2 * Real.pi ^ 2) := by ring
      rw [hsimp, neg_div, neg_mul, neg_div, neg_le_neg_iff]
      have hε_sq : ε ^ 2 ≤ 4 := by nlinarith
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hnum : (d : ℝ) * ε ^ 2 ≤ 32 * μ_norm ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    exact le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr hexp))
  have hsub_Ftilde :
      HasSubgaussianMGF Ftilde ⟨4 * Real.pi ^ 2, by positivity⟩ γ := by
    have hlip4 : LipschitzWith 1 (fun x => (4 : ℝ)⁻¹ * Ftilde x) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
      have h := hFtilde_lip.dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_ofNat] at h
      linarith
    have h1 := hasSubgaussianMGF_lipschitz_stdGaussian (E := E) hlip4
    have hmean4 : ∫ y, (4 : ℝ)⁻¹ * Ftilde y ∂γ = 0 := by
      rw [integral_const_mul, hFtilde_mean, mul_zero]
    rw [hmean4] at h1
    have h2 := h1.const_mul 4
    have hfun : (fun ω : E => 4 * ((4 : ℝ)⁻¹ * Ftilde ω - 0)) = Ftilde := by
      funext ω; ring
    rw [hfun] at h2
    refine Eq.mp (congrArg (fun c : ℝ≥0 => HasSubgaussianMGF Ftilde c γ) ?_) h2
    apply NNReal.eq
    change (4 : ℝ) ^ 2 * (Real.pi ^ 2 / 4) = 4 * Real.pi ^ 2
    ring
  have htail_Ftilde : γ.real {x | (μ_norm / 2) * ε ≤ |Ftilde x|} ≤
      2 * Real.exp (-(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2)) := by
    have ht_nn : 0 ≤ (μ_norm / 2) * ε := by positivity
    have hup : γ.real {x | (μ_norm / 2) * ε ≤ Ftilde x} ≤
        Real.exp (-((μ_norm / 2) * ε) ^ 2 / (2 * (4 * Real.pi ^ 2))) :=
      hsub_Ftilde.measure_ge_le ht_nn
    have hlo : γ.real {x | (μ_norm / 2) * ε ≤ -Ftilde x} ≤
        Real.exp (-((μ_norm / 2) * ε) ^ 2 / (2 * (4 * Real.pi ^ 2))) :=
      hsub_Ftilde.neg.measure_ge_le ht_nn
    have hsub_abs : {x : E | (μ_norm / 2) * ε ≤ |Ftilde x|} ⊆
        {x : E | (μ_norm / 2) * ε ≤ Ftilde x} ∪ {x : E | (μ_norm / 2) * ε ≤ -Ftilde x} := by
      intro x hx
      dsimp only [Set.mem_ofPred_eq, Set.mem_union] at *
      rcases le_total 0 (Ftilde x) with h | h
      · left; rwa [abs_of_nonneg h] at hx
      · right; rwa [abs_of_nonpos h] at hx
    have hunion : γ.real {x | (μ_norm / 2) * ε ≤ |Ftilde x|} ≤
        γ.real {x | (μ_norm / 2) * ε ≤ Ftilde x} + γ.real {x | (μ_norm / 2) * ε ≤ -Ftilde x} :=
      le_trans (measureReal_mono hsub_abs) (measureReal_union_le _ _)
    have hexp : -((μ_norm / 2) * ε) ^ 2 / (2 * (4 * Real.pi ^ 2)) ≤
        -(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2) := by
      have hsimp : -((μ_norm / 2) * ε) ^ 2 / (2 * (4 * Real.pi ^ 2)) =
          -(μ_norm ^ 2 * ε ^ 2) / (32 * Real.pi ^ 2) := by ring
      rw [hsimp, neg_div, neg_mul, neg_div, neg_le_neg_iff]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ 2 * μ_norm ^ 2 by linarith)
        (by positivity : 0 ≤ ε ^ 2 * (32 * Real.pi ^ 2))
      linarith
    calc γ.real {x | (μ_norm / 2) * ε ≤ |Ftilde x|}
        ≤ Real.exp (-((μ_norm / 2) * ε) ^ 2 / (2 * (4 * Real.pi ^ 2))) +
          Real.exp (-((μ_norm / 2) * ε) ^ 2 / (2 * (4 * Real.pi ^ 2))) := by
            linarith [hup, hlo, hunion]
      _ = 2 * Real.exp (-((μ_norm / 2) * ε) ^ 2 / (2 * (4 * Real.pi ^ 2))) := by ring
      _ ≤ 2 * Real.exp (-(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
  -- Combine via pushforward `stdGaussian_map_sphereDirection`.
  have hmeas_set : MeasurableSet {u : Metric.sphere (0 : E) 1 | ε ≤ |F u|} :=
    isClosed_le continuous_const hF.continuous.abs |>.measurableSet
  have hpush : σ.real {u | ε ≤ |F u|} = γ.real {x | ε ≤ |F (sphereDirection e0 x)|} := by
    have hmap := TauCeti.Probability.stdGaussian_map_sphereDirection (E := E) e0
    simp only [Measure.real, σ, ← hmap, Measure.map_apply (TauCeti.measurable_sphereDirection e0)
      hmeas_set]
    rfl
  have hcover : {x : E | ε ≤ |F (sphereDirection e0 x)|} ⊆
      {x : E | ‖x‖ ≤ μ_norm / 2} ∪ {x : E | (μ_norm / 2) * ε ≤ |Ftilde x|} := by
    intro x hx
    by_cases hnorm : ‖x‖ ≤ μ_norm / 2
    · exact Or.inl hnorm
    · right
      push Not at hnorm
      dsimp only [Set.mem_ofPred_eq, Ftilde] at *
      rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      exact mul_le_mul hnorm.le hx hε.le (norm_nonneg x)
  rw [hpush]
  calc γ.real {x | ε ≤ |F (sphereDirection e0 x)|}
      ≤ γ.real ({x | ‖x‖ ≤ μ_norm / 2} ∪ {x | (μ_norm / 2) * ε ≤ |Ftilde x|}) :=
        measureReal_mono hcover
    _ ≤ γ.real {x | ‖x‖ ≤ μ_norm / 2} + γ.real {x | (μ_norm / 2) * ε ≤ |Ftilde x|} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2)) +
          2 * Real.exp (-(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2)) :=
        add_le_add htail_norm htail_Ftilde
    _ = 3 * Real.exp (-(d : ℝ) * ε ^ 2 / (64 * Real.pi ^ 2)) := by ring

/-- **Lemma 3 (Lévy's inequality on the unit sphere, `main.tex:156-161`, Eq. (10))**:
For any `d`-dimensional real inner product space `E` (`d ≥ 1`), any `γ`-Lipschitz function
`F : ∂S^d → ℝ` (`γ > 0`), and any `ε' > 0`,
`Pr[|F(ψ) - E(F)| ≥ ε'] ≤ C₁ * exp(-C₂ * d * ε'^2 / γ^2)`
with explicit universal constants `C₁ = 3` and `C₂ = 1 / (64 * π^2)`. -/
theorem lemma_3_levy_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ))
    {F : Metric.sphere (0 : E) 1 → ℝ} (hF : LipschitzWith γ F) {ε' : ℝ} (hε' : 0 < ε') :
    (uniformSphereMeasure E).real
        {ψ | ε' ≤ |F ψ - ∫ φ, F φ ∂(uniformSphereMeasure E)|} ≤
      3 * Real.exp
        (-(1 / (64 * Real.pi ^ 2)) * (Module.finrank ℝ E : ℝ) * ε' ^ 2 / (γ : ℝ) ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let σ := uniformSphereMeasure E
  let m : ℝ := ∫ φ, F φ ∂σ
  let F0 : Metric.sphere (0 : E) 1 → ℝ := fun ψ => (γ : ℝ)⁻¹ * (F ψ - m)
  have hF0_lip : LipschitzWith 1 F0 := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    have hsub : F0 u - F0 v = (γ : ℝ)⁻¹ * (F u - F v) := by dsimp only [F0]; ring
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
    have hlip : |F u - F v| ≤ (γ : ℝ) * dist u v := by
      simpa [Real.dist_eq] using hF.dist_le_mul u v
    calc (γ : ℝ)⁻¹ * |F u - F v| ≤ (γ : ℝ)⁻¹ * ((γ : ℝ) * dist u v) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hγ.le)
      _ = dist u v := by field_simp
  have hF0_mean : ∫ ψ, F0 ψ ∂σ = 0 := by
    have hF_int : Integrable F σ :=
      hF.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
    dsimp only [F0]
    rw [integral_const_mul, integral_sub hF_int (integrable_const m), integral_const]
    simp [Measure.real, σ, measure_univ, m]
  have hset : {ψ : Metric.sphere (0 : E) 1 | ε' ≤ |F ψ - m|} =
      {ψ : Metric.sphere (0 : E) 1 | ε' / (γ : ℝ) ≤ |F0 ψ|} := by
    ext ψ
    simp only [Set.mem_ofPred_eq, F0, abs_mul, abs_of_pos (inv_pos.mpr hγ), div_eq_inv_mul]
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hγ)).symm
  rw [hset]
  have hbase := levy_unit_zero_mean hd hF0_lip hF0_mean (div_pos hε' hγ)
  have hexp : -(Module.finrank ℝ E : ℝ) * (ε' / (γ : ℝ)) ^ 2 / (64 * Real.pi ^ 2) =
      -(1 / (64 * Real.pi ^ 2)) * (Module.finrank ℝ E : ℝ) * ε' ^ 2 / (γ : ℝ) ^ 2 := by ring
  rwa [hexp] at hbase

/-- **Lemma 3 on the complex pure-state unit sphere `S^{2d-1} ⊂ ℂ^d`**:
Since `finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d`, Lévy's inequality holds on the unit sphere
of `ℂ^d` with dimension factor `2 * d` (and hence also with `d`). -/
theorem lemma_3_levy_inequality_complex {d : ℕ} (hd : 1 ≤ d) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ))
    {F : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ} (hF : LipschitzWith γ F)
    {ε' : ℝ} (hε' : 0 < ε') :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).real
        {ψ | ε' ≤ |F ψ - ∫ φ, F φ ∂(uniformSphereMeasure (EuclideanSpace ℂ (Fin d)))|} ≤
      3 * Real.exp (-(1 / (64 * Real.pi ^ 2)) * (2 * d : ℝ) * ε' ^ 2 / (γ : ℝ) ^ 2) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d))
    simp [Complex.finrank_real_complex] at h1
    omega
  have hbase := lemma_3_levy_inequality (E := EuclideanSpace ℂ (Fin d)) (by omega) hγ hF hε'
  simpa [hdim, Nat.cast_mul, Nat.cast_ofNat] using hbase

end Papers.arxiv_2301_02988
