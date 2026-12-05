module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PaperLib.Analysis.Complex.ZeroFreeOrder
public import PaperLib.Probability.Moments.LukacsCharFun

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Partial Entire Extensions and Polydisc Maximum Bounds for Characteristic Functions

This module proves Lemma 2.3 (`lem5`) of G.M. Feldman (`arXiv:2307.01132`) and related complex
analytic extension lemmas:

1. **Exponential moments from slice entirety**: if a probability measure `μ` on
   `WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))` has slice characteristic
   function `s₂ ↦ charFun μ (WithLp.toLp 2 (0, s₂))` extending to an entire function on
   `Fin q → ℂ`, then every coordinate `x ↦ (WithLp.ofLp x).2 j` has finite exponential moments
   `∫ x, Real.exp (r * |(WithLp.ofLp x).2 j|) ∂μ < ∞` for all `r : ℝ`.
2. **Partial entire extension and polydisc maximum bound (`lem5`)**: for every fixed
   `s₁ : EuclideanSpace ℝ (Fin p)`, `s₂ ↦ charFun μ (WithLp.toLp 2 (s₁, s₂))` extends to an
   entire function `sliceEntireCharFun μ s₁ : (Fin q → ℂ) → ℂ` satisfying the polydisc bound
   `‖sliceEntireCharFun μ s₁ z‖ ≤ ‖sliceEntireCharFun μ 0 w‖` for `w j = (z j).im * I`, hence
   `max_{z ∈ B_r} ‖sliceEntireCharFun μ s₁ z‖ ≤ max_{w ∈ B_r} ‖sliceEntireCharFun μ 0 w‖`.

## Main declarations

* `Papers.arxiv_2307_01132.sliceEntireCharFun`: entire extension in `z : Fin q → ℂ` of
  `s₂ ↦ charFun μ (WithLp.toLp 2 (s₁, s₂))`.
* `Papers.arxiv_2307_01132.integrable_exp_mul_abs_coord_of_entire_slice`: finite exponential
  moments in the second block from slice entirety.
* `Papers.arxiv_2307_01132.differentiable_sliceEntireCharFun`: entirety of
  `sliceEntireCharFun μ s₁` on `Fin q → ℂ`.
* `Papers.arxiv_2307_01132.norm_sliceEntireCharFun_le_zero_slice`: polydisc maximum inequality
  comparing `‖sliceEntireCharFun μ s₁ z‖` against `s₁ = 0`.

## Source correspondence

Corresponds to `main.tex`:
* `lem5` (`main.tex:186-195`): `integrable_exp_mul_abs_coord_of_entire_slice`,
  `differentiable_sliceEntireCharFun`, `sliceEntireCharFun_ofReal`,
  `norm_sliceEntireCharFun_le_zero_slice`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section PolydiscExtension

/-- Partial Fourier-Laplace transform `z ↦ ∫ exp(i⟪x₁, s₁⟫ + i ∑ j x₂ⱼ zⱼ) dμ(x₁, x₂)` for a
measure `μ` on `WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))`. -/
noncomputable def sliceEntireCharFun {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    (s₁ : EuclideanSpace ℝ (Fin p)) (z : Fin q → ℂ) : ℂ :=
  ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
    Complex.exp
      ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
        (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I) ∂μ

/-- Definitional unfolding of `sliceEntireCharFun`. -/
theorem sliceEntireCharFun_def {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    (s₁ : EuclideanSpace ℝ (Fin p)) :
    sliceEntireCharFun μ s₁ = fun z : Fin q → ℂ ↦
      ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
        Complex.exp
          ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
            (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I) ∂μ :=
  rfl

/-- Pointwise evaluation of `sliceEntireCharFun`. -/
@[simp]
theorem sliceEntireCharFun_apply {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    (s₁ : EuclideanSpace ℝ (Fin p)) (z : Fin q → ℂ) :
    sliceEntireCharFun μ s₁ z =
      ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
        Complex.exp
          ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
            (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I) ∂μ :=
  rfl

/-- On real vectors `s₂ : EuclideanSpace ℝ (Fin q)`, `sliceEntireCharFun μ s₁` agrees with the
characteristic function `charFun μ (WithLp.toLp 2 (s₁, s₂))`. -/
theorem sliceEntireCharFun_ofReal {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    (s₁ : EuclideanSpace ℝ (Fin p)) (s₂ : EuclideanSpace ℝ (Fin q)) :
    sliceEntireCharFun μ s₁ (fun j ↦ (s₂ j : ℂ)) =
      charFun μ (WithLp.toLp 2 (s₁, s₂)) := by
  rw [sliceEntireCharFun_apply, charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  rw [WithLp.prod_inner_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]
  ring

/-- **Exponential moment integrability from slice entirety.** If `s₂ ↦ charFun μ (0, s₂)` extends
to an entire function `F₀ : (Fin q → ℂ) → ℂ`, then `x ↦ Real.exp (r * |(WithLp.ofLp x).2 j|)` is
`μ`-integrable for every `r : ℝ` and `j : Fin q`. -/
theorem integrable_exp_mul_abs_coord_of_entire_slice {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    [IsProbabilityMeasure μ]
    {F₀ : (Fin q → ℂ) → ℂ} (hF₀ : Differentiable ℂ F₀)
    (hF₀_eq : ∀ s₂ : EuclideanSpace ℝ (Fin q),
      F₀ (fun j ↦ (s₂ j : ℂ)) = charFun μ (WithLp.toLp 2 (0, s₂)))
    (j : Fin q) (r : ℝ) :
    Integrable
      (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
        Real.exp (r * |(WithLp.ofLp x).2 j|)) μ := by
  let proj : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) → ℝ :=
    fun x ↦ (WithLp.ofLp x).2 j
  have hproj_meas : Measurable proj := by
    have h1 : Measurable (WithLp.ofLp :
        WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →
          EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
      WithLp.measurable_ofLp 2 _
    have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin q) ↦ y j) :=
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ))).measurable
    exact h2.comp (measurable_snd.comp h1)
  let G : ℂ → ℂ := fun w ↦ F₀ (Pi.single j w)
  have hsingle : Differentiable ℂ (fun w : ℂ ↦ (Pi.single j w : Fin q → ℂ)) := by
    rw [differentiable_pi]
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [Pi.single_eq_of_ne hkj, differentiable_const]
  have hG : Differentiable ℂ G := hF₀.comp hsingle
  have hG_eq : ∀ t : ℝ, G t = charFun (μ.map proj) t := by
    intro t
    let s₂ : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single j t
    have hsingle_eq : (Pi.single j (t : ℂ) : Fin q → ℂ) = fun k ↦ (s₂ k : ℂ) := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp [s₂]
      · simp [s₂, hkj]
    have hcf_map : charFun (μ.map proj) t = charFun μ (WithLp.toLp 2 (0, s₂)) := by
      rw [charFun_apply, integral_map hproj_meas.aemeasurable (by fun_prop), charFun_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      congr 1
      rw [WithLp.prod_inner_apply]
      simp only [inner_zero_right, zero_add, s₂,
        EuclideanSpace.inner_single_right, RCLike.inner_apply, conj_trivial, proj,
        Complex.ofReal_mul]
    rw [hcf_map]
    dsimp [G]
    rw [hsingle_eq, hF₀_eq s₂]
  have hexp_map := (MeasureTheory.exists_integrable_exp_mul_abs_of_entire_charFun hG hG_eq).1 r
  exact (integrable_map_measure (by fun_prop) hproj_meas.aemeasurable).mp hexp_map

private lemma integrable_exp_sum_mul_abs_of_entire_slice {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    [IsProbabilityMeasure μ]
    {F₀ : (Fin q → ℂ) → ℂ} (hF₀ : Differentiable ℂ F₀)
    (hF₀_eq : ∀ s₂ : EuclideanSpace ℝ (Fin q),
      F₀ (fun j ↦ (s₂ j : ℂ)) = charFun μ (WithLp.toLp 2 (0, s₂)))
    (R : ℝ) :
    Integrable
      (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
        Real.exp (R * ∑ j : Fin q, |(WithLp.ofLp x).2 j|)) μ := by
  by_cases hq : q = 0
  · subst hq
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
    exact integrable_const 1
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
    have hcoord := fun j : Fin q ↦
      integrable_exp_mul_abs_coord_of_entire_slice μ hF₀ hF₀_eq j (|R| * (q : ℝ))
    have hsum_int :
        Integrable
          (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
            ∑ j : Fin q, Real.exp (|R| * (q : ℝ) * |(WithLp.ofLp x).2 j|)) μ := by
      induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ih =>
          have hadd : Integrable
              (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
                Real.exp (|R| * (q : ℝ) * |(WithLp.ofLp x).2 j|) +
                  ∑ k ∈ s, Real.exp (|R| * (q : ℝ) * |(WithLp.ofLp x).2 k|)) μ :=
            (hcoord j).add ih
          simpa [Finset.sum_insert hjs] using hadd
    refine hsum_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin q ↦ |(WithLp.ofLp x).2 j|)
        Finset.univ_nonempty
    have hsum_le : ∑ j : Fin q, |(WithLp.ofLp x).2 j| ≤ (q : ℝ) * |(WithLp.ofLp x).2 j₀| := by
      calc ∑ j : Fin q, |(WithLp.ofLp x).2 j|
        _ ≤ ∑ _j : Fin q, |(WithLp.ofLp x).2 j₀| :=
            Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
        _ = (q : ℝ) * |(WithLp.ofLp x).2 j₀| := by simp
    have hexp_le :
        R * ∑ j : Fin q, |(WithLp.ofLp x).2 j| ≤ |R| * (q : ℝ) * |(WithLp.ofLp x).2 j₀| := by
      calc R * ∑ j : Fin q, |(WithLp.ofLp x).2 j|
        _ ≤ |R| * ∑ j : Fin q, |(WithLp.ofLp x).2 j| :=
            mul_le_mul_of_nonneg_right (le_abs_self R)
              (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
        _ ≤ |R| * ((q : ℝ) * |(WithLp.ofLp x).2 j₀|) :=
            mul_le_mul_of_nonneg_left hsum_le (abs_nonneg R)
        _ = |R| * (q : ℝ) * |(WithLp.ofLp x).2 j₀| := by ring
    exact (Real.exp_le_exp.mpr hexp_le).trans
      (Finset.single_le_sum (f := fun j : Fin q ↦ Real.exp (|R| * (q : ℝ) * |(WithLp.ofLp x).2 j|))
        (fun j _ ↦ Real.exp_nonneg _) (Finset.mem_univ j₀))

private lemma norm_sliceIntegrand_le {p q : ℕ}
    (s₁ : EuclideanSpace ℝ (Fin p)) (z : Fin q → ℂ)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    ‖Complex.exp
        ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
          (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I)‖ ≤
      Real.exp (‖z‖ * ∑ j : Fin q, |(WithLp.ofLp x).2 j|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre :
      ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
        (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I).re =
      ∑ j : Fin q, -((WithLp.ofLp x).2 j * (z j).im) := by
    simp [Complex.add_re, Complex.mul_re, Complex.re_sum]
  rw [hre]
  calc ∑ j : Fin q, -((WithLp.ofLp x).2 j * (z j).im)
    _ ≤ ∑ j : Fin q, |(WithLp.ofLp x).2 j| * ‖z j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc -((WithLp.ofLp x).2 j * (z j).im)
          _ ≤ |(WithLp.ofLp x).2 j * (z j).im| := neg_le_abs _
          _ = |(WithLp.ofLp x).2 j| * |(z j).im| := abs_mul _ _
          _ ≤ |(WithLp.ofLp x).2 j| * ‖z j‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
    _ ≤ ∑ j : Fin q, |(WithLp.ofLp x).2 j| * ‖z‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ = ‖z‖ * ∑ j : Fin q, |(WithLp.ofLp x).2 j| := by
        rw [← Finset.sum_mul, mul_comm]

/-- Integrability of the Laplace-Fourier integrand defining `sliceEntireCharFun μ s₁ z`. -/
theorem integrable_sliceEntireCharFun_integrand {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    [IsProbabilityMeasure μ]
    {F₀ : (Fin q → ℂ) → ℂ} (hF₀ : Differentiable ℂ F₀)
    (hF₀_eq : ∀ s₂ : EuclideanSpace ℝ (Fin q),
      F₀ (fun j ↦ (s₂ j : ℂ)) = charFun μ (WithLp.toLp 2 (0, s₂)))
    (s₁ : EuclideanSpace ℝ (Fin p)) (z : Fin q → ℂ) :
    Integrable
      (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
        Complex.exp
          ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
            (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I)) μ := by
  refine (integrable_exp_sum_mul_abs_of_entire_slice μ hF₀ hF₀_eq ‖z‖).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  exact norm_sliceIntegrand_le s₁ z x

/-- **Entirety of `sliceEntireCharFun μ s₁` (Lemma 2.3, part 1).** If `s₂ ↦ charFun μ (0, s₂)`
extends to an entire function `F₀ : (Fin q → ℂ) → ℂ`, then for every fixed
`s₁ : EuclideanSpace ℝ (Fin p)`, `sliceEntireCharFun μ s₁` is entire on `Fin q → ℂ`. -/
theorem differentiable_sliceEntireCharFun {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    [IsProbabilityMeasure μ]
    {F₀ : (Fin q → ℂ) → ℂ} (hF₀ : Differentiable ℂ F₀)
    (hF₀_eq : ∀ s₂ : EuclideanSpace ℝ (Fin q),
      F₀ (fun j ↦ (s₂ j : ℂ)) = charFun μ (WithLp.toLp 2 (0, s₂)))
    (s₁ : EuclideanSpace ℝ (Fin p)) :
    Differentiable ℂ (sliceEntireCharFun μ s₁) := by
  rw [← differentiableOn_univ]
  refine (TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional isOpen_univ).mp ?_
  refine ContinuousOn.analyticOnNhd_of_differentiableAt_update ?_ isOpen_univ ?_
  · rw [continuousOn_univ]
    rw [continuous_iff_continuousAt]
    intro z₀
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
        Real.exp ((‖z₀‖ + 1) * ∑ j : Fin q, |(WithLp.ofLp x).2 j|)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun z ↦ by fun_prop
    · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
      refine Filter.Eventually.of_forall fun x ↦ ?_
      refine (norm_sliceIntegrand_le s₁ z x).trans (Real.exp_le_exp.mpr ?_)
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hzn (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    · exact integrable_exp_sum_mul_abs_of_entire_slice μ hF₀ hF₀_eq (‖z₀‖ + 1)
    · refine Filter.Eventually.of_forall fun x ↦ Continuous.continuousAt ?_
      have hsum_cont : Continuous (fun z : Fin q → ℂ ↦
          ∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) := by
        induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert j s hjs ih =>
            simp only [Finset.sum_insert hjs]
            exact (continuous_const.mul (continuous_apply j)).add ih
      exact Complex.continuous_exp.comp (continuous_const.add (hsum_cont.mul continuous_const))
  · intro y _ i
    let R : ℝ := ‖y‖ + 2
    have hR_bound : ∀ (w : ℂ)
        (x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))),
        w ∈ Metric.ball (y i) 1 →
        ‖Complex.exp
            ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
              (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * Function.update y i w j) * I) *
            ((((WithLp.ofLp x).2 i : ℝ) : ℂ) * I)‖ ≤
          Real.exp ((R + 1) * ∑ j : Fin q, |(WithLp.ofLp x).2 j|) := by
      intro w x hw
      have hupd_norm : ‖Function.update y i w‖ ≤ R := by
        rw [pi_norm_le_iff_of_nonneg (by dsimp [R]; positivity)]
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          have hd : ‖w - y j‖ < 1 := by simpa [dist_eq_norm] using hw
          have hyj : ‖y j‖ ≤ ‖y‖ := norm_le_pi_norm y j
          calc ‖w‖ = ‖(w - y j) + y j‖ := by abel_nf
            _ ≤ ‖w - y j‖ + ‖y j‖ := norm_add_le _ _
            _ ≤ R := by dsimp [R]; linarith
        · simp only [Function.update_of_ne hji]
          exact (norm_le_pi_norm y j).trans (by dsimp [R]; linarith)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have h1 :
          ‖Complex.exp
              ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
                (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * Function.update y i w j) * I)‖ ≤
            Real.exp (R * ∑ j : Fin q, |(WithLp.ofLp x).2 j|) :=
        (norm_sliceIntegrand_le s₁ (Function.update y i w) x).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hupd_norm
            (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)))
      have h2 : |(WithLp.ofLp x).2 i| ≤ Real.exp (∑ j : Fin q, |(WithLp.ofLp x).2 j|) := by
        calc |(WithLp.ofLp x).2 i|
          _ ≤ ∑ j : Fin q, |(WithLp.ofLp x).2 j| :=
              Finset.single_le_sum (f := fun j : Fin q ↦ |(WithLp.ofLp x).2 j|)
                (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
          _ ≤ Real.exp (∑ j : Fin q, |(WithLp.ofLp x).2 j|) :=
              (Real.add_one_le_exp _).trans' (by linarith)
      calc _ ≤ Real.exp (R * ∑ j : Fin q, |(WithLp.ofLp x).2 j|) *
              Real.exp (∑ j : Fin q, |(WithLp.ofLp x).2 j|) :=
            mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp ((R + 1) * ∑ j : Fin q, |(WithLp.ofLp x).2 j|) := by
            rw [← Real.exp_add]
            ring_nf
    have hderiv_meas : AEStronglyMeasurable
        (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
          Complex.exp
            ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
              (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * Function.update y i (y i) j) * I) *
            ((((WithLp.ofLp x).2 i : ℝ) : ℂ) * I)) μ := by
      have hm1 : Measurable
          (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
            Complex.exp
              ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
                (∑ j : Fin q,
                  (((WithLp.ofLp x).2 j : ℝ) : ℂ) * Function.update y i (y i) j) * I)) := by
        fun_prop
      have hm2 : Measurable
          (fun x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
            (((WithLp.ofLp x).2 i : ℝ) : ℂ) * I) := by
        fun_prop
      exact (hm1.mul hm2).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (y i) zero_lt_one)
      (Filter.Eventually.of_forall fun w ↦ by fun_prop)
      (by simpa [Function.update_eq_self] using
        integrable_sliceEntireCharFun_integrand μ hF₀ hF₀_eq s₁ y)
      hderiv_meas
      (Filter.Eventually.of_forall fun x w hw ↦ hR_bound w x hw)
      (integrable_exp_sum_mul_abs_of_entire_slice μ hF₀ hF₀_eq (R + 1))
      (Filter.Eventually.of_forall fun x w _ ↦ ?_)).2.differentiableAt
    have hlin :
        HasDerivAt
          (fun u : ℂ ↦
            (⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
              (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * Function.update y i u j) * I)
          ((((WithLp.ofLp x).2 i : ℝ) : ℂ) * I) w := by
      have hsum_eq (u : ℂ) :
          ∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * Function.update y i u j =
            (((WithLp.ofLp x).2 i : ℝ) : ℂ) * u +
              ∑ j ∈ Finset.univ.erase i, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * y j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [hsum_eq]
      have hd1 : HasDerivAt (fun u : ℂ ↦ (((WithLp.ofLp x).2 i : ℝ) : ℂ) * u)
          (((WithLp.ofLp x).2 i : ℝ) : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (((WithLp.ofLp x).2 i : ℝ) : ℂ)
      have hd2 :=
        (hd1.add_const
          (∑ j ∈ Finset.univ.erase i, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * y j)).mul_const I
      simpa using hd2.const_add ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I)
    simpa [mul_comm] using hlin.cexp

/-- **Polydisc maximum inequality (Lemma 2.3, part 2).** For every `r ≥ 0`, every
`s₁ : EuclideanSpace ℝ (Fin p)`, and every `z : Fin q → ℂ` in the closed polydisc
`∀ j, ‖z j‖ ≤ r`, there exists `w : Fin q → ℂ` in the same closed polydisc (namely
`w j = ((z j).im : ℂ) * I`) such that `‖sliceEntireCharFun μ s₁ z‖ ≤ ‖sliceEntireCharFun μ 0 w‖`. -/
theorem norm_sliceEntireCharFun_le_zero_slice {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    (s₁ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (z : Fin q → ℂ) (hz : ∀ j : Fin q, ‖z j‖ ≤ r) :
    ∃ w : Fin q → ℂ, (∀ j : Fin q, ‖w j‖ ≤ r) ∧
      ‖sliceEntireCharFun μ s₁ z‖ ≤ ‖sliceEntireCharFun μ 0 w‖ := by
  let w : Fin q → ℂ := fun j ↦ ((z j).im : ℂ) * I
  refine ⟨w, fun j ↦ ?_, ?_⟩
  · dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact (Complex.abs_im_le_norm (z j)).trans (hz j)
  · have hnorm_int :
        ‖sliceEntireCharFun μ s₁ z‖ ≤
          ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
            ‖Complex.exp
              ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
                (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I)‖ ∂μ :=
      norm_integral_le_integral_norm _
    have hpointwise :
        ∀ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
          ((‖Complex.exp
              ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
                (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I)‖ : ℝ) : ℂ) =
          Complex.exp
            ((⟪(WithLp.ofLp x).1, (0 : EuclideanSpace ℝ (Fin p))⟫ : ℂ) * I +
              (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * w j) * I) := by
      intro x
      rw [Complex.norm_exp, Complex.ofReal_exp]
      congr 1
      have hre_z :
          ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
            (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I).re =
          ∑ j : Fin q, -((WithLp.ofLp x).2 j * (z j).im) := by
        simp [Complex.add_re, Complex.mul_re, Complex.re_sum]
      have hrhs :
          ((⟪(WithLp.ofLp x).1, (0 : EuclideanSpace ℝ (Fin p))⟫ : ℂ) * I +
            (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * w j) * I) =
          ((∑ j : Fin q, -((WithLp.ofLp x).2 j * (z j).im) : ℝ) : ℂ) := by
        simp only [w, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_add,
          Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc (((WithLp.ofLp x).2 j : ℂ) * (((z j).im : ℂ) * I) * I)
          _ = (((WithLp.ofLp x).2 j : ℂ) * ((z j).im : ℂ)) * (I * I) := by ring
          _ = (((WithLp.ofLp x).2 j : ℂ) * ((z j).im : ℂ)) * (-1) := by rw [I_mul_I]
          _ = -(((WithLp.ofLp x).2 j : ℂ) * ((z j).im : ℂ)) := by ring
      rw [hre_z, hrhs]
    have heq_zero :
        ((∫ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
            ‖Complex.exp
              ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
                (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I)‖ ∂μ : ℝ) : ℂ) =
          sliceEntireCharFun μ 0 w := by
      rw [← integral_complex_ofReal, sliceEntireCharFun_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall hpointwise)
    have hnonneg :
        0 ≤ ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
          ‖Complex.exp
            ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
              (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I)‖ ∂μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hnorm_zero :
        ‖sliceEntireCharFun μ 0 w‖ =
          ∫ x : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
            ‖Complex.exp
              ((⟪(WithLp.ofLp x).1, s₁⟫ : ℂ) * I +
                (∑ j : Fin q, (((WithLp.ofLp x).2 j : ℝ) : ℂ) * z j) * I)‖ ∂μ := by
      rw [← heq_zero, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact hnorm_int.trans hnorm_zero.ge

/-- Polydisc supremum form of Lemma 2.3 (`lem5`): on every closed polydisc
`B_r = {z : Fin q → ℂ | ∀ j, ‖z j‖ ≤ r}`, `⨆ z ∈ B_r, ‖sliceEntireCharFun μ s₁ z‖` is bounded
above by `⨆ w ∈ B_r, ‖sliceEntireCharFun μ 0 w‖`. -/
theorem sSup_norm_sliceEntireCharFun_le {p q : ℕ}
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))))
    [IsProbabilityMeasure μ]
    {F₀ : (Fin q → ℂ) → ℂ} (hF₀ : Differentiable ℂ F₀)
    (hF₀_eq : ∀ s₂ : EuclideanSpace ℝ (Fin q),
      F₀ (fun j ↦ (s₂ j : ℂ)) = charFun μ (WithLp.toLp 2 (0, s₂)))
    (s₁ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) :
    sSup ((fun z : Fin q → ℂ ↦ ‖sliceEntireCharFun μ s₁ z‖) '' {z | ∀ j, ‖z j‖ ≤ r}) ≤
      sSup ((fun w : Fin q → ℂ ↦ ‖sliceEntireCharFun μ 0 w‖) '' {w | ∀ j, ‖w j‖ ≤ r}) := by
  let B : Set (Fin q → ℂ) := {z | ∀ j, ‖z j‖ ≤ r}
  have hB_ne : B.Nonempty := ⟨0, fun j ↦ by simp [hr]⟩
  have hB_comp : IsCompact B := by
    have heq : B = Set.pi Set.univ fun _ : Fin q ↦ Metric.closedBall (0 : ℂ) r := by
      ext z
      simp [B, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) r
  have hcont0 : Continuous (fun w : Fin q → ℂ ↦ ‖sliceEntireCharFun μ 0 w‖) :=
    continuous_norm.comp (differentiable_sliceEntireCharFun μ hF₀ hF₀_eq 0).continuous
  have hbdd0 : BddAbove ((fun w : Fin q → ℂ ↦ ‖sliceEntireCharFun μ 0 w‖) '' B) :=
    (hB_comp.image hcont0).bddAbove
  refine csSup_le (hB_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hle⟩ := norm_sliceEntireCharFun_le_zero_slice μ s₁ z hz
  exact hle.trans (le_csSup hbdd0 ⟨w, hw, rfl⟩)

end PolydiscExtension

end Papers.arxiv_2307_01132
